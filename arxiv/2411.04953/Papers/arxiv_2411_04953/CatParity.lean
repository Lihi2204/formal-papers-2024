module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Jackson Morris, "Quantum
   Threshold is Powerful", arXiv:2411.04953, https://arxiv.org/abs/2411.04953. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04953.Parallel
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nekomata, Cat-State, Parity, and Fanout Equivalences

This module proves the exact and approximate constant-depth reductions between cat/nekomata
preparation, `Parity`, and `Fanout` used in Daniel Grier and Jackson Morris, *"Quantum Threshold
is Powerful"* (`arXiv:2411.04953`, Sections 2–3 & Appendix A, `main.tex:260-297, 318-330,
460-467, 559-622`), unconditionally under standard Lean axioms.

## Main definitions

* `hadamardAll`: depth-`0` layer applying Hadamard `H` to all `n` qubits.
* `czCircuit`, `parallelCZ`: `CZ` and parallel `n`-qubit `CZ` from `HasCNOT`.
* `ImplementsCatCopy`: Moore's cat-copy condition `(α|0⟩ + β|1⟩)|0^{n-1}⟩ ↦ α|0^n⟩ + β|1^n⟩`.
* `orGateCircuit`: depth-`1` `QAC` realization of `n`-ary `OR` from `genToffoli` and `X`.
* `nekomataToParityCircuit`: the Figure 2 (`fig:nekomata_to_parity`) reduction from an
  (approximate) `n`-nekomata preparer `C` to `Parity_n`.

## Main results

* `hadamard_conj_fanout_eq_parity`, `approxImplements_fanout_of_parity`,
  `approxImplements_parity_of_fanout`: `H^{⊗(n+1)} F_n H^{⊗(n+1)} = P_n`.
* `proposition_cat_to_fanout`: Proposition `cat-to-fanout` (`main.tex:460-467`, Moore Prop 1).
* `lemma_approx_nek`: Lemma `approx-nek` (`main.tex:318-330`, Rosenthal Lemma 4.3).
* `exactImplements_fanout_of_parity`, `exactImplements_parity_of_fanout`: exact `QAC^0`
  equivalence between `Parity_n` and `Fanout_n` (part of Proposition `EQUIV`, `main.tex:260-268`).
* `approxImplements_nekomataToParityCircuit`, `approxNekomata_of_approxFanout`,
  `lemma_approx_nek_par_fan`, `lemma_approx_nek_par_fan_sqrt_fidelity`,
  `proposition_equiv` (in `NekomataParity.lean`): repaired Lemma `approx-NEK-PAR-FAN`
  (`main.tex:290-297, 601-622`, Rosenthal Thm 3.1) and Proposition `EQUIV`.
* `nekomataToParity_sharpness_counterexample` (in `NekomataParity.lean`): exact
  `4 √(ε (1 - ε))` sharpness witness showing Figure 2 incurs `Θ(√ε)` operator-norm error under
  squared-fidelity `ε`-approximate nekomata.
-/

public section

namespace Papers.arxiv_2411_04953

open Cslib.Quantum Matrix Finset

/-! ### Hadamard Layer and the Parity–Fanout Conjugation Identity -/

/-- Apply the Hadamard gate `H` to every qubit in `Fin n` (depth `0`, size `0`). -/
noncomputable def hadamardAll (n : ℕ) : LayeredCircuit n :=
  LayeredCircuit.ofSingles
    ((List.finRange n).map fun q : Fin n =>
      ⟨1, Gate.hadamard, ⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩⟩)
    (fun g hg => by obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg; rfl)

@[simp]
theorem depth_hadamardAll (n : ℕ) : (hadamardAll n).depth = 0 := by
  simp [hadamardAll]

@[simp]
theorem size_hadamardAll (n : ℕ) : (hadamardAll n).size = 0 := by
  simp [hadamardAll]

theorem isOver_hadamardAll (B : Set (Σ k, Gate k)) (n : ℕ) : (hadamardAll n).IsOver B :=
  LayeredCircuit.isOver_ofSingles B _ _

private theorem hadamard_entry (b₁ b₂ : Bool) :
    (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => b₁) (fun _ => b₂) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if b₁ && b₂ then (-1 : ℂ) else 1) := by
  have h0 : (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => b₁) (fun _ => b₂) =
      Gate.hadamardMatrix b₁ b₂ := rfl
  rw [h0]
  cases b₁ <;> cases b₂ <;> simp [Gate.hadamardMatrix]

theorem placed_hadamard_matrix {n : ℕ} (q : Fin n) (y x : Fin n → Bool) :
    ((⟨1, Gate.hadamard, ⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩⟩ : PlacedGate n).matrix :
        Matrix _ _ ℂ) y x =
      if ∀ j, j ≠ q → y j = x j then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if y q && x q then (-1 : ℂ) else 1)
      else 0 := by
  let e : Fin 1 ↪ Fin n := ⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩
  have he (i : Fin 1) : e i = q := rfl
  change ((⟨1, Gate.hadamard, e⟩ : PlacedGate n).matrix : Matrix _ _ ℂ) y x = _
  rw [PlacedGate.matrix_apply]
  have hiff : (∀ j, (¬∃ i : Fin 1, e i = j) → y j = x j) ↔ ∀ j, j ≠ q → y j = x j :=
    ⟨fun h j hj => h j fun ⟨i, hEq⟩ => hj ((he i).symm.trans hEq).symm,
      fun h j hj => h j fun hEq => hj ⟨0, hEq.symm⟩⟩
  dsimp only
  rw [if_congr hiff rfl rfl]
  by_cases hc : ∀ j, j ≠ q → y j = x j
  · rw [ite_eq_left hc, ite_eq_left hc]
    have hy : y ∘ e = fun _ => y q := funext fun i => congrArg y (he i)
    have hx : x ∘ e = fun _ => x q := funext fun i => congrArg x (he i)
    rw [hy, hx]
    exact hadamard_entry (y q) (x q)
  · rw [ite_eq_right hc, ite_eq_right hc]

private theorem matrix_hadamard_subset {n : ℕ} (qs : List (Fin n)) (hnd : qs.Nodup)
    (y x : Fin n → Bool) :
    (Circuit.matrix (qs.map fun q : Fin n =>
        (⟨1, Gate.hadamard, ⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩⟩ : PlacedGate n)) :
        Matrix _ _ ℂ) y x =
      if ∀ j, j ∉ qs → y j = x j then
        (qs.map fun q => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (if y q && x q then (-1 : ℂ) else 1)).prod
      else 0 := by
  induction qs generalizing y x with
  | nil =>
    simp [Matrix.one_apply, funext_iff]
  | cons q rest ih =>
    obtain ⟨hqnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, Circuit.matrix_cons, Submonoid.coe_mul, Matrix.mul_apply,
      ih hnd', placed_hadamard_matrix]
    let z₀ : Fin n → Bool := Function.update x q (y q)
    rw [Finset.sum_eq_single z₀]
    · have hz₀x : ∀ j, j ≠ q → z₀ j = x j := fun j hj => by simp [z₀, hj]
      have hz₀q : z₀ q = y q := by simp [z₀]
      rw [ite_eq_left hz₀x, hz₀q]
      have hcond : (∀ j, j ∉ rest → y j = z₀ j) ↔ ∀ j, j ∉ q :: rest → y j = x j := by
        constructor
        · intro h j hj
          have hjq : j ≠ q := fun hEq => hj (hEq ▸ List.mem_cons_self)
          have hjr : j ∉ rest := fun hr => hj (List.mem_cons_of_mem _ hr)
          exact (h j hjr).trans (hz₀x j hjq)
        · intro h j hjr
          by_cases hjq : j = q
          · subst hjq; simp [z₀]
          · rw [hz₀x j hjq]
            exact h j fun hm => (List.mem_cons.mp hm).elim hjq hjr
      rw [if_congr hcond rfl rfl]
      by_cases hc : ∀ j, j ∉ q :: rest → y j = x j
      · rw [ite_eq_left hc, ite_eq_left hc]
        have hmap : rest.map (fun r => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (if y r && z₀ r then (-1 : ℂ) else 1)) =
          rest.map (fun r => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (if y r && x r then (-1 : ℂ) else 1)) := by
          refine List.map_congr_left fun r hr => ?_
          have hrq : r ≠ q := fun hEq => hqnot (hEq ▸ hr)
          simp [z₀, hrq]
        rw [hmap, List.prod_cons, mul_comm]
      · rw [ite_eq_right hc, ite_eq_right hc, zero_mul]
    · intro z _ hz
      by_cases h1 : ∀ j, j ∉ rest → y j = z j
      · by_cases h2 : ∀ j, j ≠ q → z j = x j
        · exfalso; apply hz; funext j
          by_cases hjq : j = q
          · subst hjq; simp [z₀, (h1 j hqnot).symm]
          · simp [z₀, hjq, h2 j hjq]
        · rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem matrix_hadamardAll (n : ℕ) (y x : Fin n → Bool) :
    ((hadamardAll n).matrix : Matrix _ _ ℂ) y x =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
        ∏ i : Fin n, (if y i && x i then (-1 : ℂ) else 1) := by
  rw [LayeredCircuit.matrix_eq, hadamardAll, LayeredCircuit.toCircuit_ofSingles,
    matrix_hadamard_subset (List.finRange n) (List.nodup_finRange n)]
  have hcov : ∀ j : Fin n, j ∉ List.finRange n → y j = x j :=
    fun j hj => absurd (List.mem_finRange j) hj
  rw [ite_eq_left hcov, ← List.prod_toFinset _ (List.nodup_finRange n)]
  have htf : (List.finRange n).toFinset = Finset.univ := by ext i; simp
  rw [htf, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem hadamardAll_mul_self (n : ℕ) : (hadamardAll n).matrix * (hadamardAll n).matrix = 1 := by
  apply Subtype.ext; ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, OneMemClass.coe_one, Matrix.one_apply,
    matrix_hadamardAll]
  have hfact : ∀ z : Fin n → Bool,
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (∏ i : Fin n, (if y i && z i then (-1 : ℂ) else 1)) *
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (∏ i : Fin n, (if z i && x i then (-1 : ℂ) else 1))) =
      ∏ i : Fin n, ((2 : ℂ)⁻¹ *
        ((if y i && z i then (-1 : ℂ) else 1) * (if z i && x i then (-1 : ℂ) else 1))) := by
    intro z
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_mul_distrib]
    have hsq : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      push_cast; rfl
    calc
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (∏ i, if y i && z i then (-1 : ℂ) else 1) *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (∏ i, if z i && x i then (-1 : ℂ) else 1))
          = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ n *
              ((∏ i, if y i && z i then (-1 : ℂ) else 1) *
                (∏ i, if z i && x i then (-1 : ℂ) else 1)) := by rw [mul_pow]; ring
      _ = (2 : ℂ)⁻¹ ^ n * ((∏ i, if y i && z i then (-1 : ℂ) else 1) *
            (∏ i, if z i && x i then (-1 : ℂ) else 1)) := by rw [hsq]
  rw [Finset.sum_congr rfl fun z _ => hfact z,
    ← Fintype.prod_sum (fun i b => (2 : ℂ)⁻¹ *
      ((if y i && b then (-1 : ℂ) else 1) * (if b && x i then (-1 : ℂ) else 1)))]
  have hbit (i : Fin n) :
      (∑ b : Bool, (2 : ℂ)⁻¹ *
        ((if y i && b then (-1 : ℂ) else 1) * (if b && x i then (-1 : ℂ) else 1))) =
      if y i = x i then 1 else 0 := by
    rw [Fintype.sum_bool]
    cases y i <;> cases x i <;> norm_num
  rw [Finset.prod_congr rfl fun i _ => hbit i]
  by_cases hyx : y = x
  · subst hyx; simp
  · rw [ite_eq_right hyx]
    have hex : ∃ i : Fin n, y i ≠ x i := by
      by_contra h; push Not at h; exact hyx (funext h)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem prod_neg_one_pow_hammingWeight {n : ℕ} (x : Fin n → Bool) :
    (∏ i : Fin n, (if x i then (-1 : ℂ) else 1)) =
      if hammingWeight x % 2 = 1 then -1 else 1 := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => x i = true)]
  have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin n => x i = true),
      (if x i then (-1 : ℂ) else 1)) = (-1 : ℂ) ^ hammingWeight x := by
    rw [Finset.prod_congr rfl fun i hi => ite_eq_left (Finset.mem_filter.mp hi).2,
      Finset.prod_const, hammingWeight_eq]
  have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬x i = true),
      (if x i then (-1 : ℂ) else 1)) = 1 := by
    rw [Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_filter.mp hi).2,
      Finset.prod_const_one]
  rw [h1, h2, mul_one]
  rcases Nat.even_or_odd (hammingWeight x) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hmod : hammingWeight x % 2 = 0 := by omega
    rw [hmod, ite_eq_right (by decide), hk, ← two_mul, pow_mul]; norm_num
  · have hmod : hammingWeight x % 2 = 1 := by omega
    rw [hmod, ite_eq_left rfl, hk, pow_add, pow_mul]; norm_num

/-- Hadamard conjugation identity (`main.tex:562`):
`H^{⊗(n+1)} F_n H^{⊗(n+1)} = P_n`. -/
theorem hadamard_conj_fanout_eq_parity (n : ℕ) :
    (hadamardAll (n + 1)).matrix * (fanoutGate n) * (hadamardAll (n + 1)).matrix =
      parityGate n := by
  apply Subtype.ext; ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, matrix_hadamardAll, fanoutGate_apply]
  have hinner (w : Fin (n + 1) → Bool) :
      (∑ z : Fin (n + 1) → Bool,
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n + 1) *
          ∏ i, (if y i && z i then (-1 : ℂ) else 1)) *
        (if z = (fun i => if i = 0 then w 0 else w i ^^ w 0) then 1 else 0)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n + 1) *
        ∏ i, (if y i && (if i = 0 then w 0 else w i ^^ w 0) then (-1 : ℂ) else 1) := by
    rw [Finset.sum_eq_single (fun i => if i = 0 then w 0 else w i ^^ w 0)]
    · simp
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun w _ => by rw [hinner w]]
  -- Split sum over `w : Fin (n + 1) → Bool` into `b = w 0` and `u = tailBits w`
  let eqv : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
    { toFun := fun w => (w 0, tailBits w)
      invFun := fun p => consBit p.1 p.2
      left_inv := fun w => consBit_zero_tailBits w
      right_inv := fun p => by
        ext
        · simp
        · simp [consBit_apply] }
  rw [Fintype.sum_equiv eqv _ (fun p =>
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n + 1) *
        ((if y 0 && p.1 then (-1 : ℂ) else 1) *
          ∏ i : Fin n, (if y i.succ && (p.2 i ^^ p.1) then (-1 : ℂ) else 1))) *
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n + 1) *
        ((if p.1 && x 0 then (-1 : ℂ) else 1) *
          ∏ i : Fin n, (if p.2 i && x i.succ then (-1 : ℂ) else 1)))) (fun w => by
    simp only [eqv, Equiv.coe_fn_mk, Fin.prod_univ_succ, ↓reduceIte, Fin.succ_ne_zero,
      tailBits_apply])]
  have hsq : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast; rfl
  have hxor (a b c : Bool) :
      (if a && (b ^^ c) then (-1 : ℂ) else 1) =
        (if a && b then (-1 : ℂ) else 1) * (if a && c then (-1 : ℂ) else 1) := by
    cases a <;> cases b <;> cases c <;> norm_num
  rw [Fintype.sum_prod_type]
  have hsplit (b : Bool) (u : Fin n → Bool) :
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n + 1) *
        ((if y 0 && b then (-1 : ℂ) else 1) *
          ∏ i : Fin n, (if y i.succ && (u i ^^ b) then (-1 : ℂ) else 1))) *
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n + 1) *
        ((if b && x 0 then (-1 : ℂ) else 1) *
          ∏ i : Fin n, (if u i && x i.succ then (-1 : ℂ) else 1))) =
      ((2 : ℂ)⁻¹ * ((if y 0 && b then (-1 : ℂ) else 1) * (if b && x 0 then (-1 : ℂ) else 1) *
          ∏ i : Fin n, (if y i.succ && b then (-1 : ℂ) else 1))) *
        (∏ i : Fin n, ((2 : ℂ)⁻¹ *
          ((if y i.succ && u i then (-1 : ℂ) else 1) *
            (if u i && x i.succ then (-1 : ℂ) else 1)))) := by
    have hprod := Finset.prod_congr rfl fun i (_ : i ∈ Finset.univ) => hxor (y i.succ) (u i) b
    rw [hprod, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n + 1)) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n + 1)) =
        (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ ^ n := by
      rw [← mul_pow, hsq, pow_succ']
    calc
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n + 1) *
          ((if y 0 && b then (-1 : ℂ) else 1) *
            ((∏ i : Fin n, if y i.succ && u i then (-1 : ℂ) else 1) *
              (∏ i : Fin n, if y i.succ && b then (-1 : ℂ) else 1)))) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n + 1) *
          ((if b && x 0 then (-1 : ℂ) else 1) *
            (∏ i : Fin n, if u i && x i.succ then (-1 : ℂ) else 1)))
          = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n + 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n + 1)) *
              ((if y 0 && b then (-1 : ℂ) else 1) * (if b && x 0 then (-1 : ℂ) else 1) *
                (∏ i : Fin n, if y i.succ && b then (-1 : ℂ) else 1)) *
              ((∏ i : Fin n, if y i.succ && u i then (-1 : ℂ) else 1) *
                (∏ i : Fin n, if u i && x i.succ then (-1 : ℂ) else 1)) := by ring
      _ = _ := by rw [hpow]; ring
  simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul]
  have htail_sum : (∑ u : Fin n → Bool, ∏ i : Fin n, ((2 : ℂ)⁻¹ *
      ((if y i.succ && u i then (-1 : ℂ) else 1) * (if u i && x i.succ then (-1 : ℂ) else 1)))) =
      if tailBits y = tailBits x then 1 else 0 := by
    rw [← Fintype.prod_sum (fun (i : Fin n) (c : Bool) => (2 : ℂ)⁻¹ *
      ((if y i.succ && c then (-1 : ℂ) else 1) * (if c && x i.succ then (-1 : ℂ) else 1)))]
    have hbit (i : Fin n) :
        (∑ c : Bool, (2 : ℂ)⁻¹ *
          ((if y i.succ && c then (-1 : ℂ) else 1) * (if c && x i.succ then (-1 : ℂ) else 1))) =
        if y i.succ = x i.succ then 1 else 0 := by
      rw [Fintype.sum_bool]
      cases y i.succ <;> cases x i.succ <;> norm_num
    rw [Finset.prod_congr rfl fun i _ => hbit i]
    by_cases ht : tailBits y = tailBits x
    · rw [ite_eq_left ht]
      refine Finset.prod_eq_one fun i _ =>
        ite_eq_left (by simpa [tailBits_apply] using congrFun ht i)
    · rw [ite_eq_right ht]
      have hex : ∃ i : Fin n, y i.succ ≠ x i.succ := by
        by_contra h; push Not at h; exact ht (funext fun i => by simpa [tailBits_apply] using h i)
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  have hhead_sum : (∑ b : Bool, (2 : ℂ)⁻¹ *
      ((if y 0 && b then (-1 : ℂ) else 1) * (if b && x 0 then (-1 : ℂ) else 1) *
        ∏ i : Fin n, (if y i.succ && b then (-1 : ℂ) else 1))) =
      if y 0 = (x 0 ^^ decide (hammingWeight (tailBits y) % 2 = 1)) then 1 else 0 := by
    rw [Fintype.sum_bool]
    have hfalse : (∏ i : Fin n, (if y i.succ && false then (-1 : ℂ) else 1)) = 1 := by simp
    have htrue : (∏ i : Fin n, (if y i.succ && true then (-1 : ℂ) else 1)) =
        if hammingWeight (tailBits y) % 2 = 1 then -1 else 1 := by
      simpa [tailBits_apply] using prod_neg_one_pow_hammingWeight (tailBits y)
    rw [hfalse, htrue]
    cases y 0 <;> cases x 0 <;> by_cases hp : hammingWeight (tailBits y) % 2 = 1 <;>
      simp [hp] <;> norm_num
  rw [htail_sum, hhead_sum, parityGate_apply]
  by_cases ht : tailBits y = tailBits x
  · rw [ite_eq_left ht, mul_one, ht]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h0
      funext i
      refine Fin.cases ?_ ?_ i
      · simpa [Function.update_apply] using h0
      · intro j; simpa [Function.update_apply, tailBits_apply] using congrFun ht j
    · intro h
      have := congrFun h 0; simpa [Function.update_apply] using this
  · rw [ite_eq_right ht, mul_zero]
    refine (ite_eq_right fun hy => ht (funext fun j => ?_)).symm
    have := congrFun hy j.succ
    simpa [tailBits_apply, Function.update_apply, Fin.succ_ne_zero] using this

theorem hadamard_conj_parity_eq_fanout (n : ℕ) :
    (hadamardAll (n + 1)).matrix * (parityGate n) * (hadamardAll (n + 1)).matrix =
      fanoutGate n := by
  rw [← hadamard_conj_fanout_eq_parity n]
  calc
    (hadamardAll (n + 1)).matrix *
        ((hadamardAll (n + 1)).matrix * fanoutGate n * (hadamardAll (n + 1)).matrix) *
        (hadamardAll (n + 1)).matrix
        = ((hadamardAll (n + 1)).matrix * (hadamardAll (n + 1)).matrix) * fanoutGate n *
            ((hadamardAll (n + 1)).matrix * (hadamardAll (n + 1)).matrix) := by
          simp only [mul_assoc]
    _ = fanoutGate n := by rw [hadamardAll_mul_self, one_mul, mul_one]

/-- Conjugating a circuit approximating `Parity_n` by `H^{⊗(n+1)}` on the first `n + 1` qubits
yields a circuit of identical depth, size, and ancillas approximating `Fanout_n` with the same
error `ε` (`main.tex:609-612`). -/
theorem approxImplements_fanout_of_parity {n a : ℕ} {C : LayeredCircuit ((n + 1) + a)} {ε : ℝ}
    (hC : ApproxImplements (parityGate n) C ε) :
    let H := (hadamardAll (n + 1)).mapWires (firstEmb (n + 1) a)
    let D := (H.append C).append H
    D.depth = C.depth ∧ D.size = C.size ∧
      (∀ B, C.IsOver B → D.IsOver B) ∧
      ApproxImplements (fanoutGate n) D ε := by
  intro H D
  refine ⟨by simp [D, H], by simp [D, H],
    fun B hB => LayeredCircuit.isOver_append
      (LayeredCircuit.isOver_append (LayeredCircuit.isOver_mapWires _ (isOver_hadamardAll B _)) hB)
      (LayeredCircuit.isOver_mapWires _ (isOver_hadamardAll B _)), ?_⟩
  rw [approxImplements_iff]
  intro ψ
  have hH_emb (v : Qubits (n + 1)) :
      H.eval (embedZero (a := a) v) = embedZero (a := a) ((hadamardAll (n + 1)).eval v) := by
    rw [embedZero_eq_embedState, embedZero_eq_embedState]
    exact LayeredCircuit.eval_mapWires_embedState (firstEmb (n + 1) a) (hadamardAll (n + 1)) _ v
  have hfan_eq : unitaryEquiv (fanoutGate n) ψ =
      (hadamardAll (n + 1)).eval
        (unitaryEquiv (parityGate n) ((hadamardAll (n + 1)).eval ψ)) := by
    rw [← hadamard_conj_parity_eq_fanout n, LayeredCircuit.eval_eq_unitaryEquiv,
      LayeredCircuit.eval_eq_unitaryEquiv, unitaryEquiv_mul, unitaryEquiv_mul]
  rw [hfan_eq]
  simp only [D, LayeredCircuit.eval_append]
  rw [hH_emb ψ, ← hH_emb (unitaryEquiv (parityGate n) ((hadamardAll (n + 1)).eval ψ)),
    ← map_sub, H.norm_eval]
  have hstep := (approxImplements_iff.mp hC) ((hadamardAll (n + 1)).eval ψ)
  rwa [(hadamardAll (n + 1)).norm_eval] at hstep

/-- Symmetric direction: `ε`-approximate `Fanout_n` yields `ε`-approximate `Parity_n`. -/
theorem approxImplements_parity_of_fanout {n a : ℕ} {C : LayeredCircuit ((n + 1) + a)} {ε : ℝ}
    (hC : ApproxImplements (fanoutGate n) C ε) :
    let H := (hadamardAll (n + 1)).mapWires (firstEmb (n + 1) a)
    let D := (H.append C).append H
    D.depth = C.depth ∧ D.size = C.size ∧
      (∀ B, C.IsOver B → D.IsOver B) ∧
      ApproxImplements (parityGate n) D ε := by
  intro H D
  refine ⟨by simp [D, H], by simp [D, H],
    fun B hB => LayeredCircuit.isOver_append
      (LayeredCircuit.isOver_append (LayeredCircuit.isOver_mapWires _ (isOver_hadamardAll B _)) hB)
      (LayeredCircuit.isOver_mapWires _ (isOver_hadamardAll B _)), ?_⟩
  rw [approxImplements_iff]
  intro ψ
  have hH_emb (v : Qubits (n + 1)) :
      H.eval (embedZero (a := a) v) = embedZero (a := a) ((hadamardAll (n + 1)).eval v) := by
    rw [embedZero_eq_embedState, embedZero_eq_embedState]
    exact LayeredCircuit.eval_mapWires_embedState (firstEmb (n + 1) a) (hadamardAll (n + 1)) _ v
  have hpar_eq : unitaryEquiv (parityGate n) ψ =
      (hadamardAll (n + 1)).eval
        (unitaryEquiv (fanoutGate n) ((hadamardAll (n + 1)).eval ψ)) := by
    rw [← hadamard_conj_fanout_eq_parity n, LayeredCircuit.eval_eq_unitaryEquiv,
      LayeredCircuit.eval_eq_unitaryEquiv, unitaryEquiv_mul, unitaryEquiv_mul]
  rw [hpar_eq]
  simp only [D, LayeredCircuit.eval_append]
  rw [hH_emb ψ, ← hH_emb (unitaryEquiv (fanoutGate n) ((hadamardAll (n + 1)).eval ψ)),
    ← map_sub, H.norm_eval]
  have hstep := (approxImplements_iff.mp hC) ((hadamardAll (n + 1)).eval ψ)
  rwa [(hadamardAll (n + 1)).norm_eval] at hstep

theorem exactImplements_fanout_of_parity {n a : ℕ} {C : LayeredCircuit ((n + 1) + a)}
    (hC : ExactImplements (parityGate n) C) :
    let H := (hadamardAll (n + 1)).mapWires (firstEmb (n + 1) a)
    let D := (H.append C).append H
    D.depth = C.depth ∧ D.size = C.size ∧
      (∀ B, C.IsOver B → D.IsOver B) ∧
      ExactImplements (fanoutGate n) D := by
  intro H D
  obtain ⟨hd, hs, ho, ha⟩ := approxImplements_fanout_of_parity (hC.toApprox le_rfl)
  refine ⟨hd, hs, ho, exactImplements_iff.mpr fun ψ => ?_⟩
  have h := (approxImplements_iff.mp ha) ψ
  rw [zero_mul] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

theorem exactImplements_parity_of_fanout {n a : ℕ} {C : LayeredCircuit ((n + 1) + a)}
    (hC : ExactImplements (fanoutGate n) C) :
    let H := (hadamardAll (n + 1)).mapWires (firstEmb (n + 1) a)
    let D := (H.append C).append H
    D.depth = C.depth ∧ D.size = C.size ∧
      (∀ B, C.IsOver B → D.IsOver B) ∧
      ExactImplements (parityGate n) D := by
  intro H D
  obtain ⟨hd, hs, ho, ha⟩ := approxImplements_parity_of_fanout (hC.toApprox le_rfl)
  refine ⟨hd, hs, ho, exactImplements_iff.mpr fun ψ => ?_⟩
  have h := (approxImplements_iff.mp ha) ψ
  rw [zero_mul] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-! ### Controlled-Z and Parallel Controlled-Z Layers -/

/-- Realize `CZ = (I ⊗ H) · CNOT · (I ⊗ H)` from a zero-ancilla `CNOT` circuit. -/
noncomputable def czCircuit (Ccnot : LayeredCircuit 2) : LayeredCircuit 2 :=
  let H1 := LayeredCircuit.singleQubitGate Gate.hadamard 1
  (H1.append Ccnot).append H1

@[simp]
theorem depth_czCircuit (Ccnot : LayeredCircuit 2) : (czCircuit Ccnot).depth = Ccnot.depth := by
  rw [czCircuit, LayeredCircuit.depth_append, LayeredCircuit.depth_append _ Ccnot]
  simp

@[simp]
theorem size_czCircuit (Ccnot : LayeredCircuit 2) : (czCircuit Ccnot).size = Ccnot.size := by
  rw [czCircuit, LayeredCircuit.size_append, LayeredCircuit.size_append _ Ccnot]
  simp

theorem isOver_czCircuit {B : Set (Σ k, Gate k)} {Ccnot : LayeredCircuit 2} (hC : Ccnot.IsOver B) :
    (czCircuit Ccnot).IsOver B :=
  LayeredCircuit.isOver_append
    (LayeredCircuit.isOver_append (LayeredCircuit.isOver_singleQubitGate B _ _) hC)
    (LayeredCircuit.isOver_singleQubitGate B _ _)

theorem matrix_czCircuit {Ccnot : LayeredCircuit 2} (hM : Ccnot.matrix = Gate.cnot) :
    (czCircuit Ccnot).matrix = Gate.controlled Gate.pauliZ := by
  have hH1 (y x : Fin 2 → Bool) :
      ((LayeredCircuit.singleQubitGate (n := 2) Gate.hadamard 1).matrix : Matrix _ _ ℂ) y x =
        if y 0 = x 0 then
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if y 1 && x 1 then (-1 : ℂ) else 1)
        else 0 := by
    rw [LayeredCircuit.matrix_eq, LayeredCircuit.toCircuit_singleQubitGate,
      Circuit.matrix_cons, Circuit.matrix_nil, one_mul, placed_hadamard_matrix]
    refine if_congr ⟨fun h => h 0 (by decide), fun h j hj => by
      fin_cases j
      · exact h
      · exact absurd rfl hj⟩ rfl rfl
  apply Subtype.ext; ext y x
  simp only [czCircuit, LayeredCircuit.matrix_append, Submonoid.coe_mul, Matrix.mul_apply, hM,
    hH1, Gate.cnot_apply, Gate.controlled_apply, Gate.pauliZ_apply]
  have hinner (z : Fin 2 → Bool) :
      (∑ w : Fin 2 → Bool,
        (if z = Function.update w 1 (w 1 ^^ w 0) then (1 : ℂ) else 0) *
        (if w 0 = x 0 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if w 1 && x 1 then -1 else 1) else 0)) =
      if z 0 = x 0 then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if (z 1 ^^ z 0) && x 1 then -1 else 1)
      else 0 := by
    let w₀ : Fin 2 → Bool := Function.update z 1 (z 1 ^^ z 0)
    have hz_iff (w : Fin 2 → Bool) : z = Function.update w 1 (w 1 ^^ w 0) ↔ w = w₀ := by
      constructor
      · intro h
        have h0 : z 0 = w 0 := by
          have := congrFun h 0; rwa [Function.update_of_ne (by decide)] at this
        have h1 : z 1 = (w 1 ^^ w 0) := by
          have := congrFun h 1; rwa [Function.update_self] at this
        funext i; fin_cases i
        · change w 0 = w₀ 0; simp [w₀, h0]
        · change w 1 = w₀ 1
          rw [show w₀ 1 = (z 1 ^^ z 0) from Function.update_self 1 _ z, h0, h1, Bool.xor_assoc,
            Bool.xor_self, Bool.xor_false]
      · intro h; subst h; funext i; fin_cases i <;> simp [w₀]
    rw [Finset.sum_eq_single w₀]
    · rw [ite_eq_left ((hz_iff w₀).mpr rfl), one_mul]
      simp [w₀]
    · intro w _ hw
      have hne : ¬z = Function.update w 1 (w 1 ^^ w 0) := fun h => hw ((hz_iff w).mp h)
      rw [ite_eq_right hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun z _ => by rw [hinner z]]
  let eqv : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun z => (z 0, z 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun z => by funext i; fin_cases i <;> rfl
      right_inv := fun p => by ext <;> rfl }
  rw [Fintype.sum_equiv eqv _ (fun p =>
      (if y 0 = p.1 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if y 1 && p.2 then -1 else 1) else 0) *
      (if p.1 = x 0 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if (p.2 ^^ p.1) && x 1 then -1 else 1)
        else 0))
    (fun z => by simp only [eqv, Equiv.coe_fn_mk]), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have hsq : (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  cases y 0 <;> cases x 0 <;> cases y 1 <;> cases x 1 <;> simp [hsq] <;> norm_num

private def czPairEmb {n N : ℕ} (xs ts : Fin n ↪ Fin N) (hdisj : ∀ i j, xs i ≠ ts j) (i : Fin n) :
    Fin 2 ↪ Fin N :=
  ⟨fun k => if k = 0 then xs i else ts i, fun a b h => by
    fin_cases a <;> fin_cases b <;> simp_all [hdisj i i, (hdisj i i).symm]⟩

private theorem czPairEmb_apply {n N : ℕ} (xs ts : Fin n ↪ Fin N) (hdisj : ∀ i j, xs i ≠ ts j)
    (i : Fin n) (k : Fin 2) : czPairEmb xs ts hdisj i k = if k = 0 then xs i else ts i := rfl

private theorem czPairEmb_zero {n N : ℕ} (xs ts : Fin n ↪ Fin N) (hdisj : ∀ i j, xs i ≠ ts j)
    (i : Fin n) : czPairEmb xs ts hdisj i 0 = xs i := rfl

private theorem czPairEmb_one {n N : ℕ} (xs ts : Fin n ↪ Fin N) (hdisj : ∀ i j, xs i ≠ ts j)
    (i : Fin n) : czPairEmb xs ts hdisj i 1 = ts i := rfl

/-- Apply `n` disjoint `CZ` gates in parallel between wires `xs i` and `ts i` (`i : Fin n`). -/
noncomputable def parallelCZ {n N : ℕ} (Ccnot : LayeredCircuit 2)
    (xs ts : Fin n ↪ Fin N) (hdisj : ∀ i j, xs i ≠ ts j) : LayeredCircuit N :=
  LayeredCircuit.parallelCopies (czCircuit Ccnot) ((List.finRange n).map (czPairEmb xs ts hdisj))
    ((List.nodup_iff_pairwise_ne.mp (List.nodup_finRange n)).map _ fun {i j} hne a b h => by
      fin_cases a <;> fin_cases b <;> simp only [czPairEmb_apply] at h
      · exact hne (xs.injective h)
      · exact hdisj i j h
      · exact hdisj j i h.symm
      · exact hne (ts.injective h))

theorem depth_parallelCZ_le {n N : ℕ} (Ccnot : LayeredCircuit 2)
    (xs ts : Fin n ↪ Fin N) (hdisj : ∀ i j, xs i ≠ ts j) :
    (parallelCZ Ccnot xs ts hdisj).depth ≤ Ccnot.depth :=
  (LayeredCircuit.depth_parallelCopies_le (czCircuit Ccnot) _ _).trans (by
    simp [depth_czCircuit Ccnot])

theorem size_parallelCZ {n N : ℕ} (Ccnot : LayeredCircuit 2)
    (xs ts : Fin n ↪ Fin N) (hdisj : ∀ i j, xs i ≠ ts j) :
    (parallelCZ Ccnot xs ts hdisj).size = n * Ccnot.size := by
  rw [parallelCZ, LayeredCircuit.size_parallelCopies (czCircuit Ccnot), List.length_map,
    List.length_finRange, size_czCircuit Ccnot]

theorem isOver_parallelCZ {n N : ℕ} {B : Set (Σ k, Gate k)} {Ccnot : LayeredCircuit 2}
    (hC : Ccnot.IsOver B) (xs ts : Fin n ↪ Fin N) (hdisj : ∀ i j, xs i ≠ ts j) :
    (parallelCZ Ccnot xs ts hdisj).IsOver B :=
  LayeredCircuit.isOver_parallelCopies (isOver_czCircuit hC) _ _

theorem eval_parallelCZ_ket {n N : ℕ} {Ccnot : LayeredCircuit 2} (hM : Ccnot.matrix = Gate.cnot)
    (xs ts : Fin n ↪ Fin N) (hdisj : ∀ i j, xs i ≠ ts j) (z : Fin N → Bool) :
    (parallelCZ Ccnot xs ts hdisj).eval (ket z) =
      (∏ i : Fin n, (if z (xs i) && z (ts i) then (-1 : ℂ) else 1)) • ket z := by
  ext y
  rw [parallelCZ, LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_parallelCopies,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, matrix_czCircuit hM]
  by_cases hyz : y = z
  · subst hyz
    rw [ite_eq_left (fun _ _ => rfl), ite_eq_left rfl, mul_one, List.map_map,
      ← List.prod_toFinset _ (List.nodup_finRange n)]
    have htf : (List.finRange n).toFinset = Finset.univ := by ext i; simp
    rw [htf]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [Function.comp_apply]
    rw [Gate.controlled_apply, Gate.pauliZ_apply]
    have h0 : (y ∘ czPairEmb xs ts hdisj i) 0 = y (xs i) := rfl
    have h1 : (y ∘ czPairEmb xs ts hdisj i) 1 = y (ts i) := rfl
    simp only [h0, h1, ↓reduceIte]
    cases y (xs i) <;> cases y (ts i) <;> simp
  · rw [ite_eq_right hyz, mul_zero]
    split_ifs with hoff
    · rw [List.map_map]
      apply List.prod_eq_zero
      have hex : ∃ q, y q ≠ z q := by
        by_contra h; push Not at h; exact hyz (funext h)
      obtain ⟨q, hq⟩ := hex
      have hhit : ∃ i : Fin n, xs i = q ∨ ts i = q := by
        by_contra hnone; push Not at hnone
        refine hq (hoff q ?_)
        intro e he k
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
        fin_cases k <;> simp [czPairEmb_apply, (hnone i).1, (hnone i).2]
      obtain ⟨i, hi⟩ := hhit
      refine List.mem_map.mpr ⟨i, List.mem_finRange i, ?_⟩
      dsimp only [Function.comp_apply]
      rw [Gate.controlled_apply, Gate.pauliZ_apply]
      rcases hi with rfl | rfl
      · simp [czPairEmb_zero, hq]
      · simp [czPairEmb_one, hq]
    · rfl

/-! ### Proposition `cat-to-fanout` (`main.tex:460-467, 559-582`, Moore Prop 1) -/

/-- Moore's cat-copy condition (`main.tex:463`): `C` maps
`(α|0⟩ + β|1⟩)|0^{n-1}⟩|0^a⟩` to `(α|0^n⟩ + β|1^n⟩)|0^a⟩` for all unit single-qubit states. -/
def ImplementsCatCopy (n a : ℕ) (C : LayeredCircuit (n + a)) : Prop :=
  ∀ α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 →
    C.eval (α • ket (fun _ : Fin (n + a) => false) +
        β • ket (fun i : Fin (n + a) => decide (i.1 = 0))) =
      α • ket (fun _ : Fin (n + a) => false) +
        β • ket (fun i : Fin (n + a) => decide (i.1 < n))

theorem implementsCatCopy_iff_basis {n a : ℕ} (C : LayeredCircuit (n + a)) :
    ImplementsCatCopy n a C ↔
      C.eval (ket (fun _ : Fin (n + a) => false)) = ket (fun _ : Fin (n + a) => false) ∧
      C.eval (ket (fun i : Fin (n + a) => decide (i.1 = 0))) =
        ket (fun i : Fin (n + a) => decide (i.1 < n)) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa using h 1 0 (by norm_num)
    · simpa using h 0 1 (by norm_num)
  · rintro ⟨h0, h1⟩ α β _
    rw [map_add, map_smul, map_smul, h0, h1]

/-- `(2) → (1)` in Proposition `cat-to-fanout`: an exact implementation of `Fanout_{n-1}`
directly satisfies `ImplementsCatCopy n a`. -/
theorem implementsCatCopy_of_fanout {n a : ℕ} (hn : 1 ≤ n)
    {C : LayeredCircuit (n + a)}
    (hC : ExactImplements (fanoutGate (n - 1))
      (C.mapWires (finCongr (by omega : n + a = (n - 1 + 1) + a)).toEmbedding)) :
    ImplementsCatCopy n a C := by
  rw [implementsCatCopy_iff_basis]
  let eqv : Fin (n + a) ≃ Fin ((n - 1 + 1) + a) := finCongr (by omega)
  have heqv_val (i : Fin (n + a)) : (eqv i).1 = i.1 := rfl
  have hstep (b : Bool) :
      C.eval (ket (fun i : Fin (n + a) => if i.1 = 0 then b else false)) =
        ket (fun i : Fin (n + a) => if i.1 < n then b else false) := by
    have h1 := (exactImplements_iff.mp hC) (ket (consBit b (fun _ : Fin (n - 1) => false)))
    rw [eval_fanoutGate_ket, embedZero_ket, embedZero_ket] at h1
    have hpre : ket (inputPad (n - 1 + 1) a (consBit b fun _ => false)) =
        embedState eqv.toEmbedding (fun _ => false)
          (ket (fun i : Fin (n + a) => if i.1 = 0 then b else false)) := by
      rw [embedState_ket]; congr 1; funext j
      have hje : j = eqv.toEmbedding (eqv.symm j) := (eqv.apply_symm_apply j).symm
      conv_rhs => rw [hje, glue_apply_emb]
      have hval : (eqv.symm j).1 = j.1 := rfl
      rw [inputPad_apply, hval]
      by_cases hj0 : j.1 = 0
      · rw [dite_eq_left (by omega), ite_eq_left hj0]
        have hfz : (⟨j.1, by omega⟩ : Fin (n - 1 + 1)) = 0 := Fin.ext hj0
        rw [hfz, consBit_zero]
      · rw [ite_eq_right hj0]
        split_ifs with hlt
        · have hfne : (⟨j.1, hlt⟩ : Fin (n - 1 + 1)) =
              Fin.succ ⟨j.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [hfne, consBit_apply, Fin.cons_succ]
        · rfl
    have hpost : ket (inputPad (n - 1 + 1) a (consBit b fun _ => false ^^ b)) =
        embedState eqv.toEmbedding (fun _ => false)
          (ket (fun i : Fin (n + a) => if i.1 < n then b else false)) := by
      rw [embedState_ket]; congr 1; funext j
      have hje : j = eqv.toEmbedding (eqv.symm j) := (eqv.apply_symm_apply j).symm
      conv_rhs => rw [hje, glue_apply_emb]
      have hval : (eqv.symm j).1 = j.1 := rfl
      rw [inputPad_apply, hval]
      by_cases hjn : j.1 < n
      · rw [dite_eq_left (by omega), ite_eq_left hjn]
        by_cases hj0 : j.1 = 0
        · have hfz : (⟨j.1, by omega⟩ : Fin (n - 1 + 1)) = 0 := Fin.ext hj0
          rw [hfz, consBit_zero]
        · have hfne : (⟨j.1, by omega⟩ : Fin (n - 1 + 1)) =
              Fin.succ ⟨j.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [hfne, consBit_apply, Fin.cons_succ, Bool.false_xor]
      · rw [dite_eq_right (by omega), ite_eq_right hjn]
    rw [hpre, hpost, LayeredCircuit.eval_mapWires_embedState] at h1
    exact (embedState eqv.toEmbedding (fun _ => false)).injective h1
  refine ⟨?_, ?_⟩
  · simpa using hstep false
  · have h1 := hstep true
    have hl : (fun i : Fin (n + a) => decide (i.1 = 0)) =
        fun i : Fin (n + a) => if i.1 = 0 then true else false := by
      funext i; by_cases h : i.1 = 0 <;> simp [h]
    have hr : (fun i : Fin (n + a) => decide (i.1 < n)) =
        fun i : Fin (n + a) => if i.1 < n then true else false := by
      funext i; by_cases h : i.1 < n <;> simp [h]
    rw [hl, hr]; exact h1

private def catCopyEmb {n a : ℕ} (hn : 1 ≤ n) : Fin (n + a) ↪ Fin ((n + 1) + (n - 1 + a)) :=
  ⟨fun t => if h0 : t.1 = 0 then ⟨0, by omega⟩ else ⟨n + t.1, by omega⟩,
    fun t₁ t₂ h => by
      dsimp only at h
      by_cases h1 : t₁.1 = 0 <;> by_cases h2 : t₂.1 = 0
      · exact Fin.ext (by omega)
      · rw [dite_eq_left h1, dite_eq_right h2] at h
        have hv := congrArg Fin.val h; dsimp only at hv; omega
      · rw [dite_eq_right h1, dite_eq_left h2] at h
        have hv := congrArg Fin.val h; dsimp only at hv; omega
      · rw [dite_eq_right h1, dite_eq_right h2] at h
        have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)⟩

private theorem catCopyEmb_apply {n a : ℕ} (hn : 1 ≤ n) (t : Fin (n + a)) :
    catCopyEmb (a := a) hn t = if h0 : t.1 = 0 then ⟨0, by omega⟩ else ⟨n + t.1, by omega⟩ := rfl

private def catCopyXs {n a : ℕ} (_hn : 1 ≤ n) : Fin n ↪ Fin ((n + 1) + (n - 1 + a)) :=
  ⟨fun i => ⟨i.1 + 1, by omega⟩, fun i j h => Fin.ext (by
    have hv := congrArg Fin.val h; dsimp only at hv; omega)⟩

private theorem catCopyXs_val {n a : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (catCopyXs (a := a) hn i).1 = i.1 + 1 := rfl

private def catCopyTs {n a : ℕ} (hn : 1 ≤ n) : Fin n ↪ Fin ((n + 1) + (n - 1 + a)) :=
  ⟨fun i => catCopyEmb hn ⟨i.1, by omega⟩, fun i j h => Fin.ext (by
    simpa using congrArg Fin.val ((catCopyEmb hn).injective h))⟩

private theorem catCopyTs_apply {n a : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    catCopyTs (a := a) hn i = catCopyEmb hn ⟨i.1, by omega⟩ := rfl

private theorem catCopy_disj {n a : ℕ} (hn : 1 ≤ n) (i j : Fin n) :
    catCopyXs (a := a) hn i ≠ catCopyTs (a := a) hn j := by
  intro h
  have hv := congrArg Fin.val h
  rw [catCopyXs_val, catCopyTs_apply, catCopyEmb_apply] at hv
  by_cases hj0 : j.1 = 0
  · rw [dite_eq_left hj0] at hv; dsimp only at hv; omega
  · rw [dite_eq_right hj0] at hv; dsimp only at hv; omega

/-- `(1) → (3)` in Proposition `cat-to-fanout` (`main.tex:568-581`): construct an exact
`Parity_n` circuit from any cat-copy circuit `C` using `H`, `C`, parallel `CZ`, `C†`, `H`. -/
noncomputable def parityOfCatCopyCircuit {n a : ℕ} (hn : 1 ≤ n) (Ccnot : LayeredCircuit 2)
    (C : LayeredCircuit (n + a)) : LayeredCircuit ((n + 1) + (n - 1 + a)) :=
  let H0 := LayeredCircuit.singleQubitGate (n := (n + 1) + (n - 1 + a)) Gate.hadamard ⟨0, by omega⟩
  LayeredCircuit.seq [H0, C.mapWires (catCopyEmb hn),
    parallelCZ Ccnot (catCopyXs hn) (catCopyTs hn) (catCopy_disj hn),
    C.dagger.mapWires (catCopyEmb hn), H0]

theorem parityOfCatCopy_spec {n a : ℕ} (hn : 1 ≤ n) {B : Set (Σ k, Gate k)} (hStar : StarClosed B)
    {Ccnot : LayeredCircuit 2} (hCNOTB : Ccnot.IsOver B) (hCNOTM : Ccnot.matrix = Gate.cnot)
    {C : LayeredCircuit (n + a)} (hCB : C.IsOver B) (hCat : ImplementsCatCopy n a C) :
    let D := parityOfCatCopyCircuit hn Ccnot C
    D.depth ≤ 2 * C.depth + Ccnot.depth ∧
      D.size = 2 * C.size + n * Ccnot.size ∧
      D.IsOver B ∧
      ExactImplements (parityGate n) D := by
  intro D
  have hdepth : D.depth ≤ 2 * C.depth + Ccnot.depth := by
    simp only [D, parityOfCatCopyCircuit, LayeredCircuit.depth_seq, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, LayeredCircuit.depth_singleQubitGate, zero_add,
      LayeredCircuit.depth_mapWires, LayeredCircuit.depth_dagger]
    have hcz := depth_parallelCZ_le Ccnot (catCopyXs (a := a) hn) (catCopyTs (a := a) hn)
      (catCopy_disj hn)
    omega
  have hsize : D.size = 2 * C.size + n * Ccnot.size := by
    simp only [D, parityOfCatCopyCircuit, LayeredCircuit.size_seq, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, LayeredCircuit.size_singleQubitGate, zero_add,
      LayeredCircuit.size_mapWires, LayeredCircuit.size_dagger, size_parallelCZ]
    ring
  have hover : D.IsOver B := by
    refine LayeredCircuit.isOver_seq fun E hE => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl
    · exact LayeredCircuit.isOver_singleQubitGate B _ _
    · exact LayeredCircuit.isOver_mapWires _ hCB
    · exact isOver_parallelCZ hCNOTB _ _ _
    · exact LayeredCircuit.isOver_mapWires _ (LayeredCircuit.isOver_dagger hStar hCB)
    · exact LayeredCircuit.isOver_singleQubitGate B _ _
  refine ⟨hdepth, hsize, hover, exactImplements_iff.mpr fun ψ => ?_⟩
  rw [← sum_smul_ket ψ, embedZero_eq_embedState, embedZero_eq_embedState]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun w _ => congrArg (ψ.ofLp w • ·) ?_
  rw [← embedZero_eq_embedState, ← embedZero_eq_embedState, ← consBit_zero_tailBits w,
    eval_parityGate_ket, embedZero_ket, embedZero_ket]
  set b := w 0
  set x := tailBits w
  let N := (n + 1) + (n - 1 + a)
  let eC : Fin (n + a) ↪ Fin N := catCopyEmb hn
  let xs : Fin n ↪ Fin N := catCopyXs hn
  let ts : Fin n ↪ Fin N := catCopyTs hn
  let hdisj : ∀ i j : Fin n, xs i ≠ ts j := catCopy_disj hn
  let H0 := LayeredCircuit.singleQubitGate (n := N) Gate.hadamard ⟨0, by omega⟩
  let baseX : Fin N → Bool := inputPad (n + 1) (n - 1 + a) (consBit false x)
  have hH0_ket (c : Bool) :
      H0.eval (ket (inputPad (n + 1) (n - 1 + a) (consBit c x))) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          (ket baseX + (if c then (-1 : ℂ) else 1) •
            ket (Function.update baseX ⟨0, by omega⟩ true)) := by
    ext y
    dsimp only [H0]
    rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_eq,
      LayeredCircuit.toCircuit_singleQubitGate, Circuit.matrix_cons,
      Circuit.matrix_nil, one_mul, placed_hadamard_matrix]
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      ket_apply]
    have h0val : inputPad (n + 1) (n - 1 + a) (consBit c x) ⟨0, by omega⟩ = c := by
      simp [inputPad_apply, consBit_zero]
    have hne_agree (j : Fin N) (hj : j ≠ ⟨0, by omega⟩) :
        inputPad (n + 1) (n - 1 + a) (consBit c x) j = baseX j := by
      simp only [baseX, inputPad_apply]
      by_cases hlt : j.1 < n + 1
      · rw [dite_eq_left hlt, dite_eq_left hlt]
        have hpos : j.1 ≠ 0 := fun h0 => hj (Fin.ext h0)
        have hsucc : (⟨j.1, hlt⟩ : Fin (n + 1)) = Fin.succ ⟨j.1 - 1, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hsucc, consBit_apply, consBit_apply, Fin.cons_succ, Fin.cons_succ]
      · rw [dite_eq_right hlt, dite_eq_right hlt]
    by_cases hrest : ∀ j : Fin N, j ≠ ⟨0, by omega⟩ → y j = baseX j
    · have hrest' : ∀ j : Fin N, j ≠ ⟨0, by omega⟩ →
          y j = inputPad (n + 1) (n - 1 + a) (consBit c x) j :=
        fun j hj => (hrest j hj).trans (hne_agree j hj).symm
      rw [ite_eq_left hrest', h0val]
      cases hy0 : y ⟨0, by omega⟩
      · have hyb : y = baseX := funext fun j => by
          by_cases hj : j = ⟨0, by omega⟩
          · subst hj; simpa [baseX, inputPad_apply, consBit_zero] using hy0
          · exact hrest j hj
        have hne : y ≠ Function.update baseX ⟨0, by omega⟩ true := fun h => by
          have h0 := congrFun h ⟨0, by omega⟩
          rw [hy0, Function.update_self] at h0; exact Bool.false_ne_true h0
        rw [ite_eq_left hyb, ite_eq_right hne]; simp
      · have hyu : y = Function.update baseX ⟨0, by omega⟩ true := funext fun j => by
          by_cases hj : j = ⟨0, by omega⟩
          · subst hj; rw [hy0, Function.update_self]
          · rw [Function.update_of_ne hj]; exact hrest j hj
        have hne : y ≠ baseX := fun h => by
          have h0 := congrFun h ⟨0, by omega⟩
          have hb0 : baseX ⟨0, by omega⟩ = false := by
            simp [baseX, inputPad_apply, consBit_zero]
          rw [hy0, hb0] at h0; exact Bool.false_ne_true h0.symm
        rw [ite_eq_right hne, ite_eq_left hyu]; cases c <;> simp
    · have hrest' : ¬∀ j : Fin N, j ≠ ⟨0, by omega⟩ →
          y j = inputPad (n + 1) (n - 1 + a) (consBit c x) j :=
        fun h => hrest fun j hj => (h j hj).trans (hne_agree j hj)
      rw [ite_eq_right hrest']
      have hne1 : y ≠ baseX := fun h => hrest fun j _ => congrFun h j
      have hne2 : y ≠ Function.update baseX ⟨0, by omega⟩ true := fun h =>
        hrest fun j hj => by have h0 := congrFun h j; rwa [Function.update_of_ne hj] at h0
      rw [ite_eq_right hne1, ite_eq_right hne2]; simp
  have hH0_inv (c : Bool) :
      H0.eval ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          (ket baseX + (if c then (-1 : ℂ) else 1) •
            ket (Function.update baseX ⟨0, by omega⟩ true))) =
        ket (inputPad (n + 1) (n - 1 + a) (consBit c x)) := by
    rw [← hH0_ket c]
    have hH2 : H0.matrix * H0.matrix = 1 := by
      apply Subtype.ext; ext y₁ y₂
      simp only [Submonoid.coe_mul, Matrix.mul_apply, OneMemClass.coe_one, Matrix.one_apply, H0,
        LayeredCircuit.matrix_eq, LayeredCircuit.toCircuit_singleQubitGate,
        Circuit.matrix_cons, Circuit.matrix_nil, one_mul, placed_hadamard_matrix]
      by_cases hrest : ∀ j : Fin N, j ≠ ⟨0, by omega⟩ → y₁ j = y₂ j
      · let zF := Function.update y₂ ⟨0, by omega⟩ false
        let zT := Function.update y₂ ⟨0, by omega⟩ true
        have hsub : (∑ z : Fin N → Bool,
            (if ∀ j, j ≠ ⟨0, by omega⟩ → y₁ j = z j then
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if y₁ ⟨0, by omega⟩ && z ⟨0, by omega⟩ then -1 else 1)
            else 0) *
            (if ∀ j, j ≠ ⟨0, by omega⟩ → z j = y₂ j then
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if z ⟨0, by omega⟩ && y₂ ⟨0, by omega⟩ then -1 else 1)
            else 0)) =
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if y₁ ⟨0, by omega⟩ && false then -1 else 1)) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if false && y₂ ⟨0, by omega⟩ then -1 else 1)) +
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if y₁ ⟨0, by omega⟩ && true then -1 else 1)) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if true && y₂ ⟨0, by omega⟩ then -1 else 1)) := by
          have hpair : zF ≠ zT := fun h => by
            have := congrFun h ⟨0, by omega⟩; simp [zF, zT] at this
          rw [Finset.sum_eq_add zF zT hpair]
          · have hF1 : ∀ j, j ≠ ⟨0, by omega⟩ → y₁ j = zF j := fun j hj => by
              dsimp only [zF]; rw [Function.update_of_ne hj]; exact hrest j hj
            have hF2 : ∀ j, j ≠ ⟨0, by omega⟩ → zF j = y₂ j := fun j hj => by
              dsimp only [zF]; rw [Function.update_of_ne hj]
            have hT1 : ∀ j, j ≠ ⟨0, by omega⟩ → y₁ j = zT j := fun j hj => by
              dsimp only [zT]; rw [Function.update_of_ne hj]; exact hrest j hj
            have hT2 : ∀ j, j ≠ ⟨0, by omega⟩ → zT j = y₂ j := fun j hj => by
              dsimp only [zT]; rw [Function.update_of_ne hj]
            rw [ite_eq_left hF1, ite_eq_left hF2, ite_eq_left hT1, ite_eq_left hT2]
            simp [zF, zT]
          · intro z _ ⟨hzF, hzT⟩
            by_cases h2 : ∀ j, j ≠ ⟨0, by omega⟩ → z j = y₂ j
            · exfalso
              cases hz0 : z ⟨0, by omega⟩
              · apply hzF; funext j; by_cases hj : j = ⟨0, by omega⟩
                · subst hj; dsimp only [zF]; rw [hz0, Function.update_self]
                · dsimp only [zF]; rw [Function.update_of_ne hj]; exact h2 j hj
              · apply hzT; funext j; by_cases hj : j = ⟨0, by omega⟩
                · subst hj; dsimp only [zT]; rw [hz0, Function.update_self]
                · dsimp only [zT]; rw [Function.update_of_ne hj]; exact h2 j hj
            · rw [ite_eq_right h2, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsub]
        have hsq : (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) = (2 : ℂ)⁻¹ := by
          rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
          norm_num
        have hiff : y₁ = y₂ ↔ y₁ ⟨0, by omega⟩ = y₂ ⟨0, by omega⟩ :=
          ⟨fun h => congrFun h _, fun h => funext fun j =>
            if hj : j = ⟨0, by omega⟩ then hj ▸ h else hrest j hj⟩
        rw [if_congr hiff rfl rfl]
        cases y₁ ⟨0, by omega⟩ <;> cases y₂ ⟨0, by omega⟩ <;> simp [hsq] <;> norm_num
      · have hne : y₁ ≠ y₂ := fun h => hrest fun j _ => congrFun h j
        rw [ite_eq_right hne]
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases h1 : ∀ j, j ≠ ⟨0, by omega⟩ → y₁ j = z j
        · by_cases h2 : ∀ j, j ≠ ⟨0, by omega⟩ → z j = y₂ j
          · exact absurd (fun j hj => (h1 j hj).trans (h2 j hj)) hrest
          · rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
    rw [LayeredCircuit.eval_eq_unitaryEquiv, LayeredCircuit.eval_eq_unitaryEquiv,
      ← unitaryEquiv_mul, hH2, unitaryEquiv_one]
  -- Now trace `C.mapWires eC`, `parallelCZ`, `C.dagger.mapWires eC`
  obtain ⟨hCat0, hCat1⟩ := (implementsCatCopy_iff_basis C).mp hCat
  have hglue0 : glue eC (fun _ : Fin (n + a) => false) baseX = baseX := by
    funext q
    by_cases hq : ∃ t : Fin (n + a), eC t = q
    · obtain ⟨t, rfl⟩ := hq
      rw [glue_apply_emb]
      change false = baseX (catCopyEmb hn t)
      rw [catCopyEmb_apply]
      by_cases ht0 : t.1 = 0
      · rw [dite_eq_left ht0]; simp [baseX, inputPad_apply, consBit_zero]
      · rw [dite_eq_right ht0]; simp [baseX, inputPad_apply, show ¬(n + t.1 < n + 1) by omega]
    · exact glue_of_not _ _ _ (forall_not_of_not_exists hq)
  have hglue1 : glue eC (fun t : Fin (n + a) => decide (t.1 = 0)) baseX =
      Function.update baseX ⟨0, by omega⟩ true := by
    funext q
    by_cases hq : ∃ t : Fin (n + a), eC t = q
    · obtain ⟨t, rfl⟩ := hq
      rw [glue_apply_emb]
      change decide (t.1 = 0) = Function.update baseX ⟨0, by omega⟩ true (catCopyEmb hn t)
      rw [catCopyEmb_apply]
      by_cases ht0 : t.1 = 0
      · rw [dite_eq_left ht0]; simp [ht0]
      · rw [dite_eq_right ht0]
        have hne : (⟨n + t.1, by omega⟩ : Fin N) ≠ ⟨0, by omega⟩ := fun h => by
          have hv := congrArg Fin.val h; dsimp only at hv; omega
        rw [Function.update_of_ne hne]
        simp [ht0, baseX, inputPad_apply, show ¬(n + t.1 < n + 1) by omega]
    · have hnot := forall_not_of_not_exists hq
      rw [glue_of_not _ _ _ hnot]
      have hne : q ≠ ⟨0, by omega⟩ := fun h => hnot ⟨0, by omega⟩ (by
        change catCopyEmb hn ⟨0, by omega⟩ = q; rw [catCopyEmb_apply, dite_eq_left rfl, h])
      rw [Function.update_of_ne hne]
  have hCZ_base0 : (parallelCZ Ccnot xs ts hdisj).eval (ket baseX) = ket baseX := by
    rw [eval_parallelCZ_ket hCNOTM]
    have hprod : (∏ i : Fin n, (if baseX (xs i) && baseX (ts i) then (-1 : ℂ) else 1)) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      have hts0 : baseX (ts i) = false := by
        change baseX (catCopyTs hn i) = false
        rw [catCopyTs_apply, catCopyEmb_apply]
        by_cases hi0 : i.1 = 0
        · rw [dite_eq_left hi0]; simp [baseX, inputPad_apply, consBit_zero]
        · rw [dite_eq_right hi0]; simp [baseX, inputPad_apply, show ¬(n + i.1 < n + 1) by omega]
      simp [hts0]
    rw [hprod, one_smul]
  have hCZ_cat1 : (parallelCZ Ccnot xs ts hdisj).eval
        (ket (glue eC (fun t : Fin (n + a) => decide (t.1 < n)) baseX)) =
      (if hammingWeight x % 2 = 1 then (-1 : ℂ) else 1) •
        ket (glue eC (fun t : Fin (n + a) => decide (t.1 < n)) baseX) := by
    rw [eval_parallelCZ_ket hCNOTM]
    congr 1
    have hprod : (∏ i : Fin n,
        (if glue eC (fun t => decide (t.1 < n)) baseX (xs i) &&
            glue eC (fun t => decide (t.1 < n)) baseX (ts i)
          then (-1 : ℂ) else 1)) =
        ∏ i : Fin n, (if x i then (-1 : ℂ) else 1) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have hts1 : glue eC (fun t => decide (t.1 < n)) baseX (ts i) = true := by
        change glue eC (fun t => decide (t.1 < n)) baseX (eC ⟨i.1, by omega⟩) = true
        rw [glue_apply_emb]; simp [i.isLt]
      have hxs : glue eC (fun t => decide (t.1 < n)) baseX (xs i) = x i := by
        have hnot : ∀ t : Fin (n + a), eC t ≠ xs i := fun t h => by
          have hv := congrArg Fin.val h
          change (catCopyEmb hn t).1 = (catCopyXs hn i).1 at hv
          rw [catCopyEmb_apply, catCopyXs_val] at hv
          by_cases ht0 : t.1 = 0
          · rw [dite_eq_left ht0] at hv; dsimp only at hv; omega
          · rw [dite_eq_right ht0] at hv; dsimp only at hv; omega
        rw [glue_of_not _ _ _ hnot]
        dsimp only [baseX]
        rw [inputPad_apply, catCopyXs_val, dite_eq_left (by omega)]
        have hsucc : (⟨i.1 + 1, by omega⟩ : Fin (n + 1)) = i.succ := Fin.ext rfl
        rw [hsucc, consBit_apply, Fin.cons_succ]
      rw [hts1, hxs, Bool.and_true]
    rw [hprod, prod_neg_one_pow_hammingWeight]
  -- Assemble the 5 steps!
  simp only [D, parityOfCatCopyCircuit, LayeredCircuit.eval_seq_cons, LayeredCircuit.eval_seq_nil]
  change H0.eval ((C.dagger.mapWires eC).eval ((parallelCZ Ccnot xs ts hdisj).eval
    ((C.mapWires eC).eval (H0.eval (ket (inputPad (n + 1) (n - 1 + a) (consBit b x))))))) = _
  rw [hH0_ket b]
  have hstepC0 : (C.mapWires eC).eval (ket baseX) = ket baseX := by
    rw [← hglue0, ← embedState_ket, LayeredCircuit.eval_mapWires_embedState, hCat0, embedState_ket]
  have hstepC1 : (C.mapWires eC).eval (ket (Function.update baseX ⟨0, by omega⟩ true)) =
      ket (glue eC (fun t : Fin (n + a) => decide (t.1 < n)) baseX) := by
    rw [← hglue1, ← embedState_ket, LayeredCircuit.eval_mapWires_embedState, hCat1, embedState_ket]
  have hstepC : (C.mapWires eC).eval ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket baseX + (if b then (-1 : ℂ) else 1) •
          ket (Function.update baseX ⟨0, by omega⟩ true))) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket baseX + (if b then (-1 : ℂ) else 1) •
          ket (glue eC (fun t : Fin (n + a) => decide (t.1 < n)) baseX)) := by
    rw [map_smul, map_add, map_smul, hstepC0, hstepC1]
  have hstepCZ : (parallelCZ Ccnot xs ts hdisj).eval ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket baseX + (if b then (-1 : ℂ) else 1) •
          ket (glue eC (fun t : Fin (n + a) => decide (t.1 < n)) baseX))) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket baseX + (if b then (-1 : ℂ) else 1) •
          ((if hammingWeight x % 2 = 1 then (-1 : ℂ) else 1) •
            ket (glue eC (fun t : Fin (n + a) => decide (t.1 < n)) baseX))) := by
    rw [map_smul, map_add, map_smul, hCZ_base0, hCZ_cat1]
  rw [hstepC, hstepCZ]
  have hsign : (if b then (-1 : ℂ) else 1) • ((if hammingWeight x % 2 = 1 then (-1 : ℂ) else 1) •
        ket (glue eC (fun t : Fin (n + a) => decide (t.1 < n)) baseX)) =
      (if b ^^ decide (hammingWeight x % 2 = 1) then (-1 : ℂ) else 1) •
        ket (glue eC (fun t : Fin (n + a) => decide (t.1 < n)) baseX) := by
    rw [smul_smul]
    congr 1
    cases b <;> by_cases hp : hammingWeight x % 2 = 1 <;> simp [hp]
  rw [hsign]
  have hstepCdag0 : (C.dagger.mapWires eC).eval (ket baseX) = ket baseX := by
    have hCdag0 : C.dagger.eval (ket (fun _ : Fin (n + a) => false)) =
        ket (fun _ : Fin (n + a) => false) := by
      conv_lhs => rw [← hCat0]
      exact C.eval_dagger_eval _
    rw [← hglue0, ← embedState_ket, LayeredCircuit.eval_mapWires_embedState, hCdag0, embedState_ket]
  have hstepCdag1 : (C.dagger.mapWires eC).eval
        (ket (glue eC (fun t : Fin (n + a) => decide (t.1 < n)) baseX)) =
      ket (Function.update baseX ⟨0, by omega⟩ true) := by
    have hCdag1 : C.dagger.eval (ket (fun t : Fin (n + a) => decide (t.1 < n))) =
        ket (fun t : Fin (n + a) => decide (t.1 = 0)) := by
      conv_lhs => rw [← hCat1]
      exact C.eval_dagger_eval _
    rw [← embedState_ket, LayeredCircuit.eval_mapWires_embedState, hCdag1, embedState_ket, hglue1]
  have hstepCdag : (C.dagger.mapWires eC).eval ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket baseX + (if b ^^ decide (hammingWeight x % 2 = 1) then (-1 : ℂ) else 1) •
          ket (glue eC (fun t : Fin (n + a) => decide (t.1 < n)) baseX))) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket baseX + (if b ^^ decide (hammingWeight x % 2 = 1) then (-1 : ℂ) else 1) •
          ket (Function.update baseX ⟨0, by omega⟩ true)) := by
    rw [map_smul, map_add, map_smul, hstepCdag0, hstepCdag1]
  rw [hstepCdag, hH0_inv]

/-- **Proposition `cat-to-fanout` (`main.tex:460-467`, Proposition 1 of Moore 1999)**:
in any adjoint-closed gate set `B` with `HasCNOT B`, there exist constant depth and size
overheads `d₀, s₀` (independent of `n`, `a`, and `C`) such that for all `n ≥ 1`, implementing
cat-copy `(1)`, implementing `Fanout` `(2)`, and implementing `Parity` `(3)` are equivalent in
constant depth and linear size overhead. -/
theorem proposition_cat_to_fanout {B : Set (Σ k, Gate k)} (hStar : StarClosed B)
    (hCNOT : HasCNOT B) :
    ∃ d₀ s₀ : ℕ, ∀ (n : ℕ) (_hn : 1 ≤ n),
      (∀ {a : ℕ} {C : LayeredCircuit (n + a)}, C.IsOver B → ImplementsCatCopy n a C →
        ∃ D : LayeredCircuit ((n + 1) + (n - 1 + a)),
          D.depth ≤ 2 * C.depth + d₀ ∧ D.size ≤ 2 * C.size + n * s₀ ∧
          D.IsOver B ∧ ExactImplements (parityGate n) D) ∧
      (∀ {a : ℕ} {C : LayeredCircuit ((n + 1) + a)}, C.IsOver B → ExactImplements (parityGate n) C →
        ∃ D : LayeredCircuit ((n + 1) + a), D.depth = C.depth ∧ D.size = C.size ∧
          D.IsOver B ∧ ExactImplements (fanoutGate n) D) ∧
      (∀ {a : ℕ} {C : LayeredCircuit ((n + 1) + a)}, C.IsOver B → ExactImplements (fanoutGate n) C →
        ∃ D : LayeredCircuit ((n + 1) + a), D.depth = C.depth ∧ D.size = C.size ∧
          D.IsOver B ∧ ExactImplements (parityGate n) D) ∧
      (∀ {a : ℕ} {C : LayeredCircuit (n + a)},
        ExactImplements (fanoutGate (n - 1))
          (C.mapWires (finCongr (by omega : n + a = (n - 1 + 1) + a)).toEmbedding) →
        ImplementsCatCopy n a C) := by
  obtain ⟨Ccnot, hCB, hCM⟩ := hasCNOT_iff.mp hCNOT
  refine ⟨Ccnot.depth, Ccnot.size, fun n hn =>
    ⟨fun {a C} hC hCat => ?_, fun {a C} hC hP => ?_, fun {a C} hC hF => ?_,
      fun {a C} hF => implementsCatCopy_of_fanout hn hF⟩⟩
  · obtain ⟨hd, hs, hOB, hEx⟩ := parityOfCatCopy_spec hn hStar hCB hCM hC hCat
    exact ⟨_, hd, hs.le, hOB, hEx⟩
  · obtain ⟨hd, hs, hO, hEx⟩ := exactImplements_fanout_of_parity hP
    exact ⟨_, hd, hs, hO B hC, hEx⟩
  · obtain ⟨hd, hs, hO, hEx⟩ := exactImplements_parity_of_fanout hF
    exact ⟨_, hd, hs, hO B hC, hEx⟩

/-! ### Lemma `approx-nek` (`main.tex:318-330`, Rosenthal Lemma 4.3) -/

/-- **Lemma `approx-nek` (`main.tex:318-330`, Lemma 4.3 of Rosenthal 2021)**: if the `n` target
qubits (the first `n` wires) of `φ : Qubits (n + m)` measure to `0^n` with probability at least
`1/2 - ε` and to `1^n` with probability at least `1/2 - ε`, then `φ` is a `(2 * ε)`-approximate
`n`-nekomata. -/
theorem lemma_approx_nek {n m : ℕ} (_hn : 0 < n) (φ : Qubits (n + m)) (ε : ℝ)
    (h0 : 1 / 2 - ε ≤ measureProb φ (Finset.univ.filter fun y : Fin (n + m) → Bool =>
        ∀ i : Fin n, y (Fin.castAdd m i) = false))
    (h1 : 1 / 2 - ε ≤ measureProb φ (Finset.univ.filter fun y : Fin (n + m) → Bool =>
        ∀ i : Fin n, y (Fin.castAdd m i) = true)) :
    IsApproxNekomata n m (2 * ε) φ := by
  rw [isApproxNekomata_iff]
  by_cases hε : 1 / 2 - ε ≤ 0
  · let z0 : Qubits m := ket (fun _ : Fin m => false)
    refine ⟨mkNekomata (n := n) z0 z0,
      isNekomata_iff.mpr ⟨Equiv.refl _, z0, z0, norm_ket _, norm_ket _, by
        ext x; simp [permuteQubits_apply]⟩, ?_⟩
    have hneg : 1 - 2 * ε ≤ 0 := by linarith
    exact hneg.trans (sq_nonneg _)
  · push Not at hε
    let u₀ : Qubits m := WithLp.toLp 2 fun z => φ.ofLp (Fin.addCases (fun _ => false) z)
    let u₁ : Qubits m := WithLp.toLp 2 fun z => φ.ofLp (Fin.addCases (fun _ => true) z)
    have hnorm0 : ‖u₀‖ ^ 2 = measureProb φ (Finset.univ.filter fun y : Fin (n + m) → Bool =>
        ∀ i : Fin n, y (Fin.castAdd m i) = false) := by
      rw [EuclideanSpace.norm_sq_eq, measureProb]
      refine Finset.sum_bij (fun z _ => Fin.addCases (fun _ : Fin n => false) z) ?_ ?_ ?_ ?_
      · intro z _; simp
      · intro z₁ _ z₂ _ h; funext j; simpa using congrFun h (Fin.natAdd n j)
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨fun j => y (Fin.natAdd n j), Finset.mem_univ _, ?_⟩
        funext k; refine Fin.addCases ?_ ?_ k
        · intro i; simp [hy i]
        · intro j; simp
      · intro z _; rfl
    have hnorm1 : ‖u₁‖ ^ 2 = measureProb φ (Finset.univ.filter fun y : Fin (n + m) → Bool =>
        ∀ i : Fin n, y (Fin.castAdd m i) = true) := by
      rw [EuclideanSpace.norm_sq_eq, measureProb]
      refine Finset.sum_bij (fun z _ => Fin.addCases (fun _ : Fin n => true) z) ?_ ?_ ?_ ?_
      · intro z _; simp
      · intro z₁ _ z₂ _ h; funext j; simpa using congrFun h (Fin.natAdd n j)
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨fun j => y (Fin.natAdd n j), Finset.mem_univ _, ?_⟩
        funext k; refine Fin.addCases ?_ ?_ k
        · intro i; simp [hy i]
        · intro j; simp
      · intro z _; rfl
    have hpos0 : 0 < ‖u₀‖ := by
      by_contra h; push Not at h
      have hz : ‖u₀‖ = 0 := le_antisymm h (norm_nonneg _)
      have : 0 < ‖u₀‖ ^ 2 := by linarith
      rw [hz, zero_pow two_ne_zero] at this; exact lt_irrefl 0 this
    have hpos1 : 0 < ‖u₁‖ := by
      by_contra h; push Not at h
      have hz : ‖u₁‖ = 0 := le_antisymm h (norm_nonneg _)
      have : 0 < ‖u₁‖ ^ 2 := by linarith
      rw [hz, zero_pow two_ne_zero] at this; exact lt_irrefl 0 this
    let ψ₀ : Qubits m := (((‖u₀‖⁻¹ : ℝ) : ℂ)) • u₀
    let ψ₁ : Qubits m := (((‖u₁‖⁻¹ : ℝ) : ℂ)) • u₁
    have hψ₀ : ‖ψ₀‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hpos0.ne']
    have hψ₁ : ‖ψ₁‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hpos1.ne']
    refine ⟨mkNekomata (n := n) ψ₀ ψ₁,
      isNekomata_iff.mpr ⟨Equiv.refl _, ψ₀, ψ₁, hψ₀, hψ₁, by ext x; simp [permuteQubits_apply]⟩, ?_⟩
    have hinner_part (b : Bool) (u : Qubits m) (hu : u = WithLp.toLp 2 fun z =>
        φ.ofLp (Fin.addCases (fun _ : Fin n => b) z)) :
        inner ℂ (tensorQubits (ket (fun _ : Fin n => b)) u) φ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.norm_sq_eq]
      rw [Fintype.sum_equiv (splitFinAdd n m) _ (fun p =>
        φ.ofLp (Fin.addCases p.1 p.2) *
          star ((ket (fun _ : Fin n => b)).ofLp p.1 * u.ofLp p.2)) (fun y => by
            simp only [Pi.star_apply, tensorQubits_apply, splitFinAdd_apply]
            have hy : Fin.addCases (fun i => y (Fin.castAdd m i))
                (fun j => y (Fin.natAdd n j)) = y := by
              funext k; refine Fin.addCases ?_ ?_ k <;> intro i <;> simp
            rw [hy]), Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (fun _ : Fin n => b)]
      · simp only [ket_apply, ↓reduceIte, one_mul, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [hu]
        change φ.ofLp (Fin.addCases (fun _ => b) z) *
            starRingEnd ℂ (φ.ofLp (Fin.addCases (fun _ => b) z)) = _
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · intro a _ ha; simp [ket_apply, ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hinner : inner ℂ (mkNekomata (n := n) ψ₀ ψ₁) φ =
        ((((Real.sqrt 2)⁻¹ : ℝ) * (‖u₀‖ + ‖u₁‖) : ℝ) : ℂ) := by
      rw [mkNekomata_eq]
      simp only [inner_smul_left, inner_add_left]
      have hsmul0 : tensorQubits (ket (fun _ : Fin n => false)) ψ₀ =
          (((‖u₀‖⁻¹ : ℝ) : ℂ)) • tensorQubits (ket (fun _ : Fin n => false)) u₀ := by
        ext y; simp [tensorQubits_apply, ψ₀]
      have hsmul1 : tensorQubits (ket (fun _ : Fin n => true)) ψ₁ =
          (((‖u₁‖⁻¹ : ℝ) : ℂ)) • tensorQubits (ket (fun _ : Fin n => true)) u₁ := by
        ext y; simp [tensorQubits_apply, ψ₁]
      rw [hsmul0, hsmul1, inner_smul_left, inner_smul_left,
        hinner_part false u₀ rfl, hinner_part true u₁ rfl]
      simp only [Complex.conj_ofReal]
      push_cast
      have h0c : (‖u₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos0.ne'
      have h1c : (‖u₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos1.ne'
      field_simp [h0c, h1c]
    rw [hinner, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num)]
    have hlb0 : Real.sqrt (1 / 2 - ε) ≤ ‖u₀‖ := by
      rw [← Real.sqrt_sq (norm_nonneg u₀), hnorm0]; exact Real.sqrt_le_sqrt h0
    have hlb1 : Real.sqrt (1 / 2 - ε) ≤ ‖u₁‖ := by
      rw [← Real.sqrt_sq (norm_nonneg u₁), hnorm1]; exact Real.sqrt_le_sqrt h1
    have hsum_lb : 2 * Real.sqrt (1 / 2 - ε) ≤ ‖u₀‖ + ‖u₁‖ := by linarith
    have hsq_lb : (2 * Real.sqrt (1 / 2 - ε)) ^ 2 ≤ (‖u₀‖ + ‖u₁‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum_lb 2
    rw [mul_pow, Real.sq_sqrt hε.le] at hsq_lb
    linarith

/-- Permutation-generalized `lemma_approx_nek` for arbitrary target wire positions. -/
theorem lemma_approx_nek_perm {n m : ℕ} (hn : 0 < n) (φ : Qubits (n + m))
    (σ : Equiv.Perm (Fin (n + m))) (ε : ℝ)
    (h0 : 1 / 2 - ε ≤ measureProb φ (Finset.univ.filter fun y : Fin (n + m) → Bool =>
        ∀ i : Fin n, y (σ (Fin.castAdd m i)) = false))
    (h1 : 1 / 2 - ε ≤ measureProb φ (Finset.univ.filter fun y : Fin (n + m) → Bool =>
        ∀ i : Fin n, y (σ (Fin.castAdd m i)) = true)) :
    IsApproxNekomata n m (2 * ε) φ := by
  have hmeas (b : Bool) :
      measureProb (permuteQubits σ.symm φ) (Finset.univ.filter fun y : Fin (n + m) → Bool =>
          ∀ i : Fin n, y (Fin.castAdd m i) = b) =
        measureProb φ (Finset.univ.filter fun y : Fin (n + m) → Bool =>
          ∀ i : Fin n, y (σ (Fin.castAdd m i)) = b) := by
    simp only [measureProb, permuteQubits_apply]
    refine Finset.sum_bij (fun y _ => y ∘ σ.symm) ?_ ?_ ?_ ?_
    · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      intro i; simpa using hy i
    · intro y₁ _ y₂ _ h; funext k; simpa using congrFun h (σ k)
    · intro z hz
      refine ⟨z ∘ σ, ?_, funext fun k => by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      intro i; exact hz i
    · intro y _; rfl
  obtain ⟨ν, hν, hfid⟩ := isApproxNekomata_iff.mp
    (lemma_approx_nek hn (permuteQubits σ.symm φ) ε (by rwa [hmeas]) (by rwa [hmeas]))
  obtain ⟨τ, ψ₀, ψ₁, hψ₀, hψ₁, hνeq⟩ := isNekomata_iff.mp hν
  refine isApproxNekomata_iff.mpr ⟨(permuteQubits σ.symm).symm ν, isNekomata_iff.mpr
    ⟨σ.symm.trans τ, ψ₀, ψ₁, hψ₀, hψ₁, ?_⟩, ?_⟩
  · have h1 : permuteQubits (σ.symm.trans τ) ((permuteQubits σ.symm).symm ν) =
        permuteQubits τ ν := by
      ext y; rw [permuteQubits_apply, permuteQubits_symm_apply, permuteQubits_apply]
      exact congrArg ν.ofLp (funext fun k => by simp)
    rw [h1, hνeq]
  · have hinner : inner ℂ ((permuteQubits σ.symm).symm ν) φ =
        inner ℂ ν (permuteQubits σ.symm φ) := by
      have := (permuteQubits σ.symm).inner_map_map ((permuteQubits σ.symm).symm ν) φ
      simpa using this.symm
    rwa [hinner]


end Papers.arxiv_2411_04953
