module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge M. Ramirez, Elaine Wong, Caio Alves,
   Sarah Chehade, Ryan Bennink, "Expressiveness of Commutative Quantum Circuits: A Probabilistic
   Approach", arXiv:2404.19727v2, https://arxiv.org/abs/2404.19727, DOI:
   https://doi.org/10.1109/TQE.2024.3488518. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2404_19727.LatticeVolume

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Extreme Cases, Examples 1–2, and Non-Vacuity Witnesses (Section 3.3 & Examples)

Formalization of Section 3.3 (`sec:ExtCases`) and Examples 1–2 (`ex_omega`, `main.tex:543-576,
609-611`) of *Expressiveness of Commutative Quantum Circuits: A Probabilistic Approach*
(`arXiv:2404.19727`):

- **Theorem 5** (`thm:FUExpMultinomial`, Equation `eqn:FUExpMultinomial`): for a Pauli-`Z`
  circuit containing all `N = 2^n - 1` possible rotations,
  `ℱ_U(t) = 2^{-n t} 𝔼[multinomial(t; B_t)]`, where `B_t` (`canonWalkPMF n t`) is the random walk
  with increments uniformly distributed on the canonical basis of `ℝ^{2^n}`
  (`PauliZCircuit.framePotential_allRotations`).
- **Theorem 6** (unlabeled Theorem at `main.tex:691-724`): for a Pauli-`Z` circuit with
  `N = n` rotations and full `ℤ₂`-rank `rank_{ℤ₂}(A) = n`,
  `ℱ_U(t) = (Γ(t + 1/2) / (√π Γ(t + 1)))^n` for every `t : ℕ`
  (`PauliZCircuit.framePotential_minRotations`).
- **Formalization Note 4** (`pauliZ_minRotations_without_fullRank_false`): concrete `n = 3, N = 3`
  disproof showing that the unlabeled Theorem 6 fails without the full-rank hypothesis
  `rank_{ℤ₂}(A) = n` (assumed in the paper's own proof at `main.tex:701`).
- **Examples 1 & 2** (`exampleCircuit45`): the `n = 4, N = 5` Pauli-`Z` circuit from Figure 1 /
  Example 1 (`main.tex:548-553`) and Example 2 (`main.tex:609-611`), with verified
  `rank_{ℤ₂}(A) = 3`, `#(Ω) = 8`, `v_U = 4`, and `V_U = 128`, also serving as a non-degenerate
  joint witness for the headline theorems.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2404_19727

open scoped BigOperators Matrix

/-! ### 1. Theorem 5 (`thm:FUExpMultinomial`): Complete Rotation Set `N = 2^n - 1` -/

/-- The canonical-basis random walk `B_t = (B_t^(1), ..., B_t^(2^n))` on `ℕ^{QubitBasis n}`
with increments uniformly distributed on the `2^n` canonical basis vectors
(Theorem 5, `thm:FUExpMultinomial` of `arXiv:2404.19727`). -/
noncomputable def canonWalkPMF (n : ℕ) : ℕ → PMF (QubitBasis n → ℕ)
  | 0 => PMF.pure 0
  | t + 1 => (canonWalkPMF n t).bind fun b ↦
      (Cslib.Probability.PMF.uniformOfFintype (QubitBasis n)).map fun x ↦ b + Pi.single x 1

/-- Base case `B_0 = 0` for `canonWalkPMF`. -/
@[simp]
theorem canonWalkPMF_zero (n : ℕ) : canonWalkPMF n 0 = PMF.pure 0 := by
  rfl

/-- Step recurrence for `canonWalkPMF`. -/
theorem canonWalkPMF_succ (n t : ℕ) :
    canonWalkPMF n (t + 1) = (canonWalkPMF n t).bind fun b ↦
      (Cslib.Probability.PMF.uniformOfFintype (QubitBasis n)).map fun x ↦ b + Pi.single x 1 := by
  rfl

/-- `canonWalkPMF n t` vanishes outside vectors whose coordinates sum to `t`. -/
theorem canonWalkPMF_apply_eq_zero_of_sum_ne (n t : ℕ) (b : QubitBasis n → ℕ)
    (hsum : ∑ x : QubitBasis n, b x ≠ t) :
    canonWalkPMF n t b = 0 := by
  induction t generalizing b with
  | zero =>
    rw [canonWalkPMF_zero, PMF.pure_apply]
    have hne : b ≠ 0 := by
      intro h0
      subst h0
      exact hsum (by simp)
    simp [hne]
  | succ t ih =>
    rw [canonWalkPMF_succ, PMF.bind_apply]
    refine tsum_eq_zero_iff.mpr fun b' ↦ ?_
    by_cases hb' : ∑ x : QubitBasis n, b' x = t
    · rw [PMF.map_apply]
      refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun x ↦ ?_)
      have hne : b ≠ b' + Pi.single x 1 := by
        intro heq
        apply hsum
        rw [heq]
        simp [Finset.sum_add_distrib, hb']
      simp [hne]
    · rw [ih b' hb', zero_mul]

/-- Pascal-type recurrence for `Nat.multinomial`: if `∑ x, b x = t + 1`, then
`multinomial univ b = ∑ x with 0 < b x, multinomial univ (Function.update b x (b x - 1))`. -/
private lemma multinomial_pascal {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → ℕ) (t : ℕ)
    (hsum : ∑ x : ι, b x = t + 1) :
    Nat.multinomial Finset.univ b =
      ∑ x ∈ Finset.univ.filter fun x ↦ 0 < b x,
        Nat.multinomial Finset.univ (Function.update b x (b x - 1)) := by
  have hprod_pos : 0 < ∏ y : ι, (b y).factorial :=
    Finset.prod_pos fun y _ ↦ Nat.factorial_pos (b y)
  apply Nat.eq_of_mul_eq_mul_left hprod_pos
  rw [Nat.multinomial_spec, hsum, Finset.mul_sum]
  have hterm : ∀ x ∈ Finset.univ.filter fun x ↦ 0 < b x,
      (∏ y : ι, (b y).factorial) *
          Nat.multinomial Finset.univ (Function.update b x (b x - 1)) =
        b x * t.factorial := by
    intro x hx
    have hbx : 0 < b x := (Finset.mem_filter.mp hx).2
    have hprod_eq : (∏ y : ι, (b y).factorial) =
        b x * ∏ y : ι, (Function.update b x (b x - 1) y).factorial := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x),
        ← Finset.mul_prod_erase Finset.univ
          (fun y ↦ (Function.update b x (b x - 1) y).factorial) (Finset.mem_univ x)]
      have hfac : (b x).factorial = b x * (b x - 1).factorial := by
        cases h : b x with
        | zero => omega
        | succ m => simp [Nat.factorial_succ]
      rw [Function.update_self, hfac, mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun y hy ↦ ?_
      have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      rw [Function.update_of_ne hyx]
    have hsum_upd : ∑ y : ι, Function.update b x (b x - 1) y = t := by
      have hsplit : ∑ y : ι, b y = b x + ∑ y ∈ Finset.univ.erase x, b y :=
        (Finset.add_sum_erase Finset.univ b (Finset.mem_univ x)).symm
      have hsplit' : ∑ y : ι, Function.update b x (b x - 1) y =
          (b x - 1) + ∑ y ∈ Finset.univ.erase x, b y := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hy).1]
      omega
    rw [hprod_eq, mul_assoc, Nat.multinomial_spec, hsum_upd]
  rw [Finset.sum_congr rfl hterm]
  have hsum_filter :
      ∑ x ∈ Finset.univ.filter fun x ↦ 0 < b x, b x * t.factorial =
        ∑ x : ι, b x * t.factorial := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hx
    simp [hx]
  rw [hsum_filter, ← Finset.sum_mul, hsum, Nat.factorial_succ]

/-- Multinomial distribution formula for `canonWalkPMF n t` (`main.tex:675`):
for every `b : QubitBasis n → ℕ` with `∑ x, b x = t`,
`P(B_t = b) = 2^{-n t} * multinomial(t; b)`. -/
theorem canonWalkPMF_apply_eq_multinomial (n t : ℕ) (b : QubitBasis n → ℕ)
    (hsum : ∑ x : QubitBasis n, b x = t) :
    canonWalkPMF n t b =
      ((2 : ENNReal) ^ (n * t))⁻¹ * (Nat.multinomial Finset.univ b : ENNReal) := by
  induction t generalizing b with
  | zero =>
    have hb0 : b = 0 := by
      funext x
      have hle : b x ≤ ∑ y : QubitBasis n, b y :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)
      simp only [Pi.zero_apply]
      omega
    subst hb0
    have hm : Nat.multinomial (Finset.univ : Finset (QubitBasis n)) (0 : QubitBasis n → ℕ) = 1 := by
      have hspec := Nat.multinomial_spec (Finset.univ : Finset (QubitBasis n))
        (0 : QubitBasis n → ℕ)
      simpa only [Pi.zero_apply, Nat.factorial_zero, Finset.prod_const_one, one_mul,
        Finset.sum_const_zero] using hspec
    simp [hm]
  | succ t ih =>
    rw [canonWalkPMF_succ, PMF.bind_apply]
    have hstep : ∀ b' : QubitBasis n → ℕ,
        canonWalkPMF n t b' *
            ((Cslib.Probability.PMF.uniformOfFintype (QubitBasis n)).map
              fun x ↦ b' + Pi.single x 1) b =
          ∑ x : QubitBasis n,
            if b = b' + Pi.single x 1 then
              canonWalkPMF n t b' * ((2 : ENNReal) ^ n)⁻¹
            else 0 := fun b' ↦ by
      rw [PMF.map_apply, tsum_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs
      · congr 1
        simp [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Fintype.card_fin]
      · simp
    simp_rw [hstep]
    have hcomm : (∑' b' : QubitBasis n → ℕ, ∑ x : QubitBasis n,
        if b = b' + Pi.single x 1 then canonWalkPMF n t b' * ((2 : ENNReal) ^ n)⁻¹ else 0) =
      ∑ x : QubitBasis n, ∑' b' : QubitBasis n → ℕ,
        if b = b' + Pi.single x 1 then canonWalkPMF n t b' * ((2 : ENNReal) ^ n)⁻¹ else 0 := by
      have h_rhs :
          (∑ x : QubitBasis n, ∑' b' : QubitBasis n → ℕ,
            if b = b' + Pi.single x 1 then canonWalkPMF n t b' * ((2 : ENNReal) ^ n)⁻¹ else 0) =
          ∑' x : QubitBasis n, ∑' b' : QubitBasis n → ℕ,
            if b = b' + Pi.single x 1 then canonWalkPMF n t b' * ((2 : ENNReal) ^ n)⁻¹ else 0 :=
        (tsum_fintype _).symm
      rw [h_rhs]
      trans ∑' b' : QubitBasis n → ℕ, ∑' x : QubitBasis n,
          if b = b' + Pi.single x 1 then canonWalkPMF n t b' * ((2 : ENNReal) ^ n)⁻¹ else 0
      · exact tsum_congr fun b' ↦ (tsum_fintype _).symm
      · exact tsum_comm
    rw [hcomm]
    -- Re-express each `x`-slice: `b = b' + Pi.single x 1` has a unique solution iff `0 < b x`.
    have hslice : ∀ x : QubitBasis n,
        (∑' b' : QubitBasis n → ℕ,
          if b = b' + Pi.single x 1 then canonWalkPMF n t b' * ((2 : ENNReal) ^ n)⁻¹ else 0) =
        if 0 < b x then
          canonWalkPMF n t (Function.update b x (b x - 1)) * ((2 : ENNReal) ^ n)⁻¹
        else 0 := fun x ↦ by
      by_cases hbx : 0 < b x
      · simp only [hbx, ↓reduceIte]
        have huniq : ∀ b' : QubitBasis n → ℕ,
            (b = b' + Pi.single x 1) ↔ b' = Function.update b x (b x - 1) := by
          intro b'
          constructor
          · intro heq
            funext y
            have hy := congr_fun heq y
            simp only [Pi.add_apply, Pi.single_apply] at hy
            by_cases hyx : y = x
            · subst hyx
              rw [Function.update_self]
              simp only [↓reduceIte] at hy
              omega
            · rw [Function.update_of_ne hyx]
              simp only [hyx, ↓reduceIte, add_zero] at hy
              exact hy.symm
          · intro heq
            subst heq
            funext y
            simp only [Pi.add_apply, Pi.single_apply]
            by_cases hyx : y = x
            · subst hyx
              rw [Function.update_self]
              simp only [↓reduceIte]
              omega
            · rw [Function.update_of_ne hyx]
              simp [hyx]
        refine (tsum_congr fun b' ↦ ?_).trans
          (tsum_ite_eq (Function.update b x (b x - 1)) fun b' ↦
            canonWalkPMF n t b' * ((2 : ENNReal) ^ n)⁻¹)
        by_cases h : b' = Function.update b x (b x - 1)
        · have h' : b = b' + Pi.single x 1 := (huniq b').mpr h
          rw [ite_eq_left_iff.mpr (fun hc ↦ absurd h' hc),
            ite_eq_left_iff.mpr (fun hc ↦ absurd h hc)]
        · have h' : b ≠ b' + Pi.single x 1 := fun heq ↦ h ((huniq b').mp heq)
          rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc h'),
            ite_eq_right_iff.mpr (fun hc ↦ absurd hc h)]
      · simp only [hbx, ↓reduceIte]
        refine tsum_eq_zero_iff.mpr fun b' ↦ ?_
        have hne : b ≠ b' + Pi.single x 1 := by
          intro heq
          have hx := congr_fun heq x
          simp only [Pi.add_apply, Pi.single_eq_same] at hx
          omega
        simp [hne]
    simp_rw [hslice, ← Finset.sum_filter]
    have hih : ∀ x ∈ Finset.univ.filter fun x : QubitBasis n ↦ 0 < b x,
        canonWalkPMF n t (Function.update b x (b x - 1)) * ((2 : ENNReal) ^ n)⁻¹ =
          ((2 : ENNReal) ^ (n * (t + 1)))⁻¹ *
            (Nat.multinomial Finset.univ (Function.update b x (b x - 1)) : ENNReal) := by
      intro x hx
      have hbx : 0 < b x := (Finset.mem_filter.mp hx).2
      have hsum_upd : ∑ y : QubitBasis n, Function.update b x (b x - 1) y = t := by
        have h1 : ∑ y : QubitBasis n, b y = b x + ∑ y ∈ Finset.univ.erase x, b y :=
          (Finset.add_sum_erase Finset.univ b (Finset.mem_univ x)).symm
        have h2 : ∑ y : QubitBasis n, Function.update b x (b x - 1) y =
            (b x - 1) + ∑ y ∈ Finset.univ.erase x, b y := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), Function.update_self]
          congr 1
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          rw [Function.update_of_ne (Finset.mem_erase.mp hy).1]
        omega
      rw [ih (Function.update b x (b x - 1)) hsum_upd]
      rw [mul_right_comm, ← ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)),
        ← pow_add, show n * t + n = n * (t + 1) by ring]
    rw [Finset.sum_congr rfl hih, ← Finset.mul_sum, ← Nat.cast_sum, multinomial_pascal b t hsum]

/-- Real-valued multinomial formula for `canonWalkPMF n t`. -/
theorem canonWalkPMF_toReal_eq_multinomial (n t : ℕ) (b : QubitBasis n → ℕ)
    (hsum : ∑ x : QubitBasis n, b x = t) :
    (canonWalkPMF n t b).toReal =
      ((2 : ℝ) ^ (n * t))⁻¹ * (Nat.multinomial Finset.univ b : ℝ) := by
  rw [canonWalkPMF_apply_eq_multinomial n t b hsum, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_natCast]

/-- Finiteness of the support of `canonWalkPMF n t`. -/
theorem canonWalkPMF_support_finite (n t : ℕ) : (canonWalkPMF n t).support.Finite := by
  let S : Finset (QubitBasis n → ℕ) := Fintype.piFinset fun _ : QubitBasis n ↦ Finset.range (t + 1)
  refine S.finite_toSet.subset ?_
  intro b hb
  rw [PMF.mem_support_iff] at hb
  have hsum : ∑ x : QubitBasis n, b x = t := by
    by_contra hne
    exact hb (canonWalkPMF_apply_eq_zero_of_sum_ne n t b hne)
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro x
  rw [Finset.mem_range]
  have hle : b x ≤ ∑ y : QubitBasis n, b y :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)
  omega

namespace PauliZCircuit

variable {n N : ℕ}

/-- Uniformity of `P.toCommCircuit.basisPMF` on `QubitBasis n`. -/
theorem basisPMF_eq_uniform (P : PauliZCircuit n N) :
    P.toCommCircuit.basisPMF = Cslib.Probability.PMF.uniformOfFintype (QubitBasis n) := by
  ext x
  rw [P.toCommCircuit.basisPMF_apply, P.toCommCircuit_basisWeight x,
    Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, ENNReal.ofReal_inv_of_pos (by positivity)]
  simp

/-- Linear pushforward `b ↦ b ᵥ* K` mapping occupancy counts `b : QubitBasis n → ℕ` to
partial sums `S_t = B_t K ∈ ℤ^N` (`main.tex:669`). -/
noncomputable def evalWalk (P : PauliZCircuit n N) (b : QubitBasis n → ℕ) : Fin N → ℤ :=
  fun j ↦ ∑ x : QubitBasis n, (b x : ℤ) * P.eigvalMatrix x j

/-- Entrywise evaluation formula for `P.evalWalk`. -/
theorem evalWalk_apply (P : PauliZCircuit n N) (b : QubitBasis n → ℕ) (j : Fin N) :
    P.evalWalk b j = ∑ x : QubitBasis n, (b x : ℤ) * P.eigvalMatrix x j := by rfl

/-- Exact distributional identity `S_t ∼ B_t K` (`main.tex:669`). -/
theorem sumPMF_eq_map_canonWalkPMF (P : PauliZCircuit n N) (t : ℕ) :
    P.toCommCircuit.sumPMF t = (canonWalkPMF n t).map P.evalWalk := by
  induction t with
  | zero =>
    rw [CommCircuit.sumPMF_zero, canonWalkPMF_zero, PMF.pure_map]
    congr 1
    funext j
    simp [evalWalk]
  | succ t ih =>
    rw [CommCircuit.sumPMF_succ, ih, canonWalkPMF_succ, PMF.bind_map, PMF.map_bind]
    congr 1
    funext b
    dsimp only [Function.comp_apply]
    rw [P.toCommCircuit.wavePMF_eq_map, P.basisPMF_eq_uniform, PMF.map_comp, PMF.map_comp]
    congr 1
    funext x j
    simp only [Function.comp_apply, Pi.add_apply, evalWalk, Nat.cast_add, add_mul,
      Finset.sum_add_distrib]
    congr 1
    have hsingle : ∀ y : QubitBasis n,
        ((Pi.single (M := fun _ ↦ ℕ) x (1 : ℕ) y : ℕ) : ℤ) * P.eigvalMatrix y j =
          if y = x then P.eigvalMatrix x j else 0 := fun y ↦ by
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx]
    simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [P.toCommCircuit_eigval, P.eigvalMatrix_apply]

/-- **Theorem 5 (`thm:FUExpMultinomial`, Equation `eqn:FUExpMultinomial` of `arXiv:2404.19727`)**:
when the Pauli-`Z` circuit includes all `N = 2^n - 1` possible rotations, the frame potential
equals `2^{-n t}` times the expectation of the multinomial coefficient under `canonWalkPMF n t`:
`ℱ_U(t) = 2^{-n t} ∑' b, P(B_t = b) * multinomial(t; b)`. -/
theorem framePotential_allRotations (P : PauliZCircuit n N) (hN : N = 2 ^ n - 1) (t : ℕ) :
    framePotential P.toCommCircuit.unitary P.toCommCircuit.psi0 t =
      ((2 : ℝ) ^ (n * t))⁻¹ *
        ∑' b : QubitBasis n → ℕ,
          (canonWalkPMF n t b).toReal * (Nat.multinomial Finset.univ b : ℝ) := by
  -- Step 1: `P.evalWalk` is injective on `{b | ∑ x, b x = t}` when `N = 2^n - 1`.
  let eCol : Option (Fin N) → QubitBasis n := Option.elim' (fun _ ↦ false) P.colIndex
  have heCol_inj : Function.Injective eCol := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some j => exact absurd hab.symm (P.colIndex_ne_false j)
    | some i =>
      cases b with
      | none => exact absurd hab (P.colIndex_ne_false i)
      | some j => exact congr_arg some (P.colIndex_injective hab)
  have hcard_eq : Fintype.card (Option (Fin N)) = Fintype.card (QubitBasis n) := by
    simp only [Fintype.card_option, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, hN]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  have heCol_surj : Function.Surjective eCol :=
    ((Fintype.bijective_iff_injective_and_card eCol).mpr ⟨heCol_inj, hcard_eq⟩).2
  have heval_inj : ∀ b₁ b₂ : QubitBasis n → ℕ,
      (∑ x, b₁ x = t) → (∑ x, b₂ x = t) → P.evalWalk b₁ = P.evalWalk b₂ → b₁ = b₂ := by
    intro b₁ b₂ hb₁ hb₂ hEq
    let d : QubitBasis n → ℤ := fun x ↦ (b₁ x : ℤ) - (b₂ x : ℤ)
    have hdH : Matrix.vecMul d (sylvesterHadamard n) = 0 := by
      funext y
      obtain ⟨a, rfl⟩ := heCol_surj y
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
      cases a with
      | none =>
        have hones : ∀ x : QubitBasis n, sylvesterHadamard n x (eCol none) = 1 :=
          fun x ↦ sylvesterHadamard_first_col n x
        simp_rw [hones, mul_one, d, Finset.sum_sub_distrib, ← Nat.cast_sum, hb₁, hb₂, sub_self]
      | some j =>
        have hcol : ∀ x : QubitBasis n, sylvesterHadamard n x (eCol (some j)) =
            P.eigvalMatrix x j := fun x ↦ (P.eigvalMatrix_col_eq_sylvesterHadamard x j).symm
        simp_rw [hcol, d, sub_mul, Finset.sum_sub_distrib]
        have hj := congr_fun hEq j
        simp only [evalWalk] at hj
        exact sub_eq_zero.mpr hj
    have hd_mul : Matrix.vecMul d (sylvesterHadamard n * (sylvesterHadamard n)ᵀ) = 0 := by
      rw [← Matrix.vecMul_vecMul, hdH, Matrix.zero_vecMul]
    rw [sylvesterHadamard_mul_transpose n, Matrix.vecMul_smul, Matrix.vecMul_one] at hd_mul
    have h2ne : ((2 ^ n : ℕ) : ℤ) ≠ 0 := by positivity
    funext x
    have hx := congr_fun hd_mul x
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, d] at hx
    have hsub0 : (b₁ x : ℤ) - (b₂ x : ℤ) = 0 := (mul_eq_zero.mp hx).resolve_left h2ne
    omega
  -- Step 2: reduce both `tsum`s to the finite simplex `S = {b | ∑ x, b x = t}`.
  let S : Finset (QubitBasis n → ℕ) :=
    (Fintype.piFinset fun _ : QubitBasis n ↦ Finset.range (t + 1)).filter
      fun b ↦ ∑ x : QubitBasis n, b x = t
  have hmemS : ∀ b : QubitBasis n → ℕ, b ∈ S ↔ ∑ x : QubitBasis n, b x = t := by
    intro b
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
    intro hsum x
    have hle : b x ≤ ∑ y : QubitBasis n, b y :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)
    omega
  have hmap_apply : ∀ b ∈ S, P.toCommCircuit.sumPMF t (P.evalWalk b) = canonWalkPMF n t b := by
    intro b hb
    rw [P.sumPMF_eq_map_canonWalkPMF t, PMF.map_apply]
    have hterm : ∀ b' : QubitBasis n → ℕ,
        (if P.evalWalk b = P.evalWalk b' then canonWalkPMF n t b' else 0) =
          if b' = b then canonWalkPMF n t b' else 0 := fun b' ↦ by
      by_cases hbb' : b' = b
      · subst hbb'; simp
      · by_cases hsum' : ∑ x : QubitBasis n, b' x = t
        · have hne : P.evalWalk b ≠ P.evalWalk b' := fun heq ↦
            hbb' (heval_inj b' b hsum' ((hmemS b).mp hb) heq.symm)
          simp [hbb', hne]
        · have h0 : canonWalkPMF n t b' = 0 := canonWalkPMF_apply_eq_zero_of_sum_ne n t b' hsum'
          simp [hbb', h0]
    refine (tsum_congr fun b' ↦ ?_).trans (tsum_ite_eq b fun b' ↦ canonWalkPMF n t b')
    convert hterm b'
  have hsum_zero : ∀ s : Fin N → ℤ, s ∉ S.image P.evalWalk → P.toCommCircuit.sumPMF t s = 0 := by
    intro s hs
    rw [P.sumPMF_eq_map_canonWalkPMF t, PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun b ↦ ?_
    by_cases hsum : ∑ x : QubitBasis n, b x = t
    · have hne : s ≠ P.evalWalk b := fun heq ↦
        hs (Finset.mem_image.mpr ⟨b, (hmemS b).mpr hsum, heq.symm⟩)
      simp [hne]
    · simp [canonWalkPMF_apply_eq_zero_of_sum_ne n t b hsum]
  rw [P.toCommCircuit.framePotential_eq_tsum_sumPMF_sq t]
  rw [tsum_eq_sum (s := S.image P.evalWalk) (fun s hs ↦ by rw [hsum_zero s hs]; simp)]
  rw [Finset.sum_image (fun b₁ hb₁ b₂ hb₂ hEq ↦
    heval_inj b₁ b₂ ((hmemS b₁).mp hb₁) ((hmemS b₂).mp hb₂) hEq)]
  have htsum_rhs :
      (∑' b : QubitBasis n → ℕ,
        (canonWalkPMF n t b).toReal * (Nat.multinomial Finset.univ b : ℝ)) =
      ∑ b ∈ S, (canonWalkPMF n t b).toReal * (Nat.multinomial Finset.univ b : ℝ) := by
    refine tsum_eq_sum fun b hb ↦ ?_
    have hsum_ne : ∑ x : QubitBasis n, b x ≠ t := fun h ↦ hb ((hmemS b).mpr h)
    rw [canonWalkPMF_apply_eq_zero_of_sum_ne n t b hsum_ne, ENNReal.toReal_zero, zero_mul]
  rw [htsum_rhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [hmap_apply b hb, sq, canonWalkPMF_toReal_eq_multinomial n t b ((hmemS b).mp hb)]
  ring

end PauliZCircuit

/-! ### 2. Theorem 6 (Unlabeled): Minimum Rotations `N = n` with Full Rank `r = n` -/

/-- One-dimensional uniform `±1` step distribution. -/
private noncomputable def pmOnePMF : PMF ℤ :=
  (Cslib.Probability.PMF.uniformOfFintype Bool).map fun b ↦ if b then (-1 : ℤ) else 1

private lemma pmOnePMF_apply (x : ℤ) :
    pmOnePMF x = if x = 1 ∨ x = -1 then (2 : ENNReal)⁻¹ else 0 := by
  rw [pmOnePMF, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    ↓reduceIte]
  by_cases h1 : x = 1
  · subst h1; simp
  · by_cases hm1 : x = -1
    · subst hm1; simp
    · simp [h1, hm1]

/-- One-dimensional simple symmetric random walk `S_t^(1) = X_1 + ⋯ + X_t` with `X_i ∈ {-1, 1}`. -/
private noncomputable def symWalk1D : ℕ → PMF ℤ
  | 0 => PMF.pure 0
  | t + 1 => (symWalk1D t).bind fun s ↦ pmOnePMF.map fun step ↦ s + step

private lemma symWalk1D_succ_apply (t : ℕ) (x : ℤ) :
    symWalk1D (t + 1) x =
      (2 : ENNReal)⁻¹ * (symWalk1D t (x - 1) + symWalk1D t (x + 1)) := by
  rw [symWalk1D, PMF.bind_apply]
  have hinner : ∀ s : ℤ,
      symWalk1D t s * (pmOnePMF.map fun step ↦ s + step) x =
        if s = x - 1 then symWalk1D t (x - 1) * (2 : ENNReal)⁻¹
        else if s = x + 1 then symWalk1D t (x + 1) * (2 : ENNReal)⁻¹
        else 0 := fun s ↦ by
    have hstep : (pmOnePMF.map fun step ↦ s + step) x = pmOnePMF (x - s) := by
      rw [PMF.map_apply]
      refine (tsum_congr fun step ↦ ?_).trans (tsum_ite_eq (x - s) pmOnePMF)
      exact ite_congr (propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩)
        (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [hstep, pmOnePMF_apply]
    by_cases h1 : s = x - 1
    · subst h1
      have : x - (x - 1) = 1 := by omega
      simp [this]
    · by_cases h2 : s = x + 1
      · subst h2
        have : x - (x + 1) = -1 := by omega
        simp [h1, this]
      · have hne1 : x - s ≠ 1 := by omega
        have hne2 : x - s ≠ -1 := by omega
        simp [h1, h2, hne1, hne2]
  simp_rw [hinner]
  rw [tsum_eq_sum (s := ({x - 1, x + 1} : Finset ℤ)) (fun s hs ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    simp [hs.1, hs.2])]
  have hne : x - 1 ≠ x + 1 := by omega
  rw [Finset.sum_pair hne]
  simp only [↓reduceIte, hne.symm]
  ring

private lemma symWalk1D_eq_zero_of_gt (t : ℕ) (x : ℤ) (hx : (t : ℤ) < |x|) :
    symWalk1D t x = 0 := by
  induction t generalizing x with
  | zero =>
    rw [symWalk1D, PMF.pure_apply]
    have hne : x ≠ 0 := by
      intro h0; subst h0; simp at hx
    simp [hne]
  | succ t ih =>
    rw [symWalk1D_succ_apply]
    have h1 : (t : ℤ) < |x - 1| := by
      have := abs_sub_abs_le_abs_sub x 1
      simp only [abs_one] at this
      omega
    have h2 : (t : ℤ) < |x + 1| := by
      have htri : |x| - 1 ≤ |x + 1| := by
        have := abs_add_le (x + 1) (-1)
        simp only [add_neg_cancel_right, abs_neg, abs_one] at this
        linarith
      omega
    rw [ih (x - 1) h1, ih (x + 1) h2, add_zero, mul_zero]

private lemma symWalk1D_toReal_eq_binomial (t : ℕ) (x : ℤ) :
    (symWalk1D t x).toReal =
      if ∃ k : ℕ, k ≤ t ∧ x = (t : ℤ) - 2 * (k : ℤ) then
        ((2 : ℝ) ^ t)⁻¹ * (t.choose ((t - x) / 2).toNat : ℝ)
      else 0 := by
  induction t generalizing x with
  | zero =>
    by_cases hx : x = 0
    · subst hx
      simp [symWalk1D]
    · simp [symWalk1D, PMF.pure_apply, hx]
  | succ t ih =>
    rw [symWalk1D_succ_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.toReal_add ((symWalk1D t).apply_ne_top _) ((symWalk1D t).apply_ne_top _),
      ih (x - 1), ih (x + 1)]
    by_cases hex : ∃ k : ℕ, k ≤ t + 1 ∧ x = ((t + 1 : ℕ) : ℤ) - 2 * (k : ℤ)
    · simp only [hex, ↓reduceIte]
      obtain ⟨k, hkt, hxk⟩ := hex
      have hidx : (((t + 1 : ℕ) : ℤ) - x) / 2 = (k : ℤ) := by omega
      have hidx_nat : ((((t + 1 : ℕ) : ℤ) - x) / 2).toNat = k := by
        rw [hidx]; exact Int.toNat_natCast k
      rw [hidx_nat]
      by_cases hk0 : k = 0
      · subst hk0
        have hx_eq : x = (t : ℤ) + 1 := by omega
        have he1 : ∃ m : ℕ, m ≤ t ∧ x - 1 = (t : ℤ) - 2 * (m : ℤ) := ⟨0, Nat.zero_le _, by omega⟩
        have he2 : ¬ ∃ m : ℕ, m ≤ t ∧ x + 1 = (t : ℤ) - 2 * (m : ℤ) := by
          rintro ⟨m, _, hm⟩; omega
        have hm0 : (((t : ℤ) - (x - 1)) / 2).toNat = 0 := by omega
        simp only [he1, he2, ↓reduceIte, hm0, add_zero, Nat.choose_zero_right, Nat.cast_one,
          mul_one]
        rw [pow_succ', mul_inv]
      · by_cases hkt1 : k = t + 1
        · subst hkt1
          have hx_eq : x = -((t : ℤ) + 1) := by omega
          have he1 : ¬ ∃ m : ℕ, m ≤ t ∧ x - 1 = (t : ℤ) - 2 * (m : ℤ) := by
            rintro ⟨m, hm, hmeq⟩; omega
          have he2 : ∃ m : ℕ, m ≤ t ∧ x + 1 = (t : ℤ) - 2 * (m : ℤ) := ⟨t, le_rfl, by omega⟩
          have hmt : (((t : ℤ) - (x + 1)) / 2).toNat = t := by
            have : ((t : ℤ) - (x + 1)) / 2 = (t : ℤ) := by omega
            rw [this]; exact Int.toNat_natCast t
          simp only [he1, he2, ↓reduceIte, hmt, zero_add, Nat.choose_self, Nat.cast_one, mul_one]
          rw [pow_succ', mul_inv]
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          have hmt : m < t := by omega
          have he1 : ∃ j : ℕ, j ≤ t ∧ x - 1 = (t : ℤ) - 2 * (j : ℤ) :=
            ⟨m + 1, by omega, by omega⟩
          have he2 : ∃ j : ℕ, j ≤ t ∧ x + 1 = (t : ℤ) - 2 * (j : ℤ) :=
            ⟨m, by omega, by omega⟩
          have hi1 : (((t : ℤ) - (x - 1)) / 2).toNat = m + 1 := by
            have : ((t : ℤ) - (x - 1)) / 2 = ((m + 1 : ℕ) : ℤ) := by omega
            rw [this]; exact Int.toNat_natCast (m + 1)
          have hi2 : (((t : ℤ) - (x + 1)) / 2).toNat = m := by
            have : ((t : ℤ) - (x + 1)) / 2 = (m : ℤ) := by omega
            rw [this]; exact Int.toNat_natCast m
          simp only [he1, he2, ↓reduceIte, hi1, hi2]
          rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ', mul_inv]
          ring
    · simp only [hex, ↓reduceIte]
      have he1 : ¬ ∃ m : ℕ, m ≤ t ∧ x - 1 = (t : ℤ) - 2 * (m : ℤ) := by
        rintro ⟨m, hm, hmeq⟩
        exact hex ⟨m, by omega, by omega⟩
      have he2 : ¬ ∃ m : ℕ, m ≤ t ∧ x + 1 = (t : ℤ) - 2 * (m : ℤ) := by
        rintro ⟨m, hm, hmeq⟩
        exact hex ⟨m + 1, by omega, by omega⟩
      simp [he1, he2]

private lemma sum_symWalk1D_sq_eq_gamma (t : ℕ) :
    ∑ x ∈ Finset.Icc (-(t : ℤ)) (t : ℤ), ((symWalk1D t x).toReal) ^ 2 =
      Real.Gamma ((t : ℝ) + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma ((t : ℝ) + 1)) := by
  let g : ℕ → ℤ := fun k ↦ (t : ℤ) - 2 * (k : ℤ)
  have hg_inj : Set.InjOn g (Finset.range (t + 1) : Set ℕ) := by
    intro a _ b _ hab
    dsimp only [g] at hab
    omega
  have hg_sub : (Finset.range (t + 1)).image g ⊆ Finset.Icc (-(t : ℤ)) (t : ℤ) := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    dsimp only [g]
    omega
  have hsum_img : ∑ x ∈ Finset.Icc (-(t : ℤ)) (t : ℤ), ((symWalk1D t x).toReal) ^ 2 =
      ∑ x ∈ (Finset.range (t + 1)).image g, ((symWalk1D t x).toReal) ^ 2 := by
    symm
    refine Finset.sum_subset hg_sub fun x _ hx ↦ ?_
    rw [symWalk1D_toReal_eq_binomial]
    have hnex : ¬ ∃ k : ℕ, k ≤ t ∧ x = (t : ℤ) - 2 * (k : ℤ) := by
      rintro ⟨k, hkt, hxk⟩
      exact hx (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), hxk.symm⟩)
    simp [hnex]
  rw [hsum_img, Finset.sum_image hg_inj]
  have hterm : ∀ k ∈ Finset.range (t + 1),
      ((symWalk1D t (g k)).toReal) ^ 2 =
        ((4 : ℝ) ^ t)⁻¹ * ((t.choose k : ℝ) ^ 2) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [symWalk1D_toReal_eq_binomial]
    have hex : ∃ m : ℕ, m ≤ t ∧ g k = (t : ℤ) - 2 * (m : ℤ) := ⟨k, by omega, rfl⟩
    have hidx : (((t : ℤ) - g k) / 2).toNat = k := by
      have : ((t : ℤ) - g k) / 2 = (k : ℤ) := by dsimp only [g]; omega
      rw [this]; exact Int.toNat_natCast k
    simp only [hex, ↓reduceIte, hidx]
    rw [mul_pow, inv_pow, ← pow_mul, mul_comm t 2, pow_mul]
    norm_num
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hvand : ∑ k ∈ Finset.range (t + 1), ((t.choose k : ℝ) ^ 2) =
      (((2 * t).choose t : ℕ) : ℝ) := by
    exact_mod_cast Nat.sum_range_choose_sq t
  rw [hvand, Real.Gamma_nat_add_half_eq_factorial t, Real.Gamma_nat_eq_factorial t]
  have hchoose : (((2 * t).choose t : ℕ) : ℝ) * (t.factorial : ℝ) * (t.factorial : ℝ) =
      ((2 * t).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : t ≤ 2 * t)
    have hsub : 2 * t - t = t := by omega
    rw [hsub] at h
    exact_mod_cast h
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hfac : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
  have h4 : (4 : ℝ) ^ t ≠ 0 := by positivity
  field_simp [hpi, hfac, h4]
  linarith [hchoose]

namespace PauliZCircuit

variable {n N : ℕ}

/-- **Theorem 6 (unlabeled Theorem at `main.tex:691-724` of `arXiv:2404.19727`)**:
for an `n`-qubit Pauli-`Z` circuit with `N = n` rotations and full `ℤ₂`-rank
`rank_{ℤ₂}(A) = n` (the rank hypothesis assumed in the paper's proof at `main.tex:701`), the frame
potential is given explicitly for all `t : ℕ` by
`ℱ_U(t) = (Γ(t + 1/2) / (√π Γ(t + 1)))^n`. -/
theorem framePotential_minRotations (P : PauliZCircuit n N) (hN : N = n)
    (hr : P.rowSpaceRank = n) (t : ℕ) :
    framePotential P.toCommCircuit.unitary P.toCommCircuit.psi0 t =
      (Real.Gamma ((t : ℝ) + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma ((t : ℝ) + 1))) ^ n := by
  have hrow_top : P.rowSpace = ⊤ := P.rowSpace_eq_top_iff.mpr (by omega)
  -- Step 1: `P.toCommCircuit.wavePMF` is the `N`-fold product of `pmOnePMF`.
  have hwave_prod : ∀ k : Fin N → ℤ,
      P.toCommCircuit.wavePMF k = ∏ j : Fin N, pmOnePMF (k j) := by
    intro k
    by_cases hpm : ∀ j : Fin N, k j = 1 ∨ k j = -1
    · -- Every `±1` vector belongs to `P.omega` since `P.rowSpace = ⊤`.
      let v : Fin N → ZMod 2 := fun j ↦ if k j = -1 then 1 else 0
      have hk_mem : k ∈ P.omega := by
        rw [P.mem_omega_iff]
        refine ⟨v, by rw [hrow_top]; trivial, ?_⟩
        funext j
        rw [zmod2ToPmOne_apply]
        rcases hpm j with hj | hj
        · simp [v, hj]
        · simp [v, hj]; rfl
      have hto : (P.toCommCircuit.wavePMF k).toReal = ((2 : ℝ) ^ N)⁻¹ := by
        rw [P.wavePMF_toReal_of_mem_omega hk_mem, hr, hN]
      have hwave_enn : P.toCommCircuit.wavePMF k = ((2 : ENNReal) ^ N)⁻¹ := by
        rw [← ENNReal.ofReal_toReal (P.toCommCircuit.wavePMF.apply_ne_top k), hto,
          ENNReal.ofReal_inv_of_pos (by positivity)]
        simp
      rw [hwave_enn]
      have hprod : ∏ j : Fin N, pmOnePMF (k j) = ∏ _j : Fin N, (2 : ENNReal)⁻¹ := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [pmOnePMF_apply]
        simp [hpm j]
      rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact ENNReal.inv_pow
    · push Not at hpm
      obtain ⟨j₀, hj1, hjm1⟩ := hpm
      have hk_nmem : k ∉ P.omega := by
        intro hmem
        rw [P.mem_omega_iff] at hmem
        obtain ⟨v, _, rfl⟩ := hmem
        have hvj := zmod2ToPmOne_apply v j₀
        have hpm_v : ∀ z : ZMod 2,
            (1 - 2 * ((z.val : ℕ) : ℤ)) = 1 ∨ (1 - 2 * ((z.val : ℕ) : ℤ)) = -1 := by decide
        rcases hpm_v (v j₀) with h1 | hm1
        · exact hj1 (hvj.trans h1)
        · exact hjm1 (hvj.trans hm1)
      have hwave0 : P.toCommCircuit.wavePMF k = 0 := by
        by_contra hne
        have hsupp : k ∈ P.toCommCircuit.wavePMF.support := (PMF.mem_support_iff _ _).mpr hne
        rw [P.wavePMF_support_eq_omega, Finset.mem_coe] at hsupp
        exact hk_nmem hsupp
      rw [hwave0]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      rw [pmOnePMF_apply]
      simp [hj1, hjm1]
  -- Step 2: `P.toCommCircuit.sumPMF t` factors coordinatewise into `symWalk1D t`.
  have hsum_prod : ∀ m : ℕ, ∀ s : Fin N → ℤ,
      P.toCommCircuit.sumPMF m s = ∏ j : Fin N, symWalk1D m (s j) := by
    intro m
    induction m with
    | zero =>
      intro s
      rw [CommCircuit.sumPMF_zero, PMF.pure_apply]
      by_cases hs : s = 0
      · subst hs
        simp [symWalk1D]
      · simp only [hs, ↓reduceIte]
        have hex : ∃ j : Fin N, s j ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hs (funext hall)
        obtain ⟨j₀, hj₀⟩ := hex
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [symWalk1D, PMF.pure_apply, hj₀])
    | succ m ih =>
      intro s
      rw [CommCircuit.sumPMF_succ, PMF.bind_apply]
      have hconv : ∀ u : Fin N → ℤ,
          P.toCommCircuit.sumPMF m u * (P.toCommCircuit.wavePMF.map fun k ↦ u + k) s =
            P.toCommCircuit.sumPMF m u * P.toCommCircuit.wavePMF (s - u) := fun u ↦ by
        congr 1
        rw [PMF.map_apply]
        refine (tsum_congr fun k ↦ ?_).trans (tsum_ite_eq (s - u) P.toCommCircuit.wavePMF)
        exact ite_congr (propext ⟨fun h ↦ eq_sub_of_add_eq' h.symm, fun h ↦ by rw [h]; abel⟩)
          (fun _ ↦ rfl) (fun _ ↦ rfl)
      simp_rw [hconv]
      let box : Finset (Fin N → ℤ) :=
        Fintype.piFinset fun _ : Fin N ↦ Finset.Icc (-(m : ℤ)) (m : ℤ)
      rw [tsum_eq_sum (s := box) (fun u hu ↦ by
        simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hu
        obtain ⟨j₀, hj₀⟩ := hu
        have hgt : (m : ℤ) < |u j₀| := by
          rw [lt_abs]
          by_cases hle : -(m : ℤ) ≤ u j₀
          · left; omega
          · right; omega
        rw [ih u, Finset.prod_eq_zero (Finset.mem_univ j₀) (symWalk1D_eq_zero_of_gt m (u j₀) hgt),
          zero_mul])]
      have hprod_term : ∀ u ∈ box,
          P.toCommCircuit.sumPMF m u * P.toCommCircuit.wavePMF (s - u) =
            ∏ j : Fin N, (symWalk1D m (u j) * pmOnePMF (s j - u j)) := fun u _ ↦ by
        rw [ih u, hwave_prod (s - u), ← Finset.prod_mul_distrib]
        rfl
      rw [Finset.sum_congr rfl hprod_term]
      have h1d : ∀ j : Fin N,
          symWalk1D (m + 1) (s j) =
            ∑ x ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), symWalk1D m x * pmOnePMF (s j - x) := fun j ↦ by
        rw [symWalk1D, PMF.bind_apply]
        have hinner : ∀ x : ℤ,
            symWalk1D m x * (pmOnePMF.map fun step ↦ x + step) (s j) =
              symWalk1D m x * pmOnePMF (s j - x) := fun x ↦ by
          congr 1
          rw [PMF.map_apply]
          refine (tsum_congr fun step ↦ ?_).trans (tsum_ite_eq (s j - x) pmOnePMF)
          exact ite_congr (propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩)
            (fun _ ↦ rfl) (fun _ ↦ rfl)
        simp_rw [hinner]
        refine tsum_eq_sum fun x hx ↦ ?_
        rw [Finset.mem_Icc] at hx
        have hgt : (m : ℤ) < |x| := by
          rw [lt_abs]
          by_cases hle : -(m : ℤ) ≤ x
          · left; omega
          · right; omega
        rw [symWalk1D_eq_zero_of_gt m x hgt, zero_mul]
      simp_rw [h1d]
      simpa only [box] using
        (Finset.prod_univ_sum (t := fun _ : Fin N ↦ Finset.Icc (-(m : ℤ)) (m : ℤ))
          (f := fun j x ↦ symWalk1D m x * pmOnePMF (s j - x))).symm
  -- Step 3: square, sum over `s`, factor into `N` copies of the 1D sum, and apply Gamma identity.
  rw [P.toCommCircuit.framePotential_eq_tsum_sumPMF_sq t]
  let box : Finset (Fin N → ℤ) :=
    Fintype.piFinset fun _ : Fin N ↦ Finset.Icc (-(t : ℤ)) (t : ℤ)
  rw [tsum_eq_sum (s := box) (fun s hs ↦ by
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hs
    obtain ⟨j₀, hj₀⟩ := hs
    have hgt : (t : ℤ) < |s j₀| := by
      rw [lt_abs]
      by_cases hle : -(t : ℤ) ≤ s j₀
      · left; omega
      · right; omega
    rw [hsum_prod t s,
      Finset.prod_eq_zero (Finset.mem_univ j₀) (symWalk1D_eq_zero_of_gt t (s j₀) hgt),
      ENNReal.toReal_zero, zero_pow (by norm_num)])]
  have hsq_prod : ∀ s ∈ box,
      ((P.toCommCircuit.sumPMF t s).toReal) ^ 2 =
        ∏ j : Fin N, ((symWalk1D t (s j)).toReal) ^ 2 := fun s _ ↦ by
    rw [hsum_prod t s, ENNReal.toReal_prod, Finset.prod_pow]
  rw [Finset.sum_congr rfl hsq_prod]
  have hfactor :
      ∑ s ∈ box, ∏ j : Fin N, ((symWalk1D t (s j)).toReal) ^ 2 =
        ∏ _j : Fin N, ∑ x ∈ Finset.Icc (-(t : ℤ)) (t : ℤ), ((symWalk1D t x).toReal) ^ 2 := by
    simpa only [box] using
      (Finset.prod_univ_sum (t := fun _ : Fin N ↦ Finset.Icc (-(t : ℤ)) (t : ℤ))
        (f := fun _ x ↦ ((symWalk1D t x).toReal) ^ 2)).symm
  rw [hfactor, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hN,
    sum_symWalk1D_sq_eq_gamma t]

end PauliZCircuit

/-! ### 3. Formalization Note 4: Unlabeled Theorem 6 Requires Full Rank `rank_{ℤ₂}(A) = n` -/

/-- Counterexample witness for the unlabeled Theorem 6 (`main.tex:691-699`), which omits the
full-rank condition `rank_{ℤ₂}(A) = n` assumed in its own proof (`main.tex:701`):
for `n = 3, N = 3` with `Q₀ = {0}`, `Q₁ = {1}`, `Q₂ = {0, 1}`, qubit `2` is unused so
`rank_{ℤ₂}(A) = 2 < 3` and `ℱ_U(1) = 1/4 ≠ 1/8 = (Γ(3/2) / (√π Γ(2)))^3`. -/
theorem pauliZ_minRotations_without_fullRank_false :
    ∃ P : PauliZCircuit 3 3,
      P.rowSpaceRank = 2 ∧
      framePotential P.toCommCircuit.unitary P.toCommCircuit.psi0 1 ≠
        (Real.Gamma ((1 : ℝ) + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma ((1 : ℝ) + 1))) ^ 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let qubits : Fin 3 → Finset (Fin 3) := ![{0}, {1}, {0, 1}]
  have hne : ∀ j : Fin 3, (qubits j).Nonempty := by
    intro j; fin_cases j <;> decide
  have hinj : Function.Injective qubits := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  let P : PauliZCircuit 3 3 := ⟨qubits, hne, hinj⟩
  -- Compute `P.rowSpaceRank = 2` via the injective parametrization `c ↦ c 0 • row 0 + c 1 • row 1`.
  let φ : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
    { toFun := fun c ↦ c 0 • P.archMatrix.row 0 + c 1 • P.archMatrix.row 1
      map_add' := fun a b ↦ by
        funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := fun r a ↦ by
        funext j; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    have h0 : φ c 0 = 0 := congr_fun hc 0
    have h1 : φ c 1 = 0 := congr_fun hc 1
    have hrow0 : P.archMatrix.row 0 0 = 1 ∧ P.archMatrix.row 1 0 = 0 := by
      constructor <;> simp [Matrix.row_apply, P.archMatrix_apply, P, qubits]
    have hrow1 : P.archMatrix.row 0 1 = 0 ∧ P.archMatrix.row 1 1 = 1 := by
      constructor <;> simp [Matrix.row_apply, P.archMatrix_apply, P, qubits]
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hrow0.1, hrow0.2, mul_one, mul_zero, add_zero] at h0
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hrow1.1, hrow1.2, mul_zero, mul_one, zero_add] at h1
    funext i
    fin_cases i
    · exact h0
    · exact h1
  have hφ_range : LinearMap.range φ = P.rowSpace := by
    rw [P.rowSpace_eq_span_rows]
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · rw [Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      fin_cases m
      · refine ⟨![1, 0], ?_⟩
        simp [φ]
      · refine ⟨![0, 1], ?_⟩
        simp [φ]
      · refine ⟨![0, 0], ?_⟩
        funext j
        fin_cases j <;> simp [φ, Matrix.row_apply, P.archMatrix_apply, P, qubits]
  have hrank : P.rowSpaceRank = 2 := by
    rw [P.rowSpaceRank_eq_finrank, ← hφ_range, LinearMap.finrank_range_of_inj hφ_inj,
      Module.finrank_pi, Fintype.card_fin]
  refine ⟨P, hrank, ?_⟩
  rw [P.framePotential_one, hrank]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hg1 : Real.Gamma ((1 : ℝ) + 1 / 2) = (2 : ℝ) * Real.sqrt Real.pi / 4 := by
    have h := Real.Gamma_nat_add_half_eq_factorial 1
    simpa [Nat.factorial] using h
  have hg2 : Real.Gamma ((1 : ℝ) + 1) = 1 := by
    have h := Real.Gamma_nat_eq_factorial 1
    simpa [Nat.factorial] using h
  rw [hg1, hg2]
  intro hEq
  have hval : (2 * Real.sqrt Real.pi / 4 / (Real.sqrt Real.pi * 1)) = 1 / 2 := by
    field_simp [hpi]
    ring
  rw [hval] at hEq
  norm_num at hEq

/-! ### 4. Examples 1 & 2 (`ex_omega`, `main.tex:543-576, 609-611`) and Joint Witness -/

/-- The `n = 4, N = 5` Pauli-`Z` commutative quantum circuit from Figure 1 and Examples 1–2
(`ex_omega`, `main.tex:548-553, 609-611`) with qubit subsets
`Q₀ = {0}`, `Q₁ = {1, 2, 3}`, `Q₂ = {0, 1, 2}`, `Q₃ = {1, 2}`, `Q₄ = {0, 3}`. -/
def exampleCircuit45 : PauliZCircuit 4 5 where
  qubits := ![{0}, {1, 2, 3}, {0, 1, 2}, {1, 2}, {0, 3}]
  nonempty := by
    intro j
    fin_cases j <;> decide
  injective := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

/-- Qubit-subset specification of `exampleCircuit45`. -/
theorem exampleCircuit45_eq :
    exampleCircuit45.qubits = ![{0}, {1, 2, 3}, {0, 1, 2}, {1, 2}, {0, 3}] := by rfl

private lemma exampleCircuit45_archMatrix_eq :
    exampleCircuit45.archMatrix =
      !![(1 : ZMod 2), 0, 1, 0, 1;
         0, 1, 1, 1, 0;
         0, 1, 1, 1, 0;
         0, 1, 0, 0, 1] := by
  ext m j
  rw [PauliZCircuit.archMatrix_apply]
  fin_cases m <;> fin_cases j <;> simp [exampleCircuit45]

/-- **Example 1 (`ex_omega`, `main.tex:575`)**: the `4 × 5` binary architecture matrix `A` of
`exampleCircuit45` has `ℤ₂`-rank `r = 3`. -/
theorem exampleCircuit45_rowSpaceRank : exampleCircuit45.rowSpaceRank = 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let A := exampleCircuit45.archMatrix
  let φ : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 5 → ZMod 2) :=
    { toFun := fun c ↦ c 0 • A.row 0 + c 1 • A.row 1 + c 2 • A.row 3
      map_add' := fun a b ↦ by
        funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := fun r a ↦ by
        funext j; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    have h0 := congr_fun hc 0
    have h3 := congr_fun hc 3
    have h4 := congr_fun hc 4
    have hA : ∀ m j, A m j =
        !![(1 : ZMod 2), 0, 1, 0, 1;
           0, 1, 1, 1, 0;
           0, 1, 1, 1, 0;
           0, 1, 0, 0, 1] m j := fun m j ↦ by
      rw [show A = exampleCircuit45.archMatrix from rfl, exampleCircuit45_archMatrix_eq]
    have h00 : A.row 0 0 = 1 := by rw [Matrix.row_apply, hA]; rfl
    have h10 : A.row 1 0 = 0 := by rw [Matrix.row_apply, hA]; rfl
    have h30 : A.row 3 0 = 0 := by rw [Matrix.row_apply, hA]; rfl
    have h03 : A.row 0 3 = 0 := by rw [Matrix.row_apply, hA]; rfl
    have h13 : A.row 1 3 = 1 := by rw [Matrix.row_apply, hA]; rfl
    have h33 : A.row 3 3 = 0 := by rw [Matrix.row_apply, hA]; rfl
    have h04 : A.row 0 4 = 1 := by rw [Matrix.row_apply, hA]; rfl
    have h14 : A.row 1 4 = 0 := by rw [Matrix.row_apply, hA]; rfl
    have h34 : A.row 3 4 = 1 := by rw [Matrix.row_apply, hA]; rfl
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, h00, h10, h30, mul_one, mul_zero, add_zero] at h0
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, h03, h13, h33, mul_one, mul_zero, zero_add, add_zero] at h3
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, h04, h14, h34, h0, mul_one, mul_zero, zero_add] at h4
    funext i
    fin_cases i
    · exact h0
    · exact h3
    · exact h4
  have hφ_range : LinearMap.range φ = exampleCircuit45.rowSpace := by
    rw [exampleCircuit45.rowSpace_eq_span_rows]
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      exact Submodule.add_mem _
        (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩))
    · rw [Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      have hrow21 : exampleCircuit45.archMatrix.row 2 = exampleCircuit45.archMatrix.row 1 := by
        rw [exampleCircuit45_archMatrix_eq]
        funext j
        fin_cases j <;> rfl
      fin_cases m
      · refine ⟨![1, 0, 0], ?_⟩; simp [φ, A]
      · refine ⟨![0, 1, 0], ?_⟩; simp [φ, A]
      · refine ⟨![0, 1, 0], ?_⟩
        change φ ![0, 1, 0] = exampleCircuit45.archMatrix.row 2
        rw [hrow21]
        simp [φ, A]
      · refine ⟨![0, 0, 1], ?_⟩; simp [φ, A]
  rw [exampleCircuit45.rowSpaceRank_eq_finrank, ← hφ_range,
    LinearMap.finrank_range_of_inj hφ_inj, Module.finrank_pi, Fintype.card_fin]

/-- **Example 1 (`ex_omega`, `main.tex:575`)**: the state space `Ω` of `exampleCircuit45` has
cardinality `#(Ω) = 2^3 = 8`. -/
theorem exampleCircuit45_card_omega : exampleCircuit45.omega.card = 8 := by
  rw [exampleCircuit45.card_omega, exampleCircuit45_rowSpaceRank]
  norm_num

/-- **Example 2 (`main.tex:609-611`)**: `exampleCircuit45` has half-lattice volume `v_U = 4` and
lattice volume `V_U = 2^5 * 4 = 128`. -/
theorem exampleCircuit45_latticeVolume :
    exampleCircuit45.halfLatticeVolume = 4 ∧
    exampleCircuit45.toCommCircuit.latticeVolume = 128 := by
  let rows : Fin 5 → QubitBasis 4 :=
    ![![true, false, false, false],
      ![false, true, false, false],
      ![false, false, false, true],
      ![true, true, false, true],
      ![false, true, false, true]]
  let B : Matrix (Fin 5) (Fin 5) ℤ := exampleCircuit45.subBinary rows
  have hB_eq : B =
      !![1, 0, 1, 0, 1;
         0, 1, 1, 1, 0;
         0, 1, 0, 0, 1;
         1, 0, 0, 1, 0;
         0, 0, 1, 1, 1] := by
    ext i j
    rw [show B i j = exampleCircuit45.subBinary rows i j from rfl, PauliZCircuit.subBinary_apply,
      Matrix.mul_apply, exampleCircuit45_archMatrix_eq]
    simp only [binaryTupleMatrix_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> decide
  -- Verify `B.det = -4` via exact integer LU factorization `L * B = U`.
  let L : Matrix (Fin 5) (Fin 5) ℤ :=
    !![ 1,  0,  0, 0, 0;
        0,  1,  0, 0, 0;
        0, -1,  1, 0, 0;
       -1,  1, -1, 1, 0;
        0, -1,  1, 0, 1]
  let U : Matrix (Fin 5) (Fin 5) ℤ :=
    !![1, 0,  1,  0,  1;
       0, 1,  1,  1,  0;
       0, 0, -1, -1,  1;
       0, 0,  0,  2, -2;
       0, 0,  0,  0,  2]
  have hLB : L * B = U := by
    rw [hB_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hL_tri : L.IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    fin_cases i <;> fin_cases j <;> simp_all [L]
  have hU_tri : U.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [U]
  have hLdet : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    decide
  have hUdet : U.det = -4 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    decide
  have hBdet : B.det = -4 := by
    have hmul := congr_arg Matrix.det hLB
    rw [Matrix.det_mul, hLdet, one_mul, hUdet] at hmul
    exact hmul
  -- Show the 5 rows of `B` generate `exampleCircuit45.halfLattice`.
  have hspan : AddSubgroup.closure (Set.range fun i : Fin 5 ↦ B i) =
      exampleCircuit45.halfLattice := by
    apply le_antisymm
    · rw [AddSubgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact exampleCircuit45.subBinary_row_mem_halfLattice rows i
    · rw [exampleCircuit45.halfLattice_eq_closure, AddSubgroup.closure_le]
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨u, rfl⟩ := (exampleCircuit45.mem_rowSpace_iff v).mp hv
      -- Every `u ᵥ* A` depends only on `(u 0, u 1 + u 2, u 3) ∈ (ZMod 2)^3`, giving 8 vectors.
      have hv_eq : Matrix.vecMul u exampleCircuit45.archMatrix =
          Matrix.vecMul ![u 0, u 1 + u 2, 0, u 3] exampleCircuit45.archMatrix := by
        rw [exampleCircuit45_archMatrix_eq]
        funext j
        fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four]
        ring
      rw [hv_eq]
      have hBmem : ∀ i : Fin 5, B i ∈ AddSubgroup.closure (Set.range fun i : Fin 5 ↦ B i) :=
        fun i ↦ AddSubgroup.subset_closure ⟨i, rfl⟩
      have hlift : ∀ x : Fin 4 → ZMod 2, ∀ y : Fin 5 → ℤ,
          (∀ j : Fin 5,
            ((Matrix.vecMul x
              !![(1 : ZMod 2), 0, 1, 0, 1;
                 0, 1, 1, 1, 0;
                 0, 1, 1, 1, 0;
                 0, 1, 0, 0, 1] j).val : ℤ) = y j) →
          PauliZCircuit.zmod2Lift (Matrix.vecMul x exampleCircuit45.archMatrix) = y :=
        fun x y hy ↦ by
          funext j
          rw [PauliZCircuit.zmod2Lift_apply, exampleCircuit45_archMatrix_eq]
          exact hy j
      have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      generalize u 0 = a
      generalize u 1 + u 2 = b
      generalize u 3 = c
      rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;> rcases h01 c with rfl | rfl
      · -- (0, 0, 0) ↦ 0
        have h0 :
            PauliZCircuit.zmod2Lift (Matrix.vecMul ![0, 0, 0, 0] exampleCircuit45.archMatrix) =
              0 :=
          hlift _ _ fun j ↦ by fin_cases j <;> decide
        rw [h0]; exact AddSubgroup.zero_mem _
      · -- (0, 0, 1) ↦ B 2
        have h :
            PauliZCircuit.zmod2Lift (Matrix.vecMul ![0, 0, 0, 1] exampleCircuit45.archMatrix) =
              B 2 :=
          hlift _ _ fun j ↦ by rw [hB_eq]; fin_cases j <;> decide
        rw [h]; exact hBmem 2
      · -- (0, 1, 0) ↦ B 1
        have h :
            PauliZCircuit.zmod2Lift (Matrix.vecMul ![0, 1, 0, 0] exampleCircuit45.archMatrix) =
              B 1 :=
          hlift _ _ fun j ↦ by rw [hB_eq]; fin_cases j <;> decide
        rw [h]; exact hBmem 1
      · -- (0, 1, 1) ↦ B 4
        have h :
            PauliZCircuit.zmod2Lift (Matrix.vecMul ![0, 1, 0, 1] exampleCircuit45.archMatrix) =
              B 4 :=
          hlift _ _ fun j ↦ by rw [hB_eq]; fin_cases j <;> decide
        rw [h]; exact hBmem 4
      · -- (1, 0, 0) ↦ B 0
        have h :
            PauliZCircuit.zmod2Lift (Matrix.vecMul ![1, 0, 0, 0] exampleCircuit45.archMatrix) =
              B 0 :=
          hlift _ _ fun j ↦ by rw [hB_eq]; fin_cases j <;> decide
        rw [h]; exact hBmem 0
      · -- (1, 0, 1) ↦ B 0 + B 1 - B 4
        have h :
            PauliZCircuit.zmod2Lift (Matrix.vecMul ![1, 0, 0, 1] exampleCircuit45.archMatrix) =
              B 0 + B 1 - B 4 :=
          hlift _ _ fun j ↦ by rw [hB_eq]; fin_cases j <;> decide
        rw [h]; exact AddSubgroup.sub_mem _ (AddSubgroup.add_mem _ (hBmem 0) (hBmem 1)) (hBmem 4)
      · -- (1, 1, 0) ↦ B 2 + B 3
        have h :
            PauliZCircuit.zmod2Lift (Matrix.vecMul ![1, 1, 0, 0] exampleCircuit45.archMatrix) =
              B 2 + B 3 :=
          hlift _ _ fun j ↦ by rw [hB_eq]; fin_cases j <;> decide
        rw [h]; exact AddSubgroup.add_mem _ (hBmem 2) (hBmem 3)
      · -- (1, 1, 1) ↦ B 3
        have h :
            PauliZCircuit.zmod2Lift (Matrix.vecMul ![1, 1, 0, 1] exampleCircuit45.archMatrix) =
              B 3 :=
          hlift _ _ fun j ↦ by rw [hB_eq]; fin_cases j <;> decide
        rw [h]; exact hBmem 3
  have hvol := (exampleCircuit45.latticeVolume_eq_bordered_hadamard_minor_of_span rows hspan).1
  have hV : exampleCircuit45.toCommCircuit.latticeVolume = 128 := by
    rw [hvol]
    change 2 ^ 5 * B.det.natAbs = 128
    rw [hBdet]
    decide
  have hv : exampleCircuit45.halfLatticeVolume = 4 := by
    have h2 := exampleCircuit45.latticeVolume_eq_two_pow_mul_halfLatticeVolume
    rw [hV] at h2
    omega
  exact ⟨hv, hV⟩

/-- Non-degenerate joint witness verifying that the hypotheses of Theorems 1–4, Propositions 1–3,
and Lemma 1 are simultaneously satisfied by `exampleCircuit45` (`n = 4, N = 5, r = 3, V_U = 128`,
with positive-definite covariance `Var(K) = I_5` and non-trivial lattice volume). -/
theorem headline_joint_nonvacuity :
    ∃ P : PauliZCircuit 4 5,
      P.toCommCircuit.covMatrixK.PosDef ∧
      P.rowSpaceRank = 3 ∧
      P.omega.card = 8 ∧
      P.toCommCircuit.latticeVolume = 128 :=
  ⟨exampleCircuit45, exampleCircuit45.covMatrixK_posDef, exampleCircuit45_rowSpaceRank,
    exampleCircuit45_card_omega, exampleCircuit45_latticeVolume.2⟩

end Papers.arxiv_2404_19727
