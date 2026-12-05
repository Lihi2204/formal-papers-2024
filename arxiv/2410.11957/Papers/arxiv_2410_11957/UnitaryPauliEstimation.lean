module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chirag Wadhwa, Laura Lewis, Elham Kashefi,
   Mina Doosti, "Agnostic Process Tomography", arXiv:2410.11957,
   https://arxiv.org/abs/2410.11957, DOI: https://doi.org/10.1103/q2nb-zg9m. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2410_11957.Defs
import CslibFrontier.Computability.Circuit.Quantum.Basic
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Estimating Any Pauli Coefficient of a Unitary (Lemma 2)

Formalization of Lemma 2 (`\label{lem:estimate-pauli-coeff-unitary}`, `main.tex:250-305`, citing
Lemma 17 of Arunachalam et al. [2024] and Lemma 24 of Montanaro–Osborne [2008]) of
`arXiv:2410.11957` (*Agnostic Process Tomography*), together with Case-1 formalization-note
counterexamples documenting why controlled-`U` access is strictly necessary.

## Main definitions

* `Papers.arxiv_2410_11957.pmfProd`, `pmf_toOuterMeasure_toReal_mono`: pair product and
  real-valued outer-measure monotonicity helpers for `PMF`s shared across Lemmas 2–4.
* `Papers.arxiv_2410_11957.hadamardTestRealState`, `hadamardTestImagState`: explicit final
  states of the real- and imaginary-part Hadamard tests (`main.tex:281, 295`).
* `Papers.arxiv_2410_11957.pauliCoeffEstimate`: empirical complex Pauli-coefficient estimator
  from `m` real-part and `m` imaginary-part measurement bits (`N = 2m` queries to controlled-`U`).

## Main results

* `Papers.arxiv_2410_11957.hadamardTestRealPMF_toReal`, `hadamardTestImagPMF_toReal`: exact
  measurement outcome probabilities `1/2 ± Re(Û_x)/2` and `1/2 ∓ Im(Û_x)/2` (`main.tex:285-300`).
* `Papers.arxiv_2410_11957.lemma_2_estimate_pauli_coeff_unitary`: `N = 2m = O(log(1/δ)/ε²)`
  queries to controlled-`U` and `2m + 2 = O(log(1/δ)/ε²)` post-processing operations achieve
  `‖α_x - Û_x‖ ≤ ε` with probability at least `1 - δ`.
* `Papers.arxiv_2410_11957.uncontrolled_unitary_query_cannot_estimate_pauliCoeff`,
  `Papers.arxiv_2410_11957.ancilla_cswap_circuit_decoheres_pauliX`: compiling counterexamples
  showing uncontrolled query access to `U` cannot distinguish `I` from `-I` and the ancilla-cSWAP
  circuit of `main.tex:260-261` decoheres off-diagonal coherence for `U = X`, `|a⟩ = |0⟩`.
-/

public section

namespace Papers.arxiv_2410_11957

open Matrix Finset Cslib.Quantum Cslib.Probability
open scoped Kronecker BigOperators

/-! ### Shared PMF pair-product, union-bound, and Hoeffding helpers -/

/-- Pair product of two `PMF`s, built via `PMF.bind` and `PMF.map`. -/
noncomputable def pmfProd {α β : Type*} (p : PMF α) (q : PMF β) : PMF (α × β) :=
  p.bind fun a => q.map fun b => (a, b)

theorem pmfProd_map_fst {α β : Type*} (p : PMF α) (q : PMF β) :
    (pmfProd p q).map Prod.fst = p := by
  ext a
  simp only [pmfProd, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hconst : ∀ x : α, q.map (fun _ : β => x) = PMF.pure x :=
    fun x => PMF.map_const q x
  simp_rw [hconst]
  rw [PMF.bind_pure]

theorem pmfProd_map_snd {α β : Type*} (p : PMF α) (q : PMF β) :
    (pmfProd p q).map Prod.snd = q := by
  ext b
  simp only [pmfProd, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
  rw [show (fun x : β => x) = id from rfl, PMF.map_id]

theorem pmfProd_toOuterMeasure_fst {α β : Type*} (p : PMF α) (q : PMF β) (s : Set α) :
    (pmfProd p q).toOuterMeasure {z : α × β | z.1 ∈ s} = p.toOuterMeasure s := by
  conv_rhs => rw [← pmfProd_map_fst p q]
  rw [PMF.toOuterMeasure_map_apply]
  rfl

theorem pmfProd_toOuterMeasure_snd {α β : Type*} (p : PMF α) (q : PMF β) (t : Set β) :
    (pmfProd p q).toOuterMeasure {z : α × β | z.2 ∈ t} = q.toOuterMeasure t := by
  conv_rhs => rw [← pmfProd_map_snd p q]
  rw [PMF.toOuterMeasure_map_apply]
  rfl

/-- Two-event union bound in `ℝ` for any `PMF`. -/
theorem pmf_toOuterMeasure_union_toReal_le {α : Type*} (p : PMF α) (s t : Set α) :
    (p.toOuterMeasure (s ∪ t)).toReal ≤
      (p.toOuterMeasure s).toReal + (p.toOuterMeasure t).toReal := by
  have hsub : p.toOuterMeasure (s ∪ t) ≤ p.toOuterMeasure s + p.toOuterMeasure t :=
    MeasureTheory.measure_union_le s t
  have hs : p.toOuterMeasure s ≠ ⊤ := Cslib.Probability.PMF.toOuterMeasure_ne_top p s
  have ht : p.toOuterMeasure t ≠ ⊤ := Cslib.Probability.PMF.toOuterMeasure_ne_top p t
  have hst : p.toOuterMeasure s + p.toOuterMeasure t ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hs, ht⟩
  calc
    (p.toOuterMeasure (s ∪ t)).toReal
        ≤ (p.toOuterMeasure s + p.toOuterMeasure t).toReal := ENNReal.toReal_mono hst hsub
    _ = (p.toOuterMeasure s).toReal + (p.toOuterMeasure t).toReal := ENNReal.toReal_add hs ht

/-- Monotonicity of `toOuterMeasure.toReal` for any `PMF`. -/
theorem pmf_toOuterMeasure_toReal_mono {α : Type*} (p : PMF α) {s t : Set α} (h : s ⊆ t) :
    (p.toOuterMeasure s).toReal ≤ (p.toOuterMeasure t).toReal :=
  ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top p t) (p.toOuterMeasure.mono h)

/-- Complement probability identity `P(s) + P(sᶜ) = 1` in `ℝ` for any `PMF`. -/
theorem pmf_toOuterMeasure_compl_add {α : Type*} (p : PMF α) (s : Set α) :
    (p.toOuterMeasure s).toReal + (p.toOuterMeasure sᶜ).toReal = 1 := by
  have hunion := Cslib.Probability.PMF.toOuterMeasure_union_of_disjoint p
    (disjoint_compl_right : Disjoint s sᶜ)
  have huniv : p.toOuterMeasure Set.univ = 1 := by
    rw [PMF.toOuterMeasure_apply, Set.indicator_univ]
    exact p.tsum_coe
  rw [Set.union_compl_self, huniv] at hunion
  have hs : p.toOuterMeasure s ≠ ⊤ := Cslib.Probability.PMF.toOuterMeasure_ne_top p s
  have hsc : p.toOuterMeasure sᶜ ≠ ⊤ := Cslib.Probability.PMF.toOuterMeasure_ne_top p sᶜ
  have h := congrArg ENNReal.toReal hunion.symm
  rwa [ENNReal.toReal_add hs hsc, ENNReal.toReal_one] at h

/-- Hoeffding tail bound for an empirical mean of `m` i.i.d. `±1`-valued scores:
if `m ≥ 2 log(2 / η) / γ²`, the probability of error `> γ` is at most `η`. -/
theorem hoeffding_pm_one_tail {α : Type*} [Fintype α] (p : PMF α) (s : α → ℝ)
    (hs : ∀ a, |s a| ≤ 1) {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) {m : ℕ}
    (hm : 2 * Real.log (2 / η) / γ ^ 2 ≤ (m : ℝ)) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin m => p)).toOuterMeasure
      {ω | γ < |(∑ j : Fin m, s (ω j)) / (m : ℝ) - ∑ a : α, (p a).toReal * s a|}).toReal ≤
        η := by
  have hsub : {ω : Fin m → α |
      γ < |(∑ j : Fin m, s (ω j)) / (m : ℝ) - ∑ a : α, (p a).toReal * s a|} ⊆
      {ω : Fin m → α |
      γ ≤ |(∑ j : Fin m, s (ω j)) / (m : ℝ) - ∑ a : α, (p a).toReal * s a|} := by
    intro ω hω
    exact le_of_lt (show γ < _ from hω)
  have hhoef := Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le (m := m) p s hs hγ.le
  have hmono :
      ((Cslib.Probability.PMF.pi (fun _ : Fin m => p)).toOuterMeasure
        {ω | γ < |(∑ j : Fin m, s (ω j)) / (m : ℝ) - ∑ a : α, (p a).toReal * s a|}).toReal ≤
        2 * Real.exp (-((m : ℝ) * γ ^ 2) / 2) := by
    have hle := ((Cslib.Probability.PMF.pi (fun _ : Fin m => p)).toOuterMeasure.mono hsub).trans
      hhoef
    have hne : ENNReal.ofReal (2 * Real.exp (-((m : ℝ) * γ ^ 2) / 2)) ≠ ⊤ :=
      ENNReal.ofReal_ne_top
    have htr := ENNReal.toReal_mono hne hle
    rwa [ENNReal.toReal_ofReal (by positivity)] at htr
  refine hmono.trans ?_
  have harg : -((m : ℝ) * γ ^ 2) / 2 ≤ -Real.log (2 / η) := by
    have hmul : 2 * Real.log (2 / η) ≤ (m : ℝ) * γ ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hγ)).mp hm
    linarith
  calc
    2 * Real.exp (-((m : ℝ) * γ ^ 2) / 2) ≤ 2 * Real.exp (-Real.log (2 / η)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)
    _ = η := by
      rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hη)]
      field_simp [hη.ne']

/-! ### Hadamard-test quantum circuits for Lemma 2 (`main.tex:263-305`) -/

/-- Controlled-`A` acting on the first half of the Bell register when the control qubit is `|0⟩`
(`false`), and identity when the control qubit is `|1⟩` (`true`). -/
noncomputable def ctrl0OnFirst {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ) :
    Matrix (Bool × (ι × ι)) (Bool × (ι × ι)) ℂ :=
  fun ⟨b, p⟩ ⟨b', p'⟩ =>
    if b = b' then
      if b = false then (A ⊗ₖ (1 : Matrix ι ι ℂ)) p p' else if p = p' then 1 else 0
    else 0

/-- Controlled-`A` acting on the first half of the Bell register when the control qubit is `|1⟩`
(`true`), and identity when the control qubit is `|0⟩` (`false`). -/
noncomputable def ctrl1OnFirst {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ) :
    Matrix (Bool × (ι × ι)) (Bool × (ι × ι)) ℂ :=
  fun ⟨b, p⟩ ⟨b', p'⟩ =>
    if b = b' then
      if b = true then (A ⊗ₖ (1 : Matrix ι ι ℂ)) p p' else if p = p' then 1 else 0
    else 0

/-- Phase gate `S = diag(1, i)` on the control qubit (`main.tex:295`). -/
noncomputable def phaseSOnCtrl {κ : Type*} [DecidableEq κ] :
    Matrix (Bool × κ) (Bool × κ) ℂ :=
  (Matrix.diagonal fun b : Bool => if b then Complex.I else 1) ⊗ₖ (1 : Matrix κ κ ℂ)

/-- Action of `(H ⊗ I)` on any bipartite state `Bool × κ`. -/
private theorem hadamardOnCtrl_mulVec {κ : Type*} [Fintype κ] [DecidableEq κ]
    (v : Bool × κ → ℂ) (b : Bool) (p : κ) :
    ((Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ v) (b, p) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (v (false, p) + (if b then (-1 : ℂ) else 1) * v (true, p)) := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  have hinner : ∀ a : Bool,
      (∑ q : κ, Cslib.Quantum.Gate.hadamardMatrix b a * (if p = q then (1 : ℂ) else 0) * v (a, q)) =
        Cslib.Quantum.Gate.hadamardMatrix b a * v (a, p) := by
    intro a
    have hpt : ∀ q : κ,
        Cslib.Quantum.Gate.hadamardMatrix b a * (if p = q then (1 : ℂ) else 0) * v (a, q) =
          if q = p then Cslib.Quantum.Gate.hadamardMatrix b a * v (a, p) else 0 := by
      intro q
      by_cases hq : q = p
      · subst hq; simp
      · simp [hq, Ne.symm hq]
    simp_rw [hpt]
    rw [Finset.sum_ite_eq' Finset.univ p]
    simp
  simp_rw [hinner]
  rw [Fintype.sum_bool]
  cases b <;> simp [Cslib.Quantum.Gate.hadamardMatrix] <;> ring

/-- Action of `ctrl0OnFirst A` on any state `Bool × (ι × ι)`. -/
private theorem ctrl0OnFirst_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (v : Bool × (ι × ι) → ℂ) (b : Bool) (p : ι × ι) :
    (ctrl0OnFirst A *ᵥ v) (b, p) =
      if b = false then ((A ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ (fun q => v (false, q))) p
      else v (true, p) := by
  simp only [mulVec, dotProduct, ctrl0OnFirst]
  rw [Fintype.sum_prod_type]
  have hbool : ∀ a : Bool,
      (∑ q : ι × ι,
        (if b = a then (if b = false then (A ⊗ₖ (1 : Matrix ι ι ℂ)) p q
          else if p = q then 1 else 0) else 0) * v (a, q)) =
        if a = b then
          (if b = false then ∑ q : ι × ι, (A ⊗ₖ (1 : Matrix ι ι ℂ)) p q * v (false, q)
            else v (true, p))
        else 0 := by
    intro a
    by_cases ha : a = b
    · subst ha
      simp only [↓reduceIte]
      cases a
      · simp
      · simp only [Bool.true_eq_false, ↓reduceIte]
        have hpt : ∀ q : ι × ι, (if p = q then (1 : ℂ) else 0) * v (true, q) =
            if q = p then v (true, p) else 0 := by
          intro q
          by_cases hq : q = p
          · subst hq; simp
          · simp [hq, Ne.symm hq]
        simp_rw [hpt]
        rw [Finset.sum_ite_eq' Finset.univ p]
        simp
    · simp [ha, Ne.symm ha]
  trans ∑ a : Bool, if a = b then
      (if b = false then ∑ q : ι × ι, (A ⊗ₖ (1 : Matrix ι ι ℂ)) p q * v (false, q)
        else v (true, p))
    else 0
  · exact Finset.sum_congr rfl fun a _ => hbool a
  · rw [Finset.sum_ite_eq' Finset.univ b]
    simp only [Finset.mem_univ, ↓reduceIte]

/-- Action of `ctrl1OnFirst A` on any state `Bool × (ι × ι)`. -/
private theorem ctrl1OnFirst_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (v : Bool × (ι × ι) → ℂ) (b : Bool) (p : ι × ι) :
    (ctrl1OnFirst A *ᵥ v) (b, p) =
      if b = true then ((A ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ (fun q => v (true, q))) p
      else v (false, p) := by
  simp only [mulVec, dotProduct, ctrl1OnFirst]
  rw [Fintype.sum_prod_type]
  have hbool : ∀ a : Bool,
      (∑ q : ι × ι,
        (if b = a then (if b = true then (A ⊗ₖ (1 : Matrix ι ι ℂ)) p q
          else if p = q then 1 else 0) else 0) * v (a, q)) =
        if a = b then
          (if b = true then ∑ q : ι × ι, (A ⊗ₖ (1 : Matrix ι ι ℂ)) p q * v (true, q)
            else v (false, p))
        else 0 := by
    intro a
    by_cases ha : a = b
    · subst ha
      simp only [↓reduceIte]
      cases a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hpt : ∀ q : ι × ι, (if p = q then (1 : ℂ) else 0) * v (false, q) =
            if q = p then v (false, p) else 0 := by
          intro q
          by_cases hq : q = p
          · subst hq; simp
          · simp [hq, Ne.symm hq]
        simp_rw [hpt]
        rw [Finset.sum_ite_eq' Finset.univ p]
        simp
      · simp
    · simp [ha, Ne.symm ha]
  trans ∑ a : Bool, if a = b then
      (if b = true then ∑ q : ι × ι, (A ⊗ₖ (1 : Matrix ι ι ℂ)) p q * v (true, q)
        else v (false, p))
    else 0
  · exact Finset.sum_congr rfl fun a _ => hbool a
  · rw [Finset.sum_ite_eq' Finset.univ b]
    simp only [Finset.mem_univ, ↓reduceIte]

/-- Action of `phaseSOnCtrl` on any bipartite state `Bool × κ`. -/
private theorem phaseSOnCtrl_mulVec {κ : Type*} [Fintype κ] [DecidableEq κ]
    (v : Bool × κ → ℂ) (b : Bool) (p : κ) :
    (phaseSOnCtrl *ᵥ v) (b, p) = (if b then Complex.I else 1) * v (b, p) := by
  simp only [phaseSOnCtrl, mulVec, dotProduct, kroneckerMap_apply, Matrix.diagonal_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  have hbool : ∀ a : Bool,
      (∑ q : κ, (if b = a then (if b then Complex.I else 1) else 0) *
        (if p = q then (1 : ℂ) else 0) * v (a, q)) =
        if a = b then (if b then Complex.I else 1) * v (b, p) else 0 := by
    intro a
    by_cases ha : a = b
    · subst ha
      simp only [↓reduceIte]
      have hpt : ∀ q : κ, (if a then Complex.I else 1) *
          (if p = q then (1 : ℂ) else 0) * v (a, q) =
          if q = p then (if a then Complex.I else 1) * v (a, p) else 0 := by
        intro q
        by_cases hq : q = p
        · subst hq; simp
        · simp [hq, Ne.symm hq]
      simp_rw [hpt]
      rw [Finset.sum_ite_eq' Finset.univ p]
      simp
    · simp [ha, Ne.symm ha]
  simp_rw [hbool]
  rw [Finset.sum_ite_eq' Finset.univ b]
  simp

/-- Final state of the real-part Hadamard test (`main.tex:281`):
`H_ctrl · ctrl1(U) · ctrl0(σ_x) · H_ctrl |0⟩|Φ⁺⟩`. -/
noncomputable def hadamardTestRealState {n : ℕ}
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x : PauliString n) :
    EuclideanSpace ℂ (Bool × ((Fin n → Bool) × (Fin n → Bool))) :=
  let Hc : Matrix (Bool × ((Fin n → Bool) × (Fin n → Bool)))
      (Bool × ((Fin n → Bool) × (Fin n → Bool))) ℂ :=
    Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ 1
  let ψ0 := prodState (ket false) (maxEntangled (Fin n → Bool))
  WithLp.toLp 2 ((Hc * ctrl1OnFirst U * ctrl0OnFirst (pauliStringMatrix x) * Hc) *ᵥ ψ0.ofLp)

/-- Final state of the imaginary-part Hadamard test (`main.tex:295-298`):
`H_ctrl · S_ctrl · ctrl1(U) · ctrl0(σ_x) · H_ctrl |0⟩|Φ⁺⟩`. -/
noncomputable def hadamardTestImagState {n : ℕ}
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x : PauliString n) :
    EuclideanSpace ℂ (Bool × ((Fin n → Bool) × (Fin n → Bool))) :=
  let Hc : Matrix (Bool × ((Fin n → Bool) × (Fin n → Bool)))
      (Bool × ((Fin n → Bool) × (Fin n → Bool))) ℂ :=
    Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ 1
  let ψ0 := prodState (ket false) (maxEntangled (Fin n → Bool))
  WithLp.toLp 2
    ((Hc * phaseSOnCtrl * ctrl1OnFirst U * ctrl0OnFirst (pauliStringMatrix x) * Hc) *ᵥ ψ0.ofLp)

/-- Shared intermediate state `ctrl1(U) · ctrl0(σ_x) · H_ctrl |0⟩|Φ⁺⟩` (`main.tex:277`). -/
private theorem hadamardTestMidState_apply {n : ℕ}
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x : PauliString n)
    (b : Bool) (p : (Fin n → Bool) × (Fin n → Bool)) :
    let Hc : Matrix (Bool × ((Fin n → Bool) × (Fin n → Bool)))
        (Bool × ((Fin n → Bool) × (Fin n → Bool))) ℂ :=
      Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ 1
    let ψ0 := prodState (ket false) (maxEntangled (Fin n → Bool))
    ((ctrl1OnFirst U * ctrl0OnFirst (pauliStringMatrix x) * Hc) *ᵥ ψ0.ofLp) (b, p) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        if b = false then (vecState (pauliStringMatrix x)).ofLp p else (vecState U).ofLp p := by
  intro Hc ψ0
  have h1 : ∀ a q, (Hc *ᵥ ψ0.ofLp) (a, q) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (maxEntangled (Fin n → Bool)).ofLp q := by
    intro a q
    rw [hadamardOnCtrl_mulVec]
    simp [ψ0, prodState_apply, ket_apply]
  have h2 : ∀ a q, (ctrl0OnFirst (pauliStringMatrix x) *ᵥ (Hc *ᵥ ψ0.ofLp)) (a, q) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        if a = false then (vecState (pauliStringMatrix x)).ofLp q
        else (maxEntangled (Fin n → Bool)).ofLp q := by
    intro a q
    rw [ctrl0OnFirst_mulVec]
    cases a
    · simp only [↓reduceIte, h1, vecState_ofLp_eq]
      have hsmul : (fun r => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (maxEntangled (Fin n → Bool)).ofLp r) =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (maxEntangled (Fin n → Bool)).ofLp := rfl
      rw [hsmul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    · simp only [Bool.true_eq_false, ↓reduceIte, h1]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ctrl1OnFirst_mulVec]
  cases b
  · simp [h2]
  · simp only [↓reduceIte, Bool.true_eq_false, h2, vecState_ofLp_eq]
    have hsmul : (fun r => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (maxEntangled (Fin n → Bool)).ofLp r) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (maxEntangled (Fin n → Bool)).ofLp := rfl
    rw [hsmul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

/-- Explicit amplitudes of the real-part Hadamard test state (`main.tex:281`):
`(1/2)|0⟩(|v(σ_x)⟩ + |v(U)⟩) + (1/2)|1⟩(|v(σ_x)⟩ - |v(U)⟩)`. -/
theorem hadamardTestRealState_apply {n : ℕ}
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x : PauliString n)
    (b : Bool) (p : (Fin n → Bool) × (Fin n → Bool)) :
    (hadamardTestRealState U x).ofLp (b, p) =
      (1 / 2 : ℂ) * ((vecState (pauliStringMatrix x)).ofLp p +
        (if b then (-1 : ℂ) else 1) * (vecState U).ofLp p) := by
  have hc2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    ring
  simp only [hadamardTestRealState, WithLp.ofLp_toLp]
  have hassoc : (Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ
      (1 : Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ)) *
      ctrl1OnFirst U * ctrl0OnFirst (pauliStringMatrix x) *
      (Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ
        (1 : Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ)) =
      (Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ
        (1 : Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ)) *
      (ctrl1OnFirst U * ctrl0OnFirst (pauliStringMatrix x) *
        (Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ
          (1 : Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ))) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, ← Matrix.mulVec_mulVec, hadamardOnCtrl_mulVec, hadamardTestMidState_apply,
    hadamardTestMidState_apply]
  simp only [↓reduceIte, Bool.true_eq_false]
  linear_combination ((vecState (pauliStringMatrix x)).ofLp p +
    (if b then (-1 : ℂ) else 1) * (vecState U).ofLp p) * hc2

/-- Explicit amplitudes of the imaginary-part Hadamard test state (`main.tex:295-298`):
`(1/2)|0⟩(|v(σ_x)⟩ + i|v(U)⟩) + (1/2)|1⟩(|v(σ_x)⟩ - i|v(U)⟩)`. -/
theorem hadamardTestImagState_apply {n : ℕ}
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x : PauliString n)
    (b : Bool) (p : (Fin n → Bool) × (Fin n → Bool)) :
    (hadamardTestImagState U x).ofLp (b, p) =
      (1 / 2 : ℂ) * ((vecState (pauliStringMatrix x)).ofLp p +
        (if b then (-Complex.I) else Complex.I) * (vecState U).ofLp p) := by
  have hc2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    ring
  simp only [hadamardTestImagState, WithLp.ofLp_toLp]
  have hassoc :
      (Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ
        (1 : Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ)) *
      phaseSOnCtrl * ctrl1OnFirst U * ctrl0OnFirst (pauliStringMatrix x) *
      (Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ
        (1 : Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ)) =
      (Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ
        (1 : Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ)) *
      (phaseSOnCtrl * (ctrl1OnFirst U * ctrl0OnFirst (pauliStringMatrix x) *
        (Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ
          (1 : Matrix ((Fin n → Bool) × (Fin n → Bool))
            ((Fin n → Bool) × (Fin n → Bool)) ℂ)))) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, ← Matrix.mulVec_mulVec, hadamardOnCtrl_mulVec, ← Matrix.mulVec_mulVec,
    phaseSOnCtrl_mulVec, phaseSOnCtrl_mulVec, hadamardTestMidState_apply,
    hadamardTestMidState_apply]
  cases b <;> simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, one_mul]
  · linear_combination ((vecState (pauliStringMatrix x)).ofLp p +
      Complex.I * (vecState U).ofLp p) * hc2
  · linear_combination ((vecState (pauliStringMatrix x)).ofLp p +
      (-Complex.I) * (vecState U).ofLp p) * hc2

/-- Exact probability of measuring the control qubit in state `b` in the real-part Hadamard test
(`main.tex:285-289`): `Pr[0] = 1/2 + Re(Û_x)/2`, `Pr[1] = 1/2 - Re(Û_x)/2`. -/
theorem norm_condState_hadamardTestRealState_sq {n : ℕ}
    {U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hU : U ∈ unitaryGroup (Fin n → Bool) ℂ)
    (x : PauliString n) (b : Bool) :
    ‖condState b (hadamardTestRealState U x)‖ ^ 2 =
      1 / 2 + (if b then (-1 : ℝ) else 1) * (pauliCoeff U x).re / 2 := by
  have heq : condState b (hadamardTestRealState U x) =
      (1 / 2 : ℂ) • (vecState (pauliStringMatrix x) +
        (if b then (-1 : ℂ) else 1) • vecState U) := by
    ext p
    cases b <;> simp [condState_apply, hadamardTestRealState_apply] <;> ring
  rw [heq, norm_smul, mul_pow]
  have hhalf : ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 := by norm_num
  rw [hhalf]
  have hv1 : ‖vecState (pauliStringMatrix x)‖ = 1 :=
    norm_vecState_of_unitary (pauliStringMatrix_mem_unitaryGroup x)
  have hv2 : ‖vecState U‖ = 1 := norm_vecState_of_unitary hU
  have hin : inner ℂ (vecState (pauliStringMatrix x)) (vecState U) = pauliCoeff U x :=
    inner_vecState_pauli x U
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, one_smul, one_mul]
    rw [norm_add_sq (𝕜 := ℂ), hv1, hv2, hin]
    change (1 / 4 : ℝ) * (1 ^ 2 + 2 * (pauliCoeff U x).re + 1 ^ 2) = _
    ring
  · simp only [↓reduceIte, neg_smul, one_smul, ← sub_eq_add_neg, neg_one_mul]
    rw [norm_sub_sq (𝕜 := ℂ), hv1, hv2, hin]
    change (1 / 4 : ℝ) * (1 ^ 2 - 2 * (pauliCoeff U x).re + 1 ^ 2) = _
    ring

/-- Exact probability of measuring the control qubit in state `b` in the imaginary-part Hadamard
test (`main.tex:300`): `Pr[0] = 1/2 - Im(Û_x)/2`, `Pr[1] = 1/2 + Im(Û_x)/2`. -/
theorem norm_condState_hadamardTestImagState_sq {n : ℕ}
    {U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hU : U ∈ unitaryGroup (Fin n → Bool) ℂ)
    (x : PauliString n) (b : Bool) :
    ‖condState b (hadamardTestImagState U x)‖ ^ 2 =
      1 / 2 + (if b then (1 : ℝ) else -1) * (pauliCoeff U x).im / 2 := by
  have heq : condState b (hadamardTestImagState U x) =
      (1 / 2 : ℂ) • (vecState (pauliStringMatrix x) +
        (if b then (-Complex.I) else Complex.I) • vecState U) := by
    ext p
    cases b <;> simp [condState_apply, hadamardTestImagState_apply] <;> ring
  rw [heq, norm_smul, mul_pow]
  have hhalf : ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 := by norm_num
  rw [hhalf]
  have hv1 : ‖vecState (pauliStringMatrix x)‖ = 1 :=
    norm_vecState_of_unitary (pauliStringMatrix_mem_unitaryGroup x)
  have hv2 : ‖vecState U‖ = 1 := norm_vecState_of_unitary hU
  have hin : inner ℂ (vecState (pauliStringMatrix x)) (vecState U) = pauliCoeff U x :=
    inner_vecState_pauli x U
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul]
    rw [norm_add_sq (𝕜 := ℂ), hv1, norm_smul, Complex.norm_I, one_mul, hv2, inner_smul_right, hin]
    change (1 / 4 : ℝ) * (1 ^ 2 + 2 * (Complex.I * pauliCoeff U x).re + 1 ^ 2) = _
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
    ring
  · simp only [↓reduceIte, neg_smul, ← sub_eq_add_neg, one_mul]
    rw [norm_sub_sq (𝕜 := ℂ), hv1, norm_smul, Complex.norm_I, one_mul, hv2, inner_smul_right, hin]
    change (1 / 4 : ℝ) * (1 ^ 2 - 2 * (Complex.I * pauliCoeff U x).re + 1 ^ 2) = _
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
    ring

/-- The real-part Hadamard test state has unit norm. -/
theorem norm_hadamardTestRealState {n : ℕ}
    {U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hU : U ∈ unitaryGroup (Fin n → Bool) ℂ)
    (x : PauliString n) : ‖hadamardTestRealState U x‖ = 1 := by
  have hsq : ‖hadamardTestRealState U x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_bool]
    have hsplit : ∀ b : Bool,
        (∑ p, ‖(hadamardTestRealState U x).ofLp (b, p)‖ ^ 2) =
          ‖condState b (hadamardTestRealState U x)‖ ^ 2 := by
      intro b
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun p _ => by simp [condState_apply]
    rw [hsplit true, hsplit false, norm_condState_hadamardTestRealState_sq hU x true,
      norm_condState_hadamardTestRealState_sq hU x false]
    simp
    ring
  nlinarith [norm_nonneg (hadamardTestRealState U x)]

/-- The imaginary-part Hadamard test state has unit norm. -/
theorem norm_hadamardTestImagState {n : ℕ}
    {U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hU : U ∈ unitaryGroup (Fin n → Bool) ℂ)
    (x : PauliString n) : ‖hadamardTestImagState U x‖ = 1 := by
  have hsq : ‖hadamardTestImagState U x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_bool]
    have hsplit : ∀ b : Bool,
        (∑ p, ‖(hadamardTestImagState U x).ofLp (b, p)‖ ^ 2) =
          ‖condState b (hadamardTestImagState U x)‖ ^ 2 := by
      intro b
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun p _ => by simp [condState_apply]
    rw [hsplit true, hsplit false, norm_condState_hadamardTestImagState_sq hU x true,
      norm_condState_hadamardTestImagState_sq hU x false]
    simp
    ring
  nlinarith [norm_nonneg (hadamardTestImagState U x)]

/-- Outcome distribution of measuring the control qubit in the real-part Hadamard test. -/
noncomputable def hadamardTestRealPMF {n : ℕ}
    {U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hU : U ∈ unitaryGroup (Fin n → Bool) ℂ)
    (x : PauliString n) : PMF Bool :=
  (Cslib.Quantum.measure (hadamardTestRealState U x) (norm_hadamardTestRealState hU x)).map
    Prod.fst

/-- Outcome distribution of measuring the control qubit in the imaginary-part Hadamard test. -/
noncomputable def hadamardTestImagPMF {n : ℕ}
    {U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hU : U ∈ unitaryGroup (Fin n → Bool) ℂ)
    (x : PauliString n) : PMF Bool :=
  (Cslib.Quantum.measure (hadamardTestImagState U x) (norm_hadamardTestImagState hU x)).map
    Prod.fst

/-- Exact control-qubit measurement probabilities in the real-part Hadamard test
(`main.tex:285`). -/
theorem hadamardTestRealPMF_toReal {n : ℕ}
    {U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hU : U ∈ unitaryGroup (Fin n → Bool) ℂ)
    (x : PauliString n) (b : Bool) :
    (hadamardTestRealPMF hU x b).toReal =
      1 / 2 + (if b then (-1 : ℝ) else 1) * (pauliCoeff U x).re / 2 := by
  rw [hadamardTestRealPMF, Cslib.Quantum.measure_map_fst_apply,
    ENNReal.toReal_ofReal (sq_nonneg _), norm_condState_hadamardTestRealState_sq hU x b]

/-- Exact control-qubit measurement probabilities in the imaginary-part Hadamard test
(`main.tex:300`). -/
theorem hadamardTestImagPMF_toReal {n : ℕ}
    {U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hU : U ∈ unitaryGroup (Fin n → Bool) ℂ)
    (x : PauliString n) (b : Bool) :
    (hadamardTestImagPMF hU x b).toReal =
      1 / 2 + (if b then (1 : ℝ) else -1) * (pauliCoeff U x).im / 2 := by
  rw [hadamardTestImagPMF, Cslib.Quantum.measure_map_fst_apply,
    ENNReal.toReal_ofReal (sq_nonneg _), norm_condState_hadamardTestImagState_sq hU x b]

/-- Classical estimator combining `m` real-part outcomes `r` and `m` imaginary-part outcomes `s`
(`N = 2m` total queries to controlled-`U`). -/
noncomputable def pauliCoeffEstimate {m : ℕ} (r s : Fin m → Bool) : ℂ :=
  ⟨(∑ j : Fin m, if r j then (-1 : ℝ) else 1) / (m : ℝ),
   (∑ j : Fin m, if s j then (1 : ℝ) else -1) / (m : ℝ)⟩

/-- Classical post-processing operation count for `pauliCoeffEstimate` (`O(m) = O(N)`). -/
def pauliCoeffPostProcessOps (m : ℕ) : ℕ := 2 * m + 2

/-- **Lemma 2** (`\label{lem:estimate-pauli-coeff-unitary}`, `main.tex:250-305`, repaired to
controlled-`U` query access; cf. Lemma 17 of Arunachalam et al. [2024]):
using `m` real-part and `m` imaginary-part Hadamard-test queries (`N = 2m` total controlled-`U`
queries) with `m ≥ 4 log(4 / δ) / ε²`, `pauliCoeffEstimate` satisfies `‖α_x - Û_x‖ ≤ ε` with
probability at least `1 - δ`, in classical post-processing time `2m + 2 = O(log(1/δ)/ε²)`. -/
theorem lemma_2_estimate_pauli_coeff_unitary {n : ℕ}
    {U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hU : U ∈ unitaryGroup (Fin n → Bool) ℂ)
    (x : PauliString n) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {m : ℕ}
    (hm : 4 * Real.log (4 / δ) / ε ^ 2 ≤ (m : ℝ)) :
    let π := pmfProd
      (Cslib.Probability.PMF.pi (fun _ : Fin m => hadamardTestRealPMF hU x))
      (Cslib.Probability.PMF.pi (fun _ : Fin m => hadamardTestImagPMF hU x))
    1 - δ ≤ (π.toOuterMeasure
      {rs | ‖pauliCoeffEstimate rs.1 rs.2 - pauliCoeff U x‖ ≤ ε}).toReal := by
  intro π
  let sRe : Bool → ℝ := fun b => if b then -1 else 1
  let sIm : Bool → ℝ := fun b => if b then 1 else -1
  have hmeanRe : ∑ a : Bool, (hadamardTestRealPMF hU x a).toReal * sRe a = (pauliCoeff U x).re := by
    rw [Fintype.sum_bool, hadamardTestRealPMF_toReal, hadamardTestRealPMF_toReal]
    simp only [sRe, ↓reduceIte, Bool.false_eq_true]
    ring
  have hmeanIm : ∑ a : Bool, (hadamardTestImagPMF hU x a).toReal * sIm a = (pauliCoeff U x).im := by
    rw [Fintype.sum_bool, hadamardTestImagPMF_toReal, hadamardTestImagPMF_toReal]
    simp only [sIm, ↓reduceIte, Bool.false_eq_true]
    ring
  let γ : ℝ := ε / Real.sqrt 2
  have hγ : 0 < γ := div_pos hε (Real.sqrt_pos.mpr (by norm_num))
  have hm' : 2 * Real.log (2 / (δ / 2)) / γ ^ 2 ≤ (m : ℝ) := by
    have heq : 2 * Real.log (2 / (δ / 2)) / γ ^ 2 = 4 * Real.log (4 / δ) / ε ^ 2 := by
      simp only [γ, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have h4 : (2 : ℝ) / (δ / 2) = 4 / δ := by field_simp [hδ.ne']; ring
      rw [h4]
      field_simp [hε.ne']
      ring
    linarith
  have htailRe := hoeffding_pm_one_tail (hadamardTestRealPMF hU x) sRe
    (fun a => by cases a <;> simp [sRe]) hγ (half_pos hδ) hm'
  have htailIm := hoeffding_pm_one_tail (hadamardTestImagPMF hU x) sIm
    (fun a => by cases a <;> simp [sIm]) hγ (half_pos hδ) hm'
  rw [hmeanRe] at htailRe
  rw [hmeanIm] at htailIm
  let badRe : Set ((Fin m → Bool) × (Fin m → Bool)) :=
    {rs | γ < |(∑ j, sRe (rs.1 j)) / (m : ℝ) - (pauliCoeff U x).re|}
  let badIm : Set ((Fin m → Bool) × (Fin m → Bool)) :=
    {rs | γ < |(∑ j, sIm (rs.2 j)) / (m : ℝ) - (pauliCoeff U x).im|}
  let good : Set ((Fin m → Bool) × (Fin m → Bool)) :=
    {rs | ‖pauliCoeffEstimate rs.1 rs.2 - pauliCoeff U x‖ ≤ ε}
  have hsub : goodᶜ ⊆ badRe ∪ badIm := by
    intro rs hrs
    simp only [Set.mem_compl_iff, good, Set.mem_ofPred_eq, not_le] at hrs
    by_contra hnot
    simp only [Set.mem_union, not_or, badRe, badIm, Set.mem_ofPred_eq, not_lt] at hnot
    rcases hnot with ⟨hre, him⟩
    have hnorm_sq : ‖pauliCoeffEstimate rs.1 rs.2 - pauliCoeff U x‖ ^ 2 ≤ ε ^ 2 := by
      have hre_sq : ((pauliCoeffEstimate rs.1 rs.2 - pauliCoeff U x).re) ^ 2 ≤ γ ^ 2 := by
        have h1 : |(pauliCoeffEstimate rs.1 rs.2 - pauliCoeff U x).re| ≤ γ := by
          simpa only [pauliCoeffEstimate, Complex.sub_re, sRe] using hre
        nlinarith [sq_abs (pauliCoeffEstimate rs.1 rs.2 - pauliCoeff U x).re, abs_nonneg
          (pauliCoeffEstimate rs.1 rs.2 - pauliCoeff U x).re]
      have him_sq : ((pauliCoeffEstimate rs.1 rs.2 - pauliCoeff U x).im) ^ 2 ≤ γ ^ 2 := by
        have h1 : |(pauliCoeffEstimate rs.1 rs.2 - pauliCoeff U x).im| ≤ γ := by
          simpa only [pauliCoeffEstimate, Complex.sub_im, sIm] using him
        nlinarith [sq_abs (pauliCoeffEstimate rs.1 rs.2 - pauliCoeff U x).im, abs_nonneg
          (pauliCoeffEstimate rs.1 rs.2 - pauliCoeff U x).im]
      have hcsq : ‖pauliCoeffEstimate rs.1 rs.2 - pauliCoeff U x‖ ^ 2 =
          (pauliCoeffEstimate rs.1 rs.2 - pauliCoeff U x).re ^ 2 +
            (pauliCoeffEstimate rs.1 rs.2 - pauliCoeff U x).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      have h2γ : γ ^ 2 + γ ^ 2 = ε ^ 2 := by
        simp only [γ, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      linarith
    nlinarith [norm_nonneg (pauliCoeffEstimate rs.1 rs.2 - pauliCoeff U x)]
  have hfst : (π.toOuterMeasure badRe).toReal ≤ δ / 2 := by
    have heq : π.toOuterMeasure badRe =
        (Cslib.Probability.PMF.pi (fun _ : Fin m => hadamardTestRealPMF hU x)).toOuterMeasure
          {r | γ < |(∑ j, sRe (r j)) / (m : ℝ) - (pauliCoeff U x).re|} := by
      dsimp only [π, badRe]
      exact pmfProd_toOuterMeasure_fst
        (Cslib.Probability.PMF.pi (fun _ : Fin m => hadamardTestRealPMF hU x))
        (Cslib.Probability.PMF.pi (fun _ : Fin m => hadamardTestImagPMF hU x))
        {r | γ < |(∑ j, sRe (r j)) / (m : ℝ) - (pauliCoeff U x).re|}
    rw [heq]
    exact htailRe
  have hsnd : (π.toOuterMeasure badIm).toReal ≤ δ / 2 := by
    have heq : π.toOuterMeasure badIm =
        (Cslib.Probability.PMF.pi (fun _ : Fin m => hadamardTestImagPMF hU x)).toOuterMeasure
          {s | γ < |(∑ j, sIm (s j)) / (m : ℝ) - (pauliCoeff U x).im|} := by
      dsimp only [π, badIm]
      exact pmfProd_toOuterMeasure_snd
        (Cslib.Probability.PMF.pi (fun _ : Fin m => hadamardTestRealPMF hU x))
        (Cslib.Probability.PMF.pi (fun _ : Fin m => hadamardTestImagPMF hU x))
        {s | γ < |(∑ j, sIm (s j)) / (m : ℝ) - (pauliCoeff U x).im|}
    rw [heq]
    exact htailIm
  have hbad_le : (π.toOuterMeasure goodᶜ).toReal ≤ δ := by
    have hmono := pmf_toOuterMeasure_toReal_mono π hsub
    have hunion := pmf_toOuterMeasure_union_toReal_le π badRe badIm
    linarith
  linarith [pmf_toOuterMeasure_compl_add π good]

/-! ### Case-1 Counterexamples for `main.tex:252, 260-261` (uncontrolled-`U` & ancilla-cSWAP) -/

/-- Final state of an arbitrary `N`-query quantum algorithm with uncontrolled query access to an
`n`-qubit unitary `U` (acting on `H ⊗ H_W` via `U ⊗ I_W`), interleaved with `U`-independent
unitaries `V 0, ..., V N`. -/
noncomputable def uncontrolledQueryState {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (N : ℕ) (V : Fin (N + 1) → Matrix ((Fin n → Bool) × W) ((Fin n → Bool) × W) ℂ)
    (ψ0 : EuclideanSpace ℂ ((Fin n → Bool) × W))
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    EuclideanSpace ℂ ((Fin n → Bool) × W) :=
  match N with
  | 0 => WithLp.toLp 2 (V 0 *ᵥ ψ0.ofLp)
  | k + 1 =>
    let prev := uncontrolledQueryState k (fun j => V j.castSucc) ψ0 U
    WithLp.toLp 2 ((V (Fin.last (k + 1)) * (U ⊗ₖ (1 : Matrix W W ℂ))) *ᵥ prev.ofLp)

/-- Global-phase scaling: replacing `U` by `-U` multiplies the `N`-query state by `(-1)^N`. -/
theorem uncontrolledQueryState_neg {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (N : ℕ) (V : Fin (N + 1) → Matrix ((Fin n → Bool) × W) ((Fin n → Bool) × W) ℂ)
    (ψ0 : EuclideanSpace ℂ ((Fin n → Bool) × W))
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    uncontrolledQueryState N V ψ0 (-U) = ((-1 : ℂ) ^ N) • uncontrolledQueryState N V ψ0 U := by
  induction N with
  | zero =>
    simp [uncontrolledQueryState]
  | succ k ih =>
    simp only [uncontrolledQueryState]
    rw [ih]
    ext p
    have hneg : (-U) ⊗ₖ (1 : Matrix W W ℂ) = -(U ⊗ₖ (1 : Matrix W W ℂ)) := by
      ext ⟨a, b⟩ ⟨c, d⟩
      simp
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hneg,
      Matrix.mul_neg, Matrix.neg_mulVec, Matrix.mulVec_smul, Pi.neg_apply, pow_succ]
    ring

/-- **Counterexample 1 for `main.tex:252` (global phase obstruction)**:
no quantum algorithm with only uncontrolled query access to `U` (without controlled-`U`) can
estimate `Û_{I^{⊗ n}}` to accuracy `ε < 1` with success probability `> 1 / 2`, because `U = I`
and `U = -I` produce identical measurement distributions while `Î_I = 1` and `(-I)^_I = -1`. -/
theorem uncontrolled_unitary_query_cannot_estimate_pauliCoeff {n : ℕ} {W : Type*}
    [Fintype W] [DecidableEq W] (N : ℕ)
    (V : Fin (N + 1) → Matrix ((Fin n → Bool) × W) ((Fin n → Bool) × W) ℂ)
    (ψ0 : EuclideanSpace ℂ ((Fin n → Bool) × W))
    (hnormI : ‖uncontrolledQueryState N V ψ0 1‖ = 1)
    (est : (Fin n → Bool) × W → ℂ)
    {ε δ : ℝ} (hε : ε < 1) (hδ : δ < 1 / 2) :
    have hnormNeg : ‖uncontrolledQueryState N V ψ0 (-1)‖ = 1 := by
      rw [uncontrolledQueryState_neg, norm_smul, norm_pow, norm_neg, norm_one, one_pow,
        one_mul, hnormI]
    ¬ (1 - δ ≤ ((Cslib.Quantum.measure (uncontrolledQueryState N V ψ0 1) hnormI).toOuterMeasure
          {o | ‖est o - pauliCoeff (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (pauliId n)‖ ≤
            ε}).toReal ∧
       1 - δ ≤ ((Cslib.Quantum.measure (uncontrolledQueryState N V ψ0 (-1)) hnormNeg).toOuterMeasure
          {o | ‖est o - pauliCoeff (-1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (pauliId n)‖ ≤
            ε}).toReal) := by
  intro hnormNeg ⟨h1, h2⟩
  have hpmf : Cslib.Quantum.measure (uncontrolledQueryState N V ψ0 (-1)) hnormNeg =
      Cslib.Quantum.measure (uncontrolledQueryState N V ψ0 1) hnormI := by
    ext o
    simp only [Cslib.Quantum.measure_apply, uncontrolledQueryState_neg, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [hpmf] at h2
  have hc1 : pauliCoeff (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (pauliId n) = 1 := by
    rw [← pauliStringMatrix_pauliId n, pauliCoeff_pauliStringMatrix]
    simp
  have hc2 : pauliCoeff (-1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (pauliId n) = -1 := by
    have hneg : (-1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = (-1 : ℂ) • 1 := by simp
    rw [hneg, pauliCoeff_smul, hc1, mul_one]
  rw [hc1] at h1
  rw [hc2] at h2
  let p := Cslib.Quantum.measure (uncontrolledQueryState N V ψ0 1) hnormI
  let s1 : Set ((Fin n → Bool) × W) := {o | ‖est o - 1‖ ≤ ε}
  let s2 : Set ((Fin n → Bool) × W) := {o | ‖est o - (-1)‖ ≤ ε}
  have hdisj : Disjoint s1 s2 := by
    rw [Set.disjoint_left]
    intro o ho1 ho2
    have htri : ‖(1 : ℂ) - (-1 : ℂ)‖ ≤ ‖est o - 1‖ + ‖est o - (-1)‖ := by
      have heq : (1 : ℂ) - (-1 : ℂ) = -(est o - 1) + (est o - (-1)) := by ring
      rw [heq]
      exact (norm_add_le _ _).trans (by rw [norm_neg])
    have htwo : ‖(1 : ℂ) - (-1 : ℂ)‖ = 2 := by norm_num
    change ‖est o - 1‖ ≤ ε at ho1
    change ‖est o - (-1)‖ ≤ ε at ho2
    linarith
  have hunion := Cslib.Probability.PMF.toOuterMeasure_union_of_disjoint p hdisj
  have hle1 : p.toOuterMeasure (s1 ∪ s2) ≤ 1 := Cslib.Probability.PMF.toOuterMeasure_le_one p _
  rw [hunion] at hle1
  have hs1 : p.toOuterMeasure s1 ≠ ⊤ := Cslib.Probability.PMF.toOuterMeasure_ne_top p s1
  have hs2 : p.toOuterMeasure s2 ≠ ⊤ := Cslib.Probability.PMF.toOuterMeasure_ne_top p s2
  have hsum_le : (p.toOuterMeasure s1).toReal + (p.toOuterMeasure s2).toReal ≤ 1 := by
    rw [← ENNReal.toReal_add hs1 hs2]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hle1).trans_eq ENNReal.toReal_one
  linarith

/-- Explicit state before discarding the ancilla in the ancilla-cSWAP circuit claimed at
`main.tex:260-261`: starting from `(1/√2)(|0⟩|ψ₀⟩ + |1⟩|ψ₁⟩) ⊗ |a⟩`, applying cSWAP (controlled
on `|1⟩`), `U` on the ancilla, and cSWAP again yields
`(1/√2)(|0⟩|ψ₀⟩(U|a⟩) + |1⟩(U|ψ₁⟩)|a⟩)`. -/
noncomputable def ancillaCSwapOutState {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℂ) (ψ0 ψ1 a : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ((Bool × ι) × ι) :=
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  WithLp.toLp 2 fun ⟨⟨ctrl, m⟩, anc⟩ =>
    if ctrl = false then c * ψ0.ofLp m * (U *ᵥ a.ofLp) anc
    else c * (U *ᵥ ψ1.ofLp) m * a.ofLp anc

/-- **Counterexample 2 for `main.tex:260-261` (ancilla-cSWAP decoherence)**:
after tracing out the ancilla register `|a⟩ = |0⟩` for `U = X`, `|ψ₀⟩ = |0⟩`, `|ψ₁⟩ = |0⟩`,
the off-diagonal coherence `⟨0, 0 | ρ_reduced | 1, 1⟩` vanishes (`0`, whereas true controlled-`X`
gives `1/2`), because `⟨0 | X | 0⟩ = 0`. -/
theorem ancilla_cswap_circuit_decoheres_pauliX :
    let ρ := partialTraceRight
      (pureState (ancillaCSwapOutState Cslib.Quantum.pauliX (ket false) (ket false) (ket false)))
    ρ (false, false) (true, true) = 0 := by
  intro ρ
  simp only [ρ, partialTraceRight_apply, pureState_apply, ancillaCSwapOutState,
    ↓reduceIte, Bool.true_eq_false, Cslib.Quantum.pauliX_mulVec, ket_apply, Fintype.sum_bool]
  simp

/-- Non-vacuity witness for Lemma 2 on a 2-qubit Pauli unitary (`n = 2`, `ε = 1/2`, `δ = 1/4`,
`m = 256`). -/
theorem lemma_2_nonvacuity_witness :
    let x : PauliString 2 := fun i => if i.1 = 0 then Pauli1.X else Pauli1.Z
    let hU : pauliStringMatrix x ∈ unitaryGroup (Fin 2 → Bool) ℂ :=
      pauliStringMatrix_mem_unitaryGroup x
    let π := pmfProd
      (Cslib.Probability.PMF.pi (fun _ : Fin 256 => hadamardTestRealPMF hU x))
      (Cslib.Probability.PMF.pi (fun _ : Fin 256 => hadamardTestImagPMF hU x))
    (3 / 4 : ℝ) ≤ (π.toOuterMeasure
      {rs | ‖pauliCoeffEstimate rs.1 rs.2 - pauliCoeff (pauliStringMatrix x) x‖ ≤
        (1 / 2 : ℝ)}).toReal := by
  intro x hU π
  have hlog : Real.log (4 / (1 / 4 : ℝ)) ≤ 15 := by
    have h1 : Real.log (4 / (1 / 4 : ℝ)) ≤ (4 / (1 / 4 : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hm : 4 * Real.log (4 / (1 / 4 : ℝ)) / (1 / 2 : ℝ) ^ 2 ≤ (256 : ℕ) := by
    calc
      4 * Real.log (4 / (1 / 4 : ℝ)) / (1 / 2 : ℝ) ^ 2 = 16 * Real.log (4 / (1 / 4 : ℝ)) := by ring
      _ ≤ 16 * 15 := by linarith
      _ ≤ (256 : ℕ) := by norm_num
  have h := lemma_2_estimate_pauli_coeff_unitary hU x (ε := 1 / 2) (δ := 1 / 4)
    (by norm_num) (by norm_num) hm
  simpa only [π, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] using h

end Papers.arxiv_2410_11957
