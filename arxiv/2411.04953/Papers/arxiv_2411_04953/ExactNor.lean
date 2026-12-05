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

public import Papers.arxiv_2411_04953.Gates
public import Papers.arxiv_2411_04953.Defs
public import Papers.arxiv_2411_04953.Parallel
public import Papers.arxiv_2411_04953.CatParity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase Gates, Exact `Parity_n`, and Exact `NOR_t` in `QNC^0_{wf}`

Unconditional exact constant-depth `QNC^0_{wf}` circuits for `Parity_n` and `NOR_t` (for all
`t : ℕ`), building block for exact symmetric Boolean functions in `QNC^0_{wf}` (Høyer–Špalek
2005; Takahashi–Tani 2016; `main.tex:122, 453-456, 542`).

## Main definitions

* `phaseGate1`, `cphaseGate`, `parallelPhase`, `parallelHadamard`: diagonal phase and Hadamard
  layers.
* `parityCircuit`: exact zero-ancilla depth-1 `Parity_n` circuit over `qncWfGates`.
* `norAnc`, `norCircuit`: exact depth-6, size-`O(2^t)` `NOR_t` circuit over `qncWfGates`.

## Main results

* `matrix_parityCircuit`, `eval_parityCircuit_ket`: exact specification of `parityCircuit`.
* `depth_norCircuit_le`, `size_norCircuit`, `isOver_norCircuit`, `exactImplements_norCircuit`:
  exact specification of `norCircuit`.
-/

public section

namespace Papers.arxiv_2411_04953

open Cslib.Quantum Matrix

/-! ### Phase Gates, Parallel Diagonal Layers, and Exact `Parity_n` -/

/-- Single-qubit phase gate `R_θ = diag(1, e^{iθ})`. -/
noncomputable def phaseGate1 (θ : ℝ) : Gate 1 :=
  ⟨Matrix.diagonal (fun x : Fin 1 → Bool => if x 0 then Complex.exp ((θ : ℂ) * Complex.I) else 1),
    by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
        diagonal_mul_diagonal]
      ext y x
      simp only [diagonal_apply, Matrix.one_apply]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, Pi.star_apply]
        cases hy : y 0
        · simp
        · simp only [↓reduceIte, RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
            Complex.conj_I, ← Complex.exp_add]
          ring_nf
          simp
      · simp [hyx]⟩

theorem phaseGate1_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (phaseGate1 θ : Matrix _ _ ℂ) y x =
      if y = x then (if x 0 then Complex.exp ((θ : ℂ) * Complex.I) else 1) else 0 := by
  change Matrix.diagonal _ y x = _
  by_cases h : y = x
  · subst h; simp
  · simp [h]

/-- Controlled phase gate `diag(1, 1, 1, e^{iθ})` on 2 qubits. -/
noncomputable def cphaseGate (θ : ℝ) : Gate 2 :=
  Gate.controlled (phaseGate1 θ)

theorem cphaseGate_apply (θ : ℝ) (y x : Fin 2 → Bool) :
    (cphaseGate θ : Matrix _ _ ℂ) y x =
      if y = x then (if x 0 && x 1 then Complex.exp ((θ : ℂ) * Complex.I) else 1) else 0 := by
  rw [cphaseGate, Gate.controlled_apply, phaseGate1_apply]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte]
    cases hy0 : y 0 <;> cases hy1 : y 1 <;> simp
  · rw [ite_eq_right hyx]
    by_cases h0 : y 0 = x 0
    · rw [ite_eq_left h0]
      have h1 : y 1 ≠ x 1 := fun h => hyx (funext fun i => by fin_cases i <;> assumption)
      have hne : (fun _ : Fin 1 => y 1) ≠ (fun _ : Fin 1 => x 1) := fun h => h1 (congrFun h 0)
      cases hx0 : x 0
      · simp [h1]
      · simp [hne]
    · rw [ite_eq_right h0]

theorem cphaseGate_mem_qncGates (θ : ℝ) : (⟨2, cphaseGate θ⟩ : Σ k, Gate k) ∈ qncGates :=
  mem_qncGates_iff.mpr (Or.inr rfl)

private theorem placed_phaseGate1_matrix {N : ℕ} (θ : ℝ) (q : Fin N) (y x : Fin N → Bool) :
    ((⟨1, phaseGate1 θ, ⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩⟩ : PlacedGate N).matrix :
        Matrix _ _ ℂ) y x =
      if y = x then (if x q then Complex.exp ((θ : ℂ) * Complex.I) else 1) else 0 := by
  let e : Fin 1 ↪ Fin N := ⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩
  have he (i : Fin 1) : e i = q := rfl
  change ((⟨1, phaseGate1 θ, e⟩ : PlacedGate N).matrix : Matrix _ _ ℂ) y x = _
  rw [PlacedGate.matrix_apply, phaseGate1_apply]
  by_cases hyx : y = x
  · subst hyx
    have h1 : ∀ j, (¬∃ i : Fin 1, e i = j) → y j = y j := fun _ _ => rfl
    rw [ite_eq_left h1, ite_eq_left rfl, ite_eq_left rfl]
    simp [he]
  · rw [ite_eq_right hyx]
    by_cases hA : ∀ j, (¬∃ i : Fin 1, e i = j) → y j = x j
    · rw [ite_eq_left hA]
      have hne : y ∘ e ≠ x ∘ e := fun h => hyx (funext fun j => by
        by_cases hj : j = q
        · subst hj; simpa [he] using congrFun h 0
        · exact hA j fun ⟨i, hi⟩ => hj ((he i).symm.trans hi).symm)
      rw [ite_eq_right hne]
    · rw [ite_eq_right hA]

/-- Apply single-qubit phase gates `R_{θ i}` on distinct wires `e i` (`i : Fin k`). -/
noncomputable def parallelPhase {k N : ℕ} (e : Fin k ↪ Fin N) (θ : Fin k → ℝ) :
    LayeredCircuit N :=
  LayeredCircuit.ofSingles
    ((List.finRange k).map fun i =>
      ⟨1, phaseGate1 (θ i), ⟨fun _ => e i, fun a b _ => Subsingleton.elim a b⟩⟩)
    (fun g hg => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; rfl)

@[simp]
theorem depth_parallelPhase {k N : ℕ} (e : Fin k ↪ Fin N) (θ : Fin k → ℝ) :
    (parallelPhase e θ).depth = 0 := by
  simp [parallelPhase]

@[simp]
theorem size_parallelPhase {k N : ℕ} (e : Fin k ↪ Fin N) (θ : Fin k → ℝ) :
    (parallelPhase e θ).size = 0 := by
  simp [parallelPhase]

theorem isOver_parallelPhase {k N : ℕ} (B : Set (Σ m, Gate m)) (e : Fin k ↪ Fin N)
    (θ : Fin k → ℝ) : (parallelPhase e θ).IsOver B :=
  LayeredCircuit.isOver_ofSingles B _ _

private theorem eval_phase_list_ket {k N : ℕ} (e : Fin k ↪ Fin N) (θ : Fin k → ℝ)
    (ls : List (Fin k)) (z : Fin N → Bool) :
    Circuit.eval (ls.map fun i =>
        (⟨1, phaseGate1 (θ i), ⟨fun _ => e i, fun a b _ => Subsingleton.elim a b⟩⟩ : PlacedGate N))
        (ket z) =
      (ls.map fun i => if z (e i) then Complex.exp ((θ i : ℂ) * Complex.I) else 1).prod •
        ket z := by
  induction ls with
  | nil => simp
  | cons i rest ih =>
    simp only [List.map_cons, Circuit.eval_cons, List.prod_cons]
    have h1 : PlacedGate.eval
        (⟨1, phaseGate1 (θ i), ⟨fun _ => e i, fun a b _ => Subsingleton.elim a b⟩⟩ : PlacedGate N)
        (ket z) =
        (if z (e i) then Complex.exp ((θ i : ℂ) * Complex.I) else 1) • ket z := by
      ext y
      rw [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul, ket_apply]
      rw [Finset.sum_eq_single z]
      · simp [placed_phaseGate1_matrix, ket_apply]
      · intro w _ hw; rw [ket_apply, ite_eq_right hw, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, map_smul, ih, smul_smul, mul_comm]

theorem eval_parallelPhase_ket {k N : ℕ} (e : Fin k ↪ Fin N) (θ : Fin k → ℝ) (z : Fin N → Bool) :
    (parallelPhase e θ).eval (ket z) =
      (∏ i : Fin k, (if z (e i) then Complex.exp ((θ i : ℂ) * Complex.I) else 1)) • ket z := by
  rw [LayeredCircuit.eval_eq, parallelPhase, LayeredCircuit.toCircuit_ofSingles,
    eval_phase_list_ket, ← List.prod_toFinset _ (List.nodup_finRange k)]
  have htf : (List.finRange k).toFinset = Finset.univ := by ext i; simp
  rw [htf]

/-- Apply `H` on every wire `e i` (`i : Fin k`) in depth 0, size 0. -/
noncomputable def parallelHadamard {k N : ℕ} (e : Fin k ↪ Fin N) : LayeredCircuit N :=
  (hadamardAll k).mapWires e

@[simp]
theorem depth_parallelHadamard {k N : ℕ} (e : Fin k ↪ Fin N) :
    (parallelHadamard e).depth = 0 := by
  simp [parallelHadamard]

@[simp]
theorem size_parallelHadamard {k N : ℕ} (e : Fin k ↪ Fin N) :
    (parallelHadamard e).size = 0 := by
  simp [parallelHadamard]

theorem isOver_parallelHadamard {k N : ℕ} (B : Set (Σ m, Gate m)) (e : Fin k ↪ Fin N) :
    (parallelHadamard e).IsOver B :=
  LayeredCircuit.isOver_mapWires e (isOver_hadamardAll B k)

theorem eval_parallelHadamard_ket {k N : ℕ} (e : Fin k ↪ Fin N) (z : Fin N → Bool) :
    (parallelHadamard e).eval (ket z) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k •
        ∑ u : Fin k → Bool,
          (∏ i : Fin k, (if u i && z (e i) then (-1 : ℂ) else 1)) • ket (glue e u z) := by
  have hz : ket z = embedState e z (ket (z ∘ e)) := by
    rw [embedState_ket]; congr 1; exact (glue_comp_of_agreeOff fun _ _ => rfl).symm
  rw [parallelHadamard, hz, LayeredCircuit.eval_mapWires_embedState]
  have hH : (hadamardAll k).eval (ket (z ∘ e)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k •
        ∑ u : Fin k → Bool,
          (∏ i : Fin k, (if u i && z (e i) then (-1 : ℂ) else 1)) • ket u := by
    ext y
    rw [LayeredCircuit.eval_ket_apply, matrix_hadamardAll, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
    congr 1
    rw [Finset.sum_eq_single y]
    · simp [ket_apply]
    · intro u _ hu; simp [ket_apply, Ne.symm hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hH, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ => by rw [map_smul, embedState_ket]

theorem matrix_singleGate_refl {k : ℕ} (U : Gate k) :
    (LayeredCircuit.singleGate ⟨k, U, Function.Embedding.refl _⟩).matrix = U := by
  rw [LayeredCircuit.matrix_singleGate]
  apply Subtype.ext; ext y x
  rw [PlacedGate.matrix_apply]
  dsimp only [Function.Embedding.refl_apply]
  rw [ite_eq_left (fun j hj => absurd ⟨j, rfl⟩ hj)]
  rfl

theorem eval_singleGate_eq_mapWires_refl {k N : ℕ} (U : Gate k) (e : Fin k ↪ Fin N)
    (ψ : Qubits N) :
    (LayeredCircuit.singleGate ⟨k, U, e⟩).eval ψ =
      ((LayeredCircuit.singleGate ⟨k, U, Function.Embedding.refl _⟩).mapWires e).eval ψ := by
  rw [LayeredCircuit.eval_eq_unitaryEquiv, LayeredCircuit.eval_eq_unitaryEquiv]
  congr 1; congr 1
  apply Subtype.ext; ext y x
  rw [LayeredCircuit.matrix_singleGate, PlacedGate.matrix_apply,
    LayeredCircuit.matrix_mapWires, matrix_singleGate_refl]
  dsimp only
  refine if_congr ?_ rfl rfl
  exact ⟨fun h j hj => h j fun ⟨i, hi⟩ => hj i hi,
    fun h j hj => h j fun i hi => hj ⟨i, hi⟩⟩

/-- Exact zero-ancilla depth-1, size-1 `Parity_n` circuit over `qncWfGates`. -/
noncomputable def parityCircuit (n : ℕ) : LayeredCircuit (n + 1) :=
  ((hadamardAll (n + 1)).append
    (LayeredCircuit.singleGate ⟨n + 1, fanoutGate n, Function.Embedding.refl _⟩)).append
    (hadamardAll (n + 1))

@[simp]
theorem depth_parityCircuit (n : ℕ) : (parityCircuit n).depth = 1 := by
  simp [parityCircuit]

@[simp]
theorem size_parityCircuit (n : ℕ) : (parityCircuit n).size = 1 := by
  simp [parityCircuit]

theorem isOver_parityCircuit (n : ℕ) : (parityCircuit n).IsOver qncWfGates :=
  LayeredCircuit.isOver_append
    (LayeredCircuit.isOver_append (isOver_hadamardAll _ _)
      (LayeredCircuit.isOver_singleGate (fanoutGate_mem_qncWfGates n)))
    (isOver_hadamardAll _ _)

theorem matrix_parityCircuit (n : ℕ) : (parityCircuit n).matrix = parityGate n := by
  rw [parityCircuit, LayeredCircuit.matrix_append, LayeredCircuit.matrix_append,
    matrix_singleGate_refl, ← mul_assoc]
  exact hadamard_conj_fanout_eq_parity n

theorem eval_parityCircuit_ket (n : ℕ) (b : Bool) (x : Fin n → Bool) :
    (parityCircuit n).eval (ket (consBit b x)) =
      ket (consBit (b ^^ decide (hammingWeight x % 2 = 1)) x) := by
  rw [LayeredCircuit.eval_eq_unitaryEquiv, matrix_parityCircuit]
  exact eval_parityGate_ket n b x

/-! ### Exact `NOR_t` in `QNC^0_{wf}` (Depth 6, Size `2t + 2^{t+1} + 2`) -/

/-- Number of ancilla qubits used by the exact depth-6 `NOR_t` circuit over `QNC^0_{wf}`. -/
def norAnc (t : ℕ) : ℕ :=
  2 ^ t + t * 2 ^ t

theorem norAnc_eq (t : ℕ) : norAnc t = 2 ^ t + t * 2 ^ t := by
  simp [norAnc]

private def norZEmb (t : ℕ) : Fin t ↪ Fin ((t + 1) + norAnc t) :=
  ⟨fun i => ⟨i.1 + 1, by omega⟩, fun i j h => Fin.ext (by
    have hv := congrArg Fin.val h; dsimp only at hv; omega)⟩

private theorem norZEmb_val (t : ℕ) (i : Fin t) : (norZEmb t i).1 = i.1 + 1 := rfl

private def norUEmb (t : ℕ) : Fin (2 ^ t) ↪ Fin ((t + 1) + norAnc t) :=
  ⟨fun a => ⟨t + 1 + a.1, by dsimp [norAnc]; omega⟩, fun a b h => Fin.ext (by
    have hv := congrArg Fin.val h; dsimp only at hv; omega)⟩

private theorem norUEmb_val (t : ℕ) (a : Fin (2 ^ t)) : (norUEmb t a).1 = t + 1 + a.1 := rfl

private def norZCEmb (t : ℕ) (i : Fin t) (a : Fin (2 ^ t)) : Fin ((t + 1) + norAnc t) :=
  ⟨t + 1 + 2 ^ t + i.1 * 2 ^ t + a.1, by
    dsimp [norAnc]
    have hmul : (i.1 + 1) * 2 ^ t ≤ t * 2 ^ t := Nat.mul_le_mul_right _ i.isLt
    nlinarith [a.isLt]⟩

private theorem norZCEmb_val (t : ℕ) (i : Fin t) (a : Fin (2 ^ t)) :
    (norZCEmb t i a).1 = t + 1 + 2 ^ t + i.1 * 2 ^ t + a.1 := rfl

private theorem norZCEmb_inj (t : ℕ) {i₁ i₂ : Fin t} {a₁ a₂ : Fin (2 ^ t)}
    (h : norZCEmb t i₁ a₁ = norZCEmb t i₂ a₂) : i₁ = i₂ ∧ a₁ = a₂ := by
  have hv := congrArg Fin.val h
  rw [norZCEmb_val, norZCEmb_val] at hv
  have h1 : i₁.1 * 2 ^ t + a₁.1 = i₂.1 * 2 ^ t + a₂.1 := by omega
  have hi : i₁.1 = i₂.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (i₁.1 + 1) * 2 ^ t ≤ i₂.1 * 2 ^ t := Nat.mul_le_mul_right _ hlt
      nlinarith [a₁.isLt, a₂.isLt]
    · have : (i₂.1 + 1) * 2 ^ t ≤ i₁.1 * 2 ^ t := Nat.mul_le_mul_right _ hgt
      nlinarith [a₁.isLt, a₂.isLt]
  rw [hi] at h1
  exact ⟨Fin.ext hi, Fin.ext (by omega)⟩

private noncomputable def norMask (t : ℕ) : Fin (2 ^ t) ≃ (Fin t → Bool) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

private noncomputable def norMaskList (t : ℕ) (a : Fin (2 ^ t)) : List (Fin t) :=
  (List.finRange t).filter fun i => norMask t a i

private theorem norMaskList_nodup (t : ℕ) (a : Fin (2 ^ t)) : (norMaskList t a).Nodup :=
  (List.nodup_finRange t).filter _

private theorem mem_norMaskList_iff (t : ℕ) (a : Fin (2 ^ t)) (i : Fin t) :
    i ∈ norMaskList t a ↔ norMask t a i = true := by
  simp [norMaskList]

private def norFanZEmb (t : ℕ) (i : Fin t) : Fin (2 ^ t + 1) ↪ Fin ((t + 1) + norAnc t) :=
  ⟨fun k => if hk : k.1 = 0 then norZEmb t i else norZCEmb t i ⟨k.1 - 1, by omega⟩,
    fun k₁ k₂ h => by
      dsimp only at h
      by_cases h1 : k₁.1 = 0 <;> by_cases h2 : k₂.1 = 0
      · exact Fin.ext (by omega)
      · rw [dite_eq_left h1, dite_eq_right h2] at h
        have hv := congrArg Fin.val h; rw [norZEmb_val, norZCEmb_val] at hv; omega
      · rw [dite_eq_right h1, dite_eq_left h2] at h
        have hv := congrArg Fin.val h; rw [norZEmb_val, norZCEmb_val] at hv; omega
      · rw [dite_eq_right h1, dite_eq_right h2] at h
        have ha := (norZCEmb_inj t h).2
        have hv := congrArg Fin.val ha; dsimp only at hv; exact Fin.ext (by omega)⟩

private theorem norFanZEmb_apply (t : ℕ) (i : Fin t) (k : Fin (2 ^ t + 1)) :
    norFanZEmb t i k =
      if hk : k.1 = 0 then norZEmb t i else norZCEmb t i ⟨k.1 - 1, by omega⟩ := rfl

private noncomputable def norFanZ (t : ℕ) : LayeredCircuit ((t + 1) + norAnc t) :=
  LayeredCircuit.parallelCopies
    (LayeredCircuit.singleGate ⟨2 ^ t + 1, fanoutGate (2 ^ t), Function.Embedding.refl _⟩)
    ((List.finRange t).map (norFanZEmb t))
    ((List.nodup_iff_pairwise_ne.mp (List.nodup_finRange t)).map _ fun {i j} hij a b h => by
      rw [norFanZEmb_apply, norFanZEmb_apply] at h
      by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
      · rw [dite_eq_left ha, dite_eq_left hb] at h; exact hij ((norZEmb t).injective h)
      · rw [dite_eq_left ha, dite_eq_right hb] at h
        have hv := congrArg Fin.val h; rw [norZEmb_val, norZCEmb_val] at hv; omega
      · rw [dite_eq_right ha, dite_eq_left hb] at h
        have hv := congrArg Fin.val h; rw [norZEmb_val, norZCEmb_val] at hv; omega
      · rw [dite_eq_right ha, dite_eq_right hb] at h
        exact hij (norZCEmb_inj t h).1)

private noncomputable def norParUEmb (t : ℕ) (a : Fin (2 ^ t)) :
    Fin ((norMaskList t a).length + 1) ↪ Fin ((t + 1) + norAnc t) :=
  ⟨fun k => if hk : k.1 = 0 then norUEmb t a
      else norZCEmb t ((norMaskList t a)[k.1 - 1]'(by omega)) a,
    fun k₁ k₂ h => by
      dsimp only at h
      by_cases h1 : k₁.1 = 0 <;> by_cases h2 : k₂.1 = 0
      · exact Fin.ext (by omega)
      · rw [dite_eq_left h1, dite_eq_right h2] at h
        have hv := congrArg Fin.val h; rw [norUEmb_val, norZCEmb_val] at hv; omega
      · rw [dite_eq_right h1, dite_eq_left h2] at h
        have hv := congrArg Fin.val h; rw [norUEmb_val, norZCEmb_val] at hv; omega
      · rw [dite_eq_right h1, dite_eq_right h2] at h
        have hi := (norZCEmb_inj t h).1
        have hidx := (List.Nodup.getElem_inj_iff (norMaskList_nodup t a)).mp hi
        exact Fin.ext (by omega)⟩

private theorem norParUEmb_apply (t : ℕ) (a : Fin (2 ^ t))
    (k : Fin ((norMaskList t a).length + 1)) :
    norParUEmb t a k =
      if hk : k.1 = 0 then norUEmb t a
      else norZCEmb t ((norMaskList t a)[k.1 - 1]'(by omega)) a := rfl

private noncomputable def norParU (t : ℕ) : LayeredCircuit ((t + 1) + norAnc t) :=
  LayeredCircuit.parallelList
    ((List.finRange (2 ^ t)).map fun a =>
      ((parityCircuit (norMaskList t a).length).mapWires (norParUEmb t a),
        Finset.univ.map (norParUEmb t a)))
    (fun p hp => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
      exact LayeredCircuit.supportedOn_mapWires (norParUEmb t a) _)
    ((List.nodup_iff_pairwise_ne.mp (List.nodup_finRange (2 ^ t))).map _ fun {a b} hab => by
      rw [Finset.disjoint_left]
      intro q hqa hqb
      obtain ⟨k₁, _, rfl⟩ := Finset.mem_map.mp hqa
      obtain ⟨k₂, _, h⟩ := Finset.mem_map.mp hqb
      have h' := h.symm
      rw [norParUEmb_apply, norParUEmb_apply] at h'
      by_cases h1 : k₁.1 = 0 <;> by_cases h2 : k₂.1 = 0
      · rw [dite_eq_left h1, dite_eq_left h2] at h'; exact hab ((norUEmb t).injective h')
      · rw [dite_eq_left h1, dite_eq_right h2] at h'
        have hv := congrArg Fin.val h'; rw [norUEmb_val, norZCEmb_val] at hv; omega
      · rw [dite_eq_right h1, dite_eq_left h2] at h'
        have hv := congrArg Fin.val h'; rw [norUEmb_val, norZCEmb_val] at hv; omega
      · rw [dite_eq_right h1, dite_eq_right h2] at h'
        exact hab (norZCEmb_inj t h').2)

private def norFanCEmb (t : ℕ) : Fin (2 ^ t + 1) ↪ Fin ((t + 1) + norAnc t) :=
  ⟨fun k => if hk : k.1 = 0 then ⟨0, by omega⟩ else norUEmb t ⟨k.1 - 1, by omega⟩,
    fun k₁ k₂ h => by
      dsimp only at h
      by_cases h1 : k₁.1 = 0 <;> by_cases h2 : k₂.1 = 0
      · exact Fin.ext (by omega)
      · rw [dite_eq_left h1, dite_eq_right h2] at h
        have hv := congrArg Fin.val h; rw [norUEmb_val] at hv; dsimp only at hv; omega
      · rw [dite_eq_right h1, dite_eq_left h2] at h
        have hv := congrArg Fin.val h; rw [norUEmb_val] at hv; dsimp only at hv; omega
      · rw [dite_eq_right h1, dite_eq_right h2] at h
        have hv := congrArg Fin.val ((norUEmb t).injective h); dsimp only at hv
        exact Fin.ext (by omega)⟩

private theorem norFanCEmb_apply (t : ℕ) (k : Fin (2 ^ t + 1)) :
    norFanCEmb t k =
      if hk : k.1 = 0 then ⟨0, by omega⟩ else norUEmb t ⟨k.1 - 1, by omega⟩ := rfl

private noncomputable def norFanC (t : ℕ) : LayeredCircuit ((t + 1) + norAnc t) :=
  LayeredCircuit.singleGate ⟨2 ^ t + 1, fanoutGate (2 ^ t), norFanCEmb t⟩

/-- Exact `NOR_t` circuit over `qncWfGates` (depth `≤ 6`, size `2 * t + 2 * 2^t + 2`,
ancillas `2^t + t * 2^t`) for all `t : ℕ`. -/
noncomputable def norCircuit (t : ℕ) : LayeredCircuit ((t + 1) + norAnc t) :=
  let H0 := LayeredCircuit.singleQubitGate (n := (t + 1) + norAnc t) Gate.hadamard ⟨0, by omega⟩
  let phM := parallelPhase (norUEmb t) (fun _ => -Real.pi / (2 ^ t : ℝ))
  let phP := parallelPhase (norUEmb t) (fun _ => Real.pi / (2 ^ t : ℝ))
  LayeredCircuit.seq
    [H0, norFanZ t, norParU t, phM, norFanC t, phP, norFanC t, norParU t, norFanZ t, H0]

theorem depth_norCircuit_le (t : ℕ) : (norCircuit t).depth ≤ 6 := by
  have hZ : (norFanZ t).depth ≤ 1 :=
    (LayeredCircuit.depth_parallelCopies_le _ _ _).trans (by simp)
  have hU : (norParU t).depth ≤ 1 :=
    LayeredCircuit.depth_parallelList_le _ _ _ fun p hp => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
      simp
  simp only [norCircuit, LayeredCircuit.depth_seq, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, LayeredCircuit.depth_singleQubitGate, zero_add, depth_parallelPhase,
    norFanC, LayeredCircuit.depth_singleGate]
  omega

theorem size_norCircuit (t : ℕ) : (norCircuit t).size = 2 * t + 2 * 2 ^ t + 2 := by
  have hZ : (norFanZ t).size = t := by
    rw [norFanZ, LayeredCircuit.size_parallelCopies, List.length_map, List.length_finRange,
      LayeredCircuit.size_singleGate, mul_one]
  have hU : (norParU t).size = 2 ^ t := by
    rw [norParU, LayeredCircuit.size_parallelList, List.map_map]
    have hmap : ((List.finRange (2 ^ t)).map ((fun p : LayeredCircuit _ × Finset _ => p.1.size) ∘
        fun a => ((parityCircuit (norMaskList t a).length).mapWires (norParUEmb t a),
          Finset.univ.map (norParUEmb t a)))) =
        List.replicate (2 ^ t) 1 := by
      rw [List.eq_replicate_iff]
      refine ⟨by simp, fun d hd => ?_⟩
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hd
      simp
    rw [hmap, List.sum_replicate, smul_eq_mul, mul_one]
  simp only [norCircuit, LayeredCircuit.size_seq, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, LayeredCircuit.size_singleQubitGate, zero_add, size_parallelPhase,
    norFanC, LayeredCircuit.size_singleGate, hZ, hU]
  ring

theorem isOver_norCircuit (t : ℕ) : (norCircuit t).IsOver qncWfGates := by
  refine LayeredCircuit.isOver_seq fun E hE => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
  have hZ : (norFanZ t).IsOver qncWfGates :=
    LayeredCircuit.isOver_parallelCopies
      (LayeredCircuit.isOver_singleGate (fanoutGate_mem_qncWfGates _)) _ _
  have hU : (norParU t).IsOver qncWfGates :=
    LayeredCircuit.isOver_parallelList _ _ _ fun p hp => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
      exact LayeredCircuit.isOver_mapWires _ (isOver_parityCircuit _)
  have hC : (norFanC t).IsOver qncWfGates :=
    LayeredCircuit.isOver_singleGate (fanoutGate_mem_qncWfGates _)
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact LayeredCircuit.isOver_singleQubitGate _ _ _
  · exact hZ
  · exact hU
  · exact isOver_parallelPhase _ _ _
  · exact hC
  · exact isOver_parallelPhase _ _ _
  · exact hC
  · exact hU
  · exact hZ
  · exact LayeredCircuit.isOver_singleQubitGate _ _ _

private theorem eval_norFanZ_ket (t : ℕ) (w : Fin ((t + 1) + norAnc t) → Bool) :
    (norFanZ t).eval (ket w) =
      ket (fun q =>
        if hq : ∃ (i : Fin t) (a : Fin (2 ^ t)), norZCEmb t i a = q then
          w q ^^ w (norZEmb t hq.choose)
        else w q) := by
  classical
  let w' : Fin ((t + 1) + norAnc t) → Bool := fun q =>
    if hq : ∃ (i : Fin t) (a : Fin (2 ^ t)), norZCEmb t i a = q then
      w q ^^ w (norZEmb t hq.choose)
    else w q
  ext y
  rw [norFanZ, LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_parallelCopies,
    matrix_singleGate_refl, ket_apply]
  have hspec : (if ∀ j, (∀ e ∈ (List.finRange t).map (norFanZEmb t), ∀ k, e k ≠ j) → y j = w j
      then (((List.finRange t).map (norFanZEmb t)).map
        fun e : Fin (2 ^ t + 1) ↪ Fin ((t + 1) + norAnc t) =>
          (fanoutGate (2 ^ t) : Matrix _ _ ℂ) (y ∘ e) (w ∘ e)).prod else 0) =
      if y = w' then 1 else 0 := by
    by_cases hyw : y = w'
    · subst hyw
      have hoff : ∀ j, (∀ e ∈ (List.finRange t).map (norFanZEmb t), ∀ k, e k ≠ j) → w' j = w j := by
        intro j hj
        have hnot : ¬∃ (i : Fin t) (a : Fin (2 ^ t)), norZCEmb t i a = j := by
          rintro ⟨i, a, rfl⟩
          have ha := a.isLt
          exact hj (norFanZEmb t i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
            ⟨a.1 + 1, by omega⟩
            (by rw [norFanZEmb_apply, dite_eq_right (by omega : a.1 + 1 ≠ 0)]; rfl)
        exact dite_eq_right hnot
      rw [ite_eq_left hoff, ite_eq_left rfl, List.map_map]
      refine List.prod_eq_one fun c hc => ?_
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
      dsimp only [Function.comp_apply]
      rw [fanoutGate_apply]
      refine ite_eq_left (funext fun k => ?_)
      simp only [Function.comp_apply]
      by_cases hk0 : k = 0
      · subst hk0
        rw [ite_eq_left rfl, norFanZEmb_apply, dite_eq_left (Fin.val_zero _)]
        have hnot : ¬∃ (i' : Fin t) (a : Fin (2 ^ t)), norZCEmb t i' a = norZEmb t i := by
          rintro ⟨i', a, h⟩
          have hv := congrArg Fin.val h; rw [norZCEmb_val, norZEmb_val] at hv; omega
        exact dite_eq_right hnot
      · have hk0' : k.1 ≠ 0 := fun h => hk0 (Fin.ext (h.trans (Fin.val_zero _).symm))
        rw [ite_eq_right hk0, norFanZEmb_apply, dite_eq_right hk0',
          norFanZEmb_apply, dite_eq_left (Fin.val_zero _)]
        have hex : ∃ (i' : Fin t) (a : Fin (2 ^ t)),
            norZCEmb t i' a = norZCEmb t i ⟨k.1 - 1, by omega⟩ :=
          ⟨i, ⟨k.1 - 1, by omega⟩, rfl⟩
        have hch : hex.choose = i := by
          obtain ⟨a', ha'⟩ := hex.choose_spec
          exact (norZCEmb_inj t ha').1
        change (if hq : ∃ (i' : Fin t) (a : Fin (2 ^ t)),
            norZCEmb t i' a = norZCEmb t i ⟨k.1 - 1, by omega⟩ then
              w (norZCEmb t i ⟨k.1 - 1, by omega⟩) ^^ w (norZEmb t hq.choose)
            else w (norZCEmb t i ⟨k.1 - 1, by omega⟩)) = _
        rw [dite_eq_left hex, hch]
    · rw [ite_eq_right hyw]
      by_cases hoff : ∀ j, (∀ e ∈ (List.finRange t).map (norFanZEmb t), ∀ k, e k ≠ j) → y j = w j
      · rw [ite_eq_left hoff, List.map_map]
        apply List.prod_eq_zero
        have hexq : ∃ q, y q ≠ w' q := by
          by_contra h; push Not at h; exact hyw (funext h)
        obtain ⟨q, hq⟩ := hexq
        have hhit : ∃ i : Fin t, ∃ k : Fin (2 ^ t + 1), norFanZEmb t i k = q := by
          by_contra hnone; push Not at hnone
          have hywq : y q = w q := hoff q fun e he k => by
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp he; exact hnone i k
          have hnot : ¬∃ (i : Fin t) (a : Fin (2 ^ t)), norZCEmb t i a = q := by
            rintro ⟨i, a, rfl⟩
            have ha := a.isLt
            exact hnone i ⟨a.1 + 1, by omega⟩
              (by rw [norFanZEmb_apply, dite_eq_right (by omega : a.1 + 1 ≠ 0)]; rfl)
          have hw'q : w' q = w q := dite_eq_right hnot
          exact hq (hywq.trans hw'q.symm)
        obtain ⟨i, k, rfl⟩ := hhit
        refine List.mem_map.mpr ⟨i, List.mem_finRange i, ?_⟩
        dsimp only [Function.comp_apply]
        rw [fanoutGate_apply]
        refine ite_eq_right fun heq => hq ?_
        have hke := congrFun heq k
        simp only [Function.comp_apply] at hke
        rw [hke]
        by_cases hk0 : k = 0
        · subst hk0
          rw [ite_eq_left rfl, norFanZEmb_apply, dite_eq_left (Fin.val_zero _)]
          have hnot : ¬∃ (i' : Fin t) (a : Fin (2 ^ t)), norZCEmb t i' a = norZEmb t i := by
            rintro ⟨i', a, h⟩
            have hv := congrArg Fin.val h; rw [norZCEmb_val, norZEmb_val] at hv; omega
          have hw' : w' (norZEmb t i) = w (norZEmb t i) := dite_eq_right hnot
          exact hw'.symm
        · have hk0' : k.1 ≠ 0 := fun h => hk0 (Fin.ext (h.trans (Fin.val_zero _).symm))
          rw [ite_eq_right hk0, norFanZEmb_apply, dite_eq_right hk0',
            norFanZEmb_apply, dite_eq_left (Fin.val_zero _)]
          have hex : ∃ (i' : Fin t) (a : Fin (2 ^ t)),
              norZCEmb t i' a = norZCEmb t i ⟨k.1 - 1, by omega⟩ :=
            ⟨i, ⟨k.1 - 1, by omega⟩, rfl⟩
          have hch : hex.choose = i := by
            obtain ⟨a', ha'⟩ := hex.choose_spec
            exact (norZCEmb_inj t ha').1
          change _ = if hq : ∃ (i' : Fin t) (a : Fin (2 ^ t)),
              norZCEmb t i' a = norZCEmb t i ⟨k.1 - 1, by omega⟩ then
                w (norZCEmb t i ⟨k.1 - 1, by omega⟩) ^^ w (norZEmb t hq.choose)
              else w (norZCEmb t i ⟨k.1 - 1, by omega⟩)
          rw [dite_eq_left hex, hch]
      · rw [ite_eq_right hoff]
  exact hspec

private noncomputable def norMaskParity (t : ℕ) (a : Fin (2 ^ t)) (z : Fin t → Bool) : Bool :=
  decide ((Finset.univ.filter fun i : Fin t => norMask t a i && z i).card % 2 = 1)

private theorem norMaskParity_eq_list (t : ℕ) (a : Fin (2 ^ t)) (z : Fin t → Bool) :
    norMaskParity t a z =
      decide (hammingWeight (fun j : Fin (norMaskList t a).length =>
        z ((norMaskList t a)[j])) % 2 = 1) := by
  have hcard : (Finset.univ.filter fun i : Fin t => norMask t a i && z i).card =
      hammingWeight (fun j : Fin (norMaskList t a).length => z ((norMaskList t a)[j])) := by
    rw [hammingWeight_eq]
    symm
    refine Finset.card_bij (fun j _ => (norMaskList t a)[j]) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hj ⊢
      exact ⟨(mem_norMaskList_iff t a _).mp (List.getElem_mem _), hj⟩
    · intro j₁ _ j₂ _ h
      exact Fin.ext ((List.Nodup.getElem_inj_iff (norMaskList_nodup t a)).mp h)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hi
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((mem_norMaskList_iff t a i).mpr hi.1)
      exact ⟨⟨j, hj⟩, by simpa using hi.2, rfl⟩
  rw [norMaskParity, hcard]

private theorem eval_norParU_ket (t : ℕ) (w : Fin ((t + 1) + norAnc t) → Bool)
    (hzc : ∀ (i : Fin t) (a : Fin (2 ^ t)), w (norZCEmb t i a) = w (norZEmb t i)) :
    (norParU t).eval (ket w) =
      ket (fun q =>
        if hq : ∃ a : Fin (2 ^ t), norUEmb t a = q then
          w q ^^ norMaskParity t hq.choose (fun i => w (norZEmb t i))
        else w q) := by
  classical
  have hpar_eq : (norParU t).eval (ket w) =
      (LayeredCircuit.seq ((List.finRange (2 ^ t)).map fun a =>
        (parityCircuit (norMaskList t a).length).mapWires (norParUEmb t a))).eval (ket w) := by
    rw [LayeredCircuit.eval_eq_unitaryEquiv, LayeredCircuit.eval_eq_unitaryEquiv]
    congr 1
    rw [norParU, LayeredCircuit.matrix_parallelList, LayeredCircuit.matrix_eq,
      LayeredCircuit.toCircuit_seq, List.flatMap_map, List.flatMap_map]
  rw [hpar_eq]
  -- Evaluate sequentially over `List.finRange (2 ^ t)`!
  have hstep : ∀ (ls : List (Fin (2 ^ t))) (hnd : ls.Nodup) (u : Fin ((t + 1) + norAnc t) → Bool),
      (∀ (i : Fin t) (a : Fin (2 ^ t)), u (norZCEmb t i a) = w (norZEmb t i)) →
      (LayeredCircuit.seq (ls.map fun a =>
          (parityCircuit (norMaskList t a).length).mapWires (norParUEmb t a))).eval (ket u) =
        ket (fun q =>
          if hq : ∃ a ∈ ls, norUEmb t a = q then
            u q ^^ norMaskParity t hq.choose (fun i => w (norZEmb t i))
          else u q) := by
    intro ls
    induction ls with
    | nil =>
      intro _ u _
      simp
    | cons a rest ih =>
      intro hnd u huzc
      obtain ⟨hanot, hnd'⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, LayeredCircuit.eval_seq_cons]
      let f : Fin (norMaskList t a).length → Bool := fun j => w (norZEmb t ((norMaskList t a)[j]))
      have hu_emb : ket u = embedState (norParUEmb t a) u (ket (consBit (u (norUEmb t a)) f)) := by
        rw [embedState_ket]; congr 1; funext q
        by_cases hq : ∃ k, norParUEmb t a k = q
        · obtain ⟨k, rfl⟩ := hq
          rw [glue_apply_emb, norParUEmb_apply]
          by_cases hk0 : k.1 = 0
          · rw [dite_eq_left hk0, show k = 0 from Fin.ext hk0, consBit_zero]
          · rw [dite_eq_right hk0]
            have hsucc : k = Fin.succ ⟨k.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
            conv_rhs => rw [hsucc]
            rw [consBit_apply, Fin.cons_succ]
            exact huzc _ a
        · exact (glue_of_not _ _ _ (forall_not_of_not_exists hq)).symm
      rw [hu_emb, LayeredCircuit.eval_mapWires_embedState, eval_parityCircuit_ket, embedState_ket]
      let u1 : Fin ((t + 1) + norAnc t) → Bool :=
        Function.update u (norUEmb t a)
          (u (norUEmb t a) ^^ norMaskParity t a (fun i => w (norZEmb t i)))
      have hglue_eq : glue (norParUEmb t a)
          (consBit (u (norUEmb t a) ^^ decide (hammingWeight f % 2 = 1)) f) u = u1 := by
        funext q
        by_cases hq : ∃ k, norParUEmb t a k = q
        · obtain ⟨k, rfl⟩ := hq
          rw [glue_apply_emb, norParUEmb_apply]
          by_cases hk0 : k.1 = 0
          · rw [dite_eq_left hk0, show k = 0 from Fin.ext hk0, consBit_zero]
            dsimp only [u1]; rw [Function.update_self, norMaskParity_eq_list]
          · rw [dite_eq_right hk0]
            have hsucc : k = Fin.succ ⟨k.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
            conv_lhs => rw [hsucc]
            rw [consBit_apply, Fin.cons_succ]
            have hne : norZCEmb t ((norMaskList t a)[k.1 - 1]'(by omega)) a ≠ norUEmb t a := by
              intro h; have hv := congrArg Fin.val h; rw [norZCEmb_val, norUEmb_val] at hv; omega
            dsimp only [u1]; rw [Function.update_of_ne hne, huzc]; rfl
        · rw [glue_of_not _ _ _ (forall_not_of_not_exists hq)]
          have hne : q ≠ norUEmb t a := fun h =>
            hq ⟨0, by rw [norParUEmb_apply, dite_eq_left (Fin.val_zero _), h]⟩
          dsimp only [u1]; rw [Function.update_of_ne hne]
      rw [hglue_eq]
      have hu1zc : ∀ (i : Fin t) (b : Fin (2 ^ t)), u1 (norZCEmb t i b) = w (norZEmb t i) := by
        intro i b
        have hne : norZCEmb t i b ≠ norUEmb t a := by
          intro h; have hv := congrArg Fin.val h; rw [norZCEmb_val, norUEmb_val] at hv; omega
        dsimp only [u1]; rw [Function.update_of_ne hne, huzc]
      rw [ih hnd' u1 hu1zc]
      congr 1; funext q
      by_cases hqa : q = norUEmb t a
      · subst hqa
        have hnotR : ¬∃ b ∈ rest, norUEmb t b = norUEmb t a := by
          rintro ⟨b, hb, h⟩; exact hanot ((norUEmb t).injective h ▸ hb)
        have hexC : ∃ b ∈ a :: rest, norUEmb t b = norUEmb t a := ⟨a, List.mem_cons_self, rfl⟩
        have hch : hexC.choose = a := (norUEmb t).injective hexC.choose_spec.2
        rw [dite_eq_right hnotR, dite_eq_left hexC, hch]
        dsimp only [u1]; rw [Function.update_self]
      · have hiff : (∃ b ∈ rest, norUEmb t b = q) ↔ (∃ b ∈ a :: rest, norUEmb t b = q) :=
          ⟨fun ⟨b, hb, h⟩ => ⟨b, List.mem_cons_of_mem _ hb, h⟩, fun ⟨b, hb, h⟩ =>
            (List.mem_cons.mp hb).elim (fun hba => absurd (hba ▸ h).symm hqa) fun hr => ⟨b, hr, h⟩⟩
        by_cases hR : ∃ b ∈ rest, norUEmb t b = q
        · have hC := hiff.mp hR
          have hch : hR.choose = hC.choose :=
            (norUEmb t).injective (hR.choose_spec.2.trans hC.choose_spec.2.symm)
          rw [dite_eq_left hR, dite_eq_left hC, hch]
          dsimp only [u1]; rw [Function.update_of_ne hqa]
        · rw [dite_eq_right hR, dite_eq_right (fun h => hR (hiff.mpr h))]
          dsimp only [u1]; rw [Function.update_of_ne hqa]
  rw [hstep (List.finRange (2 ^ t)) (List.nodup_finRange _) w hzc]
  congr 1; funext q
  have hiff : (∃ a ∈ List.finRange (2 ^ t), norUEmb t a = q) ↔
    (∃ a : Fin (2 ^ t), norUEmb t a = q) :=
    ⟨fun ⟨a, _, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨a, List.mem_finRange a, h⟩⟩
  by_cases h1 : ∃ a ∈ List.finRange (2 ^ t), norUEmb t a = q
  · have h2 := hiff.mp h1
    have hch : h1.choose = h2.choose :=
      (norUEmb t).injective (h1.choose_spec.2.trans h2.choose_spec.symm)
    rw [dite_eq_left h1, dite_eq_left h2, hch]
  · rw [dite_eq_right h1, dite_eq_right (fun h => h1 (hiff.mpr h))]

private theorem eval_norFanC_ket (t : ℕ) (w : Fin ((t + 1) + norAnc t) → Bool) :
    (norFanC t).eval (ket w) =
      ket (fun q => if ∃ a : Fin (2 ^ t), norUEmb t a =
        q then w q ^^ w ⟨0, by omega⟩ else w q) := by
  classical
  let tailW : Fin (2 ^ t) → Bool := fun a => w (norUEmb t a)
  have hw : ket w = embedState (norFanCEmb t) w (ket (consBit (w ⟨0, by omega⟩) tailW)) := by
    rw [embedState_ket]; congr 1; funext q
    by_cases hq : ∃ k, norFanCEmb t k = q
    · obtain ⟨k, rfl⟩ := hq
      rw [glue_apply_emb, norFanCEmb_apply]
      by_cases hk0 : k.1 = 0
      · rw [dite_eq_left hk0, show k = 0 from Fin.ext hk0, consBit_zero]
      · rw [dite_eq_right hk0]
        have hsucc : k = Fin.succ ⟨k.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
        conv_rhs => rw [hsucc]
        rw [consBit_apply, Fin.cons_succ]
    · exact (glue_of_not _ _ _ (forall_not_of_not_exists hq)).symm
  rw [norFanC, hw, eval_singleGate_eq_mapWires_refl,
    LayeredCircuit.eval_mapWires_embedState, LayeredCircuit.eval_eq_unitaryEquiv,
    matrix_singleGate_refl, eval_fanoutGate_ket, embedState_ket]
  congr 1; funext q
  by_cases hq : ∃ k, norFanCEmb t k = q
  · obtain ⟨k, rfl⟩ := hq
    rw [glue_apply_emb, norFanCEmb_apply]
    by_cases hk0 : k.1 = 0
    · rw [dite_eq_left hk0, show k = 0 from Fin.ext hk0, consBit_zero]
      have hnot : ¬∃ a : Fin (2 ^ t), norUEmb t a = ⟨0, by omega⟩ := by
        rintro ⟨a, h⟩; have hv :=
          congrArg Fin.val h; rw [norUEmb_val] at hv; dsimp only at hv; omega
      rw [ite_eq_right hnot]
    · rw [dite_eq_right hk0]
      have hsucc : k = Fin.succ ⟨k.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
      conv_lhs => rw [hsucc]
      rw [consBit_apply, Fin.cons_succ, ite_eq_left ⟨⟨k.1 - 1, by omega⟩, rfl⟩]
  · rw [glue_of_not _ _ _ (forall_not_of_not_exists hq)]
    have hnot : ¬∃ a : Fin (2 ^ t), norUEmb t a = q := by
      rintro ⟨a, rfl⟩
      have ha : a.1 < 2 ^ t := a.isLt
      exact hq ⟨⟨a.1 + 1, by omega⟩, by
        rw [norFanCEmb_apply, dite_eq_right (by omega : a.1 + 1 ≠ 0)]
        rfl⟩
    rw [ite_eq_right hnot]

private theorem norPhase_prod (t : ℕ) (c : Bool) (z : Fin t → Bool) :
    (∏ a : Fin (2 ^ t),
        ((if norMaskParity t a z then
            Complex.exp ((-Real.pi / (2 ^ t : ℝ) : ℝ) * Complex.I) else 1) *
         (if norMaskParity t a z ^^ c then
            Complex.exp ((Real.pi / (2 ^ t : ℝ) : ℝ) * Complex.I) else 1))) =
      if c && decide (∀ i : Fin t, z i = false) then (-1 : ℂ) else 1 := by
  cases c
  · simp only [Bool.xor_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine Finset.prod_eq_one fun a _ => ?_
    cases norMaskParity t a z
    · simp
    · simp only [↓reduceIte, ← Complex.exp_add]
      have hzero : ((-Real.pi / (2 ^ t : ℝ) : ℝ) : ℂ) * Complex.I +
          ((Real.pi / (2 ^ t : ℝ) : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
      rw [hzero, Complex.exp_zero]
  · simp only [Bool.true_and, Bool.xor_true]
    by_cases hz : ∀ i : Fin t, z i = false
    · rw [ite_eq_left (by simp [hz])]
      have hall : ∀ a : Fin (2 ^ t), norMaskParity t a z = false := fun a => by
        rw [norMaskParity]
        have hempty : (Finset.univ.filter fun i : Fin t => norMask t a i && z i) = ∅ := by
          ext i; simp [hz i]
        rw [hempty]; simp
      have hterm_all (a : Fin (2 ^ t)) :
          (if norMaskParity t a z then
            Complex.exp ((-Real.pi / (2 ^ t : ℝ) : ℝ) * Complex.I) else 1) *
          (if !(norMaskParity t a z) then
            Complex.exp ((Real.pi / (2 ^ t : ℝ) : ℝ) * Complex.I) else 1) =
            Complex.exp ((Real.pi / (2 ^ t : ℝ) : ℝ) * Complex.I) := by
        rw [hall a]; simp
      have hprod : (∏ a : Fin (2 ^ t),
          ((if norMaskParity t a z then
              Complex.exp ((-Real.pi / (2 ^ t : ℝ) : ℝ) * Complex.I) else 1) *
           (if !(norMaskParity t a z) then
              Complex.exp ((Real.pi / (2 ^ t : ℝ) : ℝ) * Complex.I) else 1))) =
          (Complex.exp ((Real.pi / (2 ^ t : ℝ) : ℝ) * Complex.I)) ^ (2 ^ t) := by
        rw [Finset.prod_congr rfl fun a _ => hterm_all a, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      rw [hprod, ← Complex.exp_nat_mul]
      have hpow : ((2 : ℂ) ^ t) ≠ 0 := pow_ne_zero t (by norm_num)
      have harg : ((2 ^ t : ℕ) : ℂ) * (((Real.pi / (2 ^ t : ℝ) : ℝ) : ℂ) * Complex.I) =
          (Real.pi : ℂ) * Complex.I := by
        push_cast
        field_simp [hpow]
      rw [harg, Complex.exp_pi_mul_I]
    · rw [ite_eq_right (by simpa using hz)]
      push Not at hz
      obtain ⟨i₀, hi₀⟩ := hz
      have hi₀t : z i₀ = true := Bool.eq_true_of_not_eq_false hi₀
      let flip : Fin (2 ^ t) → Fin (2 ^ t) := fun a =>
        (norMask t).symm (Function.update (norMask t a) i₀ (!(norMask t a i₀)))
      have hflip_inv : Function.Involutive flip := fun a => by
        dsimp only [flip]
        rw [Equiv.apply_symm_apply]
        have hupd : Function.update (Function.update (norMask t a) i₀ (!(norMask t a i₀))) i₀
            (!Function.update (norMask t a) i₀ (!(norMask t a i₀)) i₀) = norMask t a := by
          funext i
          by_cases hi : i = i₀
          · subst hi; simp
          · simp [hi]
        rw [hupd, Equiv.symm_apply_apply]
      have hflip_par (a : Fin (2 ^ t)) : norMaskParity t (flip a) z = !(norMaskParity t a z) := by
        rw [norMaskParity, norMaskParity]
        let S := Finset.univ.filter fun i : Fin t => norMask t a i && z i
        let S' := Finset.univ.filter fun i : Fin t => norMask t (flip a) i && z i
        have hm (i : Fin t) : norMask t (flip a) i =
            if i = i₀ then !(norMask t a i₀) else norMask t a i := by
          dsimp only [flip]; rw [Equiv.apply_symm_apply]
          by_cases hi : i = i₀
          · subst hi; simp
          · simp [hi]
        have hcard : S'.card = if i₀ ∈ S then S.card - 1 else S.card + 1 := by
          by_cases hmem : i₀ ∈ S
          · rw [ite_eq_left hmem]
            have hti : norMask t a i₀ = true := by
              simpa [S, hi₀t] using (Finset.mem_filter.mp hmem).2
            have hEq : S' = S.erase i₀ := by
              ext i
              simp only [S', S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, hm]
              by_cases hi : i = i₀
              · subst hi; simp [hti]
              · simp [hi]
            rw [hEq, Finset.card_erase_of_mem hmem]
          · rw [ite_eq_right hmem]
            have hfi : norMask t a i₀ = false := by
              have hnot : ¬(norMask t a i₀ && z i₀ = true) := by simpa [S] using hmem
              cases h : norMask t a i₀ <;> simp [h, hi₀t] at hnot ⊢
            have hEq : S' = insert i₀ S := by
              ext i
              simp only [S', S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, hm]
              by_cases hi : i = i₀
              · subst hi; simp [hfi, hi₀t]
              · simp [hi]
            rw [hEq, Finset.card_insert_of_notMem hmem]
        change decide (S'.card % 2 = 1) = !decide (S.card % 2 = 1)
        rw [hcard]
        by_cases hmem : i₀ ∈ S
        · rw [ite_eq_left hmem]
          have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨i₀, hmem⟩
          by_cases hp : S.card % 2 = 1 <;> simp [hp, show (S.card - 1) % 2 = 1 ↔
            S.card % 2 ≠ 1 by omega]
        · rw [ite_eq_right hmem]
          by_cases hp : S.card % 2 = 1 <;> simp [hp, show (S.card + 1) % 2 = 1 ↔
            S.card % 2 ≠ 1 by omega]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a => norMaskParity t a z =
        true)]
      have hcard_eq : (Finset.univ.filter fun a : Fin (2 ^ t) => norMaskParity t a z = true).card =
          (Finset.univ.filter fun a : Fin (2 ^ t) => ¬norMaskParity t a z = true).card := by
        refine Finset.card_bij (fun a _ => flip a) ?_ ?_ ?_
        · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          rw [hflip_par, ha]; decide
        · intro a₁ _ a₂ _ h; exact hflip_inv.injective h
        · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          refine ⟨flip b, ?_, hflip_inv b⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hflip_par]
          cases hpb : norMaskParity t b z <;> simp [hpb] at hb ⊢
      have hterm1 (a : Fin (2 ^ t)) (ha : a ∈ Finset.univ.filter fun a : Fin (2 ^ t) =>
          norMaskParity t a z = true) :
          (if norMaskParity t a z then
            Complex.exp ((-Real.pi / (2 ^ t : ℝ) : ℝ) * Complex.I) else 1) *
          (if !(norMaskParity t a z) then
            Complex.exp ((Real.pi / (2 ^ t : ℝ) : ℝ) * Complex.I) else 1) =
            Complex.exp ((-Real.pi / (2 ^ t : ℝ) : ℝ) * Complex.I) := by
        have ht := (Finset.mem_filter.mp ha).2; simp [ht]
      have hp1 : (∏ a ∈ Finset.univ.filter (fun a : Fin (2 ^ t) => norMaskParity t a z = true),
          ((if norMaskParity t a z then
              Complex.exp ((-Real.pi / (2 ^ t : ℝ) : ℝ) * Complex.I) else 1) *
           (if !(norMaskParity t a z) then
              Complex.exp ((Real.pi / (2 ^ t : ℝ) : ℝ) * Complex.I) else 1))) =
          (Complex.exp ((-Real.pi / (2 ^ t : ℝ) : ℝ) * Complex.I)) ^
            (Finset.univ.filter fun a : Fin (2 ^ t) => norMaskParity t a z = true).card := by
        rw [Finset.prod_congr rfl hterm1, Finset.prod_const]
      have hterm2 (a : Fin (2 ^ t)) (ha : a ∈ Finset.univ.filter fun a : Fin (2 ^ t) =>
          ¬norMaskParity t a z = true) :
          (if norMaskParity t a z then
            Complex.exp ((-Real.pi / (2 ^ t : ℝ) : ℝ) * Complex.I) else 1) *
          (if !(norMaskParity t a z) then
            Complex.exp ((Real.pi / (2 ^ t : ℝ) : ℝ) * Complex.I) else 1) =
            Complex.exp ((Real.pi / (2 ^ t : ℝ) : ℝ) * Complex.I) := by
        have hf : norMaskParity t a z = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp ha).2
        simp [hf]
      have hp2 : (∏ a ∈ Finset.univ.filter (fun a : Fin (2 ^ t) => ¬norMaskParity t a z = true),
          ((if norMaskParity t a z then
              Complex.exp ((-Real.pi / (2 ^ t : ℝ) : ℝ) * Complex.I) else 1) *
           (if !(norMaskParity t a z) then
              Complex.exp ((Real.pi / (2 ^ t : ℝ) : ℝ) * Complex.I) else 1))) =
          (Complex.exp ((Real.pi / (2 ^ t : ℝ) : ℝ) * Complex.I)) ^
            (Finset.univ.filter fun a : Fin (2 ^ t) => norMaskParity t a z = true).card := by
        rw [Finset.prod_congr rfl hterm2, Finset.prod_const, hcard_eq]
      rw [hp1, hp2, ← mul_pow, ← Complex.exp_add]
      have hzero : ((-Real.pi / (2 ^ t : ℝ) : ℝ) : ℂ) * Complex.I +
          ((Real.pi / (2 ^ t : ℝ) : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
      rw [hzero, Complex.exp_zero, one_pow]

theorem exactImplements_norCircuit (t : ℕ) :
    ExactImplements (boolFuncGateLeft (fun z : Fin t → Bool => decide (∀ i, z i = false)))
      (norCircuit t) := by
  rw [exactImplements_iff]
  intro ψ
  rw [← sum_smul_ket ψ, embedZero_eq_embedState, embedZero_eq_embedState]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun w _ => congrArg (ψ.ofLp w • ·) ?_
  rw [← embedZero_eq_embedState, ← embedZero_eq_embedState, ← consBit_zero_tailBits w,
    eval_boolFuncGateLeft_ket, embedZero_ket, embedZero_ket]
  set b := w 0
  set z := tailBits w
  let N := (t + 1) + norAnc t
  let H0 := LayeredCircuit.singleQubitGate (n := N) Gate.hadamard ⟨0, by omega⟩
  let phM := parallelPhase (norUEmb t) (fun _ => -Real.pi / (2 ^ t : ℝ))
  let phP := parallelPhase (norUEmb t) (fun _ => Real.pi / (2 ^ t : ℝ))
  -- Core inner circuit `inner` maps `ket (inputPad (consBit c z))` to `phase(c, z) • ket (inputPad
  -- (consBit c z))`
  let inner := LayeredCircuit.seq [norFanZ t, norParU t, phM, norFanC t, phP, norFanC t, norParU t,
    norFanZ t]
  have hinner (c : Bool) :
      inner.eval (ket (inputPad (t + 1) (norAnc t) (consBit c z))) =
        (if c && decide (∀ i : Fin t, z i = false) then (-1 : ℂ) else 1) •
          ket (inputPad (t + 1) (norAnc t) (consBit c z)) := by
    let s0 : Fin N → Bool := inputPad (t + 1) (norAnc t) (consBit c z)
    have hs0_0 : s0 ⟨0, by omega⟩ = c := by simp [s0, inputPad_apply, consBit_zero]
    have hs0_z (i : Fin t) : s0 (norZEmb t i) = z i := by
      dsimp only [s0]
      rw [inputPad_apply, dite_eq_left (by rw [norZEmb_val]; omega)]
      have hs : (⟨(norZEmb t i).1, by rw [norZEmb_val]; omega⟩ : Fin (t + 1)) = i.succ :=
        Fin.ext (norZEmb_val t i)
      rw [hs, consBit_apply, Fin.cons_succ]
    have hs0_u (a : Fin (2 ^ t)) : s0 (norUEmb t a) = false := by
      simp [s0, inputPad_apply, norUEmb_val, show ¬(t + 1 + a.1 < t + 1) by omega]
    have hs0_zc (i : Fin t) (a : Fin (2 ^ t)) : s0 (norZCEmb t i a) = false := by
      simp [s0, inputPad_apply, norZCEmb_val, show ¬(t + 1 + 2 ^ t + i.1 * 2 ^ t + a.1 < t +
        1) by omega]
    -- Trace states `s0 → s1 → s2 → s3 → s2 → s1 → s0`
    simp only [inner, LayeredCircuit.eval_seq_cons, LayeredCircuit.eval_seq_nil]
    rw [eval_norFanZ_ket]
    set s1 : Fin N → Bool := fun q =>
      if hq : ∃ (i : Fin t) (a : Fin (2 ^ t)), norZCEmb t i a = q then
        s0 q ^^ s0 (norZEmb t hq.choose)
      else s0 q
    have hs1_0 : s1 ⟨0, by omega⟩ = c := by
      have hnot : ¬∃ (i : Fin t) (a : Fin (2 ^ t)), norZCEmb t i a = ⟨0, by omega⟩ := by
        rintro ⟨i, a, h⟩; have hv :=
          congrArg Fin.val h; rw [norZCEmb_val] at hv; dsimp only at hv; omega
      dsimp only [s1]; rw [dite_eq_right hnot, hs0_0]
    have hs1_z (i : Fin t) : s1 (norZEmb t i) = z i := by
      have hnot : ¬∃ (i' : Fin t) (a : Fin (2 ^ t)), norZCEmb t i' a = norZEmb t i := by
        rintro ⟨i', a, h⟩; have hv :=
          congrArg Fin.val h; rw [norZCEmb_val, norZEmb_val] at hv; omega
      dsimp only [s1]; rw [dite_eq_right hnot, hs0_z]
    have hs1_u (a : Fin (2 ^ t)) : s1 (norUEmb t a) = false := by
      have hnot : ¬∃ (i : Fin t) (a' : Fin (2 ^ t)), norZCEmb t i a' = norUEmb t a := by
        rintro ⟨i, a', h⟩; have hv :=
          congrArg Fin.val h; rw [norZCEmb_val, norUEmb_val] at hv; omega
      dsimp only [s1]; rw [dite_eq_right hnot, hs0_u]
    have hs1_zc (i : Fin t) (a : Fin (2 ^ t)) : s1 (norZCEmb t i a) = s1 (norZEmb t i) := by
      have hex : ∃ (i' : Fin t) (a' : Fin (2 ^ t)), norZCEmb t i' a' = norZCEmb t i a := ⟨i, a, rfl⟩
      have hch : hex.choose = i := by
        obtain ⟨a', ha'⟩ := hex.choose_spec; exact (norZCEmb_inj t ha').1
      rw [hs1_z i]
      dsimp only [s1]; rw [dite_eq_left hex, hch, hs0_zc, Bool.false_xor, hs0_z]
    rw [eval_norParU_ket t s1 hs1_zc]
    set s2 : Fin N → Bool := fun q =>
      if hq : ∃ a : Fin (2 ^ t), norUEmb t a = q then
        s1 q ^^ norMaskParity t hq.choose (fun i => s1 (norZEmb t i))
      else s1 q
    have hs2_u (a : Fin (2 ^ t)) : s2 (norUEmb t a) = norMaskParity t a z := by
      have hex : ∃ a' : Fin (2 ^ t), norUEmb t a' = norUEmb t a := ⟨a, rfl⟩
      have hch : hex.choose = a := (norUEmb t).injective hex.choose_spec
      dsimp only [s2]; rw [dite_eq_left hex, hch, hs1_u, Bool.false_xor]
      congr 1; funext i; exact hs1_z i
    have hs2_0 : s2 ⟨0, by omega⟩ = c := by
      have hnot : ¬∃ a : Fin (2 ^ t), norUEmb t a = ⟨0, by omega⟩ := by
        rintro ⟨a, h⟩; have hv :=
          congrArg Fin.val h; rw [norUEmb_val] at hv; dsimp only at hv; omega
      dsimp only [s2]; rw [dite_eq_right hnot, hs1_0]
    rw [eval_parallelPhase_ket, map_smul, eval_norFanC_ket]
    set s3 : Fin N → Bool := fun q =>
      if ∃ a : Fin (2 ^ t), norUEmb t a = q then s2 q ^^ s2 ⟨0, by omega⟩ else s2 q
    have hs3_u (a : Fin (2 ^ t)) : s3 (norUEmb t a) = (norMaskParity t a z ^^ c) := by
      dsimp only [s3]; rw [ite_eq_left ⟨a, rfl⟩, hs2_u, hs2_0]
    have hs3_0 : s3 ⟨0, by omega⟩ = c := by
      have hnot : ¬∃ a : Fin (2 ^ t), norUEmb t a = ⟨0, by omega⟩ := by
        rintro ⟨a, h⟩; have hv :=
          congrArg Fin.val h; rw [norUEmb_val] at hv; dsimp only at hv; omega
      dsimp only [s3]; rw [ite_eq_right hnot, hs2_0]
    rw [map_smul, eval_parallelPhase_ket, smul_smul, map_smul, eval_norFanC_ket]
    have hs3_back : (fun q => if ∃ a : Fin (2 ^ t), norUEmb t a = q then s3 q ^^ s3 ⟨0, by omega⟩
        else s3 q) = s2 := by
      funext q
      by_cases hq : ∃ a : Fin (2 ^ t), norUEmb t a = q
      · rw [ite_eq_left hq, hs3_0]
        dsimp only [s3]; rw [ite_eq_left hq, hs2_0, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · rw [ite_eq_right hq]; dsimp only [s3]; rw [ite_eq_right hq]
    rw [hs3_back]
    have hs2_zc (i : Fin t) (a : Fin (2 ^ t)) : s2 (norZCEmb t i a) = s2 (norZEmb t i) := by
      have hnot1 : ¬∃ a' : Fin (2 ^ t), norUEmb t a' = norZCEmb t i a := by
        rintro ⟨a', h⟩; have hv := congrArg Fin.val h; rw [norUEmb_val, norZCEmb_val] at hv; omega
      have hnot2 : ¬∃ a' : Fin (2 ^ t), norUEmb t a' = norZEmb t i := by
        rintro ⟨a', h⟩; have hv := congrArg Fin.val h; rw [norUEmb_val, norZEmb_val] at hv; omega
      dsimp only [s2]; rw [dite_eq_right hnot1, dite_eq_right hnot2, hs1_zc]
    have hs2_z (i : Fin t) : s2 (norZEmb t i) = s1 (norZEmb t i) := by
      have hnot2 : ¬∃ a' : Fin (2 ^ t), norUEmb t a' = norZEmb t i := by
        rintro ⟨a', h⟩; have hv := congrArg Fin.val h; rw [norUEmb_val, norZEmb_val] at hv; omega
      dsimp only [s2]; rw [dite_eq_right hnot2]
    rw [map_smul, eval_norParU_ket t s2 hs2_zc]
    have hs2_back : (fun q => if hq : ∃ a : Fin (2 ^ t), norUEmb t a = q then
        s2 q ^^ norMaskParity t hq.choose (fun i => s2 (norZEmb t i)) else s2 q) = s1 := by
      funext q
      by_cases hq : ∃ a : Fin (2 ^ t), norUEmb t a = q
      · dsimp only [s2]; rw [dite_eq_left hq, dite_eq_left hq]
        have hpar : (fun i => if hq' : ∃ a : Fin (2 ^ t), norUEmb t a =
          norZEmb t i then _ else s1 (norZEmb t i)) =
            (fun i => s1 (norZEmb t i)) := funext fun i => hs2_z i
        rw [hpar, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · dsimp only [s2]; rw [dite_eq_right hq, dite_eq_right hq]
    rw [hs2_back, map_smul, eval_norFanZ_ket]
    have hs1_back : (fun q => if hq : ∃ (i : Fin t) (a : Fin (2 ^ t)), norZCEmb t i a = q then
        s1 q ^^ s1 (norZEmb t hq.choose) else s1 q) = s0 := by
      funext q
      by_cases hq : ∃ (i : Fin t) (a : Fin (2 ^ t)), norZCEmb t i a = q
      · rw [dite_eq_left hq]
        have hz_eq : s1 (norZEmb t hq.choose) = s0 (norZEmb t hq.choose) := by
          rw [hs1_z, hs0_z]
        rw [hz_eq]
        dsimp only [s1]
        rw [dite_eq_left hq, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · rw [dite_eq_right hq]
        dsimp only [s1]
        rw [dite_eq_right hq]
    rw [hs1_back, ← Finset.prod_mul_distrib]
    congr 1
    rw [← norPhase_prod t c z]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [hs2_u, hs3_u, mul_comm]
  -- Now conjugate `inner` by `H0` (Hadamard on qubit `0`)!
  have hH0_ket (c : Bool) : H0.eval (ket (inputPad (t + 1) (norAnc t) (consBit c z))) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (inputPad (t + 1) (norAnc t) (consBit false z)) +
          (if c then (-1 : ℂ) else 1) • ket (inputPad (t + 1) (norAnc t) (consBit true z))) := by
    ext y
    rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_eq,
      LayeredCircuit.toCircuit_singleQubitGate, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
      placed_hadamard_matrix]
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      ket_apply]
    have h0_eq : inputPad (t + 1) (norAnc t) (consBit c z) ⟨0, by omega⟩ = c := by
      simp [inputPad_apply, consBit_zero]
    rw [h0_eq]
    have hrest_iff : (∀ j : Fin N, j ≠ ⟨0, by omega⟩ →
      y j = inputPad (t + 1) (norAnc t) (consBit c z) j) ↔
        y = inputPad (t + 1) (norAnc t) (consBit false z) ∨
        y = inputPad (t + 1) (norAnc t) (consBit true z) := by
      constructor
      · intro h
        cases hy0 : y ⟨0, by omega⟩
        · left; funext q
          by_cases hq : q = ⟨0, by omega⟩
          · subst hq; rw [inputPad_apply, dite_eq_left (by omega : 0 < t + 1)]
            rw [show (⟨0, by omega⟩ : Fin (t + 1)) = 0 from rfl, consBit_zero]; exact hy0
          · rw [h q hq]; simp only [inputPad_apply]
            by_cases hlt : q.1 < t + 1
            · rw [dite_eq_left hlt, dite_eq_left hlt]
              have hne0 : q.1 ≠ 0 := fun h0 => hq (Fin.ext h0)
              have hs : (⟨q.1, hlt⟩ : Fin (t + 1)) = Fin.succ ⟨q.1 - 1, by omega⟩ :=
                Fin.ext (by simp; omega)
              rw [hs, consBit_apply, consBit_apply, Fin.cons_succ, Fin.cons_succ]
            · rw [dite_eq_right hlt, dite_eq_right hlt]
        · right; funext q
          by_cases hq : q = ⟨0, by omega⟩
          · subst hq; rw [inputPad_apply, dite_eq_left (by omega : 0 < t + 1)]
            rw [show (⟨0, by omega⟩ : Fin (t + 1)) = 0 from rfl, consBit_zero]; exact hy0
          · rw [h q hq]; simp only [inputPad_apply]
            by_cases hlt : q.1 < t + 1
            · rw [dite_eq_left hlt, dite_eq_left hlt]
              have hne0 : q.1 ≠ 0 := fun h0 => hq (Fin.ext h0)
              have hs : (⟨q.1, hlt⟩ : Fin (t + 1)) = Fin.succ ⟨q.1 - 1, by omega⟩ :=
                Fin.ext (by simp; omega)
              rw [hs, consBit_apply, consBit_apply, Fin.cons_succ, Fin.cons_succ]
            · rw [dite_eq_right hlt, dite_eq_right hlt]
      · rintro (rfl | rfl) j hj
        · simp only [inputPad_apply]
          by_cases hlt : j.1 < t + 1
          · rw [dite_eq_left hlt, dite_eq_left hlt]
            have hne0 : j.1 ≠ 0 := fun h0 => hj (Fin.ext h0)
            have hs : (⟨j.1, hlt⟩ : Fin (t + 1)) = Fin.succ ⟨j.1 - 1, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hs, consBit_apply, consBit_apply, Fin.cons_succ, Fin.cons_succ]
          · rw [dite_eq_right hlt, dite_eq_right hlt]
        · simp only [inputPad_apply]
          by_cases hlt : j.1 < t + 1
          · rw [dite_eq_left hlt, dite_eq_left hlt]
            have hne0 : j.1 ≠ 0 := fun h0 => hj (Fin.ext h0)
            have hs : (⟨j.1, hlt⟩ : Fin (t + 1)) = Fin.succ ⟨j.1 - 1, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hs, consBit_apply, consBit_apply, Fin.cons_succ, Fin.cons_succ]
          · rw [dite_eq_right hlt, dite_eq_right hlt]
    have hft : inputPad (t + 1) (norAnc t) (consBit false z) ≠
        inputPad (t + 1) (norAnc t) (consBit true z) := fun h => by
      have := congrFun h ⟨0, by omega⟩; simp [inputPad_apply, consBit_zero] at this
    by_cases hrest : ∀ j : Fin N, j ≠ ⟨0, by omega⟩ →
      y j = inputPad (t + 1) (norAnc t) (consBit c z) j
    · rw [ite_eq_left hrest]
      rcases hrest_iff.mp hrest with rfl | rfl
      · simp [hft, inputPad_apply, consBit_zero]
      · simp [hft.symm, inputPad_apply, consBit_zero]
    · rw [ite_eq_right hrest]
      have hnf : y ≠ inputPad (t + 1) (norAnc t) (consBit false z) :=
        fun h => hrest (hrest_iff.mpr (Or.inl h))
      have hnt : y ≠ inputPad (t + 1) (norAnc t) (consBit true z) :=
        fun h => hrest (hrest_iff.mpr (Or.inr h))
      rw [ite_eq_right hnf, ite_eq_right hnt]; simp
  have hH0_sq (v : Qubits N) : H0.eval (H0.eval v) = v := by
    rw [LayeredCircuit.eval_eq_unitaryEquiv, LayeredCircuit.eval_eq_unitaryEquiv,
      ← unitaryEquiv_mul]
    have hmul : H0.matrix * H0.matrix = 1 := by
      apply Subtype.ext; ext y x
      rw [LayeredCircuit.matrix_eq, LayeredCircuit.toCircuit_singleQubitGate, Circuit.matrix_cons,
        Circuit.matrix_nil, one_mul, Submonoid.coe_mul, Submonoid.coe_one, Matrix.mul_apply,
        Matrix.one_apply]
      let e0 : Fin 1 ↪ Fin N := ⟨fun _ => ⟨0, by omega⟩, fun i j _ => Subsingleton.elim i j⟩
      change ∑ z : Fin N →
        Bool, ((⟨1, Gate.hadamard, e0⟩ : PlacedGate N).matrix : Matrix _ _ ℂ) y z *
          ((⟨1, Gate.hadamard, e0⟩ : PlacedGate N).matrix : Matrix _ _ ℂ) z x = if y =
            x then 1 else 0
      have hterm (z : Fin N → Bool) :
          ((⟨1, Gate.hadamard, e0⟩ : PlacedGate N).matrix : Matrix _ _ ℂ) y z *
          ((⟨1, Gate.hadamard, e0⟩ : PlacedGate N).matrix : Matrix _ _ ℂ) z x =
            if (∀ j : Fin N, j ≠ ⟨0, by omega⟩ → y j = z j) ∧
               (∀ j : Fin N, j ≠ ⟨0, by omega⟩ → z j = x j) then
              (if y ⟨0, by omega⟩ && z ⟨0,
                by omega⟩ then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
              (if z ⟨0, by omega⟩ && x ⟨0,
                by omega⟩ then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
            else 0 := by
        rw [placed_hadamard_matrix, placed_hadamard_matrix]
        by_cases h1 : ∀ j : Fin N, j ≠ ⟨0, by omega⟩ → y j = z j
        · by_cases h2 : ∀ j : Fin N, j ≠ ⟨0, by omega⟩ → z j = x j
          · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (And.intro h1 h2)]
            cases y ⟨0, by omega⟩ <;> cases z ⟨0, by omega⟩ <;> cases x ⟨0, by omega⟩ <;> simp
          · rw [ite_eq_left h1, ite_eq_right h2, mul_zero, ite_eq_right (fun h => h2 h.2)]
        · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h => h1 h.1)]
      rw [Finset.sum_congr rfl fun z _ => hterm z]
      by_cases hrest : ∀ j : Fin N, j ≠ ⟨0, by omega⟩ → y j = x j
      · let zF : Fin N → Bool := Function.update x ⟨0, by omega⟩ false
        let zT : Fin N → Bool := Function.update x ⟨0, by omega⟩ true
        have hFT : zF ≠ zT := fun h => by have := congrFun h ⟨0, by omega⟩; simp [zF, zT] at this
        rw [Finset.sum_eq_add zF zT hFT]
        · have hF1 : (∀ j : Fin N, j ≠ ⟨0, by omega⟩ →
            y j = zF j) ∧ (∀ j : Fin N, j ≠ ⟨0, by omega⟩ → zF j = x j) :=
            ⟨fun j hj => (hrest j hj).trans (Function.update_of_ne hj false x).symm,
              fun j hj => Function.update_of_ne hj false x⟩
          have hT1 : (∀ j : Fin N, j ≠ ⟨0, by omega⟩ →
            y j = zT j) ∧ (∀ j : Fin N, j ≠ ⟨0, by omega⟩ → zT j = x j) :=
            ⟨fun j hj => (hrest j hj).trans (Function.update_of_ne hj true x).symm,
              fun j hj => Function.update_of_ne hj true x⟩
          rw [ite_eq_left hF1, ite_eq_left hT1]
          have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
            rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
          have hzf0 : zF ⟨0, by omega⟩ = false :=
            Function.update_self (⟨0, by omega⟩ : Fin N) false x
          have hzt0 : zT ⟨0, by omega⟩ = true :=
            Function.update_self (⟨0, by omega⟩ : Fin N) true x
          simp only [hzf0, hzt0, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
          by_cases hyx0 : y ⟨0, by omega⟩ = x ⟨0, by omega⟩
          · have hyx : y = x := funext fun j => by
              by_cases hj : j = ⟨0, by omega⟩
              · subst hj; exact hyx0
              · exact hrest j hj
            rw [ite_eq_left hyx, hyx0]
            cases x ⟨0, by omega⟩
            · simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
                Complex.ofReal_inv]
              rw [hsq]; norm_num
            · simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
                neg_mul_neg, Complex.ofReal_inv]
              rw [hsq]; norm_num
          · have hyx : y ≠ x := fun h => hyx0 (congrFun h ⟨0, by omega⟩)
            rw [ite_eq_right hyx]
            cases hy0 : y ⟨0, by omega⟩ <;> cases hx0 : x ⟨0, by omega⟩
            · exact absurd (hy0.trans hx0.symm) hyx0
            · simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]; ring
            · simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]; ring
            · exact absurd (hy0.trans hx0.symm) hyx0
        · intro z _ ⟨h1, h2⟩
          refine ite_eq_right fun ⟨_, hzx⟩ => ?_
          cases hz0 : z ⟨0, by omega⟩
          · refine h1 (funext fun j => ?_)
            dsimp only [zF]
            by_cases hj : j = ⟨0, by omega⟩
            · subst hj; rw [hz0, Function.update_self]
            · rw [hzx j hj, Function.update_of_ne hj]
          · refine h2 (funext fun j => ?_)
            dsimp only [zT]
            by_cases hj : j = ⟨0, by omega⟩
            · subst hj; rw [hz0, Function.update_self]
            · rw [hzx j hj, Function.update_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hyx : y ≠ x := fun h => hrest fun j _ => congrFun h j
        rw [ite_eq_right hyx]
        refine Finset.sum_eq_zero fun z _ => ite_eq_right fun ⟨h1,
          h2⟩ => hrest fun j hj => (h1 j hj).trans (h2 j hj)
    rw [hmul, unitaryEquiv_one]
  change (LayeredCircuit.seq [H0, norFanZ t, norParU t, phM, norFanC t, phP, norFanC t,
    norParU t, norFanZ t, H0]).eval (ket (inputPad (t + 1) (norAnc t) (consBit b z))) = _
  have hseq_eq : (LayeredCircuit.seq [H0, norFanZ t, norParU t, phM, norFanC t, phP, norFanC t,
      norParU t, norFanZ t, H0]).eval (ket (inputPad (t + 1) (norAnc t) (consBit b z))) =
      H0.eval (inner.eval (H0.eval (ket (inputPad (t + 1) (norAnc t) (consBit b z))))) := by
    simp only [inner, LayeredCircuit.eval_seq_cons, LayeredCircuit.eval_seq_nil]
  rw [hseq_eq, hH0_ket b, map_smul, map_smul, map_add, map_smul, hinner false, hinner true]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_smul, Bool.true_and, smul_smul]
  have hsign : (if b then (-1 : ℂ) else 1) * (if decide (∀ i : Fin t, z i = false) then -1 else 1) =
      if b ^^ decide (∀ i : Fin t, z i = false) then (-1 : ℂ) else 1 := by
    cases b <;> cases decide (∀ i : Fin t, z i = false) <;> simp
  rw [hsign, ← map_smul, ← hH0_ket (b ^^ decide (∀ i : Fin t, z i = false)), hH0_sq]


end Papers.arxiv_2411_04953
