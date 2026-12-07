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

public import Papers.arxiv_2411_04953.GridReflection
import TauCeti.Data.Nat.Choose.Central
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Depth-4 Grid Circuit and Theorem `GRID`

This module formalizes the `n × (m + 1)` Grid Circuit (`fig:nekomata_construction`) and Theorem
`GRID` (`main.tex:337-397`) of Daniel Grier and Jackson Morris, *"Quantum Threshold is Powerful"*
(`arXiv:2411.04953`):

* **Repaired Theorem `GRID` (`theorem_grid`)**: for any nonempty parity-restricted `S ⊆ {0, 1}^n`
  with `16 * |S| ≤ 2^n`, choosing `m = ⌈-ln 2 / (2 ln(1 - 2 γ_1))⌉` yields a depth-`4`,
  size-`≤ n + 3 m` (`16 |S|^2 m ≤ 2^{2n}`) `QAC_S` circuit preparing an
  `(8 * |S| / 2^n)`-approximate `n`-nekomata.
* **Sharpness and refutation of `O(|S|^2 2^{-2n})` (`theorem_grid_sharpness`,
  `disproof_grid_quadratic_error`, `theorem_grid_sharpness_any_perm`,
  `disproof_grid_quadratic_error_any_perm`)**: every `n`-nekomata (target-aligned or under any
  qubit permutation) has infidelity at least `|S| / (4 * 2^n)` against the grid state, showing the
  proof's `O(|S| 2^{-n})` bound is tight.

## Main definitions

* `gridColEmb`, `gridRowEmb`, `gridColStage`, `gridRowStage`, `gridCircuit`, `gridColumns`.

## Main results

* `gridCircuit_eval_apply`, `gridCircuit_outcome_bounds`: exact amplitudes and target probabilities.
* `theorem_grid`: repaired Theorem `GRID` (`main.tex:343-397`).
* `theorem_grid_sharpness`, `disproof_grid_quadratic_error`, `theorem_grid_sharpness_any_perm`,
  `disproof_grid_quadratic_error_any_perm`: sharpness witnesses (`Ω(|S| 2^{-n})`) refuting the
  literal `O(|S|^2 2^{-2n})` statement claim.
-/

public section

namespace Papers.arxiv_2411_04953

open Cslib.Quantum Matrix

/-! ### The Depth-4 Grid Circuit (`fig:nekomata_construction`, `main.tex:337-397`) -/

/-- Column embedding `j : Fin m` into `Fin (n + n * m)` (wires `n + j * n .. n + j * n + n - 1`). -/
def gridColEmb (n m : ℕ) (j : Fin m) : Fin n ↪ Fin (n + n * m) :=
  ⟨fun i => ⟨n + j.1 * n + i.1, by
      have h1 : j.1 + 1 ≤ m := j.isLt
      have h2 : (j.1 + 1) * n ≤ m * n := Nat.mul_le_mul_right n h1
      rw [Nat.add_mul, one_mul, mul_comm m n] at h2
      omega⟩,
    fun i₁ i₂ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega)⟩

theorem gridColEmb_val (n m : ℕ) (j : Fin m) (i : Fin n) :
    (gridColEmb n m j i).1 = n + j.1 * n + i.1 := by
  simp only [gridColEmb]; rfl

/-- Row embedding `i : Fin n` for `genToffoli m` on `Fin (n + n * m)`:
controls `k : Fin m ↦ gridColEmb n m k i`, target `Fin.last m ↦ ⟨i, _⟩`. -/
def gridRowEmb (n m : ℕ) (i : Fin n) : Fin (m + 1) ↪ Fin (n + n * m) :=
  ⟨fun k => if h : k.1 < m then gridColEmb n m ⟨k.1, h⟩ i else ⟨i.1, by omega⟩,
    fun k₁ k₂ hk => by
      dsimp only at hk
      by_cases h1 : k₁.1 < m <;> by_cases h2 : k₂.1 < m
      · rw [dite_eq_left h1, dite_eq_left h2] at hk
        have hv := congrArg Fin.val hk
        simp only [gridColEmb_val] at hv
        have hn : 0 < n := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 i
        have hmul : k₁.1 * n = k₂.1 * n := by omega
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hn hmul)
      · rw [dite_eq_left h1, dite_eq_right h2] at hk
        have hv := congrArg Fin.val hk; simp only [gridColEmb_val] at hv; omega
      · rw [dite_eq_right h1, dite_eq_left h2] at hk
        have hv := congrArg Fin.val hk; simp only [gridColEmb_val] at hv; omega
      · exact Fin.ext (by omega)⟩

theorem gridRowEmb_castSucc (n m : ℕ) (i : Fin n) (k : Fin m) :
    gridRowEmb n m i k.castSucc = gridColEmb n m k i := by
  apply Fin.ext
  have hlt : k.castSucc.1 < m := k.isLt
  change (if h : k.castSucc.1 < m then gridColEmb n m ⟨k.castSucc.1, h⟩ i else ⟨i.1, by omega⟩).1 =
    _
  rw [dite_eq_left hlt]; rfl

theorem gridRowEmb_last (n m : ℕ) (i : Fin n) :
    gridRowEmb n m i (Fin.last m) = Fin.castAdd (n * m) i := by
  apply Fin.ext
  have hlt : ¬((Fin.last m).1 < m) := by simp
  change (if h : (Fin.last m).1 < m then gridColEmb n m ⟨(Fin.last m).1, h⟩ i
    else (⟨i.1, by omega⟩ : Fin (n + n * m))).1 = i.1
  rw [dite_eq_right hlt]

private theorem gridColEmb_disjoint (n m : ℕ) {j₁ j₂ : Fin m} (h : j₁ ≠ j₂) :
    Disjoint (Finset.univ.map (gridColEmb n m j₁)) (Finset.univ.map (gridColEmb n m j₂)) := by
  rw [Finset.disjoint_left]
  intro q hq1 hq2
  rcases Finset.mem_map.mp hq1 with ⟨i₁, _, rfl⟩
  rcases Finset.mem_map.mp hq2 with ⟨i₂, _, heq⟩
  have hv := congrArg Fin.val heq
  simp only [gridColEmb_val] at hv
  have hlt : j₁.1 < j₂.1 ∨ j₂.1 < j₁.1 := Nat.lt_or_gt.mp (Fin.val_ne_of_ne h)
  rcases hlt with hlt | hlt
  · have hstep : (j₁.1 + 1) * n ≤ j₂.1 * n := Nat.mul_le_mul_right n hlt
    rw [Nat.add_mul, one_mul] at hstep; omega
  · have hstep : (j₂.1 + 1) * n ≤ j₁.1 * n := Nat.mul_le_mul_right n hlt
    rw [Nat.add_mul, one_mul] at hstep; omega

private theorem gridRowEmb_disjoint (n m : ℕ) {i₁ i₂ : Fin n} (h : i₁ ≠ i₂) :
    Disjoint (Finset.univ.map (gridRowEmb n m i₁)) (Finset.univ.map (gridRowEmb n m i₂)) := by
  rw [Finset.disjoint_left]
  intro q hq1 hq2
  rcases Finset.mem_map.mp hq1 with ⟨k₁, _, rfl⟩
  rcases Finset.mem_map.mp hq2 with ⟨k₂, _, heq⟩
  refine Fin.lastCases (fun heq => ?_) (fun k₁' heq => ?_) k₁ heq
  · refine Fin.lastCases (fun heq => ?_) (fun k₂' heq => ?_) k₂ heq
    · rw [gridRowEmb_last, gridRowEmb_last] at heq
      exact h (Fin.ext (by simpa using (congrArg Fin.val heq).symm))
    · rw [gridRowEmb_last, gridRowEmb_castSucc] at heq
      have hv := congrArg Fin.val heq; simp only [gridColEmb_val, Fin.val_castAdd] at hv; omega
  · refine Fin.lastCases (fun heq => ?_) (fun k₂' heq => ?_) k₂ heq
    · rw [gridRowEmb_castSucc, gridRowEmb_last] at heq
      have hv := congrArg Fin.val heq; simp only [gridColEmb_val, Fin.val_castAdd] at hv; omega
    · rw [gridRowEmb_castSucc, gridRowEmb_castSucc] at heq
      have hv := congrArg Fin.val heq; simp only [gridColEmb_val] at hv
      by_cases hk : k₁' = k₂'
      · subst hk; exact h (Fin.ext (by omega))
      · rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hk) with hlt | hlt
        · have hstep : (k₁'.1 + 1) * n ≤ k₂'.1 * n := Nat.mul_le_mul_right n hlt
          rw [Nat.add_mul, one_mul] at hstep; omega
        · have hstep : (k₂'.1 + 1) * n ≤ k₁'.1 * n := Nat.mul_le_mul_right n hlt
          rw [Nat.add_mul, one_mul] at hstep; omega

/-- Stage 1 + Stage 2: on each non-target column `j : Fin m`, initialize `|0^n⟩ ↦ |1^n⟩` and apply
`R_{ψ_S}` in parallel. -/
noncomputable def gridColStage {n : ℕ} (hn : 0 < n) (S : Finset (Fin n → Bool)) (m : ℕ) :
    LayeredCircuit (n + n * m) :=
  let colCirc : LayeredCircuit n := (notAll n).append (reflectPsiCircuit hn S)
  let embs : List (Fin n ↪ Fin (n + n * m)) := (List.finRange m).map (gridColEmb n m)
  LayeredCircuit.parallelCopies colCirc embs (by
    rw [List.pairwise_map]
    exact (List.nodup_finRange m).imp fun h i j hij =>
      Finset.disjoint_left.mp (gridColEmb_disjoint n m h)
        (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hij.symm⟩))

/-- Stage 3: apply `genToffoli m` along each of the `n` rows in parallel, with the target qubit
being wire `i` in column `0`. -/
noncomputable def gridRowStage (n m : ℕ) : LayeredCircuit (n + n * m) :=
  let tof : LayeredCircuit (m + 1) :=
    LayeredCircuit.singleGate ⟨m + 1, genToffoli m, Function.Embedding.refl _⟩
  let embs : List (Fin (m + 1) ↪ Fin (n + n * m)) := (List.finRange n).map (gridRowEmb n m)
  LayeredCircuit.parallelCopies tof embs (by
    rw [List.pairwise_map]
    exact (List.nodup_finRange n).imp fun h i j hij =>
      Finset.disjoint_left.mp (gridRowEmb_disjoint n m h)
        (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hij.symm⟩))

/-- **The depth-`4`, size-`(n + 3m)` Grid Circuit** (`fig:nekomata_construction`,
`main.tex:337-397`) on `n + n * m` qubits (the first `n` wires are the target column). -/
noncomputable def gridCircuit {n : ℕ} (hn : 0 < n) (S : Finset (Fin n → Bool)) (m : ℕ) :
    LayeredCircuit (n + n * m) :=
  (gridColStage hn S m).append (gridRowStage n m)

theorem depth_gridCircuit_le {n : ℕ} (hn : 0 < n) (S : Finset (Fin n → Bool)) (m : ℕ) :
    (gridCircuit hn S m).depth ≤ 4 := by
  have hc : (gridColStage hn S m).depth ≤ 3 := by
    refine (LayeredCircuit.depth_parallelCopies_le _ _ _).trans ?_
    rw [LayeredCircuit.depth_append, depth_notAll, zero_add]
    exact depth_reflectPsiCircuit_le hn S
  have hr : (gridRowStage n m).depth ≤ 1 := by
    refine (LayeredCircuit.depth_parallelCopies_le _ _ _).trans ?_
    simp
  rw [gridCircuit, LayeredCircuit.depth_append]; omega

theorem size_gridCircuit_le {n : ℕ} (hn : 0 < n) (S : Finset (Fin n → Bool)) (m : ℕ) :
    (gridCircuit hn S m).size ≤ n + 3 * m := by
  have hc : (gridColStage hn S m).size ≤ 3 * m := by
    rw [gridColStage, LayeredCircuit.size_parallelCopies, List.length_map, List.length_finRange,
      LayeredCircuit.size_append, size_notAll, zero_add, mul_comm]
    exact Nat.mul_le_mul_right m (size_reflectPsiCircuit_le hn S)
  have hr : (gridRowStage n m).size = n := by
    rw [gridRowStage, LayeredCircuit.size_parallelCopies, List.length_map, List.length_finRange,
      LayeredCircuit.size_singleGate, mul_one]
  rw [gridCircuit, LayeredCircuit.size_append]; omega

theorem isOver_gridCircuit {n : ℕ} (hn : 0 < n) (S : Finset (Fin n → Bool)) (m : ℕ) :
    (gridCircuit hn S m).IsOver (qacParityRestrictedGates S) := by
  refine LayeredCircuit.isOver_append ?_ ?_
  · exact LayeredCircuit.isOver_parallelCopies
      (LayeredCircuit.isOver_append (isOver_notAll _ _) (isOver_reflectPsiCircuit hn S)) _ _
  · exact LayeredCircuit.isOver_parallelCopies
      (LayeredCircuit.isOver_singleGate
        (qacGates_subset_qacParityRestrictedGates S (genToffoli_mem_qacGates m))) _ _

/-- Grid bit-string equivalence `Fin (n + n * m) → Bool ≃ (Fin n → Bool) × (Fin m → Fin n → Bool)`,
extracting the target column and the `m` non-target columns. -/
private def splitGrid (n m : ℕ) :
    (Fin (n + n * m) → Bool) ≃ (Fin n → Bool) × (Fin m → Fin n → Bool) where
  toFun y := (fun i => y (Fin.castAdd (n * m) i), fun j i => y (gridColEmb n m j i))
  invFun p q :=
    if h : q.1 < n then p.1 ⟨q.1, h⟩
    else
      let r := q.1 - n
      have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by
        subst h0; have hq := q.isLt; simp at hq
      have hdiv : r / n < m := Nat.div_lt_of_lt_mul (by have hq := q.isLt; omega)
      p.2 ⟨r / n, hdiv⟩ ⟨r % n, Nat.mod_lt r hn⟩
  left_inv y := by
    funext q
    dsimp only
    by_cases hq : q.1 < n
    · rw [dite_eq_left hq]; congr 1
    · rw [dite_eq_right hq]
      congr 1; apply Fin.ext
      simp only [gridColEmb_val]
      have hdm := Nat.div_add_mod (q.1 - n) n
      rw [mul_comm] at hdm; omega
  right_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => funext fun i => ?_)
    · simp [Fin.val_castAdd, i.isLt]
    · dsimp only
      have hge : ¬(gridColEmb n m j i).1 < n := by rw [gridColEmb_val]; omega
      rw [dite_eq_right hge]
      have hn : 0 < n := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 i
      have hsub : (gridColEmb n m j i).1 - n = j.1 * n + i.1 := by rw [gridColEmb_val]; omega
      have hdiv : (j.1 * n + i.1) / n = j.1 := by
        rw [mul_comm j.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt i.isLt, add_zero]
      have hmod : (j.1 * n + i.1) % n = i.1 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
      have h1 : (⟨((gridColEmb n m j i).1 - n) / n,
          Nat.div_lt_of_lt_mul (by have hq := (gridColEmb n m j i).isLt; omega)⟩ : Fin m) = j :=
        Fin.ext (by simp [hsub, hdiv])
      have h2 : (⟨((gridColEmb n m j i).1 - n) % n, Nat.mod_lt _ hn⟩ : Fin n) = i :=
        Fin.ext (by simp [hsub, hmod])
      rw [h1, h2]

private theorem eval_mapWires_of_zeroOn {k N : ℕ} (C : LayeredCircuit k) (e : Fin k ↪ Fin N)
    (ψ : Qubits N) (hzero : ∀ u : Fin N → Bool, (∃ i, u (e i) = true) → ψ.ofLp u = 0)
    (z : Fin N → Bool) :
    ((C.mapWires e).eval ψ).ofLp z =
      ψ.ofLp (glue e (fun _ => false) z) * (C.eval (ket fun _ => false)).ofLp (z ∘ e) := by
  let u₀ : Fin N → Bool := glue e (fun _ => false) z
  conv_lhs => rw [← sum_smul_ket ψ]
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single u₀]
  · rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    have hu₀ : ket u₀ = embedState e z (ket fun _ => false) := (embedState_ket ..).symm
    rw [hu₀, LayeredCircuit.eval_mapWires_embedState, embedState_apply]
    have hA : AgreeOff e z z := fun _ _ => rfl
    rw [ite_eq_left hA]
  · intro u _ hu
    rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hex : ∃ i, u (e i) = true
    · rw [hzero u hex, zero_mul]
    · push Not at hex
      have hnotA : ¬AgreeOff e z u := by
        intro hA
        apply hu; funext q
        dsimp only [u₀]
        by_cases hq : ∃ i, e i = q
        · obtain ⟨i, rfl⟩ := hq
          rw [glue_apply_emb]; exact Bool.eq_false_iff.mpr (hex i)
        · rw [glue_of_not _ _ _ (forall_not_of_not_exists hq)]
          exact (hA q (forall_not_of_not_exists hq)).symm
      rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires, ite_eq_right hnotA,
        mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact output amplitudes of `gridCircuit hn S m` on `|0^{n + n * m}⟩`. -/
theorem gridCircuit_eval_apply {n : ℕ} (hn : 0 < n) (S : Finset (Fin n → Bool)) (m : ℕ)
    (y : Fin (n + n * m) → Bool) :
    ((gridCircuit hn S m).eval (ket fun _ => false)).ofLp y =
      (if ∀ i : Fin n, y (Fin.castAdd (n * m) i) =
          decide (∀ j : Fin m, y (gridColEmb n m j i) = true) then 1 else 0) *
        ∏ j : Fin m,
          ((reflectPsiCircuit hn S).eval (ket fun _ => true)).ofLp
            (fun i => y (gridColEmb n m j i)) := by
  let φ : Qubits n := (reflectPsiCircuit hn S).eval (ket fun _ => true)
  let colCirc : LayeredCircuit n := (notAll n).append (reflectPsiCircuit hn S)
  have hcol0 : colCirc.eval (ket fun _ => false) = φ := by
    dsimp only [colCirc, φ]
    rw [LayeredCircuit.eval_append, eval_notAll_ket]; rfl
  -- Step 1: exact amplitudes after `gridColStage` by reverse list induction
  have hstage1 (z : Fin (n + n * m) → Bool) :
      ((gridColStage hn S m).eval (ket fun _ => false)).ofLp z =
        (if ∀ i : Fin n, z (Fin.castAdd (n * m) i) = false then 1 else 0) *
          ∏ j : Fin m, φ.ofLp (fun i => z (gridColEmb n m j i)) := by
    rw [gridColStage, LayeredCircuit.eval_parallelCopies_eq_seq]
    have hfold : ∀ (l : List (Fin m)), l.Nodup →
        ∀ z : Fin (n + n * m) → Bool,
          ((LayeredCircuit.seq (l.map fun j => colCirc.mapWires (gridColEmb n m j))).eval
            (ket fun _ => false)).ofLp z =
            (if (∀ i : Fin n, z (Fin.castAdd (n * m) i) = false) ∧
                (∀ j : Fin m, j ∉ l → ∀ i : Fin n, z (gridColEmb n m j i) = false) then 1 else 0) *
              ∏ j ∈ l.toFinset, φ.ofLp (fun i => z (gridColEmb n m j i)) := by
      intro l
      induction l using List.reverseRecOn with
      | nil =>
        intro _ z
        simp only [List.map_nil, LayeredCircuit.eval_seq_nil, ket_apply, List.not_mem_nil,
          not_false_eq_true, forall_const, List.toFinset_nil, Finset.prod_empty, mul_one]
        refine if_congr ?_ rfl rfl
        constructor
        · intro hz; subst hz; simp
        · rintro ⟨ht, hc⟩
          have heq := (splitGrid n m).symm_apply_apply z
          rw [← heq]
          have hpair : splitGrid n m z = (fun _ => false, fun _ _ => false) :=
            Prod.ext (funext fun i => ht i) (funext fun j => funext fun i => hc j i)
          rw [hpair]; funext q; dsimp [splitGrid]; split_ifs <;> rfl
      | append_singleton l j₀ ih =>
        intro hl z
        have hnd_l : l.Nodup := (List.nodup_append.mp hl).1
        have hj₀_not : j₀ ∉ l := fun h => (List.nodup_append.mp hl).2.2 j₀ h j₀ (by simp) rfl
        have hsnoc : (LayeredCircuit.seq ((l ++ [j₀]).map fun j =>
            colCirc.mapWires (gridColEmb n m j))).eval (ket fun _ => false) =
            (colCirc.mapWires (gridColEmb n m j₀)).eval
              ((LayeredCircuit.seq (l.map fun j => colCirc.mapWires (gridColEmb n m j))).eval
                (ket fun _ => false)) := by
          rw [LayeredCircuit.eval_eq_unitaryEquiv, LayeredCircuit.eval_eq_unitaryEquiv,
            LayeredCircuit.eval_eq_unitaryEquiv, ← unitaryEquiv_mul]
          congr 2
          rw [LayeredCircuit.matrix_eq, LayeredCircuit.matrix_eq, LayeredCircuit.matrix_eq,
            LayeredCircuit.toCircuit_seq, LayeredCircuit.toCircuit_seq, List.map_append,
            List.map_singleton, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, Circuit.matrix_append]
        rw [hsnoc]
        have hzero : ∀ u : Fin (n + n * m) → Bool,
            (∃ i : Fin n, u (gridColEmb n m j₀ i) = true) →
            ((LayeredCircuit.seq (l.map fun j => colCirc.mapWires (gridColEmb n m j))).eval
              (ket fun _ => false)).ofLp u = 0 := by
          rintro u ⟨i, hi⟩
          rw [ih hnd_l u]
          have hnot : ¬((∀ i' : Fin n, u (Fin.castAdd (n * m) i') = false) ∧
              ∀ j : Fin m, j ∉ l → ∀ i' : Fin n, u (gridColEmb n m j i') = false) := fun h => by
            have := h.2 j₀ hj₀_not i; simp [hi] at this
          rw [ite_eq_right hnot, zero_mul]
        rw [eval_mapWires_of_zeroOn colCirc (gridColEmb n m j₀) _ hzero z, hcol0, ih hnd_l]
        have hglue_tgt (i : Fin n) :
            glue (gridColEmb n m j₀) (fun _ => false) z (Fin.castAdd (n * m) i) =
              z (Fin.castAdd (n * m) i) := by
          refine glue_of_not _ _ _ fun i' h => ?_
          have hv := congrArg Fin.val h
          simp only [gridColEmb_val, Fin.val_castAdd] at hv
          have := i.isLt; omega
        have hglue_col (j : Fin m) (hj : j ≠ j₀) (i : Fin n) :
            glue (gridColEmb n m j₀) (fun _ => false) z (gridColEmb n m j i) =
              z (gridColEmb n m j i) := by
          refine glue_of_not _ _ _ fun i' h => ?_
          exact Finset.disjoint_left.mp (gridColEmb_disjoint n m hj.symm)
            (Finset.mem_map.mpr ⟨i', Finset.mem_univ _, rfl⟩)
            (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, h.symm⟩)
        have hglue_j0 (i : Fin n) :
            glue (gridColEmb n m j₀) (fun _ => false) z (gridColEmb n m j₀ i) = false :=
          glue_apply_emb ..
        have hcond :
            ((∀ i : Fin n, glue (gridColEmb n m j₀) (fun _ => false) z (Fin.castAdd (n * m) i) =
                false) ∧
             ∀ j : Fin m, j ∉ l → ∀ i : Fin n,
                glue (gridColEmb n m j₀) (fun _ => false) z (gridColEmb n m j i) = false) ↔
            ((∀ i : Fin n, z (Fin.castAdd (n * m) i) = false) ∧
             ∀ j : Fin m, j ∉ l ++ [j₀] → ∀ i : Fin n, z (gridColEmb n m j i) = false) := by
          simp only [hglue_tgt, List.mem_append, List.mem_singleton, not_or]
          constructor
          · rintro ⟨ht, hc⟩; refine ⟨ht, fun j ⟨hjl, hjne⟩ i => ?_⟩
            simpa [hglue_col j hjne i] using hc j hjl i
          · rintro ⟨ht, hc⟩; refine ⟨ht, fun j hjl i => ?_⟩
            by_cases hje : j = j₀
            · subst hje; exact hglue_j0 i
            · rw [hglue_col j hje i]; exact hc j ⟨hjl, hje⟩ i
        rw [if_congr hcond rfl rfl]
        have hprod_eq : (∏ j ∈ l.toFinset,
            φ.ofLp (fun i => glue (gridColEmb n m j₀) (fun _ => false) z (gridColEmb n m j i))) =
            ∏ j ∈ l.toFinset, φ.ofLp (fun i => z (gridColEmb n m j i)) := by
          refine Finset.prod_congr rfl fun j hj => ?_
          have hjne : j ≠ j₀ := fun h => hj₀_not (h ▸ List.mem_toFinset.mp hj)
          exact congrArg φ.ofLp (funext fun i => hglue_col j hjne i)
        have htf : (l ++ [j₀]).toFinset = insert j₀ l.toFinset := by
          ext j; simp
        rw [hprod_eq, htf, Finset.prod_insert (by simpa [List.mem_toFinset] using hj₀_not)]
        change _ * (∏ j ∈ l.toFinset, φ.ofLp (fun i => z (gridColEmb n m j i))) *
            φ.ofLp (fun i => z (gridColEmb n m j₀ i)) = _
        ring
    rw [List.map_map]
    have h := hfold (List.finRange m) (List.nodup_finRange m) z
    have htf : (List.finRange m).toFinset = Finset.univ := by ext j; simp
    have hvac : ((∀ i : Fin n, z (Fin.castAdd (n * m) i) = false) ∧
        ∀ j : Fin m, j ∉ List.finRange m → ∀ i : Fin n, z (gridColEmb n m j i) = false) ↔
        (∀ i : Fin n, z (Fin.castAdd (n * m) i) = false) := by
      simp [List.mem_finRange]
    rw [if_congr hvac rfl rfl, htf] at h
    exact h
  -- Step 2: `gridRowStage` is the involutive classical permutation flipping target bit `i`
  -- iff row `i` is all `true`.
  let rowPerm : (Fin (n + n * m) → Bool) → (Fin (n + n * m) → Bool) := fun u =>
    (splitGrid n m).symm
      (fun i => u (Fin.castAdd (n * m) i) ^^ decide (∀ j : Fin m, u (gridColEmb n m j i) = true),
       fun j i => u (gridColEmb n m j i))
  have hrowPerm_tgt (u : Fin (n + n * m) → Bool) (i : Fin n) :
      rowPerm u (Fin.castAdd (n * m) i) =
        (u (Fin.castAdd (n * m) i) ^^ decide (∀ j : Fin m, u (gridColEmb n m j i) = true)) :=
    congrFun (congrArg Prod.fst ((splitGrid n m).apply_symm_apply
      (fun i => u (Fin.castAdd (n * m) i) ^^ decide (∀ j : Fin m, u (gridColEmb n m j i) = true),
       fun j i => u (gridColEmb n m j i)))) i
  have hrowPerm_col (u : Fin (n + n * m) → Bool) (j : Fin m) (i : Fin n) :
      rowPerm u (gridColEmb n m j i) = u (gridColEmb n m j i) :=
    congrFun (congrFun (congrArg Prod.snd ((splitGrid n m).apply_symm_apply
      (fun i => u (Fin.castAdd (n * m) i) ^^ decide (∀ j : Fin m, u (gridColEmb n m j i) = true),
       fun j i => u (gridColEmb n m j i)))) j) i
  have hrowPerm_inv (u : Fin (n + n * m) → Bool) : rowPerm (rowPerm u) = u := by
    apply (splitGrid n m).injective
    refine Prod.ext (funext fun i => ?_) (funext fun j => funext fun i => ?_)
    · change rowPerm (rowPerm u) (Fin.castAdd (n * m) i) = u (Fin.castAdd (n * m) i)
      rw [hrowPerm_tgt, hrowPerm_tgt]
      simp only [hrowPerm_col, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · exact (hrowPerm_col (rowPerm u) j i).trans (hrowPerm_col u j i)
  have hrow_ket (u : Fin (n + n * m) → Bool) :
      (gridRowStage n m).eval (ket u) = ket (rowPerm u) := by
    rw [gridRowStage, LayeredCircuit.eval_parallelCopies_eq_seq]
    let tof : LayeredCircuit (m + 1) :=
      LayeredCircuit.singleGate ⟨m + 1, genToffoli m, Function.Embedding.refl _⟩
    have hstep (i : Fin n) (w : Fin (n + n * m) → Bool) :
        (tof.mapWires (gridRowEmb n m i)).eval (ket w) =
          ket (Function.update w (Fin.castAdd (n * m) i)
            (w (Fin.castAdd (n * m) i) ^^ decide (∀ j : Fin m, w (gridColEmb n m j i) =
              true))) := by
      let rowVec : Fin (m + 1) → Bool :=
        snocBit (fun j : Fin m => w (gridColEmb n m j i)) (w (Fin.castAdd (n * m) i))
      have hw : ket w = embedState (gridRowEmb n m i) w (ket rowVec) := by
        rw [embedState_ket]; congr 1; funext q
        by_cases hq : ∃ k : Fin (m + 1), gridRowEmb n m i k = q
        · obtain ⟨k, rfl⟩ := hq; rw [glue_apply_emb]
          refine Fin.lastCases ?_ (fun j => ?_) k
          · simp [gridRowEmb_last, rowVec]
          · simp [gridRowEmb_castSucc, rowVec, snocBit_apply]
        · exact (glue_of_not _ _ _ (forall_not_of_not_exists hq)).symm
      rw [hw, LayeredCircuit.eval_mapWires_embedState]
      have htof : tof.eval (ket rowVec) =
          ket (snocBit (fun j : Fin m => w (gridColEmb n m j i))
            (w (Fin.castAdd (n * m) i) ^^ decide (∀ j : Fin m, w (gridColEmb n m j i) =
              true))) := by
        dsimp only [tof, rowVec]
        rw [LayeredCircuit.eval_singleGate, PlacedGate.eval,
          show (⟨m + 1, genToffoli m, Function.Embedding.refl _⟩ : PlacedGate (m + 1)).matrix =
            genToffoli m by
              apply Subtype.ext; ext a b; rw [PlacedGate.matrix_apply]
              rw [ite_eq_left (fun j hj => absurd ⟨j, rfl⟩ hj)]; rfl,
          eval_genToffoli_ket]
      rw [htof, embedState_ket]; congr 1; funext q
      by_cases hq : ∃ k : Fin (m + 1), gridRowEmb n m i k = q
      · obtain ⟨k, rfl⟩ := hq; rw [glue_apply_emb]
        refine Fin.lastCases ?_ (fun j => ?_) k
        · rw [gridRowEmb_last, snocBit_last, Function.update_self]
        · rw [gridRowEmb_castSucc, snocBit_apply, Fin.snoc_castSucc,
            Function.update_of_ne (fun h => by
              have hv := congrArg Fin.val h
              simp only [gridColEmb_val, Fin.val_castAdd] at hv
              omega)]
      · rw [glue_of_not _ _ _ (forall_not_of_not_exists hq),
          Function.update_of_ne (fun h => hq ⟨Fin.last m, by rw [gridRowEmb_last, h]⟩)]
    have hfold : ∀ (l : List (Fin n)), l.Nodup → ∀ w : Fin (n + n * m) → Bool,
        (LayeredCircuit.seq (l.map fun i => tof.mapWires (gridRowEmb n m i))).eval (ket w) =
          ket ((splitGrid n m).symm
            (fun i => if i ∈ l then
                w (Fin.castAdd (n * m) i) ^^ decide (∀ j : Fin m, w (gridColEmb n m j i) = true)
              else w (Fin.castAdd (n * m) i),
             fun j i => w (gridColEmb n m j i))) := by
      intro l
      induction l with
      | nil =>
        intro _ w
        simp only [List.map_nil, LayeredCircuit.eval_seq_nil, List.not_mem_nil, ↓reduceIte]
        congr 1; exact ((splitGrid n m).symm_apply_apply w).symm
      | cons i₀ rest ih =>
        intro hl w
        rw [List.nodup_cons] at hl
        rw [List.map_cons, LayeredCircuit.eval_seq_cons, hstep, ih hl.2]
        congr 1; apply (splitGrid n m).injective
        have hcol_ne (j : Fin m) (i : Fin n) :
            gridColEmb n m j i ≠ Fin.castAdd (n * m) i₀ := fun h => by
          have hv := congrArg Fin.val h
          simp only [gridColEmb_val, Fin.val_castAdd] at hv
          have := i₀.isLt; omega
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        refine Prod.ext (funext fun i => ?_) (funext fun j => funext fun i => ?_)
        · simp only [Function.update_of_ne (hcol_ne _ _)]
          by_cases hi : i = i₀
          · subst hi; simp [hl.1, Function.update_self]
          · simp [hi]
        · exact Function.update_of_ne (hcol_ne j i) _ w
    rw [List.map_map]
    simpa [Function.comp_def, rowPerm, List.mem_finRange] using
      hfold (List.finRange n) (List.nodup_finRange n) u
  -- Combine Stage 1 and Stage 2
  rw [gridCircuit, LayeredCircuit.eval_append]
  conv_lhs => rw [← sum_smul_ket ((gridColStage hn S m).eval _)]
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single (rowPerm y)]
  · rw [map_smul, hrow_ket, hrowPerm_inv, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply,
      ite_eq_left rfl, mul_one, hstage1]
    simp only [hrowPerm_tgt, hrowPerm_col]
    have hiff : (∀ i : Fin n,
        (y (Fin.castAdd (n * m) i) ^^ decide (∀ j : Fin m, y (gridColEmb n m j i) = true)) =
          false) ↔
        ∀ i : Fin n, y (Fin.castAdd (n * m) i) =
          decide (∀ j : Fin m, y (gridColEmb n m j i) = true) := by
      constructor <;> intro h i
      · have hi := h i
        cases hy : y (Fin.castAdd (n * m) i) <;>
          cases hd : decide (∀ j : Fin m, y (gridColEmb n m j i) = true) <;>
          simp_all
      · rw [h i, Bool.xor_self]
    rw [if_congr hiff rfl rfl]
  · intro u _ hu
    rw [map_smul, hrow_ket, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
    have hne : y ≠ rowPerm u := fun h => hu (by rw [h, hrowPerm_inv])
    rw [ite_eq_right hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Target measurement probability of `gridCircuit hn S m` on any predicate `P` of the `n` target
bits, expressed as a product-measure sum over the `m` non-target columns. -/
private theorem gridCircuit_targetProb {n : ℕ} (hn : 0 < n) (S : Finset (Fin n → Bool)) (m : ℕ)
    (P : (Fin n → Bool) → Prop) [DecidablePred P] :
    let φ := (reflectPsiCircuit hn S).eval (ket fun _ => true)
    measureProb ((gridCircuit hn S m).eval (ket fun _ => false))
        (Finset.univ.filter fun y : Fin (n + n * m) →
          Bool => P (fun i => y (Fin.castAdd (n * m) i))) =
      ∑ z ∈ Finset.univ.filter (fun z : Fin m → Fin n → Bool =>
          P (fun i => decide (∀ j : Fin m, z j i = true))),
        ∏ j : Fin m, ‖φ.ofLp (z j)‖ ^ 2 := by
  intro φ
  rw [measureProb]
  have hterm (y : Fin (n + n * m) → Bool) :
      ‖((gridCircuit hn S m).eval (ket fun _ => false)).ofLp y‖ ^ 2 =
        if ∀ i : Fin n, y (Fin.castAdd (n * m) i) =
            decide (∀ j : Fin m, y (gridColEmb n m j i) = true) then
          ∏ j : Fin m, ‖φ.ofLp (fun i => y (gridColEmb n m j i))‖ ^ 2
        else 0 := by
    rw [gridCircuit_eval_apply]
    by_cases h : ∀ i : Fin n, y (Fin.castAdd (n * m) i) =
        decide (∀ j : Fin m, y (gridColEmb n m j i) = true)
    · rw [ite_eq_left h, ite_eq_left h, one_mul, norm_prod, Finset.prod_pow]
    · rw [ite_eq_right h, ite_eq_right h, zero_mul, norm_zero, zero_pow two_ne_zero]
  rw [Finset.sum_congr rfl fun y _ => hterm y, ← Finset.sum_filter]
  refine Finset.sum_bij (fun y _ => fun j i => y (gridColEmb n m j i)) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    convert hy.1 using 1
    funext i; exact (hy.2 i).symm
  · intro y₁ hy₁ y₂ hy₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
    apply (splitGrid n m).injective
    refine Prod.ext (funext fun i => ?_) (funext fun j => funext fun i => ?_)
    · simp only [splitGrid, Equiv.coe_fn_mk, hy₁.2 i, hy₂.2 i]
      congr 1; exact propext ⟨fun hc j => by simpa [← congrFun (congrFun h j) i] using hc j,
        fun hc j => by simpa [congrFun (congrFun h j) i] using hc j⟩
    · exact congrFun (congrFun h j) i
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine ⟨(splitGrid n m).symm (fun i => decide (∀ j : Fin m, z j i = true), z), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : ∀ i, (splitGrid n m).symm (fun i => decide (∀ j : Fin m, z j i = true), z)
          (Fin.castAdd (n * m) i) = decide (∀ j : Fin m, z j i = true) := fun i =>
        congrFun (congrArg Prod.fst ((splitGrid n m).apply_symm_apply _)) i
      have h2 : ∀ j i, (splitGrid n m).symm (fun i => decide (∀ j : Fin m, z j i = true), z)
          (gridColEmb n m j i) = z j i := fun j i =>
        congrFun (congrFun (congrArg Prod.snd ((splitGrid n m).apply_symm_apply _)) j) i
      refine ⟨by simpa [h1] using hz, fun i => by simp [h1, h2]⟩
    · funext j i
      exact congrFun (congrFun (congrArg Prod.snd ((splitGrid n m).apply_symm_apply _)) j) i
  · intro y _; rfl

/-- Exact target probabilities of `gridCircuit hn S m`:
- `P[target = 1^n] = p_1 ^ m`,
- `P[target = 0^n] ≥ (p_0 + p_1) ^ m - p_1 ^ m`,
- and when `1 ≤ m`, `P[target ∉ {0^n, 1^n}] ≥ m * (1 - p_0 - p_1) * p_1 ^ (m - 1)`. -/
theorem gridCircuit_outcome_bounds {n : ℕ} (hn : 0 < n) {S : Finset (Fin n → Bool)}
    (hS : IsParityRestricted S) (m : ℕ) :
    let r : ℝ := (S.card : ℝ) / (2 ^ n : ℝ)
    let γ₀ : ℝ := (1 - 2 * r) ^ 2
    let γ₁ : ℝ := (2 * r) ^ 2
    let p₀ : ℝ := 4 * γ₀ * γ₁
    let p₁ : ℝ := (1 - 2 * γ₁) ^ 2
    let Ψ := (gridCircuit hn S m).eval (ket fun _ => false)
    measureProb Ψ (Finset.univ.filter fun y => ∀ i : Fin n, y (Fin.castAdd (n * m) i) = true) =
      p₁ ^ m ∧
    (p₀ + p₁) ^ m - p₁ ^ m ≤
      measureProb Ψ (Finset.univ.filter fun y => ∀ i : Fin n, y (Fin.castAdd (n * m) i) = false) ∧
    (1 ≤ m →
      (m : ℝ) * (1 - p₀ - p₁) * p₁ ^ (m - 1) ≤
        measureProb Ψ (Finset.univ.filter fun y =>
          ¬(∀ i : Fin n, y (Fin.castAdd (n * m) i) = false) ∧
          ¬(∀ i : Fin n, y (Fin.castAdd (n * m) i) = true))) := by
  intro r γ₀ γ₁ p₀ p₁ Ψ
  let φ := (reflectPsiCircuit hn S).eval (ket fun _ => true)
  obtain ⟨hp0, hp1⟩ := reflectPsiCircuit_probs hn hS
  have hnormφ : (∑ w : Fin n → Bool, ‖φ.ofLp w‖ ^ 2) = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, (reflectPsiCircuit hn S).norm_eval, norm_ket, one_pow]
  have h01 : (fun _ : Fin n => false) ≠ (fun _ : Fin n => true) := fun h => by
    have := congrFun h ⟨0, hn⟩; simp at this
  have hgood_sum : (∑ w ∈ ({(fun _ => false), (fun _ => true)} : Finset (Fin n → Bool)),
      ‖φ.ofLp w‖ ^ 2) = p₀ + p₁ := by
    rw [Finset.sum_pair h01, hp0, hp1]
  have hbad_sum : (∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool =>
      w ≠ (fun _ => false) ∧ w ≠ (fun _ => true)), ‖φ.ofLp w‖ ^ 2) = 1 - p₀ - p₁ := by
    have hcompl : (Finset.univ.filter fun w : Fin n → Bool =>
        w ≠ (fun _ => false) ∧ w ≠ (fun _ => true)) =
        Finset.univ \ {(fun _ => false), (fun _ => true)} := by
      ext w; simp
    have hs := Finset.sum_sdiff
      (Finset.subset_univ ({(fun _ => false), (fun _ => true)} : Finset (Fin n → Bool)))
      (f := fun w => ‖φ.ofLp w‖ ^ 2)
    rw [hgood_sum, hnormφ] at hs
    rw [hcompl]; linarith
  refine ⟨?_, ?_, ?_⟩
  · -- `P[target = 1^n] = p_1 ^ m`
    have h := gridCircuit_targetProb hn S m (fun t => ∀ i : Fin n, t i = true)
    dsimp only at h
    rw [h]
    have hfilt : (Finset.univ.filter fun z : Fin m → Fin n → Bool =>
        ∀ i : Fin n, decide (∀ j : Fin m, z j i = true) = true) =
        {fun _ _ => true} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_singleton]
      constructor
      · intro hz; funext j i; exact hz i j
      · intro hz; subst hz; simp
    rw [hfilt, Finset.sum_singleton, Finset.prod_congr rfl fun j _ => hp1, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  · -- `P[target = 0^n] ≥ (p_0 + p_1)^m - p_1^m`
    have h := gridCircuit_targetProb hn S m (fun t => ∀ i : Fin n, t i = false)
    dsimp only at h
    rw [h]
    let goodSet : Finset (Fin m → Fin n → Bool) :=
      Finset.univ.filter fun z =>
        (∀ j : Fin m, z j = (fun _ => false) ∨ z j = (fun _ => true)) ∧
        z ≠ (fun _ _ => true)
    have hsub : goodSet ⊆ Finset.univ.filter (fun z : Fin m → Fin n → Bool =>
        ∀ i : Fin n, decide (∀ j : Fin m, z j i = true) = false) := by
      intro z hz
      simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not,
        not_forall] at hz ⊢
      have hex : ∃ j : Fin m, z j = fun _ => false := by
        by_contra hall; push Not at hall
        apply hz.2; funext j
        exact (hz.1 j).resolve_left (hall j)
      obtain ⟨j₀, hj₀⟩ := hex
      intro i; exact ⟨j₀, by simp [hj₀]⟩
    have hle : (∑ z ∈ goodSet, ∏ j : Fin m, ‖φ.ofLp (z j)‖ ^ 2) ≤
        ∑ z ∈ Finset.univ.filter (fun z : Fin m → Fin n → Bool =>
          ∀ i : Fin n, decide (∀ j : Fin m, z j i = true) = false),
        ∏ j : Fin m, ‖φ.ofLp (z j)‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        Finset.prod_nonneg fun _ _ => sq_nonneg _
    have hall_good : (∑ z ∈ Finset.univ.filter (fun z : Fin m → Fin n → Bool =>
        ∀ j : Fin m, z j = (fun _ => false) ∨ z j = (fun _ => true)),
        ∏ j : Fin m, ‖φ.ofLp (z j)‖ ^ 2) = (p₀ + p₁) ^ m := by
      have hpi : (Finset.univ.filter fun z : Fin m → Fin n → Bool =>
          ∀ j : Fin m, z j = (fun _ => false) ∨ z j = (fun _ => true)) =
          Fintype.piFinset fun _ : Fin m =>
            ({(fun _ => false), (fun _ => true)} : Finset (Fin n → Bool)) := by
        ext z; simp [Fintype.mem_piFinset]
      rw [hpi, ← Finset.prod_univ_sum (f := fun (_ : Fin m) (w : Fin n → Bool) => ‖φ.ofLp w‖ ^ 2)]
      simp [hgood_sum]
    have hgood_eq : (∑ z ∈ goodSet, ∏ j : Fin m, ‖φ.ofLp (z j)‖ ^ 2) = (p₀ + p₁) ^ m - p₁ ^ m := by
      have hmem1 : (fun _ : Fin m => fun _ : Fin n => true) ∈
          Finset.univ.filter (fun z : Fin m → Fin n → Bool =>
            ∀ j : Fin m, z j = (fun _ => false) ∨ z j = (fun _ => true)) := by simp
      have herase : goodSet =
          (Finset.univ.filter fun z : Fin m → Fin n → Bool =>
            ∀ j : Fin m, z j = (fun _ => false) ∨ z j = (fun _ => true)).erase
            (fun _ _ => true) := by
        ext z; simp [goodSet, and_comm]
      rw [herase, Finset.sum_erase_eq_sub hmem1, hall_good]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hp1]
    linarith
  · -- Sharpness lower bound when `1 ≤ m`: single-bad-column disjoint events
    intro hm
    have h := gridCircuit_targetProb hn S m
      (fun t => ¬(∀ i : Fin n, t i = false) ∧ ¬(∀ i : Fin n, t i = true))
    dsimp only at h
    rw [h]
    let badW : Finset (Fin n → Bool) := Finset.univ.filter fun w =>
      w ≠ (fun _ => false) ∧ w ≠ (fun _ => true)
    let singleBad (j₀ : Fin m) : Finset (Fin m → Fin n → Bool) :=
      Finset.univ.filter fun z => z j₀ ∈ badW ∧ ∀ j : Fin m, j ≠ j₀ → z j = fun _ => true
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) singleBad := by
      intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [singleBad, badW, Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
      exact hz1.1.2 (hz2.2 j₁ hne)
    have hsub : Finset.univ.biUnion singleBad ⊆ Finset.univ.filter (fun z : Fin m → Fin n → Bool =>
        ¬(∀ i : Fin n, decide (∀ j : Fin m, z j i = true) = false) ∧
        ¬(∀ i : Fin n, decide (∀ j : Fin m, z j i = true) = true)) := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨j₀, _, hz0⟩
      simp only [singleBad, badW, Finset.mem_filter, Finset.mem_univ, true_and] at hz0 ⊢
      have ht_eq (i : Fin n) : decide (∀ j : Fin m, z j i = true) = z j₀ i := by
        cases hzi : z j₀ i
        · exact decide_eq_false fun hall => by have := hall j₀; simp [hzi] at this
        · refine decide_eq_true fun j => ?_
          by_cases hj : j = j₀
          · subst hj; exact hzi
          · rw [hz0.2 j hj]
      simp only [ht_eq]
      exact ⟨fun h0 => hz0.1.1 (funext h0), fun h1 => hz0.1.2 (funext h1)⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun z : Fin m → Fin n → Bool => ∏ j : Fin m, ‖φ.ofLp (z j)‖ ^ 2) hsub
      (fun _ _ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _)
    rw [Finset.sum_biUnion (fun a ha b hb hab => hdisj ha hb hab)] at hle
    have hsum_j0 (j₀ : Fin m) :
        (∑ z ∈ singleBad j₀, ∏ j : Fin m, ‖φ.ofLp (z j)‖ ^ 2) =
          (1 - p₀ - p₁) * p₁ ^ (m - 1) := by
      have hbij : (∑ z ∈ singleBad j₀, ∏ j : Fin m, ‖φ.ofLp (z j)‖ ^ 2) =
          ∑ w ∈ badW, ‖φ.ofLp w‖ ^ 2 * p₁ ^ (m - 1) := by
        refine Finset.sum_bij (fun z _ => z j₀) ?_ ?_ ?_ ?_
        · intro z hz; exact (Finset.mem_filter.mp hz).2.1
        · intro z₁ hz1 z₂ hz2 heq
          simp only [singleBad, Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
          funext j
          by_cases hj : j = j₀
          · subst hj; exact heq
          · rw [hz1.2 j hj, hz2.2 j hj]
        · intro w hw
          refine ⟨Function.update (fun _ => fun _ => true) j₀ w, ?_, Function.update_self ..⟩
          simp only [singleBad, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.update_self]
          exact ⟨hw, fun j hj => Function.update_of_ne hj w (fun _ => fun _ => true)⟩
        · intro z hz
          simp only [singleBad, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
          congr 1
          have hprod : (∏ j ∈ Finset.univ.erase j₀, ‖φ.ofLp (z j)‖ ^ 2) =
              ∏ _j ∈ Finset.univ.erase j₀, p₁ :=
            Finset.prod_congr rfl fun j hj => by rw [hz.2 j (Finset.ne_of_mem_erase hj), hp1]
          rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
            Finset.card_univ, Fintype.card_fin]
      rw [hbij, ← Finset.sum_mul, hbad_sum]
    rw [Finset.sum_congr rfl fun j₀ _ => hsum_j0 j₀, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc] at hle
    exact hle

/-! ### Elementary Real Analysis Lemmas for Theorem `GRID` -/

private theorem exp_neg_one_lt : Real.exp (-1) < 961 / 2048 := by
  have hhalf : (3 : ℝ) / 2 ≤ Real.exp (1 / 2) := by
    have := Real.add_one_le_exp ((1 : ℝ) / 2); linarith
  have h1 : (9 : ℝ) / 4 ≤ Real.exp 1 := by
    have hsq : ((3 : ℝ) / 2) ^ 2 ≤ (Real.exp (1 / 2)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hhalf 2
    rw [sq, sq, ← Real.exp_add, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num] at hsq
    linarith
  rw [Real.exp_neg]
  have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  rw [inv_lt_comm₀ hpos (by norm_num)]
  linarith

private theorem three_fifths_lt_log_two : (3 : ℝ) / 5 < Real.log 2 := by
  have hq : (4 : ℝ) / 5 ≤ Real.exp (-(1 / 5 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 5 : ℝ)); linarith
  have hcube : ((4 : ℝ) / 5) ^ 3 ≤ (Real.exp (-(1 / 5 : ℝ))) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hq 3
  have hexp3 : (Real.exp (-(1 / 5 : ℝ))) ^ 3 = (Real.exp ((3 : ℝ) / 5))⁻¹ := by
    rw [← Real.exp_nat_mul, show (3 : ℕ) * -(1 / 5 : ℝ) = -((3 : ℝ) / 5) by norm_num, Real.exp_neg]
  rw [hexp3] at hcube
  have hexp : Real.exp ((3 : ℝ) / 5) < 2 := by
    have hpos : (0 : ℝ) < Real.exp ((3 : ℝ) / 5) := Real.exp_pos _
    have hle : Real.exp ((3 : ℝ) / 5) ≤ 125 / 64 := by
      have hinv : (64 : ℝ) / 125 ≤ (Real.exp ((3 : ℝ) / 5))⁻¹ := by norm_num at hcube; linarith
      rw [le_inv_comm₀ (by norm_num) hpos] at hinv
      linarith
    linarith
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
  exact hexp

/-- Chosen column count `m = ⌈-ln 2 / (2 ln(1 - 2 γ_1))⌉` for Theorem `GRID` (`main.tex:375`,
repaired from nearest-integer rounding to ceiling so `(1 - 2 γ_1)^{2m} ≤ 1/2` holds cleanly). -/
noncomputable def gridColumns (n cardS : ℕ) : ℕ :=
  let r : ℝ := (cardS : ℝ) / (2 ^ n : ℝ)
  let γ₁ : ℝ := (2 * r) ^ 2
  Nat.ceil (-Real.log 2 / (2 * Real.log (1 - 2 * γ₁)))

private theorem gridColumns_spec {n cardS : ℕ} (hpos : 1 ≤ cardS) (hle : 16 * cardS ≤ 2 ^ n) :
    let r : ℝ := (cardS : ℝ) / (2 ^ n : ℝ)
    let γ₁ : ℝ := (2 * r) ^ 2
    let m : ℕ := gridColumns n cardS
    1 ≤ m ∧
    (1 : ℝ) / 2 - 2 * γ₁ < (1 - 2 * γ₁) ^ (2 * m) ∧
    (1 - 2 * γ₁) ^ (2 * m) ≤ 1 / 2 ∧
    (1 : ℝ) / 2 < 4 * (m : ℝ) * γ₁ ∧
    4 * (m : ℝ) * γ₁ < 1 ∧
    16 * cardS ^ 2 * m ≤ 2 ^ (2 * n) := by
  intro r γ₁ m
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_le : r ≤ 1 / 16 := by
    dsimp only [r]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (16 : ℝ) * (cardS : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast hle
    linarith
  have hγ1_pos : 0 < γ₁ := by dsimp only [γ₁]; positivity
  have hγ1_le : γ₁ ≤ 1 / 64 := by
    dsimp only [γ₁]; nlinarith
  have hbase_pos : 0 < 1 - 2 * γ₁ := by linarith
  have hbase_lt1 : 1 - 2 * γ₁ < 1 := by linarith
  have hlog_neg : Real.log (1 - 2 * γ₁) < 0 := Real.log_neg hbase_pos hbase_lt1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let x : ℝ := -Real.log 2 / (2 * Real.log (1 - 2 * γ₁))
  have hx_pos : 0 < x := div_pos_of_neg_of_neg (neg_lt_zero.mpr hlog2_pos) (by linarith)
  have hm_ge_x : x ≤ (m : ℝ) := Nat.le_ceil x
  have hm_lt_x1 : (m : ℝ) < x + 1 := by
    have := Nat.ceil_lt_add_one hx_pos.le
    exact this
  have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have : (m : ℝ) = 0 := by exact_mod_cast h0
    linarith)
  -- Express `(1 - 2 γ_1)^(2m) = exp (2m * log(1 - 2 γ_1))`
  have hpow_exp : (1 - 2 * γ₁) ^ (2 * m) = Real.exp ((2 * (m : ℝ)) * Real.log (1 - 2 * γ₁)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos]
    congr 1; push_cast; ring
  have h2x_log : 2 * x * Real.log (1 - 2 * γ₁) = -Real.log 2 := by
    dsimp only [x]
    have hne : Real.log (1 - 2 * γ₁) ≠ 0 := hlog_neg.ne
    field_simp [hne]
  have hp1_le_half : (1 - 2 * γ₁) ^ (2 * m) ≤ 1 / 2 := by
    rw [hpow_exp]
    have harg : 2 * (m : ℝ) * Real.log (1 - 2 * γ₁) ≤ -Real.log 2 := by
      rw [← h2x_log]; nlinarith
    calc
      Real.exp (2 * (m : ℝ) * Real.log (1 - 2 * γ₁)) ≤ Real.exp (-Real.log 2) :=
        Real.exp_le_exp.mpr harg
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hp1_gt : 1 / 2 * (1 - 2 * γ₁) ^ 2 < (1 - 2 * γ₁) ^ (2 * m) := by
    rw [hpow_exp]
    have harg : -Real.log 2 + 2 * Real.log (1 - 2 * γ₁) < 2 * (m : ℝ) * Real.log (1 - 2 * γ₁) := by
      rw [← h2x_log]; nlinarith
    calc
      1 / 2 * (1 - 2 * γ₁) ^ 2
          = Real.exp (-Real.log 2 + 2 * Real.log (1 - 2 * γ₁)) := by
            rw [Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num),
              show 2 * Real.log (1 - 2 * γ₁) =
                Real.log (1 - 2 * γ₁) + Real.log (1 - 2 * γ₁) by ring,
              Real.exp_add, Real.exp_log hbase_pos]
            ring
      _ < Real.exp (2 * (m : ℝ) * Real.log (1 - 2 * γ₁)) := Real.exp_lt_exp.mpr harg
  have hp1_gt_lin : 1 / 2 - 2 * γ₁ < (1 - 2 * γ₁) ^ (2 * m) := by
    nlinarith [sq_nonneg γ₁]
  have h4mγ_lt1 : 4 * (m : ℝ) * γ₁ < 1 := by
    have hle_exp : (1 - 2 * γ₁) ^ (2 * m) ≤ Real.exp (-(4 * (m : ℝ) * γ₁)) := by
      have h1 : 1 - 2 * γ₁ ≤ Real.exp (-2 * γ₁) := by
        have := Real.add_one_le_exp (-2 * γ₁); linarith
      have h2 := pow_le_pow_left₀ hbase_pos.le h1 (2 * m)
      rw [← Real.exp_nat_mul] at h2
      convert h2 using 2; push_cast; ring
    have hlt_exp : Real.exp (-1) < Real.exp (-(4 * (m : ℝ) * γ₁)) := by
      have h31 : (961 : ℝ) / 2048 ≤ 1 / 2 * (1 - 2 * γ₁) ^ 2 := by nlinarith
      linarith [exp_neg_one_lt]
    have := Real.exp_lt_exp.mp hlt_exp
    linarith
  have h4mγ_gt_half : 1 / 2 < 4 * (m : ℝ) * γ₁ := by
    have hlog_lb : -(2 * γ₁ / (1 - 2 * γ₁)) ≤ Real.log (1 - 2 * γ₁) := by
      have h1 : Real.log ((1 - 2 * γ₁)⁻¹) ≤ (1 - 2 * γ₁)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr hbase_pos)
      rw [Real.log_inv] at h1
      have h2 : (1 - 2 * γ₁)⁻¹ - 1 = 2 * γ₁ / (1 - 2 * γ₁) := by
        field_simp [hbase_pos.ne']; ring
      linarith
    have hprod : Real.log 2 ≤ 2 * (m : ℝ) * (-Real.log (1 - 2 * γ₁)) := by
      have h1 : -Real.log 2 ≥ 2 * (m : ℝ) * Real.log (1 - 2 * γ₁) := by
        rw [← h2x_log]; nlinarith
      linarith
    have hupper : -Real.log (1 - 2 * γ₁) ≤ (64 : ℝ) / 31 * γ₁ := by
      have h1 : 2 * γ₁ / (1 - 2 * γ₁) ≤ (64 : ℝ) / 31 * γ₁ := by
        rw [div_le_iff₀ hbase_pos]; nlinarith
      linarith
    have h2 : Real.log 2 ≤ (128 : ℝ) / 31 * ((m : ℝ) * γ₁) := by
      have := mul_le_mul_of_nonneg_left hupper (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ))
      linarith
    linarith [three_fifths_lt_log_two]
  have hsize_nat : 16 * cardS ^ 2 * m ≤ 2 ^ (2 * n) := by
    have hreal : (16 * (cardS : ℝ) ^ 2 * (m : ℝ)) < (2 ^ (2 * n) : ℝ) := by
      have h4 : 4 * (m : ℝ) * (2 * ((cardS : ℝ) / (2 ^ n : ℝ))) ^ 2 < 1 := h4mγ_lt1
      have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) ^ 2 := by positivity
      have hrew : 4 * (m : ℝ) * (2 * ((cardS : ℝ) / (2 ^ n : ℝ))) ^ 2 =
          (16 * (cardS : ℝ) ^ 2 * (m : ℝ)) / ((2 ^ n : ℝ) ^ 2) := by ring
      rw [hrew, div_lt_one h2n_pos] at h4
      have h2pow : (2 ^ n : ℝ) ^ 2 = (2 ^ (2 * n) : ℝ) := by rw [← pow_mul, mul_comm n 2]
      linarith
    have hreal' : ((16 * cardS ^ 2 * m : ℕ) : ℝ) ≤ ((2 ^ (2 * n) : ℕ) : ℝ) := by
      push_cast; exact hreal.le
    exact_mod_cast hreal'
  exact ⟨hm_pos, hp1_gt_lin, hp1_le_half, h4mγ_gt_half, h4mγ_lt1, hsize_nat⟩

/-! ### Repaired Theorem `GRID` and Sharpness Witness (`main.tex:343-397`) -/

/-- **Repaired Theorem `GRID` (`main.tex:343-397`)**: for any nonempty parity-restricted set
`S ⊆ {0, 1}^n` with `16 * |S| ≤ 2^n` (i.e. `|S| ≤ 2^{n-4}`), `gridCircuit hn S (gridColumns n |S|)`
is a depth-`4`, size-`≤ n + 3 m` (`16 |S|^2 m ≤ 2^{2n}`) `QAC_S` circuit preparing an
`(8 * |S| / 2^n)`-approximate (`= |S| / 2^{n-3}`) `n`-nekomata. -/
theorem theorem_grid {n : ℕ} (hn : 0 < n) {S : Finset (Fin n → Bool)}
    (hS : IsParityRestricted S) (hne : S.Nonempty) (hcard : 16 * S.card ≤ 2 ^ n) :
    let m := gridColumns n S.card
    let C := gridCircuit hn S m
    C.depth ≤ 4 ∧
    C.size ≤ n + 3 * m ∧
    16 * S.card ^ 2 * m ≤ 2 ^ (2 * n) ∧
    C.IsOver (qacParityRestrictedGates S) ∧
    IsApproxNekomata n (n * m) (8 * (S.card : ℝ) / (2 ^ n : ℝ))
      (C.eval (ket fun _ => false)) := by
  intro m C
  have hpos : 1 ≤ S.card := Finset.one_le_card.mpr hne
  obtain ⟨_hm1, hp1_gt, hp1_le, _h4gt, h4lt, hsize⟩ := gridColumns_spec hpos hcard
  refine ⟨depth_gridCircuit_le hn S m, size_gridCircuit_le hn S m, hsize,
    isOver_gridCircuit hn S m, ?_⟩
  obtain ⟨hP1, hP0, _⟩ := gridCircuit_outcome_bounds hn hS m
  let r : ℝ := (S.card : ℝ) / (2 ^ n : ℝ)
  let γ₀ : ℝ := (1 - 2 * r) ^ 2
  let γ₁ : ℝ := (2 * r) ^ 2
  let p₀ : ℝ := 4 * γ₀ * γ₁
  let p₁ : ℝ := (1 - 2 * γ₁) ^ 2
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_le : r ≤ 1 / 16 := by
    dsimp only [r]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (16 : ℝ) * (S.card : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast hcard
    linarith
  have h1_sub_p : 1 - p₀ - p₁ = 4 * γ₁ * (1 - γ₀ - γ₁) := by
    dsimp only [p₀, p₁]; ring
  have h1_sub_γ : 1 - γ₀ - γ₁ = 4 * r * (1 - 2 * r) := by
    dsimp only [γ₀, γ₁]; ring
  have hbad_nn : 0 ≤ 1 - p₀ - p₁ := by
    rw [h1_sub_p, h1_sub_γ]; dsimp only [γ₁]; nlinarith
  have hbad_le1 : 1 - p₀ - p₁ ≤ 1 := by
    dsimp only [p₀, p₁, γ₀, γ₁]; nlinarith
  have hbern : 1 - (m : ℝ) * (1 - p₀ - p₁) ≤ (p₀ + p₁) ^ m := by
    have hgen : ∀ k : ℕ, 1 - (k : ℝ) * (1 - p₀ - p₁) ≤ (p₀ + p₁) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hsum_nn : 0 ≤ p₀ + p₁ := by linarith
        have hstep := mul_le_mul_of_nonneg_right ih hsum_nn
        rw [pow_succ]
        push_cast
        nlinarith [sq_nonneg (1 - p₀ - p₁)]
    exact hgen m
  have hbad_bound : (m : ℝ) * (1 - p₀ - p₁) ≤ 4 * r := by
    rw [h1_sub_p, h1_sub_γ, show (m : ℝ) * (4 * γ₁ * (4 * r * (1 - 2 * r))) =
        (4 * (m : ℝ) * γ₁) * (4 * r * (1 - 2 * r)) by ring]
    have h1 : 4 * r * (1 - 2 * r) ≤ 4 * r := by nlinarith
    nlinarith
  have h0_bound : 1 / 2 - 4 * r ≤
      measureProb (C.eval (ket fun _ => false))
        (Finset.univ.filter fun y => ∀ i : Fin n, y (Fin.castAdd (n * m) i) = false) := by
    have hP1_le : p₁ ^ m ≤ 1 / 2 := by
      dsimp only [p₁]; rw [← pow_mul]; exact hp1_le
    linarith
  have h1_bound : 1 / 2 - 4 * r ≤
      measureProb (C.eval (ket fun _ => false))
        (Finset.univ.filter fun y => ∀ i : Fin n, y (Fin.castAdd (n * m) i) = true) := by
    rw [hP1]
    have hP1_gt : 1 / 2 - 2 * γ₁ < p₁ ^ m := by
      dsimp only [p₁]; rw [← pow_mul]; exact hp1_gt
    have h2γ : 2 * γ₁ ≤ 4 * r := by dsimp only [γ₁]; nlinarith
    linarith
  have hnek := lemma_approx_nek hn (C.eval (ket fun _ => false)) (4 * r) h0_bound h1_bound
  simpa only [r, show 2 * (4 * ((S.card : ℝ) / (2 ^ n : ℝ))) =
    8 * (S.card : ℝ) / (2 ^ n : ℝ) by ring] using hnek

/-- **Sharpness witness for Theorem `GRID` (`main.tex:343-397`)**: for every nonempty
parity-restricted `S ⊆ {0, 1}^n` (`n ≥ 1`, `16 * |S| ≤ 2^n`), the grid state
`Ψ = (gridCircuit hn S (gridColumns n |S|)).eval |0⟩` has bad-target probability at least
`|S| / (4 * 2^n)`, so every target-aligned `n`-nekomata `ν = mkNekomata ψ₀ ψ₁` has infidelity
`1 - |⟨ν | Ψ⟩|^2 ≥ |S| / (4 * 2^n)` (`Ω(|S| 2^{-n})`). -/
theorem theorem_grid_sharpness {n : ℕ} (hn : 0 < n) {S : Finset (Fin n → Bool)}
    (hS : IsParityRestricted S) (hne : S.Nonempty) (hcard : 16 * S.card ≤ 2 ^ n) :
    let m := gridColumns n S.card
    let Ψ := (gridCircuit hn S m).eval (ket fun _ => false)
    (S.card : ℝ) / (4 * (2 ^ n : ℝ)) ≤
      measureProb Ψ (Finset.univ.filter fun y =>
        ¬(∀ i : Fin n, y (Fin.castAdd (n * m) i) = false) ∧
        ¬(∀ i : Fin n, y (Fin.castAdd (n * m) i) = true)) ∧
    ∀ (ψ₀ ψ₁ : Qubits (n * m)), ‖ψ₀‖ = 1 → ‖ψ₁‖ = 1 →
      (S.card : ℝ) / (4 * (2 ^ n : ℝ)) ≤
        1 - ‖inner ℂ (mkNekomata (n := n) ψ₀ ψ₁) Ψ‖ ^ 2 := by
  intro m Ψ
  have hpos : 1 ≤ S.card := Finset.one_le_card.mpr hne
  obtain ⟨hm1, hp1_gt, _hp1_le, h4gt, _h4lt, _hsize⟩ := gridColumns_spec hpos hcard
  obtain ⟨_hP1, _hP0, hbad⟩ := gridCircuit_outcome_bounds hn hS m
  let r : ℝ := (S.card : ℝ) / (2 ^ n : ℝ)
  let γ₀ : ℝ := (1 - 2 * r) ^ 2
  let γ₁ : ℝ := (2 * r) ^ 2
  let p₀ : ℝ := 4 * γ₀ * γ₁
  let p₁ : ℝ := (1 - 2 * γ₁) ^ 2
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_le : r ≤ 1 / 16 := by
    dsimp only [r]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (16 : ℝ) * (S.card : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast hcard
    linarith
  have hγ1_le : γ₁ ≤ 1 / 64 := by dsimp only [γ₁]; nlinarith
  have hp1_le1 : p₁ ≤ 1 := by dsimp only [p₁]; nlinarith
  have hp1_nn : 0 ≤ p₁ := sq_nonneg _
  have hp1_pow_ge : 1 / 4 ≤ p₁ ^ (m - 1) := by
    have h1 : p₁ ^ m ≤ p₁ ^ (m - 1) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, pow_succ]
      nlinarith [pow_nonneg hp1_nn (m - 1)]
    have h2 : 1 / 4 ≤ p₁ ^ m := by
      dsimp only [p₁]; rw [← pow_mul]; linarith
    linarith
  have h1_sub_p : 1 - p₀ - p₁ = 4 * γ₁ * (4 * r * (1 - 2 * r)) := by
    dsimp only [p₀, p₁, γ₀, γ₁]; ring
  have hbad_lb : r / 4 ≤ (m : ℝ) * (1 - p₀ - p₁) * p₁ ^ (m - 1) := by
    rw [h1_sub_p]
    have hrew : (m : ℝ) * (4 * γ₁ * (4 * r * (1 - 2 * r))) * p₁ ^ (m - 1) =
        (4 * (m : ℝ) * γ₁) * (4 * r * (1 - 2 * r)) * p₁ ^ (m - 1) := by ring
    rw [hrew]
    have h4r : 7 / 2 * r ≤ 4 * r * (1 - 2 * r) := by nlinarith
    have hprod1 : 7 / 4 * r ≤ (4 * (m : ℝ) * γ₁) * (4 * r * (1 - 2 * r)) := by nlinarith
    nlinarith
  have hbad_final : (S.card : ℝ) / (4 * (2 ^ n : ℝ)) ≤
      measureProb Ψ (Finset.univ.filter fun y =>
        ¬(∀ i : Fin n, y (Fin.castAdd (n * m) i) = false) ∧
        ¬(∀ i : Fin n, y (Fin.castAdd (n * m) i) = true)) := by
    have hrew : (S.card : ℝ) / (4 * (2 ^ n : ℝ)) = r / 4 := by dsimp only [r]; ring
    rw [hrew]
    exact hbad_lb.trans (hbad hm1)
  refine ⟨hbad_final, fun ψ₀ ψ₁ h₀ h₁ => ?_⟩
  -- Bound `‖inner ℂ (mkNekomata ψ₀ ψ₁) Ψ‖ ^ 2 ≤ 1 - measureProb Ψ Sbad`
  let Sgood : Finset (Fin (n + n * m) → Bool) := Finset.univ.filter fun y =>
    (∀ i : Fin n, y (Fin.castAdd (n * m) i) = false) ∨
    (∀ i : Fin n, y (Fin.castAdd (n * m) i) = true)
  let Sbad : Finset (Fin (n + n * m) → Bool) := Finset.univ.filter fun y =>
    ¬(∀ i : Fin n, y (Fin.castAdd (n * m) i) = false) ∧
    ¬(∀ i : Fin n, y (Fin.castAdd (n * m) i) = true)
  let Ψgood : Qubits (n + n * m) := WithLp.toLp 2 fun y => if y ∈ Sgood then Ψ.ofLp y else 0
  have hsupp : ∀ y : Fin (n + n * m) → Bool, y ∉ Sgood →
      (mkNekomata (n := n) ψ₀ ψ₁).ofLp y = 0 := by
    intro y hy
    simp only [Sgood, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hy
    rw [mkNekomata_eq, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply,
      tensorQubits_apply, tensorQubits_apply, ket_apply, ket_apply]
    have h0 : (fun i : Fin n => y (Fin.castAdd (n * m) i)) ≠ fun _ => false := fun h =>
      hy.1 fun i => congrFun h i
    have h1 : (fun i : Fin n => y (Fin.castAdd (n * m) i)) ≠ fun _ => true := fun h =>
      hy.2 fun i => congrFun h i
    rw [ite_eq_right h0, ite_eq_right h1]; simp
  have hinner_eq : inner ℂ (mkNekomata (n := n) ψ₀ ψ₁) Ψ =
      inner ℂ (mkNekomata (n := n) ψ₀ ψ₁) Ψgood := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Ψgood]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ Sgood
    · simp [hy]
    · simp [hy, hsupp y hy]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (mkNekomata (n := n) ψ₀ ψ₁) Ψgood
  rw [norm_mkNekomata hn h₀ h₁, one_mul] at hcs
  have hsq : ‖inner ℂ (mkNekomata (n := n) ψ₀ ψ₁) Ψ‖ ^ 2 ≤ ‖Ψgood‖ ^ 2 := by
    rw [hinner_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) hcs 2
  have hgood_sq : ‖Ψgood‖ ^ 2 = measureProb Ψ Sgood := by
    rw [EuclideanSpace.norm_sq_eq, measureProb]
    simp only [Ψgood, apply_ite (‖·‖ ^ 2), norm_zero, zero_pow two_ne_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hnormΨ : ‖Ψ‖ = 1 := by dsimp only [Ψ]; rw [(gridCircuit hn S m).norm_eval, norm_ket]
  have hcompl : Sgood = Finset.univ \ Sbad := by
    ext y; simp only [Sgood, Sbad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    tauto
  have hsum : measureProb Ψ Sgood + measureProb Ψ Sbad = 1 := by
    rw [hcompl, measureProb, measureProb, Finset.sum_sdiff (Finset.subset_univ _),
      ← measureProb, measureProb_univ, hnormΨ, one_pow]
  linarith

private theorem disproof_grid_quadratic_lt_r4 (C : ℝ) :
    ∃ (n : ℕ), 0 < n ∧ ∃ (S : Finset (Fin n → Bool)),
      IsParityRestricted S ∧ S.Nonempty ∧ 16 * S.card ≤ 2 ^ n ∧
      C * ((S.card : ℝ) / (2 ^ n : ℝ)) ^ 2 < (S.card : ℝ) / (4 * (2 ^ n : ℝ)) := by
  let k : ℕ := max 128 (Nat.ceil (max C 0) * 4 + 1) ^ 2
  let n : ℕ := 2 * k
  have hn : 0 < n := by dsimp only [n, k]; positivity
  let S : Finset (Fin n → Bool) := exactWeightSet n k
  have hcard_eq : S.card = k.centralBinom := by rw [card_exactWeightSet]; rfl
  have hne : S.Nonempty := Finset.card_pos.mp (by rw [hcard_eq]; exact Nat.centralBinom_pos k)
  have hub := Nat.centralBinom_mul_sqrt_le_four_pow k
  have h4k : (4 : ℝ) ^ k = (2 ^ n : ℝ) := by dsimp only [n]; rw [pow_mul]; norm_num
  have hr_le_inv_sqrt : (S.card : ℝ) / (2 ^ n : ℝ) ≤ 1 / Real.sqrt (2 * k + 1) := by
    rw [hcard_eq, ← h4k, div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact hub
  have h16 : 16 * S.card ≤ 2 ^ n := by
    have hsq16 : (16 : ℝ) ≤ Real.sqrt (2 * k + 1) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have hk128 : 128 ≤ k := by
        calc 128 ≤ 128 ^ 2 := by norm_num
          _ ≤ k := Nat.pow_le_pow_left (le_max_left _ _) 2
      have : (128 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk128
      linarith
    have hreal : (16 : ℝ) * (S.card : ℝ) ≤ (2 ^ n : ℝ) := by
      have h1 : (S.card : ℝ) * 16 ≤ (S.card : ℝ) * Real.sqrt (2 * k + 1) :=
        mul_le_mul_of_nonneg_left hsq16 (Nat.cast_nonneg _)
      rw [hcard_eq] at h1; rw [hcard_eq, ← h4k]; linarith
    exact_mod_cast hreal
  refine ⟨n, hn, S, isParityRestricted_exactWeightSet n k, hne, h16, ?_⟩
  have hr_pos : 0 < (S.card : ℝ) / (2 ^ n : ℝ) := by
    have : 0 < S.card := Finset.card_pos.mpr hne; positivity
  have hC_lt : C * ((S.card : ℝ) / (2 ^ n : ℝ)) < 1 / 4 := by
    have hC_le : C ≤ (Nat.ceil (max C 0) : ℝ) := (le_max_left C 0).trans (Nat.le_ceil _)
    have hsqrt_gt : 4 * (Nat.ceil (max C 0) : ℝ) < Real.sqrt (2 * k + 1) := by
      rw [Real.lt_sqrt (by positivity)]
      have hk_ge : (Nat.ceil (max C 0) * 4 + 1) ^ 2 ≤ k :=
        Nat.pow_le_pow_left (le_max_right _ _) 2
      have hk_real : ((Nat.ceil (max C 0) : ℝ) * 4 + 1) ^ 2 ≤ (k : ℝ) := by exact_mod_cast hk_ge
      nlinarith
    have h1 : C * ((S.card : ℝ) / (2 ^ n : ℝ)) ≤
        (Nat.ceil (max C 0) : ℝ) * (1 / Real.sqrt (2 * k + 1)) := by
      calc C * ((S.card : ℝ) / (2 ^ n : ℝ))
          ≤ (Nat.ceil (max C 0) : ℝ) * ((S.card : ℝ) / (2 ^ n : ℝ)) :=
            mul_le_mul_of_nonneg_right hC_le hr_pos.le
        _ ≤ (Nat.ceil (max C 0) : ℝ) * (1 / Real.sqrt (2 * k + 1)) :=
            mul_le_mul_of_nonneg_left hr_le_inv_sqrt (Nat.cast_nonneg _)
    have h2 : (Nat.ceil (max C 0) : ℝ) * (1 / Real.sqrt (2 * k + 1)) < 1 / 4 := by
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have h1 := mul_lt_mul_of_pos_right hC_lt hr_pos
  have hrew1 : C * ((S.card : ℝ) / (2 ^ n : ℝ)) * ((S.card : ℝ) / (2 ^ n : ℝ)) =
      C * ((S.card : ℝ) / (2 ^ n : ℝ)) ^ 2 := by ring
  have hrew2 : 1 / 4 * ((S.card : ℝ) / (2 ^ n : ℝ)) = (S.card : ℝ) / (4 * (2 ^ n : ℝ)) := by ring
  linarith

/-- **Refutation of the literal `O(|S|^2 2^{-2n})` error claim in Theorem `GRID`
(`main.tex:344`)**: for every constant `C : ℝ`, there exists an even `n ≥ 4` and a nonempty
parity-restricted set `S = exactWeightSet n (n / 2)` with `16 * |S| ≤ 2^n` whose grid state has
target-aligned nekomata infidelity strictly greater than `C * (|S| / 2^n)^2`. -/
theorem disproof_grid_quadratic_error (C : ℝ) :
    ∃ (n : ℕ) (hn : 0 < n) (S : Finset (Fin n → Bool)),
      IsParityRestricted S ∧ S.Nonempty ∧ 16 * S.card ≤ 2 ^ n ∧
      ∀ (ψ₀ ψ₁ : Qubits (n * gridColumns n S.card)), ‖ψ₀‖ = 1 → ‖ψ₁‖ = 1 →
        C * ((S.card : ℝ) / (2 ^ n : ℝ)) ^ 2 <
          1 - ‖inner ℂ (mkNekomata (n := n) ψ₀ ψ₁)
            ((gridCircuit hn S (gridColumns n S.card)).eval (ket fun _ => false))‖ ^ 2 := by
  obtain ⟨n, hn, S, hPR, hne, h16, hlt⟩ := disproof_grid_quadratic_lt_r4 C
  refine ⟨n, hn, S, hPR, hne, h16, fun ψ₀ ψ₁ h₀ h₁ => ?_⟩
  linarith [(theorem_grid_sharpness hn hPR hne h16).2 ψ₀ ψ₁ h₀ h₁]

private theorem gridCircuit_colAllOneProb {n : ℕ} (hn : 0 < n) {S : Finset (Fin n → Bool)}
    (hS : IsParityRestricted S) (m : ℕ) (j₀ : Fin m) :
    let r : ℝ := (S.card : ℝ) / (2 ^ n : ℝ)
    let γ₁ : ℝ := (2 * r) ^ 2
    let p₁ : ℝ := (1 - 2 * γ₁) ^ 2
    measureProb ((gridCircuit hn S m).eval (ket fun _ => false))
        (Finset.univ.filter fun y : Fin (n + n * m) → Bool =>
          ∀ i : Fin n, y (gridColEmb n m j₀ i) = true) = p₁ := by
  intro r γ₁ p₁
  let φ := (reflectPsiCircuit hn S).eval (ket fun _ => true)
  obtain ⟨_, hp1⟩ := reflectPsiCircuit_probs hn hS
  have hnormφ : (∑ w : Fin n → Bool, ‖φ.ofLp w‖ ^ 2) = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, (reflectPsiCircuit hn S).norm_eval, norm_ket, one_pow]
  rw [measureProb]
  have hterm (y : Fin (n + n * m) → Bool) :
      ‖((gridCircuit hn S m).eval (ket fun _ => false)).ofLp y‖ ^ 2 =
        if ∀ i : Fin n, y (Fin.castAdd (n * m) i) =
            decide (∀ j : Fin m, y (gridColEmb n m j i) = true) then
          ∏ j : Fin m, ‖φ.ofLp (fun i => y (gridColEmb n m j i))‖ ^ 2
        else 0 := by
    rw [gridCircuit_eval_apply]
    by_cases h : ∀ i : Fin n, y (Fin.castAdd (n * m) i) =
        decide (∀ j : Fin m, y (gridColEmb n m j i) = true)
    · rw [ite_eq_left h, ite_eq_left h, one_mul, norm_prod, Finset.prod_pow]
    · rw [ite_eq_right h, ite_eq_right h, zero_mul, norm_zero, zero_pow two_ne_zero]
  rw [Finset.sum_congr rfl fun y _ => hterm y, ← Finset.sum_filter]
  have hbij : (∑ y ∈ Finset.univ.filter (fun y : Fin (n + n * m) → Bool =>
        (∀ i : Fin n, y (gridColEmb n m j₀ i) = true) ∧
        (∀ i : Fin n, y (Fin.castAdd (n * m) i) =
          decide (∀ j : Fin m, y (gridColEmb n m j i) = true))),
        ∏ j : Fin m, ‖φ.ofLp (fun i => y (gridColEmb n m j i))‖ ^ 2) =
      ∑ z ∈ Finset.univ.filter (fun z : Fin m → Fin n → Bool => z j₀ = fun _ => true),
        ∏ j : Fin m, ‖φ.ofLp (z j)‖ ^ 2 := by
    refine Finset.sum_bij (fun y _ => fun j i => y (gridColEmb n m j i)) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact funext fun i => hy.1 i
    · intro y₁ hy₁ y₂ hy₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
      apply (splitGrid n m).injective
      refine Prod.ext (funext fun i => ?_) (funext fun j => funext fun i => ?_)
      · simp only [splitGrid, Equiv.coe_fn_mk, hy₁.2 i, hy₂.2 i]
        congr 1; exact propext ⟨fun hc j => by simpa [← congrFun (congrFun h j) i] using hc j,
          fun hc j => by simpa [congrFun (congrFun h j) i] using hc j⟩
      · exact congrFun (congrFun h j) i
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨(splitGrid n m).symm (fun i => decide (∀ j : Fin m, z j i = true), z), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : ∀ i, (splitGrid n m).symm (fun i => decide (∀ j : Fin m, z j i = true), z)
            (Fin.castAdd (n * m) i) = decide (∀ j : Fin m, z j i = true) := fun i =>
          congrFun (congrArg Prod.fst ((splitGrid n m).apply_symm_apply _)) i
        have h2 : ∀ j i, (splitGrid n m).symm (fun i => decide (∀ j : Fin m, z j i = true), z)
            (gridColEmb n m j i) = z j i := fun j i =>
          congrFun (congrFun (congrArg Prod.snd ((splitGrid n m).apply_symm_apply _)) j) i
        exact ⟨fun i => by rw [h2, hz], fun i => by simp [h1, h2]⟩
      · funext j i
        exact congrFun (congrFun (congrArg Prod.snd ((splitGrid n m).apply_symm_apply _)) j) i
    · intro y _; rfl
  rw [Finset.filter_filter, hbij]
  have hpi : (Finset.univ.filter fun z : Fin m → Fin n → Bool => z j₀ = fun _ => true) =
      Fintype.piFinset fun j : Fin m =>
        if j = j₀ then ({fun _ => true} : Finset (Fin n → Bool)) else Finset.univ := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun hz j => by
      split_ifs with hj
      · subst hj; simp [hz]
      · exact Finset.mem_univ _,
      fun hz => by simpa using hz j₀⟩
  rw [hpi, ← Finset.prod_univ_sum (f := fun (j : Fin m) (w : Fin n → Bool) => ‖φ.ofLp w‖ ^ 2)]
  have hprod : (∏ j : Fin m, ∑ w ∈ (if j = j₀ then ({fun _ => true} : Finset (Fin n → Bool))
        else Finset.univ), ‖φ.ofLp w‖ ^ 2) = ∏ j : Fin m, if j = j₀ then p₁ else 1 := by
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs with hj
    · simpa [Finset.sum_singleton] using hp1
    · exact hnormφ
  rw [hprod, Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ j₀)]

/-- **Permutation-invariant sharpness of Theorem `GRID` (`main.tex:343-397`)**:
for every nonempty parity-restricted `S ⊆ {0, 1}^n` (`n ≥ 1`, `16 * |S| ≤ 2^n`), the grid state
`Ψ = (gridCircuit hn S (gridColumns n |S|)).eval |0⟩` has infidelity at least `|S| / (4 * 2^n)`
against *every* `n`-nekomata `ν` (`IsNekomata n (n * m) ν`, under arbitrary qubit ordering `σ`). -/
theorem theorem_grid_sharpness_any_perm {n : ℕ} (hn : 0 < n) {S : Finset (Fin n → Bool)}
    (hS : IsParityRestricted S) (hne : S.Nonempty) (hcard : 16 * S.card ≤ 2 ^ n) :
    let m := gridColumns n S.card
    let Ψ := (gridCircuit hn S m).eval (ket fun _ => false)
    ∀ ν : Qubits (n + n * m), IsNekomata n (n * m) ν →
      (S.card : ℝ) / (4 * (2 ^ n : ℝ)) ≤ 1 - ‖inner ℂ ν Ψ‖ ^ 2 := by
  intro m Ψ ν hν
  obtain ⟨σ, ψ₀, ψ₁, hψ₀, hψ₁, hνeq⟩ := isNekomata_iff.mp hν
  have hν_apply (y : Fin (n + n * m) → Bool) :
      ν.ofLp y = (mkNekomata (n := n) ψ₀ ψ₁).ofLp (y ∘ σ.symm) := by
    have := congrArg (fun φ : Qubits (n + n * m) => φ.ofLp (y ∘ σ.symm)) hνeq
    have hsub : (y ∘ σ.symm) ∘ σ = y := funext fun q => by simp
    rw [permuteQubits_apply, hsub] at this
    exact this
  let f : Fin n → Fin (n + n * m) := fun i => σ.symm (Fin.castAdd (n * m) i)
  have hf_inj : Function.Injective f := fun _ _ h =>
    Fin.castAdd_injective n (n * m) (σ.symm.injective h)
  have hnormν : ‖ν‖ = 1 := by
    rw [← (permuteQubits σ).norm_map ν, hνeq]; exact norm_mkNekomata hn hψ₀ hψ₁
  have hnormΨ : ‖Ψ‖ = 1 := by dsimp only [Ψ]; rw [(gridCircuit hn S m).norm_eval, norm_ket]
  by_cases hlt : ∀ i : Fin n, (f i).1 < n
  · let g : Fin n → Fin n := fun i => ⟨(f i).1, hlt i⟩
    have hg_surj : Function.Surjective g :=
      ((Fintype.bijective_iff_injective_and_card g).mpr
        ⟨fun a b h =>
          hf_inj (Fin.ext (by have hv : (g a).1 = (g b).1 := congrArg Fin.val h; exact hv)),
          rfl⟩).2
    let Sgood : Finset (Fin (n + n * m) → Bool) := Finset.univ.filter fun y =>
      (∀ i : Fin n, y (Fin.castAdd (n * m) i) = false) ∨
      (∀ i : Fin n, y (Fin.castAdd (n * m) i) = true)
    let Sbad : Finset (Fin (n + n * m) → Bool) := Finset.univ.filter fun y =>
      ¬(∀ i : Fin n, y (Fin.castAdd (n * m) i) = false) ∧
      ¬(∀ i : Fin n, y (Fin.castAdd (n * m) i) = true)
    let Ψgood : Qubits (n + n * m) := WithLp.toLp 2 fun y => if y ∈ Sgood then Ψ.ofLp y else 0
    have hsupp : ∀ y : Fin (n + n * m) → Bool, y ∉ Sgood → ν.ofLp y = 0 := by
      intro y hy
      simp only [Sgood, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hy
      rw [hν_apply, mkNekomata_eq, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply,
        tensorQubits_apply, tensorQubits_apply, ket_apply, ket_apply]
      have h0 : (fun i : Fin n => (y ∘ σ.symm) (Fin.castAdd (n * m) i)) ≠ fun _ => false := by
        intro h; apply hy.1; intro j; obtain ⟨i, hi⟩ := hg_surj j
        have hfeq : f i = Fin.castAdd (n * m) j :=
          Fin.ext (by have hv : (g i).1 = j.1 := congrArg Fin.val hi; exact hv)
        simpa [Function.comp_apply, f, hfeq] using congrFun h i
      have h1 : (fun i : Fin n => (y ∘ σ.symm) (Fin.castAdd (n * m) i)) ≠ fun _ => true := by
        intro h; apply hy.2; intro j; obtain ⟨i, hi⟩ := hg_surj j
        have hfeq : f i = Fin.castAdd (n * m) j :=
          Fin.ext (by have hv : (g i).1 = j.1 := congrArg Fin.val hi; exact hv)
        simpa [Function.comp_apply, f, hfeq] using congrFun h i
      rw [ite_eq_right h0, ite_eq_right h1]; simp
    have hinner_eq : inner ℂ ν Ψ = inner ℂ ν Ψgood := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Ψgood]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y ∈ Sgood <;> simp [hy, hsupp]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) ν Ψgood
    rw [hnormν, one_mul] at hcs
    have hsq : ‖inner ℂ ν Ψ‖ ^ 2 ≤ ‖Ψgood‖ ^ 2 := by
      rw [hinner_eq]; exact pow_le_pow_left₀ (norm_nonneg _) hcs 2
    have hgood_sq : ‖Ψgood‖ ^ 2 = measureProb Ψ Sgood := by
      rw [EuclideanSpace.norm_sq_eq, measureProb]
      simp only [Ψgood, apply_ite (‖·‖ ^ 2), norm_zero, zero_pow two_ne_zero]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hcompl : Sgood = Finset.univ \ Sbad := by
      ext y; simp only [Sgood, Sbad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      tauto
    have hsum : measureProb Ψ Sgood + measureProb Ψ Sbad = 1 := by
      rw [hcompl, measureProb, measureProb, Finset.sum_sdiff (Finset.subset_univ _),
        ← measureProb, measureProb_univ, hnormΨ, one_pow]
    linarith [(theorem_grid_sharpness hn hS hne hcard).1]
  · push Not at hlt; obtain ⟨i₀, hi₀⟩ := hlt
    let q₀ := f i₀
    have hm1 : 1 ≤ m := (gridColumns_spec (Finset.one_le_card.mpr hne) hcard).1
    have hq₀_lt : q₀.1 - n < n * m := by have := q₀.isLt; omega
    let j₀ : Fin m := ⟨(q₀.1 - n) / n, Nat.div_lt_of_lt_mul (by nlinarith [hq₀_lt])⟩
    let r₀ : Fin n := ⟨(q₀.1 - n) % n, Nat.mod_lt _ hn⟩
    have hq₀_eq : gridColEmb n m j₀ r₀ = q₀ := by
      apply Fin.ext; simp only [gridColEmb_val, j₀, r₀]
      have hdm := Nat.div_add_mod (q₀.1 - n) n; rw [mul_comm] at hdm; omega
    let E : Finset (Fin (n + n * m) → Bool) := Finset.univ.filter fun y => y q₀ = false
    let A : Finset (Fin (n + n * m) → Bool) :=
      Finset.univ.filter fun y => ∀ i : Fin n, y (gridColEmb n m j₀ i) = true
    have hdisj : Disjoint E A := Finset.disjoint_left.mpr fun y hyE hyA => by
      simp only [E, A, Finset.mem_filter, Finset.mem_univ, true_and] at hyE hyA
      have := hyA r₀; rw [hq₀_eq, hyE] at this; exact Bool.false_ne_true this
    have hunivΨ : (∑ y : Fin (n + n * m) → Bool, ‖Ψ.ofLp y‖ ^ 2) = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hnormΨ, one_pow]
    have hprobE_le : measureProb Ψ E ≤ 1 - measureProb Ψ A := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_sdiff.mpr ⟨Finset.subset_univ E, hdisj⟩)
        (f := fun y => ‖Ψ.ofLp y‖ ^ 2) (fun _ _ _ => sq_nonneg _)
      have hs := Finset.sum_sdiff (Finset.subset_univ A) (f := fun y => ‖Ψ.ofLp y‖ ^ 2)
      rw [measureProb, measureProb, hunivΨ] at *; linarith
    have hprobA := gridCircuit_colAllOneProb hn hS m j₀
    have hr_le : (S.card : ℝ) / (2 ^ n : ℝ) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      exact_mod_cast (by linarith [hcard] : S.card * 16 ≤ 1 * 2 ^ n)
    have hr_nn : 0 ≤ (S.card : ℝ) / (2 ^ n : ℝ) := by positivity
    have hprobE_16 : measureProb Ψ E ≤ 1 / 16 := by
      have hγ : (2 * ((S.card : ℝ) / (2 ^ n : ℝ))) ^ 2 ≤ 1 / 64 := by nlinarith
      have hγ_nn : 0 ≤ (2 * ((S.card : ℝ) / (2 ^ n : ℝ))) ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg ((2 * ((S.card : ℝ) / (2 ^ n : ℝ))) ^ 2)]
    have hprobE_compl : measureProb Ψ (Finset.univ \ E) ≤ 1 := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ \ E))
        (f := fun y => ‖Ψ.ofLp y‖ ^ 2) (fun _ _ _ => sq_nonneg _)
      dsimp only [measureProb] at hle ⊢; linarith
    have hprob_ν_E : measureProb ν E = 1 / 2 := by
      dsimp only [measureProb]
      have hbij : (∑ y ∈ E, ‖ν.ofLp y‖ ^ 2) =
          ∑ z ∈ Finset.univ.filter (fun z : Fin (n + n * m) → Bool =>
            z (Fin.castAdd (n * m) i₀) = false),
            ‖(mkNekomata (n := n) ψ₀ ψ₁).ofLp z‖ ^ 2 := by
        refine Finset.sum_bij (fun y _ => y ∘ σ.symm) ?_ ?_ ?_ ?_
        · intro y hy; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          simpa [Function.comp_apply, q₀, f] using hy
        · intro y₁ _ y₂ _ h; funext q; simpa using congrFun h (σ q)
        · intro z hz; refine ⟨z ∘ σ, ?_, funext fun q => by simp⟩
          simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          simpa [Function.comp_apply, q₀, f] using hz
        · intro y _; rw [hν_apply]
      rw [hbij, Finset.sum_equiv (splitFinAdd n (n * m))
        (t := (Finset.univ.filter fun u : Fin n → Bool => u i₀ = false) ×ˢ Finset.univ)
        (g := fun p => ‖(mkNekomata (n := n) ψ₀ ψ₁).ofLp ((splitFinAdd n (n * m)).symm p)‖ ^ 2)
        (fun z => by simp [splitFinAdd_apply]) (fun _ _ => by simp), Finset.sum_product]
      have hu_term (u : Fin n → Bool) (hu : u i₀ = false) :
          (∑ v : Fin (n * m) → Bool,
            ‖(mkNekomata (n := n) ψ₀ ψ₁).ofLp ((splitFinAdd n (n * m)).symm (u, v))‖ ^ 2) =
          if u = fun _ => false then (1 / 2 : ℝ) else 0 := by
        have hne1 : u ≠ fun _ => true := fun h => by
          have := congrFun h i₀; rw [hu] at this; exact Bool.false_ne_true this
        have hval (v : Fin (n * m) → Bool) :
            (mkNekomata (n := n) ψ₀ ψ₁).ofLp ((splitFinAdd n (n * m)).symm (u, v)) =
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                ((if u = fun _ => false then (1 : ℂ) else 0) * ψ₀.ofLp v) := by
          rw [mkNekomata_eq, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply,
            tensorQubits_apply, tensorQubits_apply, ket_apply, ket_apply]
          have h1 : (fun i : Fin n => (splitFinAdd n (n * m)).symm (u, v) (Fin.castAdd (n * m) i)) =
              u := funext fun i => by simp [splitFinAdd_symm_apply]
          have h2 : (fun j : Fin (n * m) =>
              (splitFinAdd n (n * m)).symm (u, v) (Fin.natAdd n j)) = v :=
            funext fun j => by simp [splitFinAdd_symm_apply]
          rw [h1, h2, ite_eq_right hne1, zero_mul, add_zero, smul_eq_mul]
        simp_rw [hval, norm_mul, mul_pow]
        by_cases hu0 : u = fun _ => false
        · rw [ite_eq_left hu0, ite_eq_left hu0]
          simp only [one_mul, norm_one, one_pow]
          have hsq2 : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
            rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
              Real.sq_sqrt (by norm_num)]; ring
          rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, hψ₀, one_pow, mul_one, hsq2]
        · rw [ite_eq_right hu0, ite_eq_right hu0]
          simp
      rw [Finset.sum_congr rfl fun u hu => by
        simpa using hu_term u (Finset.mem_filter.mp hu).2, Finset.sum_ite_eq',
        ite_eq_left (by simp)]
      norm_num
    have hprob_ν_compl : measureProb ν (Finset.univ \ E) = 1 / 2 := by
      have hs := Finset.sum_sdiff (Finset.subset_univ E) (f := fun y => ‖ν.ofLp y‖ ^ 2)
      have huniv : (∑ y : Fin (n + n * m) → Bool, ‖ν.ofLp y‖ ^ 2) = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hnormν, one_pow]
      dsimp only [measureProb] at hprob_ν_E ⊢; linarith
    have hsplit_inner : inner ℂ ν Ψ =
        (∑ y ∈ E, star (ν.ofLp y) * Ψ.ofLp y) +
        (∑ y ∈ Finset.univ \ E, star (ν.ofLp y) * Ψ.ofLp y) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, mul_comm]
      conv_rhs => rw [add_comm]
      exact (Finset.sum_sdiff (Finset.subset_univ E)
        (f := fun y => star (ν.ofLp y) * Ψ.ofLp y)).symm
    have hcs_set (T : Finset (Fin (n + n * m) → Bool)) :
        ‖∑ y ∈ T, star (ν.ofLp y) * Ψ.ofLp y‖ ≤
          Real.sqrt (measureProb ν T) * Real.sqrt (measureProb Ψ T) := by
      have htri := (norm_sum_le T fun y => star (ν.ofLp y) * Ψ.ofLp y).trans
        (Finset.sum_le_sum fun y _ => by rw [norm_mul, norm_star])
      simpa [measureProb] using htri.trans
        (Real.sum_mul_le_sqrt_mul_sqrt T (fun y => ‖ν.ofLp y‖) (fun y => ‖Ψ.ofLp y‖))
    have hb1 : ‖∑ y ∈ E, star (ν.ofLp y) * Ψ.ofLp y‖ ≤ Real.sqrt (1 / 2) * Real.sqrt (1 / 16) := by
      refine (hcs_set E).trans ?_; rw [hprob_ν_E]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprobE_16) (Real.sqrt_nonneg _)
    have hb2 : ‖∑ y ∈ Finset.univ \ E, star (ν.ofLp y) * Ψ.ofLp y‖ ≤ Real.sqrt (1 / 2) * 1 := by
      refine (hcs_set (Finset.univ \ E)).trans ?_; rw [hprob_ν_compl]
      exact mul_le_mul_of_nonneg_left (by simpa using Real.sqrt_le_sqrt hprobE_compl)
        (Real.sqrt_nonneg _)
    have hnorm_inner : ‖inner ℂ ν Ψ‖ ≤ 5 / 4 * Real.sqrt (1 / 2) := by
      have hle := (norm_add_le _ _).trans (add_le_add hb1 hb2); rw [← hsplit_inner] at hle
      have hsq16 : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
        rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq16] at hle
      linarith
    have hsq_inner : ‖inner ℂ ν Ψ‖ ^ 2 ≤ 25 / 32 := by
      have h1 : ‖inner ℂ ν Ψ‖ ^ 2 ≤ (5 / 4 * Real.sqrt (1 / 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_inner 2
      have h2 : (5 / 4 * Real.sqrt (1 / 2)) ^ 2 = 25 / 32 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith
    have hq : (S.card : ℝ) / (4 * (2 ^ n : ℝ)) = 1 / 4 * ((S.card : ℝ) / (2 ^ n : ℝ)) := by ring
    linarith

/-- **Permutation-invariant refutation of `O(|S|^2 2^{-2n})` in Theorem `GRID`
(`main.tex:344`)**: for every constant `C : ℝ`, there exists an even `n ≥ 4` and a nonempty
parity-restricted set `S = exactWeightSet n (n / 2)` with `16 * |S| ≤ 2^n` whose grid state is
not an `(C * (|S| / 2^n)^2)`-approximate `n`-nekomata under any qubit ordering. -/
theorem disproof_grid_quadratic_error_any_perm (C : ℝ) :
    ∃ (n : ℕ) (hn : 0 < n) (S : Finset (Fin n → Bool)),
      IsParityRestricted S ∧ S.Nonempty ∧ 16 * S.card ≤ 2 ^ n ∧
      ¬IsApproxNekomata n (n * gridColumns n S.card) (C * ((S.card : ℝ) / (2 ^ n : ℝ)) ^ 2)
        ((gridCircuit hn S (gridColumns n S.card)).eval (ket fun _ => false)) := by
  obtain ⟨n, hn, S, hPR, hne, h16, hlt⟩ := disproof_grid_quadratic_lt_r4 C
  refine ⟨n, hn, S, hPR, hne, h16, fun hNek => ?_⟩
  obtain ⟨ν, hν, hfid⟩ := isApproxNekomata_iff.mp hNek
  linarith [theorem_grid_sharpness_any_perm hn hPR hne h16 ν hν]

end Papers.arxiv_2411_04953
