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

public import Papers.arxiv_2411_04953.UnitaryDecomp
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Level Unitary Synthesis and Exact Gate-Set Inclusions

This module proves exact zero-ancilla synthesis of arbitrary `k`-qubit unitaries over any gate set
supporting `CNOT` via two-level Givens factorization, and derives the standard circuit class
inclusions `QNC i ⊆ QAC i ⊆ QTC i` and `BQNC i ⊆ BQAC i ⊆ BQTC i`.

## Main definitions

* `twoLevelGate`: two-level unitary acting as `V : Gate 1` on `span{|u⟩, |v⟩}`.

## Main results

* `exists_exact_of_hasCNOT`: exact zero-ancilla synthesis of arbitrary `U : Gate k` with uniform
  depth/size bounds depending only on `k`.
* `boundedErrorClass_subset_of_exact_gate_sim`: exact gate simulation yields bounded-error class
  inclusion without amplification.
* `exists_exact_genToffoli_over_qtcGates`: exact 1-gate simulation of `genToffoli m` by
  `thresholdGate m m`.
* `qnc_subset_qac`, `qac_subset_qtc`, `bqnc_subset_bqac`, `bqac_subset_bqtc`: standard quantum
  circuit class inclusions.
-/

public section

namespace Papers.arxiv_2411_04953

open Cslib.Quantum Matrix

/-! ### Two-Level Unitaries and Exact Arbitrary `Gate k` Synthesis -/

/-- Two-level unitary on `k` qubits acting as `V : Gate 1` on `span{|u⟩, |v⟩}` (`u ≠ v`,
mapping `b0 ↔ u`, `b1 ↔ v`) and as the identity on all other computational basis vectors. -/
noncomputable def twoLevelGate {k : ℕ} (u v : Fin k → Bool) (huv : u ≠ v) (V : Gate 1) : Gate k :=
  ⟨Matrix.of fun y x =>
      if x = u then
        if y = u then (V : Matrix _ _ ℂ) b0 b0
        else if y = v then (V : Matrix _ _ ℂ) b1 b0 else 0
      else if x = v then
        if y = u then (V : Matrix _ _ ℂ) b0 b1
        else if y = v then (V : Matrix _ _ ℂ) b1 b1 else 0
      else if y = x then 1 else 0, by
    rw [mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hVV : (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) * star (V : Matrix _ _ ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff.mp V.2
    have hb01 : b0 ≠ b1 := b0_ne_b1
    have hsumV (p q : Fin 1 → Bool) :
        (V : Matrix _ _ ℂ) p b0 * star ((V : Matrix _ _ ℂ) q b0) +
        (V : Matrix _ _ ℂ) p b1 * star ((V : Matrix _ _ ℂ) q b1) = if p = q then 1 else 0 := by
      have h := congrFun (congrFun hVV p) q
      rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_add b0 b1 hb01] at h
      · simpa [Matrix.star_apply] using h
      · intro w _ ⟨hw0, hw1⟩
        exfalso; cases hw : w 0
        · exact hw0 (by rw [fin1_bool_eq w, hw]; rfl)
        · exact hw1 (by rw [fin1_bool_eq w, hw]; rfl)
      · intro h'; exact absurd (Finset.mem_univ _) h'
      · intro h'; exact absurd (Finset.mem_univ _) h'
    by_cases hyu : y = u
    · subst hyu
      rw [Finset.sum_eq_add y v huv]
      · simp only [Matrix.star_apply, Matrix.of_apply, ↓reduceIte, huv.symm]
        by_cases hxu : x = y
        · subst hxu; simpa [huv.symm] using hsumV b0 b0
        · by_cases hxv : x = v
          · subst hxv; simpa [huv, huv.symm, hb01] using hsumV b0 b1
          · simp [hxu, hxv, Ne.symm hxu]
      · intro z _ ⟨hzu, hzv⟩; simp [Matrix.of_apply, hzu, hzv, Ne.symm hzu]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hyv : y = v
      · subst hyv
        rw [Finset.sum_eq_add u y huv]
        · simp only [Matrix.star_apply, Matrix.of_apply, ↓reduceIte, huv.symm]
          by_cases hxu : x = u
          · subst hxu; simpa [huv.symm, hb01.symm] using hsumV b1 b0
          · by_cases hxv : x = y
            · subst hxv; simpa [huv.symm] using hsumV b1 b1
            · simp [hxu, hxv, Ne.symm hxv]
        · intro z _ ⟨hzu, hzv⟩; simp [Matrix.of_apply, hzu, hzv, Ne.symm hzv]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single y]
        · simp only [Matrix.star_apply, Matrix.of_apply, hyu, hyv, ↓reduceIte, one_mul]
          by_cases hyx : y = x
          · subst hyx; simp
          · simp [hyx, Ne.symm hyx]
        · intro z _ hzy; simp [Matrix.of_apply, hyu, hyv, Ne.symm hzy]
        · intro h; exact absurd (Finset.mem_univ _) h⟩

theorem twoLevelGate_apply {k : ℕ} (u v : Fin k → Bool) (huv : u ≠ v) (V : Gate 1)
    (y x : Fin k → Bool) :
    (twoLevelGate u v huv V : Matrix _ _ ℂ) y x =
      if x = u then
        if y = u then (V : Matrix _ _ ℂ) b0 b0
        else if y = v then (V : Matrix _ _ ℂ) b1 b0 else 0
      else if x = v then
        if y = u then (V : Matrix _ _ ℂ) b0 b1
        else if y = v then (V : Matrix _ _ ℂ) b1 b1 else 0
      else if y = x then 1 else 0 := by
  unfold twoLevelGate; rfl

private theorem twoLevelGate_conj_swap {k : ℕ} (u z v : Fin k → Bool)
    (huz : u ≠ z) (hzv : z ≠ v) (huv : u ≠ v) (V : Gate 1) :
    twoLevelGate u z huz Gate.not * twoLevelGate z v hzv V * twoLevelGate u z huz Gate.not =
      twoLevelGate u v huv V := by
  have hb01 : b0 ≠ b1 := b0_ne_b1
  have hS_ket (w : Fin k → Bool) :
      unitaryEquiv (twoLevelGate u z huz Gate.not) (ket w) =
        ket (if w = u then z else if w = z then u else w) := by
    ext y
    rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single w]
    · rw [ket_apply, ite_eq_left rfl, mul_one, twoLevelGate_apply, ket_apply]
      by_cases hwu : w = u
      · subst hwu
        by_cases hyw : y = w
        · subst hyw; simp [huz, gate_not_b0_b0]
        · by_cases hyz : y = z
          · subst hyz; simp [huz.symm, gate_not_b1_b0]
          · simp [hyw, hyz]
      · by_cases hwz : w = z
        · subst hwz
          by_cases hyu : y = u
          · subst hyu; simp [huz.symm, gate_not_b0_b1]
          · by_cases hyw : y = w
            · subst hyw; simp [huz.symm, gate_not_b1_b1]
            · simp [hyu, hyw, huz.symm]
        · simp [hwu, hwz]
    · intro x _ hx; rw [ket_apply, ite_eq_right hx, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hT_ket (a c : Fin k → Bool) (hac : a ≠ c) (U : Gate 1) (w : Fin k → Bool) :
      unitaryEquiv (twoLevelGate a c hac U) (ket w) =
        if w = a then (U : Matrix _ _ ℂ) b0 b0 • ket a + (U : Matrix _ _ ℂ) b1 b0 • ket c
        else if w = c then (U : Matrix _ _ ℂ) b0 b1 • ket a + (U : Matrix _ _ ℂ) b1 b1 • ket c
        else ket w := by
    ext y
    rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single w]
    · rw [ket_apply, ite_eq_left rfl, mul_one, twoLevelGate_apply]
      by_cases hwa : w = a
      · subst hwa; simp only [↓reduceIte, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, ket_apply]
        by_cases hyw : y = w
        · subst hyw; simp [hac]
        · by_cases hyc : y = c
          · subst hyc; simp [hac.symm]
          · simp [hyw, hyc]
      · by_cases hwc : w = c
        · subst hwc; simp only [hac.symm, ↓reduceIte, WithLp.ofLp_add, WithLp.ofLp_smul,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, ket_apply]
          by_cases hya : y = a
          · subst hya; simp [hac]
          · by_cases hyw : y = w
            · subst hyw; simp [hac.symm]
            · simp [hya, hyw]
        · simp [hwa, hwc, ket_apply]
    · intro x _ hx; rw [ket_apply, ite_eq_right hx, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  apply Subtype.ext; ext y x
  have hact : unitaryEquiv (twoLevelGate u z huz Gate.not * twoLevelGate z v hzv V *
        twoLevelGate u z huz Gate.not) (ket x) =
      unitaryEquiv (twoLevelGate u v huv V) (ket x) := by
    rw [unitaryEquiv_mul, unitaryEquiv_mul, hS_ket, hT_ket z v hzv V, hT_ket u v huv V]
    by_cases hxu : x = u
    · subst hxu
      simp only [↓reduceIte, map_add, map_smul, hS_ket, huz.symm, hzv.symm, huv.symm]
    · by_cases hxv : x = v
      · subst hxv
        simp only [huv.symm, hzv.symm, ↓reduceIte, map_add, map_smul, hS_ket, huz.symm]
      · by_cases hxz : x = z
        · subst hxz
          simp only [huz, huz.symm, hzv, huv, ↓reduceIte, hS_ket]
        · simp only [hxu, hxv, hxz, ↓reduceIte, hS_ket]
  have hval := congrArg (fun φ : Qubits k => φ.ofLp y) hact
  rw [unitaryEquiv_apply, unitaryEquiv_apply, mulVec, mulVec, dotProduct, dotProduct,
    Finset.sum_eq_single x, Finset.sum_eq_single x] at hval
  · simpa [ket_apply] using hval
  · intro w _ hw; rw [ket_apply, ite_eq_right hw, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro w _ hw; rw [ket_apply, ite_eq_right hw, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Synthesize a two-level unitary `twoLevelGate u v huv V` when `u` and `v` differ at a single
coordinate `idx : Fin k`. -/
private theorem exists_exact_twoLevel_adj {B : Set (Σ m, Gate m)} {Ccnot : LayeredCircuit 2}
    (hB : Ccnot.IsOver B) (hM : Ccnot.matrix = Gate.cnot) {k : ℕ}
    (hk : 1 ≤ k) :
    ∃ d s : ℕ, ∀ (u v : Fin k → Bool) (huv : u ≠ v) (idx : Fin k),
      (∀ j : Fin k, j ≠ idx → u j = v j) → ∀ V : Gate 1,
        ∃ C : LayeredCircuit k, C.depth ≤ d ∧ C.size ≤ s ∧ C.IsOver B ∧
          C.matrix = twoLevelGate u v huv V := by
  obtain ⟨d₀, s₀, hMC⟩ := exists_exact_multiControlled hB hM (k - 1)
  refine ⟨d₀, s₀, fun u v huv idx hadj V => ?_⟩
  have hne_idx : u idx ≠ v idx := fun heq => huv (funext fun j =>
    if hj : j = idx then hj ▸ heq else hadj j hj)
  -- Conjugating `V` by `X` if `u idx = true` lets `b0` align with `u idx` and `b1` with `v idx`
  let V' : Gate 1 := if u idx then Gate.not * V * Gate.not else V
  obtain ⟨CM, hdM, hsM, hoM, hmM⟩ := hMC V'
  -- Build bijection `σ : Fin ((k - 1) + 1) ≃ Fin k` sending `Fin.last (k - 1)` to `idx`
  let σ : Fin ((k - 1) + 1) ≃ Fin k :=
    (finCongr (by omega : (k - 1) + 1 = k)).trans
      (Equiv.swap (⟨k - 1, by omega⟩ : Fin k) idx)
  have hσ_last : σ (Fin.last (k - 1)) = idx := by
    simp [σ, Fin.last]
  -- Layer of `X` gates on all coordinates `j ≠ idx` where `u j = false`
  let xList : List (PlacedGate k) :=
    ((List.finRange k).filter fun j => j ≠ idx && !u j).map fun j =>
      ⟨1, Gate.not, ⟨fun _ => j, fun a b _ => Subsingleton.elim a b⟩⟩
  let xLayer : LayeredCircuit k := LayeredCircuit.ofSingles xList fun g hg => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg; rfl
  let circ : LayeredCircuit k := LayeredCircuit.seq [xLayer, CM.mapWires σ.toEmbedding, xLayer]
  refine ⟨circ, ?_, ?_, ?_, ?_⟩
  · simp only [circ, LayeredCircuit.depth_seq, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, xLayer, LayeredCircuit.depth_ofSingles, zero_add,
      LayeredCircuit.depth_mapWires]
    exact hdM
  · simp only [circ, LayeredCircuit.size_seq, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, xLayer, LayeredCircuit.size_ofSingles, zero_add,
      LayeredCircuit.size_mapWires]
    exact hsM
  · refine LayeredCircuit.isOver_seq fun E hE => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl | rfl
    · exact LayeredCircuit.isOver_ofSingles _ _ _
    · exact LayeredCircuit.isOver_mapWires _ hoM
    · exact LayeredCircuit.isOver_ofSingles _ _ _
  · -- Evaluate `xLayer` on any `ket w`
    have hxLayer_ket (w : Fin k → Bool) :
        xLayer.eval (ket w) = ket (fun j => if j ≠ idx ∧ u j = false then !w j else w j) := by
      have hlist : ∀ (ls : List (Fin k)), ls.Nodup →
          Circuit.eval (ls.map fun j =>
            (⟨1, Gate.not, ⟨fun _ => j, fun a b _ => Subsingleton.elim a b⟩⟩ : PlacedGate k))
            (ket w) = ket (fun j => if j ∈ ls then !w j else w j) := by
        intro ls hnd
        induction ls generalizing w with
        | nil => simp
        | cons q rest ih =>
          obtain ⟨hqnot, hnd'⟩ := List.nodup_cons.mp hnd
          rw [List.map_cons, Circuit.eval_cons]
          have hhead : (⟨1, Gate.not, ⟨fun _ => q, fun a b _ => Subsingleton.elim a b⟩⟩ :
              PlacedGate k).eval (ket w) = ket (Function.update w q (!w q)) := by
            have hsqg : (⟨1, Gate.not, ⟨fun _ => q, fun a b _ => Subsingleton.elim a b⟩⟩ :
                PlacedGate k).eval (ket w) =
                (LayeredCircuit.singleQubitGate Gate.not q).eval (ket w) := by
              simp [LayeredCircuit.eval_eq, LayeredCircuit.toCircuit_singleQubitGate]
            rw [hsqg]
            ext y
            rw [LayeredCircuit.eval_ket_apply, singleQubitGate_matrix, ket_apply, Gate.not_apply]
            by_cases hy : y = Function.update w q (!w q)
            · subst hy
              rw [ite_eq_left rfl, ite_eq_left (fun j hj => Function.update_of_ne hj _ _),
                Function.update_self, ite_eq_left rfl]
            · rw [ite_eq_right hy]
              by_cases h1 : ∀ j, j ≠ q → y j = w j
              · rw [ite_eq_left h1]
                have h2 : (fun _ : Fin 1 => y q) ≠ fun _ => !w q :=
                  fun h => hy (funext fun j => by
                  by_cases hj : j = q
                  · subst hj; rw [Function.update_self]; exact congrFun h 0
                  · rw [Function.update_of_ne hj, h1 j hj])
                rw [ite_eq_right h2]
              · rw [ite_eq_right h1]
          rw [hhead, ih _ hnd']
          congr 1; funext j
          by_cases hj : j = q
          · subst hj; simp [hqnot]
          · simp [hj]
      dsimp only [xLayer]
      rw [LayeredCircuit.eval_eq, LayeredCircuit.toCircuit_ofSingles,
        hlist _ ((List.nodup_finRange k).filter _)]
      congr 1; funext j
      simp [List.mem_filter]
    let flipU (w : Fin k → Bool) : Fin k → Bool :=
      fun j => if j ≠ idx ∧ u j = false then !w j else w j
    have hflip_inv (w : Fin k → Bool) : flipU (flipU w) = w := by
      funext j; dsimp only [flipU]; split_ifs <;> simp
    have hact (w : Fin k → Bool) :
        circ.eval (ket w) = unitaryEquiv (twoLevelGate u v huv V) (ket w) := by
      simp only [circ, LayeredCircuit.eval_seq_cons, LayeredCircuit.eval_seq_nil, hxLayer_ket]
      have hCM_emb (z : Fin k → Bool) :
          (CM.mapWires σ.toEmbedding).eval (ket z) =
            embedState σ.toEmbedding z (CM.eval (ket (z ∘ σ))) := by
        have hz : ket z = embedState σ.toEmbedding z (ket (z ∘ σ)) := by
          rw [embedState_ket]; congr 1; exact (glue_comp_of_agreeOff fun _ _ => rfl).symm
        conv_lhs => rw [hz]
        exact LayeredCircuit.eval_mapWires_embedState σ.toEmbedding CM z (ket (z ∘ σ))
      rw [hCM_emb, LayeredCircuit.eval_eq_unitaryEquiv CM, hmM]
      have hcomp_snoc (z : Fin k → Bool) :
          z ∘ σ = snocBit (fun i : Fin (k - 1) => z (σ i.castSucc)) (z idx) := by
        funext r
        refine Fin.lastCases ?_ (fun i => ?_) r
        · simp [hσ_last]
        · simp [snocBit_apply]
      rw [hcomp_snoc, eval_multiControlled_ket]
      have hctrl_iff : (∀ i : Fin (k - 1), flipU w (σ i.castSucc) = true) ↔
          ∀ j : Fin k, j ≠ idx → w j = u j := by
        constructor
        · intro h j hj
          let r := σ.symm j
          have hr_ne : r ≠ Fin.last (k - 1) := fun hr => hj (by
            rw [← σ.apply_symm_apply j, show σ.symm j = Fin.last (k - 1) from hr, hσ_last])
          have hrlt : r.1 < k - 1 := by
            have := r.isLt; have : r.1 ≠ k - 1 := fun h0 => hr_ne (Fin.ext h0); omega
          have hcast : r = (⟨r.1, hrlt⟩ : Fin (k - 1)).castSucc := Fin.ext rfl
          have h1 := h ⟨r.1, hrlt⟩
          rw [← hcast, Equiv.apply_symm_apply] at h1
          dsimp only [flipU] at h1
          cases huj : u j
          · rw [huj, ite_eq_left ⟨hj, rfl⟩] at h1
            cases hwj : w j
            · rfl
            · rw [hwj] at h1; exact Bool.noConfusion h1
          · rw [huj, ite_eq_right (fun h => Bool.noConfusion h.2)] at h1; exact h1
        · intro h i
          have hne : σ i.castSucc ≠ idx := fun heq =>
            Fin.castSucc_ne_last i (σ.injective (heq.trans hσ_last.symm))
          dsimp only [flipU]
          rw [h (σ i.castSucc) hne]
          cases u (σ i.castSucc) <;> simp [hne]
      have hglue_bit (c : Bool) :
          glue σ.toEmbedding (snocBit (fun i : Fin (k - 1) => flipU w (σ i.castSucc)) c) (flipU w) =
            Function.update (flipU w) idx c := by
        funext j
        have hje : j = σ.toEmbedding (σ.symm j) := (σ.apply_symm_apply j).symm
        conv_lhs => rw [hje, glue_apply_emb]
        by_cases hj : j = idx
        · subst hj
          have hsym : σ.symm j = Fin.last (k - 1) := σ.injective (by simp [hσ_last])
          rw [hsym]; simp
        · have hr_ne : σ.symm j ≠ Fin.last (k - 1) := fun hr => hj (by
            rw [← σ.apply_symm_apply j, hr, hσ_last])
          have hcast : σ.symm j = (⟨(σ.symm j).1, by
              have := (σ.symm j).isLt
              have : (σ.symm j).1 ≠ k - 1 := fun h0 => hr_ne (Fin.ext h0); omega⟩ :
              Fin (k - 1)).castSucc := Fin.ext rfl
          rw [hcast, snocBit_apply, Fin.snoc_castSucc, ← hcast, σ.apply_symm_apply,
            Function.update_of_ne hj]
      have hflip_upd (c : Bool) (hall : ∀ j : Fin k, j ≠ idx → w j = u j) :
          flipU (Function.update (flipU w) idx c) = Function.update u idx c := by
        funext j
        by_cases hj : j = idx
        · subst hj; dsimp only [flipU]; simp
        · dsimp only [flipU]; rw [Function.update_of_ne hj, Function.update_of_ne hj]
          have := hall j hj
          cases huj : u j <;> simp [hj, huj, this]
      by_cases hall : ∀ j : Fin k, j ≠ idx → w j = u j
      · rw [ite_eq_left (hctrl_iff.mpr hall), map_add, map_smul, map_smul, embedState_ket,
          embedState_ket, hglue_bit, hglue_bit, map_add, map_smul, map_smul, hxLayer_ket,
          hxLayer_ket]
        change (V' : Matrix _ _ ℂ) b0 (fun _ : Fin 1 => flipU w idx) •
            ket (flipU (Function.update (flipU w) idx false)) +
          (V' : Matrix _ _ ℂ) b1 (fun _ : Fin 1 => flipU w idx) •
            ket (flipU (Function.update (flipU w) idx true)) = _
        rw [hflip_upd false hall, hflip_upd true hall]
        have hfl_idx : flipU w idx = w idx := by dsimp [flipU]; simp
        rw [hfl_idx]
        have hupd_eq (b : Bool) (hb : b = u idx ∨ b = v idx) :
            Function.update u idx b = if b = u idx then u else v := by
          rcases hb with rfl | rfl
          · rw [ite_eq_left rfl]; funext j; by_cases hj : j = idx <;> simp [hj]
          · rw [ite_eq_right hne_idx.symm]; funext j
            by_cases hj : j = idx
            · subst hj; simp
            · simp [hj, hadj j hj]
        have hwu_or_wv : w = u ∨ w = v := by
          by_cases hwi : w idx = u idx
          · left; funext j; by_cases hj : j = idx
            · subst hj; exact hwi
            · exact hall j hj
          · right; funext j; by_cases hj : j = idx
            · subst hj; cases h1 : w j <;> cases h2 : u j <;> cases h3 : v j <;> simp_all
            · exact (hall j hj).trans (hadj j hj)
        have htwo (w' : Fin k → Bool) :
            unitaryEquiv (twoLevelGate u v huv V) (ket w') =
              if w' = u then (V : Matrix _ _ ℂ) b0 b0 • ket u + (V : Matrix _ _ ℂ) b1 b0 • ket v
              else if w' = v then (V : Matrix _ _ ℂ) b0 b1 • ket u +
                (V : Matrix _ _ ℂ) b1 b1 • ket v
              else ket w' := by
          ext y; rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single w']
          · rw [ket_apply, ite_eq_left rfl, mul_one, twoLevelGate_apply]
            by_cases hwu : w' = u
            · rw [hwu, ite_eq_left rfl, ite_eq_left rfl]
              simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul, ket_apply]
              by_cases hyu : y = u
              · subst hyu; simp [huv]
              · by_cases hyv : y = v
                · subst hyv; simp [huv.symm]
                · simp [hyu, hyv]
            · by_cases hwv : w' = v
              · rw [hwv, ite_eq_right huv.symm, ite_eq_left rfl, ite_eq_right huv.symm,
                  ite_eq_left rfl]
                simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
                  smul_eq_mul, ket_apply]
                by_cases hyu : y = u
                · subst hyu; simp [huv]
                · by_cases hyv : y = v
                  · subst hyv; simp [huv.symm]
                  · simp [hyu, hyv]
              · simp [hwu, hwv, ket_apply]
          · intro z _ hz; rw [ket_apply, ite_eq_right hz, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [htwo]
        rcases hwu_or_wv with hwu | hwv
        · rw [hwu, ite_eq_left rfl]
          cases hui : u idx
          · have hvi : v idx = true :=
              Bool.eq_true_of_not_eq_false (by rw [← hui]; exact hne_idx.symm)
            rw [hupd_eq false (Or.inl hui.symm), hupd_eq true (Or.inr hvi.symm)]
            simp [V', hui]
          · have hvi : v idx = false := Bool.eq_false_iff.mpr (by rw [← hui]; exact hne_idx.symm)
            rw [hupd_eq false (Or.inr hvi.symm), hupd_eq true (Or.inl hui.symm)]
            simp only [V', hui, ↓reduceIte, gate1_mul_apply, gate_not_b0_b0, gate_not_b0_b1,
              gate_not_b1_b0, gate_not_b1_b1, mul_zero, zero_mul, mul_one,
              one_mul, add_zero, zero_add]
            exact add_comm _ _
        · rw [hwv, ite_eq_right huv.symm, ite_eq_left rfl]
          cases hui : u idx
          · have hvi : v idx = true :=
              Bool.eq_true_of_not_eq_false (by rw [← hui]; exact hne_idx.symm)
            rw [hupd_eq false (Or.inl hui.symm), hupd_eq true (Or.inr hvi.symm)]
            simp [V', hui, hvi]
          · have hvi : v idx = false := Bool.eq_false_iff.mpr (by rw [← hui]; exact hne_idx.symm)
            rw [hupd_eq false (Or.inr hvi.symm), hupd_eq true (Or.inl hui.symm)]
            simp only [V', hui, hvi, ↓reduceIte, gate1_mul_apply, gate_not_b0_b0, gate_not_b0_b1,
              gate_not_b1_b0, gate_not_b1_b1, mul_zero, zero_mul, mul_one,
              one_mul, add_zero, zero_add]
            exact add_comm _ _
      · rw [ite_eq_right (fun h => hall (hctrl_iff.mp h)), embedState_ket]
        have hsame : glue σ.toEmbedding
            (snocBit (fun i : Fin (k - 1) => flipU w (σ i.castSucc)) (flipU w idx)) (flipU w) =
            flipU w := by
          rw [hglue_bit]; exact Function.update_eq_self idx (flipU w)
        rw [hsame, hxLayer_ket]
        change ket (flipU (flipU w)) = _
        rw [hflip_inv]
        have hwu : w ≠ u := fun h => hall fun j _ => congrFun h j
        have hwv : w ≠ v := fun h => hall fun j hj => (congrFun h j).trans (hadj j hj).symm
        ext y; rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single w]
        · simp only [ket_apply, ↓reduceIte, mul_one, twoLevelGate_apply, hwu, hwv]
        · intro z _ hz; rw [ket_apply, ite_eq_right hz, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
    apply Subtype.ext; ext y x
    have := congrArg (fun φ : Qubits k => φ.ofLp y) (hact x)
    rw [LayeredCircuit.eval_ket_apply, unitaryEquiv_apply, mulVec, dotProduct,
      Finset.sum_eq_single x] at this
    · simpa [ket_apply] using this
    · intro z _ hz; rw [ket_apply, ite_eq_right hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Synthesize ANY two-level unitary `twoLevelGate u v huv V` on `k ≥ 1` qubits with zero ancillas
and depth/size bounded by constants depending only on `k` and `Ccnot`. -/
private theorem exists_exact_twoLevel {B : Set (Σ m, Gate m)} {Ccnot : LayeredCircuit 2}
    (hB : Ccnot.IsOver B) (hM : Ccnot.matrix = Gate.cnot) {k : ℕ} (hk : 1 ≤ k) :
    ∃ d s : ℕ, ∀ (u v : Fin k → Bool) (huv : u ≠ v) (V : Gate 1),
      ∃ C : LayeredCircuit k, C.depth ≤ d ∧ C.size ≤ s ∧ C.IsOver B ∧
        C.matrix = twoLevelGate u v huv V := by
  obtain ⟨d₁, s₁, hadj⟩ := exists_exact_twoLevel_adj hB hM hk
  have hrec : ∀ r : ℕ, ∀ (u v : Fin k → Bool) (huv : u ≠ v),
      (Finset.univ.filter fun j : Fin k => u j ≠ v j).card ≤ r + 1 →
      ∀ V : Gate 1, ∃ C : LayeredCircuit k,
        C.depth ≤ (2 * r + 1) * d₁ ∧ C.size ≤ (2 * r + 1) * s₁ ∧
        C.IsOver B ∧ C.matrix = twoLevelGate u v huv V := by
    intro r
    induction r with
    | zero =>
      intro u v huv hcard V
      have hne : (Finset.univ.filter fun j : Fin k => u j ≠ v j).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply huv; funext j
        by_contra hne'
        have : j ∈ Finset.univ.filter fun j : Fin k => u j ≠ v j := by simp [hne']
        rw [hempty] at this; exact Finset.notMem_empty j this
      obtain ⟨idx, hidx⟩ := hne
      have honly : ∀ j : Fin k, j ≠ idx → u j = v j := fun j hj => by
        by_contra hne'
        have hmem : j ∈ Finset.univ.filter fun j : Fin k => u j ≠ v j := by simp [hne']
        have h2 : 2 ≤ (Finset.univ.filter fun j : Fin k => u j ≠ v j).card :=
          Finset.one_lt_card.mpr ⟨j, hmem, idx, hidx, hj⟩
        omega
      obtain ⟨C, hd, hs, ho, hm⟩ := hadj u v huv idx honly V
      exact ⟨C, by simpa using hd, by simpa using hs, ho, hm⟩
    | succ r ih =>
      intro u v huv hcard V
      by_cases hle : (Finset.univ.filter fun j : Fin k => u j ≠ v j).card ≤ r + 1
      · obtain ⟨C, hd, hs, ho, hm⟩ := ih u v huv hle V
        exact ⟨C, hd.trans (by nlinarith), hs.trans (by nlinarith), ho, hm⟩
      · have hgt : 2 ≤ (Finset.univ.filter fun j : Fin k => u j ≠ v j).card := by omega
        obtain ⟨j₁, hj₁, j₂, hj₂, hj12⟩ := Finset.one_lt_card.mp hgt
        let z : Fin k → Bool := Function.update u j₁ (v j₁)
        have huj₁ : u j₁ ≠ v j₁ := (Finset.mem_filter.mp hj₁).2
        have huj₂ : u j₂ ≠ v j₂ := (Finset.mem_filter.mp hj₂).2
        have huz : u ≠ z := fun h => huj₁ (by simpa [z] using congrFun h j₁)
        have hzv : z ≠ v := fun h => huj₂ (by
          have := congrFun h j₂; simpa [z, hj12.symm] using this)
        have hz_adj : ∀ j : Fin k, j ≠ j₁ → u j = z j := fun j hj => by simp [z, hj]
        have hfilt : (Finset.univ.filter fun j : Fin k => z j ≠ v j) =
            (Finset.univ.filter fun j : Fin k => u j ≠ v j).erase j₁ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, z]
          by_cases hj : j = j₁
          · subst hj; simp
          · simp [hj]
        have hcard' : (Finset.univ.filter fun j : Fin k => z j ≠ v j).card ≤ r + 1 := by
          rw [hfilt, Finset.card_erase_of_mem hj₁]; omega
        obtain ⟨CS, hdS, hsS, hoS, hmS⟩ := hadj u z huz j₁ hz_adj Gate.not
        obtain ⟨CT, hdT, hsT, hoT, hmT⟩ := ih z v hzv hcard' V
        refine ⟨LayeredCircuit.seq [CS, CT, CS], ?_, ?_, ?_, ?_⟩
        · simp only [LayeredCircuit.depth_seq, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero]
          nlinarith
        · simp only [LayeredCircuit.size_seq, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero]
          nlinarith
        · refine LayeredCircuit.isOver_seq fun E hE => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
          rcases hE with rfl | rfl | rfl <;> assumption
        · rw [LayeredCircuit.matrix_eq, LayeredCircuit.toCircuit_seq]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Circuit.matrix_append,
            ← LayeredCircuit.matrix_eq, hmS, hmT]
          exact twoLevelGate_conj_swap u z v huz hzv huv V
  refine ⟨(2 * k + 1) * d₁, (2 * k + 1) * s₁, fun u v huv V => ?_⟩
  have hcard : (Finset.univ.filter fun j : Fin k => u j ≠ v j).card ≤ k + 1 :=
    (Finset.card_le_univ _).trans (by simp)
  exact hrec k u v huv hcard V

/-- Givens 2-level elimination: given `a, b : ℂ` with `b ≠ 0`, there is a 1-qubit unitary `G`
sending `(a, b)` to `(√(‖a‖² + ‖b‖²), 0)`. -/
private theorem exists_givens_gate1 (a b : ℂ) :
    ∃ G : Gate 1,
      (G : Matrix _ _ ℂ) b1 b0 * a + (G : Matrix _ _ ℂ) b1 b1 * b = 0 := by
  by_cases h0 : a = 0 ∧ b = 0
  · refine ⟨1, ?_⟩; simp [h0.1, h0.2]
  · have hpos : 0 < ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      rcases not_and_or.mp h0 with ha | hb
      · have : 0 < ‖a‖ := norm_pos_iff.mpr ha; positivity
      · have : 0 < ‖b‖ := norm_pos_iff.mpr hb; positivity
    let r : ℝ := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hr_sq : (r : ℂ) * (r : ℂ) = a * starRingEnd ℂ a + b * starRingEnd ℂ b := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
      simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    let G : Gate 1 := mkGate1 (star a / r) (star b / r) (-b / r) (a / r)
      (by
        simp only [RCLike.star_def, map_div₀, Complex.conj_ofReal, starRingEnd_self_apply]
        field_simp [hr_ne]; linear_combination -hr_sq)
      (by
        simp only [RCLike.star_def, map_div₀, map_neg, Complex.conj_ofReal]
        field_simp [hr_ne]; ring)
      (by
        simp only [RCLike.star_def, map_div₀, Complex.conj_ofReal, starRingEnd_self_apply]
        field_simp [hr_ne]; ring)
      (by
        simp only [RCLike.star_def, map_div₀, map_neg, Complex.conj_ofReal]
        field_simp [hr_ne]; linear_combination -hr_sq)
    refine ⟨G, ?_⟩
    simp only [G, mkGate1_apply, b0_apply, b1_apply, Bool.false_eq_true, ↓reduceIte]
    field_simp [hr_ne]; ring

/-- **Exact zero-ancilla universality of `{1-qubit, CNOT}`**: for every `k ≥ 1` and any gate set
`B` supporting zero-ancilla `CNOT`, there exist uniform depth and size bounds `d, s` (depending
only on `k` and `Ccnot`) such that every `k`-qubit unitary `U : Gate k` is realized exactly with
zero ancillas by a circuit over `B`. -/
theorem exists_exact_of_hasCNOT {B : Set (Σ m, Gate m)} (hCNOT : HasCNOT B) {k : ℕ}
    (hk : 1 ≤ k) :
    ∃ d s : ℕ, ∀ U : Gate k,
      ∃ C : LayeredCircuit k, C.depth ≤ d ∧ C.size ≤ s ∧ C.IsOver B ∧ C.matrix = U := by
  obtain ⟨Ccnot, hB, hM⟩ := hasCNOT_iff.mp hCNOT
  obtain ⟨d₂, s₂, hTL⟩ := exists_exact_twoLevel hB hM hk
  have hseq_nil : (LayeredCircuit.seq ([] : List (LayeredCircuit k))).matrix = 1 := by
    rw [LayeredCircuit.matrix_eq, LayeredCircuit.toCircuit_seq]; simp
  have hseq_cons (C : LayeredCircuit k) (Cs : List (LayeredCircuit k)) :
      (LayeredCircuit.seq (C :: Cs)).matrix = (LayeredCircuit.seq Cs).matrix * C.matrix := by
    rw [LayeredCircuit.matrix_eq, LayeredCircuit.matrix_eq, LayeredCircuit.matrix_eq,
      LayeredCircuit.toCircuit_seq, LayeredCircuit.toCircuit_seq, List.flatMap_cons,
      Circuit.matrix_append]
  -- Every unitary `U : Gate k` factors as a product of at most `2^k * 2^k` two-level unitaries!
  let N := 2 ^ k
  let enum : Fin N ≃ (Fin k → Bool) := (Fintype.equivFinOfCardEq (by simp [N])).symm
  have hfactor : ∀ m : ℕ, m ≤ N → ∀ U : Gate k,
      (∀ i j : Fin N, i.1 < m → (U : Matrix _ _ ℂ) (enum j) (enum i) = if j = i then 1 else 0) →
      ∃ (L : List (LayeredCircuit k)),
        L.length ≤ (N - m) * N ∧
        (∀ C ∈ L, C.depth ≤ d₂ ∧ C.size ≤ s₂ ∧ C.IsOver B) ∧
        (LayeredCircuit.seq L).matrix = U := by
    intro m hm
    -- Induct downward on `N - m`
    suffices h : ∀ r : ℕ, ∀ m ≤ N, N - m = r → ∀ U : Gate k,
        (∀ i j : Fin N, i.1 < m → (U : Matrix _ _ ℂ) (enum j) (enum i) = if j = i then 1 else 0) →
        ∃ (L : List (LayeredCircuit k)),
          L.length ≤ r * N ∧
          (∀ C ∈ L, C.depth ≤ d₂ ∧ C.size ≤ s₂ ∧ C.IsOver B) ∧
          (LayeredCircuit.seq L).matrix = U from h (N - m) m hm rfl
    intro r
    induction r with
    | zero =>
      intro m hm hrm U hU
      have hmN : m = N := by omega
      have hU1 : U = 1 := by
        apply Subtype.ext; ext y x
        have := hU (enum.symm x) (enum.symm y) (by omega)
        simp only [Equiv.apply_symm_apply, Matrix.one_apply, Submonoid.coe_one] at this ⊢
        rw [this]
        refine if_congr ⟨fun h => by simpa using congrArg enum h,
          fun h => enum.injective (by simpa using h)⟩ rfl rfl
      exact ⟨[], by simp, by simp, by rw [hseq_nil, hU1]⟩
    | succ r ih =>
      intro m hm hrm U hU
      have hm_lt : m < N := by omega
      let idxM : Fin N := ⟨m, hm_lt⟩
      -- Step 1: Clear entries `(j, m)` for `j > m` using at most `N - 1 - m` Givens rotations
      have hclear : ∀ t : ℕ, m + 1 ≤ t → t ≤ N →
          ∃ (L : List (LayeredCircuit k)) (W : Gate k),
            L.length ≤ t - (m + 1) ∧
            (∀ C ∈ L, C.depth ≤ d₂ ∧ C.size ≤ s₂ ∧ C.IsOver B) ∧
            (LayeredCircuit.seq L).matrix * W = U ∧
            (∀ i j : Fin N, i.1 < m →
              (W : Matrix _ _ ℂ) (enum j) (enum i) = if j = i then 1 else 0) ∧
            (∀ j : Fin N, m < j.1 → j.1 < t → (W : Matrix _ _ ℂ) (enum j) (enum idxM) = 0) := by
        intro t hmt htN
        induction t with
        | zero => omega
        | succ t ihT =>
          by_cases hbase : m + 1 = t + 1
          · refine ⟨[], U, by simp, by simp, by rw [hseq_nil, one_mul], hU,
              fun j h1 h2 => by omega⟩
          · obtain ⟨L', W', hlen', hres', hmul', hprev', hzero'⟩ := ihT (by omega) (by omega)
            let idxT : Fin N := ⟨t, by omega⟩
            have hMT : enum idxM ≠ enum idxT := fun h => by
              have := congrArg Fin.val (enum.injective h); dsimp [idxM, idxT] at this; omega
            obtain ⟨G, hG⟩ := exists_givens_gate1
              ((W' : Matrix _ _ ℂ) (enum idxM) (enum idxM))
              ((W' : Matrix _ _ ℂ) (enum idxT) (enum idxM))
            let G2 : Gate k := twoLevelGate (enum idxM) (enum idxT) hMT G
            let G2d : Gate k := twoLevelGate (enum idxM) (enum idxT) hMT (star G)
            have hG2_inv : G2d * G2 = 1 := by
              have hGG : star G * G = 1 := Subtype.ext (Unitary.coe_star_mul_self G)
              apply Subtype.ext; ext y x
              rw [Submonoid.coe_mul, Matrix.mul_apply, Submonoid.coe_one, Matrix.one_apply]
              have hact (w : Fin k → Bool) :
                  unitaryEquiv (G2d * G2) (ket w) = ket w := by
                rw [unitaryEquiv_mul]
                -- direct check via `twoLevelGate`
                have h1 (A : Gate 1) (z : Fin k → Bool) :
                    unitaryEquiv (twoLevelGate (enum idxM) (enum idxT) hMT A) (ket z) =
                      if z = enum idxM then
                        (A : Matrix _ _ ℂ) b0 b0 • ket (enum idxM) +
                        (A : Matrix _ _ ℂ) b1 b0 • ket (enum idxT)
                      else if z = enum idxT then
                        (A : Matrix _ _ ℂ) b0 b1 • ket (enum idxM) +
                        (A : Matrix _ _ ℂ) b1 b1 • ket (enum idxT)
                      else ket z := by
                  ext y'; rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single z]
                  · rw [ket_apply, ite_eq_left rfl, mul_one, twoLevelGate_apply]
                    by_cases hzm : z = enum idxM
                    · subst hzm; simp [ket_apply]
                      by_cases hym : y' = enum idxM
                      · subst hym; simp [hMT]
                      · by_cases hyt : y' = enum idxT
                        · subst hyt; simp [hMT.symm]
                        · simp [hym, hyt]
                    · by_cases hzt : z = enum idxT
                      · subst hzt; simp [hMT.symm, ket_apply]
                        by_cases hym : y' = enum idxM
                        · subst hym; simp [hMT]
                        · by_cases hyt : y' = enum idxT
                          · subst hyt; simp [hMT.symm]
                          · simp [hym, hyt]
                      · simp [hzm, hzt, ket_apply]
                  · intro q _ hq; rw [ket_apply, ite_eq_right hq, mul_zero]
                  · intro h; exact absurd (Finset.mem_univ _) h
                dsimp only [G2, G2d]
                rw [h1 G]
                by_cases hwm : w = enum idxM
                · subst hwm
                  simp only [↓reduceIte, map_add, map_smul, h1 (star G), hMT.symm]
                  have hc0 : ((star G : Gate 1) : Matrix _ _ ℂ) b0 b0 * (G : Matrix _ _ ℂ) b0 b0 +
                      ((star G : Gate 1) : Matrix _ _ ℂ) b0 b1 * (G : Matrix _ _ ℂ) b1 b0 =
                        1 := by
                    rw [← gate1_mul_apply, hGG]; simp
                  have hc1 : ((star G : Gate 1) : Matrix _ _ ℂ) b1 b0 * (G : Matrix _ _ ℂ) b0 b0 +
                      ((star G : Gate 1) : Matrix _ _ ℂ) b1 b1 * (G : Matrix _ _ ℂ) b1 b0 =
                        0 := by
                    rw [← gate1_mul_apply, hGG]
                    have hb01 : b0 ≠ b1 := b0_ne_b1
                    simp [hb01.symm]
                  set km := ket (enum idxM); set kt := ket (enum idxT)
                  have hlin : (G : Matrix _ _ ℂ) b0 b0 •
                        (((star G : Gate 1) : Matrix _ _ ℂ) b0 b0 • km +
                         ((star G : Gate 1) : Matrix _ _ ℂ) b1 b0 • kt) +
                      (G : Matrix _ _ ℂ) b1 b0 •
                        (((star G : Gate 1) : Matrix _ _ ℂ) b0 b1 • km +
                         ((star G : Gate 1) : Matrix _ _ ℂ) b1 b1 • kt) =
                      (((star G : Gate 1) : Matrix _ _ ℂ) b0 b0 * (G : Matrix _ _ ℂ) b0 b0 +
                       ((star G : Gate 1) : Matrix _ _ ℂ) b0 b1 * (G : Matrix _ _ ℂ) b1 b0) • km +
                      (((star G : Gate 1) : Matrix _ _ ℂ) b1 b0 * (G : Matrix _ _ ℂ) b0 b0 +
                       ((star G : Gate 1)
                         : Matrix _ _ ℂ) b1 b1 * (G : Matrix _ _ ℂ) b1 b0) • kt := by
                    module
                  rw [hlin, hc0, hc1]; simp
                · by_cases hwt : w = enum idxT
                  · subst hwt
                    simp only [hMT.symm, ↓reduceIte, map_add, map_smul, h1 (star G)]
                    have hc0 : ((star G : Gate 1)
                      : Matrix _ _ ℂ) b0 b0 * (G : Matrix _ _ ℂ) b0 b1 +
                        ((star G : Gate 1) : Matrix _ _ ℂ) b0 b1 * (G : Matrix _ _ ℂ) b1 b1 =
                          0 := by
                      rw [← gate1_mul_apply, hGG]
                      have hb01 : b0 ≠ b1 := b0_ne_b1
                      simp [hb01]
                    have hc1 : ((star G : Gate 1)
                      : Matrix _ _ ℂ) b1 b0 * (G : Matrix _ _ ℂ) b0 b1 +
                        ((star G : Gate 1) : Matrix _ _ ℂ) b1 b1 * (G : Matrix _ _ ℂ) b1 b1 =
                          1 := by
                      rw [← gate1_mul_apply, hGG]; simp
                    set km := ket (enum idxM); set kt := ket (enum idxT)
                    have hlin : (G : Matrix _ _ ℂ) b0 b1 •
                          (((star G : Gate 1) : Matrix _ _ ℂ) b0 b0 • km +
                           ((star G : Gate 1) : Matrix _ _ ℂ) b1 b0 • kt) +
                        (G : Matrix _ _ ℂ) b1 b1 •
                          (((star G : Gate 1) : Matrix _ _ ℂ) b0 b1 • km +
                           ((star G : Gate 1) : Matrix _ _ ℂ) b1 b1 • kt) =
                        (((star G : Gate 1) : Matrix _ _ ℂ) b0 b0 * (G : Matrix _ _ ℂ) b0 b1 +
                         ((star G : Gate 1)
                           : Matrix _ _ ℂ) b0 b1 * (G : Matrix _ _ ℂ) b1 b1) • km +
                        (((star G : Gate 1) : Matrix _ _ ℂ) b1 b0 * (G : Matrix _ _ ℂ) b0 b1 +
                         ((star G : Gate 1)
                           : Matrix _ _ ℂ) b1 b1 * (G : Matrix _ _ ℂ) b1 b1) • kt := by
                      module
                    rw [hlin, hc0, hc1]; simp
                  · simp only [hwm, hwt, ↓reduceIte, h1 (star G)]
              have hval := congrArg (fun φ : Qubits k => φ.ofLp y) (hact x)
              rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single x,
                ket_apply, ite_eq_left rfl, mul_one, ket_apply] at hval
              · simpa [Submonoid.coe_mul, Matrix.mul_apply] using hval
              · intro q _ hq; rw [ket_apply, ite_eq_right hq, mul_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            obtain ⟨CG, hdG, hsG, hoG, hmG⟩ := hTL (enum idxM) (enum idxT) hMT (star G)
            -- Remember `LayeredCircuit.seq (C :: Ls)` multiplies on the LEFT: `(seq Ls).matrix *
            -- C.matrix`!
            -- So put `CG` at the END (`L' ++ [CG]`), wait: `(seq (CG :: L')).matrix = (seq
            -- L').matrix * CG.matrix`!
            -- Let `W_new = G2 * W'`, then `(seq L').matrix * G2d * (G2 * W') = (seq L').matrix *
            -- W' = U`!
            refine ⟨CG :: L', G2 * W', by simp; omega, ?_, ?_, ?_, ?_⟩
            · intro C hC
              rcases List.mem_cons.mp hC with rfl | hmem
              · exact ⟨hdG, hsG, hoG⟩
              · exact hres' C hmem
            · rw [hseq_cons, hmG]
              calc
                (LayeredCircuit.seq L').matrix * G2d * (G2 * W')
                    = (LayeredCircuit.seq L').matrix * (G2d * G2) * W' := by simp [mul_assoc]
                _ = (LayeredCircuit.seq L').matrix * W' := by rw [hG2_inv, mul_one]
                _ = U := hmul'
            · -- Columns `i < m` unchanged (`W' (enum z) (enum i) = δ_{z, i}`, `i ≠ m, t`)
              intro i j hi
              rw [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single (enum i)]
              · rw [hprev' i i hi, ite_eq_left rfl, mul_one, twoLevelGate_apply]
                have him : enum i ≠ enum idxM := fun h => by
                  have := congrArg Fin.val (enum.injective h); dsimp [idxM] at this; omega
                have hit : enum i ≠ enum idxT := fun h => by
                  have := congrArg Fin.val (enum.injective h); dsimp [idxT] at this; omega
                rw [ite_eq_right him, ite_eq_right hit]
                exact if_congr ⟨fun h => enum.injective h, fun h => congrArg enum h⟩ rfl rfl
              · intro z _ hz
                have := hprev' i (enum.symm z) hi
                rw [Equiv.apply_symm_apply] at this
                have hne : enum.symm z ≠ i := fun h => hz (by rw [← h, Equiv.apply_symm_apply])
                rw [this, ite_eq_right hne, mul_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            · -- Entries `(j, m)` for `m < j < t + 1` are `0`
              intro j hjm hjt
              rw [Submonoid.coe_mul, Matrix.mul_apply]
              by_cases hjeq : j = idxT
              · subst hjeq
                rw [Finset.sum_eq_add (enum idxM) (enum idxT) hMT]
                · dsimp only [G2]; simp only [twoLevelGate_apply, ↓reduceIte, hMT.symm]
                  exact hG
                · intro z _ ⟨hzm, hzt⟩
                  dsimp only [G2]; simp [twoLevelGate_apply, hzm, hzt, Ne.symm hzt]
                · intro h; exact absurd (Finset.mem_univ _) h
                · intro h; exact absurd (Finset.mem_univ _) h
              · have hjlt : j.1 < t := by
                  have : j.1 ≠ t := fun h => hjeq (Fin.ext h); omega
                rw [Finset.sum_eq_single (enum j)]
                · rw [hzero' j hjm hjlt, mul_zero]
                · intro z _ hzj
                  have hjm' : enum j ≠ enum idxM := fun h => by
                    have := congrArg Fin.val (enum.injective h); dsimp [idxM] at this; omega
                  have hjt' : enum j ≠ enum idxT := fun h => hjeq (enum.injective h)
                  dsimp only [G2]; simp [twoLevelGate_apply, hjm', hjt', Ne.symm hzj]
                · intro h; exact absurd (Finset.mem_univ _) h
      obtain ⟨Lc, Wc, hlenC, hresC, hmulC, hprevC, hzeroC⟩ := hclear N (by omega) le_rfl
      -- Now column `m` of `Wc` is zero everywhere except `(m, m)` (entries `< m` vanish by
      -- unitarity!)
      have hcol_m_zero : ∀ j : Fin N, j ≠ idxM →
        (Wc : Matrix _ _ ℂ) (enum j) (enum idxM) = 0 := by
        intro j hjm
        rcases lt_or_gt_of_ne (fun h => hjm (Fin.ext h)) with hlt | hgt
        · -- Row `j < m`: column `j` is `e_j`, so orthogonality gives `Wc_{j, m} = 0`!
          have hWc' : star (Wc : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) *
              (Wc : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) = 1 :=
            Matrix.mem_unitaryGroup_iff'.mp Wc.2
          have horth := congrFun (congrFun hWc' (enum j)) (enum idxM)
          rw [Matrix.mul_apply, Matrix.one_apply_ne (fun h => hjm (enum.injective h))] at horth
          rw [Finset.sum_eq_single (enum j)] at horth
          · rw [Matrix.star_apply, hprevC j j hlt, ite_eq_left rfl, star_one, one_mul] at horth
            exact horth
          · intro z _ hzj
            have := hprevC j (enum.symm z) hlt
            rw [Equiv.apply_symm_apply] at this
            have hne : enum.symm z ≠ j := fun h => hzj (by rw [← h, Equiv.apply_symm_apply])
            rw [Matrix.star_apply, this, ite_eq_right hne, star_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · exact hzeroC j hgt j.isLt
      -- Hence `‖Wc_{m, m}‖ = 1`: apply a 2-level phase gate `P = diag(e^{-i arg}, 1)` on `(idxM,
      -- other)`!
      let α : ℂ := (Wc : Matrix _ _ ℂ) (enum idxM) (enum idxM)
      have hα_norm : ‖α‖ = 1 := by
        have hWc' : star (Wc : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) *
            (Wc : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) = 1 :=
          Matrix.mem_unitaryGroup_iff'.mp Wc.2
        have h1 := congrFun (congrFun hWc' (enum idxM)) (enum idxM)
        rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single (enum idxM)] at h1
        · rw [Matrix.star_apply, RCLike.star_def, Complex.conj_mul'] at h1
          have hsq : ‖α‖ ^ 2 = 1 := by exact_mod_cast h1
          exact (sq_eq_sq₀ (norm_nonneg α) zero_le_one).mp (by simpa using hsq)
        · intro z _ hzm
          have hne : enum.symm z ≠ idxM := fun h => hzm (by rw [← h, Equiv.apply_symm_apply])
          have hz0 := hcol_m_zero (enum.symm z) hne
          rw [Equiv.apply_symm_apply] at hz0
          rw [hz0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      -- Pick any partner `idxO ≠ idxM` (exists since `N = 2^k ≥ 2`)
      have hN2 : 2 ≤ N := by
        change 2 ≤ 2 ^ k; exact Nat.le_self_pow (by omega) 2
      let idxO : Fin N := if m = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hMO : enum idxM ≠ enum idxO := fun h => by
        have hv := congrArg Fin.val (enum.injective h)
        dsimp only [idxM, idxO] at hv; split_ifs at hv <;> simp at hv <;> omega
      let φ : ℝ := α.arg
      let Pgate : Gate 1 := mkGate1 (Complex.exp (-(φ : ℂ) * Complex.I)) 0 0 1
        (by
          have h := exp_mul_star_exp (-φ)
          rw [Complex.ofReal_neg] at h; simpa using h)
        (by simp) (by simp) (by simp)
      let PgateD : Gate 1 := mkGate1 (Complex.exp ((φ : ℂ) * Complex.I)) 0 0 1
        (by simpa [RCLike.star_def] using exp_mul_star_exp φ) (by simp) (by simp) (by simp)
      let P2 : Gate k := twoLevelGate (enum idxM) (enum idxO) hMO Pgate
      let P2d : Gate k := twoLevelGate (enum idxM) (enum idxO) hMO PgateD
      have hP2_inv : P2d * P2 = 1 := by
        apply Subtype.ext; ext y x
        rw [Submonoid.coe_mul, Matrix.mul_apply, Submonoid.coe_one, Matrix.one_apply]
        by_cases hxm : x = enum idxM
        · subst hxm
          rw [Finset.sum_eq_single (enum idxM)]
          · simp only [P2d, P2, twoLevelGate_apply, Pgate, PgateD, mkGate1_apply, b0_apply,
              b1_apply, Bool.false_eq_true, ↓reduceIte]
            by_cases hym : y = enum idxM
            · subst hym; simp only [↓reduceIte, ← Complex.exp_add]
              have : (φ : ℂ) * Complex.I + -(φ : ℂ) * Complex.I = 0 := by ring
              rw [this, Complex.exp_zero]
            · simp [hym]
          · intro z _ hzm
            simp [P2, twoLevelGate_apply, Pgate, mkGate1_apply, b0_apply, b1_apply, hzm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_single x]
          · simp only [P2d, P2, twoLevelGate_apply, Pgate, PgateD, mkGate1_apply, b0_apply,
              b1_apply, Bool.false_eq_true, ↓reduceIte, hxm]
            by_cases hxo : x = enum idxO
            · subst hxo; simp
              by_cases hyo : y = enum idxO
              · subst hyo; simp [hMO.symm]
              · by_cases hym : y = enum idxM <;> simp [hym, hyo, hMO]
            · simp [hxo]
          · intro z _ hzx
            simp only [P2, twoLevelGate_apply, Pgate, mkGate1_apply, b0_apply, b1_apply, hxm,
              Bool.false_eq_true, ↓reduceIte]
            by_cases hxo : x = enum idxO
            · subst hxo; simp [hzx]
            · simp [hxo, hzx]
          · intro h; exact absurd (Finset.mem_univ _) h
      obtain ⟨CP, hdP, hsP, hoP, hmP⟩ := hTL (enum idxM) (enum idxO) hMO PgateD
      -- Verify `P2 * Wc` fixes all columns `i < m + 1`!
      have hWnext : ∀ i j : Fin N, i.1 < m + 1 →
          ((P2 * Wc : Gate k) : Matrix _ _ ℂ) (enum j) (enum i) = if j = i then 1 else 0 := by
        intro i j hi
        by_cases him : i = idxM
        · subst him
          rw [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single (enum idxM)]
          · dsimp only [P2]; rw [twoLevelGate_apply, ite_eq_left rfl]
            by_cases hjm : j = idxM
            · subst hjm
              rw [ite_eq_left rfl, ite_eq_left rfl]; dsimp only [Pgate]; rw [mkGate1_apply]
              simp only [b0_apply, Bool.false_eq_true, ↓reduceIte]
              have hα_pol : α = Complex.exp ((φ : ℂ) * Complex.I) := by
                have := Complex.norm_mul_exp_arg_mul_I α
                rw [hα_norm] at this; simpa [φ] using this.symm
              change Complex.exp (-(φ : ℂ) * Complex.I) * α = 1
              rw [hα_pol, ← Complex.exp_add]
              have : -(φ : ℂ) * Complex.I + (φ : ℂ) * Complex.I = 0 := by ring
              rw [this, Complex.exp_zero]
            · have hne : enum j ≠ enum idxM := fun h => hjm (enum.injective h)
              rw [ite_eq_right hjm, ite_eq_right hne]
              by_cases hjo : enum j = enum idxO
              · rw [ite_eq_left hjo]; dsimp only [Pgate]; rw [mkGate1_apply]
                simp [b0_apply, b1_apply]
              · rw [ite_eq_right hjo, zero_mul]
          · intro z _ hzm
            have hne : enum.symm z ≠ idxM := fun h => hzm (by rw [← h, Equiv.apply_symm_apply])
            have hz0 := hcol_m_zero (enum.symm z) hne
            rw [Equiv.apply_symm_apply] at hz0; rw [hz0, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hilt : i.1 < m := by have : i.1 ≠ m := fun h => him (Fin.ext h); omega
          rw [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single (enum i)]
          · rw [hprevC i i hilt, ite_eq_left rfl, mul_one]; dsimp only [P2]; rw [twoLevelGate_apply]
            have hneM : enum i ≠ enum idxM := fun h => him (enum.injective h)
            rw [ite_eq_right hneM]
            by_cases hio : enum i = enum idxO
            · rw [ite_eq_left hio]
              by_cases hjm : enum j = enum idxM
              · rw [ite_eq_left hjm]; dsimp only [Pgate]; rw [mkGate1_apply]
                simp only [Fin.isValue, Bool.false_eq_true, ↓reduceIte, right_eq_ite_iff,
                  zero_ne_one, imp_false, ne_eq]
                exact fun h => hneM (h ▸ hjm)
              · rw [ite_eq_right hjm, ← hio]
                by_cases hji : j = i
                · subst hji; rw [ite_eq_left rfl, ite_eq_left rfl]
                  dsimp only [Pgate]; rw [mkGate1_apply]; simp [b1_apply]
                · rw [ite_eq_right hji, ite_eq_right (fun h => hji (enum.injective h))]
            · rw [ite_eq_right hio]
              exact if_congr ⟨fun h => enum.injective h, fun h => congrArg enum h⟩ rfl rfl
          · intro z _ hzi
            have := hprevC i (enum.symm z) hilt
            rw [Equiv.apply_symm_apply] at this
            have hne : enum.symm z ≠ i := fun h => hzi (by rw [← h, Equiv.apply_symm_apply])
            rw [this, ite_eq_right hne, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
      obtain ⟨Lrest, hlenR, hresR, hmulR⟩ := ih (m + 1) (by omega) (by omega) (P2 * Wc) hWnext
      -- Total list: `Lrest ++ (CP :: Lc)`!
      -- `(seq (Lrest ++ CP :: Lc)).matrix = (seq (CP :: Lc)).matrix * (seq Lrest).matrix
      --   = (seq Lc).matrix * P2d * (P2 * Wc) = (seq Lc).matrix * Wc = U`!
      refine ⟨Lrest ++ CP :: Lc, ?_, ?_, ?_⟩
      · rw [List.length_append, List.length_cons]
        have h1 : Lc.length + 1 ≤ N := by omega
        nlinarith
      · intro C hC
        rcases List.mem_append.mp hC with h1 | h2
        · exact hresR C h1
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact ⟨hdP, hsP, hoP⟩
          · exact hresC C h3
      · have hseq_app (A B : List (LayeredCircuit k)) :
            (LayeredCircuit.seq (A ++ B)).matrix =
              (LayeredCircuit.seq B).matrix * (LayeredCircuit.seq A).matrix := by
          rw [LayeredCircuit.matrix_eq, LayeredCircuit.matrix_eq, LayeredCircuit.matrix_eq,
            LayeredCircuit.toCircuit_seq, LayeredCircuit.toCircuit_seq,
            LayeredCircuit.toCircuit_seq, List.flatMap_append, Circuit.matrix_append]
        rw [hseq_app, hmulR, hseq_cons, hmP]
        calc
          (LayeredCircuit.seq Lc).matrix * P2d * (P2 * Wc)
              = (LayeredCircuit.seq Lc).matrix * (P2d * P2) * Wc := by simp [mul_assoc]
          _ = (LayeredCircuit.seq Lc).matrix * Wc := by rw [hP2_inv, mul_one]
          _ = U := hmulC
  refine ⟨N * N * d₂, N * N * s₂, fun U => ?_⟩
  obtain ⟨L, hlen, hres, hmul⟩ := hfactor 0 (Nat.zero_le N) U (fun i _ h => by omega)
  refine ⟨LayeredCircuit.seq L, ?_, ?_, ?_, hmul⟩
  · rw [LayeredCircuit.depth_seq]
    have hle : ∀ L : List (LayeredCircuit k),
        (∀ C ∈ L, C.depth ≤ d₂ ∧ C.size ≤ s₂ ∧ C.IsOver B) →
        (L.map LayeredCircuit.depth).sum ≤ L.length * d₂ := by
      intro L hL
      induction L with
      | nil => simp
      | cons C rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := (hL C List.mem_cons_self).1
        have h2 := ih (fun D hD => hL D (List.mem_cons_of_mem _ hD))
        nlinarith
    exact (hle L hres).trans (Nat.mul_le_mul_right d₂ (by simpa using hlen))
  · rw [LayeredCircuit.size_seq]
    have hle : ∀ L : List (LayeredCircuit k),
        (∀ C ∈ L, C.depth ≤ d₂ ∧ C.size ≤ s₂ ∧ C.IsOver B) →
        (L.map LayeredCircuit.size).sum ≤ L.length * s₂ := by
      intro L hL
      induction L with
      | nil => simp
      | cons C rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := (hL C List.mem_cons_self).2.1
        have h2 := ih (fun D hD => hL D (List.mem_cons_of_mem _ hD))
        nlinarith
    exact (hle L hres).trans (Nat.mul_le_mul_right s₂ (by simpa using hlen))
  · exact LayeredCircuit.isOver_seq fun C hC => (hres C hC).2.2

/-! ### Bounded-Error Inclusion from Exact Gate Simulation and `QNC ⊆ QAC ⊆ QTC` -/

/-- Exact constant-depth polynomial-size gate simulation preserves `BoundedErrorClass B i`
directly (with no amplification needed), whenever `HasCNOT B₂`. -/
theorem boundedErrorClass_subset_of_exact_gate_sim {B₁ B₂ : Set (Σ k, Gate k)}
    (hCNOT : HasCNOT B₂) (dMax : ℕ) (sBound aBound : ℕ → ℕ)
    (hsP : IsPolyBounded sBound) (haP : IsPolyBounded aBound)
    (hsim : ∀ {k : ℕ} (U : Gate k), (⟨k, U⟩ : Σ k, Gate k) ∈ B₁ →
      ∃ (a : ℕ) (C : LayeredCircuit (k + a)),
        a ≤ aBound k ∧ C.depth ≤ dMax ∧ C.size ≤ sBound k ∧ C.IsOver B₂ ∧ ExactImplements U C)
    (i : ℕ) :
    BoundedErrorClass B₁ i ⊆ BoundedErrorClass B₂ i := by
  classical
  obtain ⟨Cswap, hCswapB, hCswapM⟩ := hasSwap_iff.mp (hasSwap_of_hasCNOT hCNOT)
  intro L hL
  obtain ⟨F, hRes, hComp⟩ := mem_boundedErrorClass_iff.mp hL
  obtain ⟨hOver, hAnc, hSize, dF, hdF⟩ := inResourceBound_iff.mp hRes
  obtain ⟨Cs, ks, hCs⟩ := isPolyBounded_iff.mp hsP
  obtain ⟨Ca, ka, hCa⟩ := isPolyBounded_iff.mp haP
  let width : ℕ → ℕ := fun n => n + F.ancilla n
  let sMax : ℕ → ℕ := fun n => Cs * (width n + 1) ^ ks
  let aMax : ℕ → ℕ := fun n => Ca * (width n + 1) ^ ka
  let simAt (n : ℕ) : GateSimSpec {g ∈ B₁ | g.1 ≤ width n} B₂ dMax (sMax n) (aMax n) 0 :=
    { anc := fun {k} U h => (hsim U h.1).choose
      circ := fun {k} U h => (hsim U h.1).choose_spec.choose
      anc_le := fun {k} U h =>
        (hsim U h.1).choose_spec.choose_spec.1.trans
          ((hCa k).trans (Nat.mul_le_mul_left Ca
            (Nat.pow_le_pow_left (Nat.add_le_add_right h.2 1) ka)))
      depth_le := fun {k} U h => (hsim U h.1).choose_spec.choose_spec.2.1
      size_le := fun {k} U h =>
        (hsim U h.1).choose_spec.choose_spec.2.2.1.trans
          ((hCs k).trans (Nat.mul_le_mul_left Cs
            (Nat.pow_le_pow_left (Nat.add_le_add_right h.2 1) ks)))
      isOver := fun {k} U h => (hsim U h.1).choose_spec.choose_spec.2.2.2.1
      approx := fun {k} U h => (hsim U h.1).choose_spec.choose_spec.2.2.2.2.toApprox le_rfl }
  have hOverW (n : ℕ) : (F.circuit n).IsOver {g ∈ B₁ | g.1 ≤ width n} := by
    rw [LayeredCircuit.isOver_iff]
    intro L' hL' g hg
    refine ⟨(LayeredCircuit.isOver_iff.mp (hOver n)) L' hL' g hg, ?_⟩
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g.wires g.wires.injective
  let extra (n : ℕ) : ℕ := (F.circuit n).size * aMax n
  let totalAnc (n : ℕ) : ℕ := F.ancilla n + extra n
  let subRaw (n : ℕ) : LayeredCircuit (n + totalAnc n) :=
    (substituteLayered (simAt n) (F.circuit n) (hOverW n)).mapWires
      (finCongr (add_assoc n (F.ancilla n) (extra n))).toEmbedding
  let buildCirc (n : ℕ) : LayeredCircuit (n + totalAnc n) :=
    if hpos : 0 < width n then
      if hne : (⟨width n - 1, by dsimp [width, totalAnc] at hpos ⊢; omega⟩ : Fin (n + totalAnc n)) ≠
          ⟨n + totalAnc n - 1, by dsimp [width, totalAnc] at hpos ⊢; omega⟩ then
        (subRaw n).append (swapTwoQubits Cswap _ _ hne)
      else subRaw n
    else subRaw n
  let F' : QuantumCircuitFamily := ⟨totalAnc, buildCirc⟩
  have hWidthP : IsPolyBounded width := isPolyBounded_add isPolyBounded_id hAnc
  have haMaxP : IsPolyBounded aMax :=
    isPolyBounded_comp (f := fun m => Ca * (m + 1) ^ ka)
      (isPolyBounded_iff.mpr ⟨Ca, ka, fun _ => le_rfl⟩) hWidthP
  have hsMaxP : IsPolyBounded sMax :=
    isPolyBounded_comp (f := fun m => Cs * (m + 1) ^ ks)
      (isPolyBounded_iff.mpr ⟨Cs, ks, fun _ => le_rfl⟩) hWidthP
  refine mem_boundedErrorClass_iff.mpr ⟨F', inResourceBound_iff.mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro n
    dsimp only [F', buildCirc]
    have hsubO : (subRaw n).IsOver B₂ :=
      LayeredCircuit.isOver_mapWires _ (isOver_substituteLayered _ _ _)
    split_ifs
    · exact LayeredCircuit.isOver_append hsubO (isOver_swapTwoQubits hCswapB _ _ _)
    · exact hsubO
    · exact hsubO
  · exact isPolyBounded_add hAnc (isPolyBounded_mul hSize haMaxP)
  · refine isPolyBounded_mono (fun n => ?_)
      (isPolyBounded_add (isPolyBounded_mul hSize hsMaxP) (isPolyBounded_const Cswap.size))
    change (buildCirc n).size ≤ _
    have hsubS : (subRaw n).size ≤ (F.circuit n).size * sMax n := by
      rw [LayeredCircuit.size_mapWires]; exact size_substituteLayered_le _ _ _
    dsimp only [buildCirc]
    split_ifs
    · rw [LayeredCircuit.size_append, size_swapTwoQubits]; omega
    · omega
    · omega
  · refine ⟨dF * dMax + Cswap.depth, fun n => ?_⟩
    change (buildCirc n).depth ≤ _
    have hsubD : (subRaw n).depth ≤ dF * (Nat.log 2 (n + 1) + 1) ^ i * dMax := by
      rw [LayeredCircuit.depth_mapWires]
      exact (depth_substituteLayered_le _ _ _).trans (Nat.mul_le_mul_right dMax (hdF n))
    have hpow : 1 ≤ (Nat.log 2 (n + 1) + 1) ^ i := Nat.one_le_pow i _ (Nat.succ_pos _)
    dsimp only [buildCirc]
    split_ifs
    · rw [LayeredCircuit.depth_append, depth_swapTwoQubits]; nlinarith
    · nlinarith
    · nlinarith
  · rw [boundedErrorComputes_iff]
    intro n hn x
    have hposF : 0 < n + F.ancilla n := by omega
    have hposW : 0 < width n := hposF
    have hposF' : 0 < n + totalAnc n := by dsimp [totalAnc]; omega
    have hprob_eq : lastQubitAcceptProb hposF' (F'.circuit n) x =
        lastQubitAcceptProb hposF (F.circuit n) x := by
      let castS : Fin (width n + extra n) ≃ Fin (n + totalAnc n) :=
        finCongr (add_assoc n (F.ancilla n) (extra n))
      have hcastS_val (j : Fin (width n + extra n)) : (castS j).1 = j.1 := rfl
      let subC := substituteLayered (simAt n) (F.circuit n) (hOverW n)
      have hinpS : ket (inputPad n (totalAnc n) x) =
          embedState castS.toEmbedding (fun _ => false)
            (embedZero (a := extra n) (ket (inputPad n (F.ancilla n) x))) := by
        rw [embedZero_ket, embedState_ket]; congr 1; funext q
        have hqe : q = castS.toEmbedding (castS.symm q) := (castS.apply_symm_apply q).symm
        conv_rhs => rw [hqe, glue_apply_emb]
        have hval : (castS.symm q).1 = q.1 := by
          have := hcastS_val (castS.symm q); rw [castS.apply_symm_apply] at this; exact this.symm
        simp only [inputPad_apply, hval]
        by_cases hqn : q.1 < n
        · rw [dite_eq_left hqn, dite_eq_left (by dsimp [width]; omega), dite_eq_left hqn]
        · rw [dite_eq_right hqn]
          by_cases hqw : q.1 < width n
          · rw [dite_eq_left hqw, dite_eq_right hqn]
          · rw [dite_eq_right hqw]
      have hsub_eval : (subRaw n).eval (ket (inputPad n (totalAnc n) x)) =
          embedState castS.toEmbedding (fun _ => false)
            (embedZero (a := extra n) ((F.circuit n).eval (ket (inputPad n (F.ancilla n) x)))) := by
        dsimp only [subRaw]
        rw [hinpS, LayeredCircuit.eval_mapWires_embedState]
        congr 1
        have hex := exactImplements_iff.mp (exactImplements_substituteLayered (simAt n)
          (F.circuit n) (hOverW n)) (ket (inputPad n (F.ancilla n) x))
        simpa [LayeredCircuit.eval_eq_unitaryEquiv] using hex
      have hbit_prob : measureProb ((subRaw n).eval (ket (inputPad n (totalAnc n) x)))
            (Finset.univ.filter fun y : Fin (n + totalAnc n) → Bool =>
              y ⟨width n - 1, by dsimp [width, totalAnc]; omega⟩ = true) =
          lastQubitAcceptProb hposF (F.circuit n) x := by
        rw [hsub_eval, lastQubitAcceptProb_eq, ← measureProb_embedZero_bit (a := extra n) hposF]
        simp only [measureProb]
        refine Finset.sum_bij (fun y _ => y ∘ castS.toEmbedding) ?_ ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          have heq : castS.toEmbedding (firstEmb (n + F.ancilla n) (extra n)
              ⟨n + F.ancilla n - 1, Nat.sub_lt hposF one_pos⟩) =
              ⟨width n - 1, by dsimp [width, totalAnc]; omega⟩ :=
            Fin.ext (by rw [show castS.toEmbedding _ = castS _ from rfl, hcastS_val,
              firstEmb_apply]; rfl)
          simpa only [Function.comp_apply, heq] using hy
        · intro y₁ _ y₂ _ hc; funext q; simpa using congrFun hc (castS.symm q)
        · intro z hz
          refine ⟨z ∘ castS.symm, ?_, funext fun q => by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          have heq : castS.symm ⟨width n - 1, by dsimp [width, totalAnc]; omega⟩ =
              firstEmb (width n) (extra n) ⟨width n - 1, Nat.sub_lt hposF one_pos⟩ := by
            apply castS.injective; rw [castS.apply_symm_apply]
            exact Fin.ext (by rw [hcastS_val, firstEmb_apply]; rfl)
          simpa only [Function.comp_apply, heq] using hz
        · intro y _
          rw [embedState_apply]
          have hA : AgreeOff castS.toEmbedding y (fun _ => false) :=
            fun q hq => absurd (hq (castS.symm q)) (by simp)
          rw [ite_eq_left hA]
      rw [lastQubitAcceptProb_eq]
      change measureProb ((buildCirc n).eval (ket (inputPad n (totalAnc n) x))) _ = _
      dsimp only [buildCirc]
      rw [dite_eq_left hposW]
      by_cases hne : (⟨width n - 1, by dsimp [width, totalAnc]; omega⟩ : Fin (n + totalAnc n)) ≠
          ⟨n + totalAnc n - 1, by dsimp [width, totalAnc]; omega⟩
      · rw [dite_eq_left hne, LayeredCircuit.eval_append, measureProb_swapTwoQubits hCswapM]
        exact hbit_prob
      · rw [dite_eq_right hne]
        push Not at hne
        rw [← hne]
        exact hbit_prob
    rw [hprob_eq]
    exact (boundedErrorComputes_iff.mp hComp) n hn x

/-- Exact 1-gate zero-ancilla simulation of `genToffoli m` by `thresholdGate m m`
(permuting target wire `Fin.last m` to wire `0`). -/
theorem exists_exact_genToffoli_over_qtcGates (m : ℕ) :
    ∃ C : LayeredCircuit (m + 1),
      C.depth = 1 ∧ C.size = 1 ∧ C.IsOver qtcGates ∧ C.matrix = genToffoli m := by
  let σ : Fin (m + 1) ↪ Fin (m + 1) :=
    ⟨fun i => if h : i.1 = 0 then Fin.last m else ⟨i.1 - 1, by omega⟩,
      fun i j hij => by
        dsimp only at hij
        by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
        · exact Fin.ext (by omega)
        · rw [dite_eq_left hi, dite_eq_right hj] at hij
          have hv := congrArg Fin.val hij; simp [Fin.last] at hv; omega
        · rw [dite_eq_right hi, dite_eq_left hj] at hij
          have hv := congrArg Fin.val hij; simp [Fin.last] at hv; omega
        · rw [dite_eq_right hi, dite_eq_right hj] at hij
          have hv := congrArg Fin.val hij; dsimp only at hv; exact Fin.ext (by omega)⟩
  let C : LayeredCircuit (m + 1) := LayeredCircuit.singleGate ⟨m + 1, thresholdGate m m, σ⟩
  refine ⟨C, by simp [C], by simp [C],
    LayeredCircuit.isOver_singleGate (thresholdGate_mem_qtcGates (le_refl m)), ?_⟩
  apply Subtype.ext; ext y x
  dsimp only [C]
  rw [LayeredCircuit.matrix_singleGate, PlacedGate.matrix_apply, thresholdGate_apply,
    genToffoli_apply]
  have hsurj : Function.Surjective σ := (Finite.injective_iff_surjective).mp σ.injective
  have hoff : ∀ j, (¬∃ i, σ i = j) → y j = x j := fun j hj =>
    absurd (hsurj j) hj
  rw [ite_eq_left hoff]
  have hσ0 : σ 0 = Fin.last m := Fin.ext (by simp [σ])
  have hσs (i : Fin m) : σ i.succ = i.castSucc := Fin.ext (by simp [σ])
  have htail (w : Fin (m + 1) → Bool) : tailBits (w ∘ σ) = initBits w := by
    funext i
    rw [tailBits_apply, Function.comp_apply, initBits_apply, hσs]
  have hhw : (m ≤ hammingWeight (initBits x)) ↔ ∀ i : Fin m, initBits x i = true := by
    rw [hammingWeight_eq]
    constructor
    · intro h i
      by_contra hne
      have hlt : (Finset.univ.filter fun j : Fin m => initBits x j = true).card <
          (Finset.univ : Finset (Fin m)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,
          fun heq => by
          have : i ∈ Finset.univ.filter fun j : Fin m => initBits x j = true := by rw [heq]; simp
          exact hne (Finset.mem_filter.mp this).2⟩)
      simp only [Finset.card_univ, Fintype.card_fin] at hlt; omega
    · intro h
      have heq : (Finset.univ.filter fun j : Fin m => initBits x j = true) = Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, h j]
      rw [heq]; simp
  refine if_congr ?_ rfl rfl
  rw [htail, show decide (m ≤ hammingWeight (initBits x)) =
    decide (∀ i : Fin m, initBits x i = true) from decide_eq_decide.mpr hhw]
  constructor
  · intro h; funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [hσ0] using congrFun h 0
    · simpa [hσs, Fin.castSucc_ne_last] using congrFun h i.succ
  · intro h; funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [hσ0] using congrFun h (Fin.last m)
    · simpa [hσs, Fin.castSucc_ne_last] using congrFun h j.castSucc

/-- Tensoring with zero ancillas is the identity on `Qubits k`. -/
theorem embedZero_zero {k : ℕ} (ψ : Qubits k) : embedZero (a := 0) ψ = ψ := by
  ext y; rw [embedZero_apply]
  have hA : AgreeOff (firstEmb k 0) y (fun _ => false) := fun j hj =>
    absurd (hj j) (not_not.mpr (Fin.ext (by rw [firstEmb_apply]; rfl)))
  rw [ite_eq_left hA]
  have hc : y ∘ firstEmb k 0 = y := funext fun j =>
    congrArg y (Fin.ext (by rw [firstEmb_apply]; rfl))
  rw [hc]

private theorem singleQubitGate_matrix_eq_self (U : Gate 1) :
    (LayeredCircuit.singleQubitGate U 0).matrix = U := by
  apply Subtype.ext; ext y x
  have hA : ∀ j : Fin 1, j ≠ 0 → y j = x j := fun j hj => absurd (Fin.ext (by omega)) hj
  rw [singleQubitGate_matrix, ite_eq_left hA]
  have hy : (fun _ : Fin 1 => y 0) = y := funext fun i => congrArg y (Fin.ext (by omega))
  have hx : (fun _ : Fin 1 => x 0) = x := funext fun i => congrArg x (Fin.ext (by omega))
  rw [hy, hx]

/-- `QNC^i ⊆ QAC^i` for all `i : ℕ`. -/
theorem qnc_subset_qac (i : ℕ) : QNC i ⊆ QAC i := by
  obtain ⟨d2, s2, h2⟩ := exists_exact_of_hasCNOT hasCNOT_qacGates (k := 2) (by decide)
  refine exactClass_subset_of_exact_gate_sim hasCNOT_qacGates d2 (fun _ => s2) (fun _ => 0)
    (isPolyBounded_const s2) (isPolyBounded_const 0) (fun {k} U hU => ?_) i
  rcases mem_qncGates_iff.mp hU with h1 | h2k
  · subst h1
    refine ⟨0, LayeredCircuit.singleQubitGate U 0, le_rfl, by simp, by simp,
      LayeredCircuit.isOver_singleQubitGate _ _ _, exactImplements_iff.mpr fun ψ => ?_⟩
    rw [embedZero_zero, embedZero_zero, LayeredCircuit.eval_eq_unitaryEquiv,
      singleQubitGate_matrix_eq_self]
  · subst h2k
    obtain ⟨C, hd, hs, ho, hm⟩ := h2 U
    exact ⟨0, C, le_rfl, hd, hs, ho, exactImplements_iff.mpr fun ψ => by
      rw [embedZero_zero, embedZero_zero, LayeredCircuit.eval_eq_unitaryEquiv, hm]⟩

/-- `BQNC^i ⊆ BQAC^i` for all `i : ℕ`. -/
theorem bqnc_subset_bqac (i : ℕ) : BQNC i ⊆ BQAC i := by
  obtain ⟨d2, s2, h2⟩ := exists_exact_of_hasCNOT hasCNOT_qacGates (k := 2) (by decide)
  refine boundedErrorClass_subset_of_exact_gate_sim hasCNOT_qacGates d2 (fun _ => s2) (fun _ => 0)
    (isPolyBounded_const s2) (isPolyBounded_const 0) (fun {k} U hU => ?_) i
  rcases mem_qncGates_iff.mp hU with h1 | h2k
  · subst h1
    refine ⟨0, LayeredCircuit.singleQubitGate U 0, le_rfl, by simp, by simp,
      LayeredCircuit.isOver_singleQubitGate _ _ _, exactImplements_iff.mpr fun ψ => ?_⟩
    rw [embedZero_zero, embedZero_zero, LayeredCircuit.eval_eq_unitaryEquiv,
      singleQubitGate_matrix_eq_self]
  · subst h2k
    obtain ⟨C, hd, hs, ho, hm⟩ := h2 U
    exact ⟨0, C, le_rfl, hd, hs, ho, exactImplements_iff.mpr fun ψ => by
      rw [embedZero_zero, embedZero_zero, LayeredCircuit.eval_eq_unitaryEquiv, hm]⟩

/-- `QAC^i ⊆ QTC^i` for all `i : ℕ`. -/
theorem qac_subset_qtc (i : ℕ) : QAC i ⊆ QTC i := by
  refine exactClass_subset_of_exact_gate_sim hasCNOT_qtcGates 1 (fun _ => 1) (fun _ => 0)
    (isPolyBounded_const 1) (isPolyBounded_const 0) (fun {k} U hU => ?_) i
  rcases hU with h1 | ⟨m, hEq⟩
  · rw [mem_singleQubitGates_iff] at h1; dsimp only at h1; subst h1
    refine ⟨0, LayeredCircuit.singleQubitGate U 0, le_rfl, by simp, by simp,
      LayeredCircuit.isOver_singleQubitGate _ _ _, exactImplements_iff.mpr fun ψ => ?_⟩
    rw [embedZero_zero, embedZero_zero, LayeredCircuit.eval_eq_unitaryEquiv,
      singleQubitGate_matrix_eq_self]
  · cases hEq
    obtain ⟨C, hd, hs, ho, hm⟩ := exists_exact_genToffoli_over_qtcGates m
    exact ⟨0, C, le_rfl, le_of_eq hd, le_of_eq hs, ho, exactImplements_iff.mpr fun ψ => by
      rw [embedZero_zero, embedZero_zero, LayeredCircuit.eval_eq_unitaryEquiv, hm]⟩

/-- `BQAC^i ⊆ BQTC^i` for all `i : ℕ`. -/
theorem bqac_subset_bqtc (i : ℕ) : BQAC i ⊆ BQTC i := by
  refine boundedErrorClass_subset_of_exact_gate_sim hasCNOT_qtcGates 1 (fun _ => 1) (fun _ => 0)
    (isPolyBounded_const 1) (isPolyBounded_const 0) (fun {k} U hU => ?_) i
  rcases hU with h1 | ⟨m, hEq⟩
  · rw [mem_singleQubitGates_iff] at h1; dsimp only at h1; subst h1
    refine ⟨0, LayeredCircuit.singleQubitGate U 0, le_rfl, by simp, by simp,
      LayeredCircuit.isOver_singleQubitGate _ _ _, exactImplements_iff.mpr fun ψ => ?_⟩
    rw [embedZero_zero, embedZero_zero, LayeredCircuit.eval_eq_unitaryEquiv,
      singleQubitGate_matrix_eq_self]
  · cases hEq
    obtain ⟨C, hd, hs, ho, hm⟩ := exists_exact_genToffoli_over_qtcGates m
    exact ⟨0, C, le_rfl, le_of_eq hd, le_of_eq hs, ho, exactImplements_iff.mpr fun ψ => by
      rw [embedZero_zero, embedZero_zero, LayeredCircuit.eval_eq_unitaryEquiv, hm]⟩

end Papers.arxiv_2411_04953
