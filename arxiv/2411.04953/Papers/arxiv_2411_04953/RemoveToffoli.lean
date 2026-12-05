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

public import Papers.arxiv_2411_04953.SubsRefutation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Light-Cone Locality and Case-2 Refutation of Branch 1 (`|S_n| ≥ Ω(2^n)`)

This module proves that on the full even-Hamming-weight family `S_m = ℰ_m` (`|ℰ_m| = 2^{m-1}`),
every `U_{ℰ_m}` phase gate decomposes into a depth-`0` layer of single-qubit gates, and uses
backward/forward light-cone locality for `QNC` circuits to refute Branch 1 (`|S_n| ≥ Ω(2^n)`) of
Corollary `main.tex:440-442` (`main.tex:109, 413, 426`).

## Main definitions

* `layerCone`, `lightCone`, `fwdCone`: causal light cones of layered quantum circuits.

## Main results

* `exists_qnc_eq_of_evenWeightFamily`: depth-preserving elimination of `U_{ℰ_m}` gates.
* `disproof_branch1_parity`, `disproof_branch1_nekomata`: Case-2 refutations of Branch 1 for
  approximate `Parity_n` (`2^d < n → 1/2 ≤ ε`) and approximate `n`-nekomata (`4^d < n → 1/2 ≤ ε`).
* `branch1_and_subs_standing_hypotheses_nonvacuous`: joint non-vacuity witness.
-/

public section

namespace Papers.arxiv_2411_04953

open Cslib.Quantum Matrix

/-! ### Light-Cone Locality and Refutations of Branch 1 (`|S_n| ≥ Ω(2^n)`) -/

private noncomputable def negIGate : Gate 1 :=
  mkGate1 (-1) 0 0 (-1) (by simp) (by simp) (by simp) (by simp)

private noncomputable def negZGateRT : Gate 1 :=
  mkGate1 (-1) 0 0 1 (by simp) (by simp) (by simp) (by simp)

private noncomputable def zGateRT : Gate 1 :=
  mkGate1 1 0 0 (-1) (by simp) (by simp) (by simp) (by simp)

private theorem matrix_singleGate_negI {N : ℕ} (q : Fin N) :
    (⟨1, negIGate, ⟨fun _ => q, fun a b _ => Subsingleton.elim a b⟩⟩ : PlacedGate N).matrix =
      ⟨-(1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ), by
        rw [Matrix.mem_unitaryGroup_iff]; simp⟩ := by
  apply Subtype.ext; ext y x
  rw [PlacedGate.matrix_apply]
  change (if ∀ j : Fin N, (¬∃ _ : Fin 1, q = j) → y j = x j then
      (negIGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y q) (fun _ => x q) else 0) =
    (-(1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) y x
  rw [Matrix.neg_apply, Matrix.one_apply, negIGate, mkGate1_apply]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left (fun _ _ => rfl), ite_eq_left rfl]
    cases y q <;> simp
  · rw [ite_eq_right hyx, neg_zero]
    by_cases hrest : ∀ j : Fin N, (¬∃ _ : Fin 1, q = j) → y j = x j
    · rw [ite_eq_left hrest]
      have hne : y q ≠ x q := fun h => hyx (funext fun j => by
        by_cases hj : j = q
        · subst hj; exact h
        · exact hrest j fun ⟨_, hq⟩ => hj hq.symm)
      cases hy : y q <;> cases hx : x q <;> simp_all
    · rw [ite_eq_right hrest]

private theorem matrix_parityRestricted_evenWeight_eq_singles {N m : ℕ} (hN : 0 < N)
    (e : Fin m ↪ Fin N) :
    ∃ (S : List (PlacedGate N)),
      (∀ g ∈ S, g.arity = 1) ∧
      (∀ h : PlacedGate N,
        PlacedGateDisjoint h ⟨m, parityRestrictedGate (evenWeightSet m), e⟩ →
        ∀ x ∈ S, h.matrix * x.matrix = x.matrix * h.matrix) ∧
      Circuit.matrix S =
        (⟨m, parityRestrictedGate (evenWeightSet m), e⟩ : PlacedGate N).matrix := by
  cases m with
  | zero =>
    refine ⟨[⟨1, negIGate, ⟨fun _ => ⟨0, hN⟩, fun a b _ => Subsingleton.elim a b⟩⟩],
      by simp, ?_, ?_⟩
    · intro h _ x hx
      rw [List.mem_singleton.mp hx, matrix_singleGate_negI]
      apply Subtype.ext; simp
    · rw [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, matrix_singleGate_negI]
      apply Subtype.ext; ext y x
      rw [PlacedGate.matrix_apply, parityRestrictedGate_apply]
      have hiff : (∀ j : Fin N, (¬∃ i : Fin 0, e i = j) → y j = x j) ↔ y = x :=
        ⟨fun h => funext fun j => h j fun ⟨i, _⟩ => Fin.elim0 i, fun h j _ => congrFun h j⟩
      rw [if_congr hiff rfl rfl]
      have h0mem : (x ∘ e) ∈ evenWeightSet 0 := by simp [mem_evenWeightSet_iff, hammingWeight_eq]
      by_cases hyx : y = x
      · subst hyx; simp [h0mem]
      · simp [hyx]
  | succ m =>
    let g0 : PlacedGate N := ⟨1, negZGateRT, ⟨fun _ => e 0, fun a b _ => Subsingleton.elim a b⟩⟩
    let rest : List (PlacedGate N) :=
      (List.finRange m).map fun i =>
        ⟨1, zGateRT, ⟨fun _ => e i.succ, fun a b _ => Subsingleton.elim a b⟩⟩
    refine ⟨g0 :: rest, ?_, ?_, ?_⟩
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hmem
      · rfl
      · rcases List.mem_map.mp hmem with ⟨_, _, rfl⟩; rfl
    · intro h hdisj x hx
      refine placedGateDisjoint_commute (placedGateDisjoint_iff.mpr ?_)
      rcases List.mem_cons.mp hx with rfl | hmem
      · intro i _ hEq; exact placedGateDisjoint_iff.mp hdisj i 0 hEq
      · rcases List.mem_map.mp hmem with ⟨k, _, rfl⟩
        intro i _ hEq; exact placedGateDisjoint_iff.mp hdisj i k.succ hEq
    · have hsingle (U : Gate 1) (d0 d1 : ℂ)
          (hd0 : (U : Matrix (Fin 1 → Bool) (Fin 1 →
            Bool) ℂ) (fun _ => false) (fun _ => false) = d0)
          (hd1 : (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => true) (fun _ => true) = d1)
          (h01 : (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => false) (fun _ => true) = 0)
          (h10 : (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => true) (fun _ => false) = 0)
          (q : Fin N) (x : Fin N → Bool) :
          (⟨1, U, ⟨fun _ => q, fun a b _ => Subsingleton.elim a b⟩⟩ : PlacedGate N).eval (ket x) =
            (if x q then d1 else d0) • ket x := by
        have hgw (i : Fin 1) :
            (⟨1, U, ⟨fun _ => q, fun a b _ => Subsingleton.elim a b⟩⟩ : PlacedGate N).wires i =
              q := rfl
        ext y
        rw [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single x]
        · rw [ket_apply, ite_eq_left rfl, mul_one, PlacedGate.matrix_apply, WithLp.ofLp_smul,
            Pi.smul_apply, smul_eq_mul, ket_apply]
          simp only [Function.comp_def, hgw]
          by_cases hyx : y = x
          · subst hyx
            rw [ite_eq_left (fun _ _ => rfl), ite_eq_left rfl, mul_one]
            cases hx : y q
            · simpa [hx] using hd0
            · simpa [hx] using hd1
          · rw [ite_eq_right hyx, mul_zero]
            by_cases hrest : ∀ j : Fin N, (¬∃ _ : Fin 1, q = j) → y j = x j
            · rw [ite_eq_left hrest]
              have hne : y q ≠ x q := fun h => hyx (funext fun j => by
                by_cases hj : j = q
                · subst hj; exact h
                · exact hrest j fun ⟨_, hq⟩ => hj hq.symm)
              cases hy : y q <;> cases hx : x q
              · exact absurd (hy.trans hx.symm) hne
              · simpa [hy, hx] using h01
              · simpa [hy, hx] using h10
              · exact absurd (hy.trans hx.symm) hne
            · exact ite_eq_right hrest
        · intro z _ hz; rw [ket_apply, ite_eq_right hz, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hlist : ∀ (ls : List (Fin m)) (x : Fin N → Bool),
          Circuit.eval (ls.map fun i =>
            (⟨1, zGateRT, ⟨fun _ => e i.succ, fun a b _ => Subsingleton.elim a b⟩⟩ : PlacedGate N))
            (ket x) =
          (ls.map fun i => if x (e i.succ) then (-1 : ℂ) else 1).prod • ket x := by
        intro ls x
        induction ls with
        | nil => simp
        | cons i t ih =>
          rw [List.map_cons, Circuit.eval_cons, hsingle zGateRT 1 (-1)
            (by simp [zGateRT, mkGate1_apply]) (by simp [zGateRT, mkGate1_apply])
            (by simp [zGateRT, mkGate1_apply]) (by simp [zGateRT, mkGate1_apply]),
            map_smul, ih, smul_smul, List.map_cons, List.prod_cons, mul_comm]
      have hact (x : Fin N → Bool) :
          Circuit.eval (g0 :: rest) (ket x) =
            (⟨m + 1, parityRestrictedGate (evenWeightSet (m +
              1)), e⟩ : PlacedGate N).eval (ket x) := by
        rw [Circuit.eval_cons, hsingle negZGateRT (-1) 1
          (by simp [negZGateRT, mkGate1_apply]) (by simp [negZGateRT, mkGate1_apply])
          (by simp [negZGateRT, mkGate1_apply]) (by simp [negZGateRT, mkGate1_apply]),
          map_smul, hlist, smul_smul]
        have hprod : (if x (e 0) then (1 : ℂ) else -1) *
            ((List.finRange m).map fun i => if x (e i.succ) then (-1 : ℂ) else 1).prod =
            if (x ∘ e) ∈ evenWeightSet (m + 1) then (-1 : ℂ) else 1 := by
          have hfin : (∏ i : Fin (m + 1), if x (e i) then (-1 : ℂ) else 1) =
              (if x (e 0) then (-1 : ℂ) else 1) *
                ∏ i : Fin m, if x (e i.succ) then (-1 : ℂ) else 1 := Fin.prod_univ_succ _
          have hlist_eq :
              ((List.finRange m).map fun i => if x (e i.succ) then (-1 : ℂ) else 1).prod =
              ∏ i : Fin m, if x (e i.succ) then (-1 : ℂ) else 1 := (Fin.prod_univ_def _).symm
          have hneg : (if x (e 0) then (1 : ℂ) else -1) = -(if x (e 0) then (-1 : ℂ) else 1) := by
            cases x (e 0) <;> simp
          rw [hlist_eq, hneg, neg_mul, ← hfin,
            show (∏ i : Fin (m + 1), if x (e i) then (-1 : ℂ) else 1) =
                if hammingWeight (x ∘ e) % 2 = 1 then (-1 : ℂ) else 1 by
              simpa [Function.comp_apply] using prod_neg_one_pow_hammingWeight (x ∘ e)]
          simp only [mem_evenWeightSet_iff]
          by_cases hp : hammingWeight (x ∘ e) % 2 = 0
          · simp [hp]
          · have heq1 : hammingWeight (x ∘ e) % 2 = 1 := by omega
            simp [heq1]
        rw [hprod]
        ext y
        rw [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single x]
        · rw [ket_apply, ite_eq_left rfl, mul_one, PlacedGate.matrix_apply,
            parityRestrictedGate_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
          by_cases hyx : y = x
          · subst hyx; rw [ite_eq_left (fun _ _ => rfl), ite_eq_left rfl, ite_eq_left rfl, mul_one]
          · rw [ite_eq_right hyx, mul_zero]
            by_cases hoff : ∀ j : Fin N, (¬∃ i : Fin (m + 1), e i = j) → y j = x j
            · rw [ite_eq_left hoff]
              have hne : y ∘ e ≠ x ∘ e := fun h => hyx (funext fun j => by
                by_cases hj : ∃ i, e i = j
                · obtain ⟨i, rfl⟩ := hj; exact congrFun h i
                · exact hoff j hj)
              rw [ite_eq_right hne]
            · rw [ite_eq_right hoff]
        · intro z _ hz; rw [ket_apply, ite_eq_right hz, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      apply Subtype.ext; ext y x
      have hval := congrArg (fun φ : Qubits N => φ.ofLp y) (hact x)
      rw [Circuit.eval_ket_apply, PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct,
        Finset.sum_eq_single x] at hval
      · simpa [ket_apply] using hval
      · intro z _ hz; rw [ket_apply, ite_eq_right hz, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h

private theorem comm_circuit_matrix_of_forall {N : ℕ} {U : Gate N} {S : List (PlacedGate N)}
    (h : ∀ x ∈ S, U * x.matrix = x.matrix * U) :
    U * Circuit.matrix S = Circuit.matrix S * U := by
  induction S with
  | nil => simp
  | cons x rest ih =>
    rw [Circuit.matrix_cons]
    have h1 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have h2 := h x List.mem_cons_self
    calc
      U * (Circuit.matrix rest * x.matrix) = (U * Circuit.matrix rest) * x.matrix := by
        rw [mul_assoc]
      _ = (Circuit.matrix rest * U) * x.matrix := by rw [h1]
      _ = Circuit.matrix rest * (U * x.matrix) := by rw [mul_assoc]
      _ = Circuit.matrix rest * (x.matrix * U) := by rw [h2]
      _ = (Circuit.matrix rest * x.matrix) * U := by rw [mul_assoc]

/-- Any circuit over `qncParityFamilyGates evenWeightSet` on `N ≥ 1` qubits has an exact
depth-preserving equivalent circuit over `qncGates` (since `U_{ℰ_m}` is a layer of single-qubit
gates). -/
theorem exists_qnc_eq_of_evenWeightFamily {N : ℕ} (hN : 0 < N) (C : LayeredCircuit N)
    (hOver : C.IsOver (qncParityFamilyGates evenWeightSet)) :
    ∃ C' : LayeredCircuit N, C'.depth = C.depth ∧ C'.IsOver qncGates ∧ C'.matrix = C.matrix := by
  have hsplit : ∀ (ms : List (PlacedGate N)),
      ms.Pairwise PlacedGateDisjoint →
      (∀ g ∈ ms, (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ qncParityFamilyGates evenWeightSet) →
      ∃ (extraS keptM : List (PlacedGate N)),
        (∀ g ∈ extraS, g.arity = 1) ∧
        keptM.Pairwise PlacedGateDisjoint ∧
        (∀ g ∈ keptM, g ∈ ms) ∧
        (∀ g ∈ keptM, (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ qncGates) ∧
        (∀ h : PlacedGate N, (∀ g ∈ ms, PlacedGateDisjoint h g) →
          h.matrix * Circuit.matrix extraS = Circuit.matrix extraS * h.matrix) ∧
        Circuit.matrix (extraS ++ keptM) = Circuit.matrix ms := by
    intro ms hpw hmem
    induction ms with
    | nil => exact ⟨[], [], by simp, List.Pairwise.nil, by simp, by simp, by simp, rfl⟩
    | cons g rest ih =>
      obtain ⟨hg_disj, hrest_pw⟩ := List.pairwise_cons.mp hpw
      obtain ⟨eS, kM, heS, hkM_pw, hkM_sub, hkM_over, heS_comm, hmat_rest⟩ :=
        ih hrest_pw (fun g' hg' => hmem g' (List.mem_cons_of_mem _ hg'))
      have hgm := hmem g List.mem_cons_self
      rcases hgm with hqnc | ⟨m, hEq⟩
      · refine ⟨eS, g :: kM, heS,
          List.pairwise_cons.mpr ⟨fun g' hg' => hg_disj g' (hkM_sub g' hg'), hkM_pw⟩,
          fun g' hg' => (List.mem_cons.mp hg').elim (fun h => h ▸ List.mem_cons_self)
            (fun h => List.mem_cons_of_mem _ (hkM_sub g' h)),
          fun g' hg' => (List.mem_cons.mp hg').elim (fun h => h ▸ hqnc) (hkM_over g'),
          fun h hh => heS_comm h fun g' hg' => hh g' (List.mem_cons_of_mem _ hg'), ?_⟩
        rw [Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_cons, ← hmat_rest,
          Circuit.matrix_append, mul_assoc, heS_comm g hg_disj, ← mul_assoc]
      · cases g with | mk arity gate wires =>
        dsimp only at hEq
        cases hEq
        obtain ⟨Sg, hSg1, hSg_comm, hSgM⟩ := matrix_parityRestricted_evenWeight_eq_singles hN wires
        refine ⟨Sg ++ eS, kM, fun x hx => (List.mem_append.mp hx).elim (hSg1 x) (heS x),
          hkM_pw, fun g' hg' => List.mem_cons_of_mem _ (hkM_sub g' hg'), hkM_over, ?_, ?_⟩
        · intro h hh
          have h1 := comm_circuit_matrix_of_forall (hSg_comm h (hh _ List.mem_cons_self))
          have h2 := heS_comm h fun g' hg' => hh g' (List.mem_cons_of_mem _ hg')
          rw [Circuit.matrix_append, ← mul_assoc, h2, mul_assoc, h1, ← mul_assoc]
        · rw [List.append_assoc, Circuit.matrix_append, hmat_rest, hSgM, Circuit.matrix_cons]
  have hlayer (L : CircuitLayer N)
      (hL : ∀ g ∈ L.multis,
        (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ qncParityFamilyGates evenWeightSet) :
      ∃ L' : CircuitLayer N,
        (∀ g ∈ L'.multis, (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ qncGates) ∧
        Circuit.matrix (L'.singles ++ L'.multis) = Circuit.matrix (L.singles ++ L.multis) := by
    obtain ⟨eS, kM, heS, hkM_pw, _, hkM_over, _, hmat⟩ := hsplit L.multis L.multis_disjoint hL
    refine ⟨⟨L.singles ++ eS, kM,
      fun g hg => (List.mem_append.mp hg).elim (L.singles_arity g) (heS g), hkM_pw⟩,
      hkM_over, ?_⟩
    dsimp only
    rw [List.append_assoc, Circuit.matrix_append, hmat, Circuit.matrix_append]
  have hlayers : ∀ (ls : List (CircuitLayer N)),
      (∀ L ∈ ls, ∀ g ∈ L.multis,
        (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ qncParityFamilyGates evenWeightSet) →
      ∃ ls' : List (CircuitLayer N),
        ls'.length = ls.length ∧
        (∀ L' ∈ ls', ∀ g ∈ L'.multis, (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ qncGates) ∧
        Circuit.matrix (ls'.flatMap fun L => L.singles ++ L.multis) =
          Circuit.matrix (ls.flatMap fun L => L.singles ++ L.multis) := by
    intro ls hls
    induction ls with
    | nil => exact ⟨[], rfl, by simp, rfl⟩
    | cons L rest ih =>
      obtain ⟨L', hL'over, hL'mat⟩ := hlayer L (hls L List.mem_cons_self)
      obtain ⟨rest', hlen, hover, hmat⟩ :=
        ih (fun L₁ hL₁ => hls L₁ (List.mem_cons_of_mem _ hL₁))
      refine ⟨L' :: rest', by simp [hlen], fun L₁ hL₁ => ?_, ?_⟩
      · rcases List.mem_cons.mp hL₁ with rfl | hmem
        · exact hL'over
        · exact hover L₁ hmem
      · simp only [List.flatMap_cons, Circuit.matrix_append, hmat, hL'mat]
  obtain ⟨ls', hlen, hover, hmat⟩ := hlayers C.layers (LayeredCircuit.isOver_iff.mp hOver)
  refine ⟨⟨ls', C.finalSingles, C.finalSingles_arity⟩,
    by rw [LayeredCircuit.depth_eq, LayeredCircuit.depth_eq]; exact hlen,
    LayeredCircuit.isOver_iff.mpr hover, ?_⟩
  rw [LayeredCircuit.matrix_eq, LayeredCircuit.matrix_eq, LayeredCircuit.toCircuit_eq,
    LayeredCircuit.toCircuit_eq, Circuit.matrix_append, Circuit.matrix_append, hmat]

/-- Support (touched wire set) of a placed gate. -/
private def gateSupp {N : ℕ} (g : PlacedGate N) : Finset (Fin N) :=
  Finset.univ.image g.wires

private theorem mem_gateSupp_iff {N : ℕ} {g : PlacedGate N} {q : Fin N} :
    q ∈ gateSupp g ↔ ∃ i : Fin g.arity, g.wires i = q := by
  simp [gateSupp]

private theorem card_gateSupp_le {N : ℕ} (g : PlacedGate N) : (gateSupp g).card ≤ g.arity := by
  simpa [gateSupp] using Finset.card_image_le (f := g.wires) (s := Finset.univ)

private theorem disjoint_gateSupp_of_placedGateDisjoint {N : ℕ} {g₁ g₂ : PlacedGate N}
    (h : PlacedGateDisjoint g₁ g₂) : Disjoint (gateSupp g₁) (gateSupp g₂) := by
  refine Finset.disjoint_left.mpr fun q h1 h2 => ?_
  obtain ⟨i, rfl⟩ := mem_gateSupp_iff.mp h1
  obtain ⟨j, hj⟩ := mem_gateSupp_iff.mp h2
  exact placedGateDisjoint_iff.mp h i j hj.symm

/-- Single-layer causal cone of a wire set `K`: qubits in `K` or sharing a multi-qubit gate in `L`
with some qubit in `K`. -/
noncomputable def layerCone {N : ℕ} (L : CircuitLayer N) (K : Finset (Fin N)) : Finset (Fin N) := by
  classical
  exact K ∪ (L.multis.filter fun g => ¬Disjoint K (gateSupp g)).toFinset.biUnion gateSupp

/-- Backward causal light cone of wire set `K` through layers `ls`. -/
noncomputable def lightCone {N : ℕ} : List (CircuitLayer N) → Finset (Fin N) → Finset (Fin N)
  | [], K => K
  | L :: rest, K => layerCone L (lightCone rest K)

/-- Forward causal light cone of wire set `K` through circuit `C`. -/
noncomputable def fwdCone {N : ℕ} (C : LayeredCircuit N) (K : Finset (Fin N)) : Finset (Fin N) :=
  lightCone C.layers.reverse K

private theorem subset_layerCone {N : ℕ} (L : CircuitLayer N) (K : Finset (Fin N)) :
    K ⊆ layerCone L K := by
  classical
  dsimp only [layerCone]
  exact Finset.subset_union_left

private theorem subset_lightCone {N : ℕ} (ls : List (CircuitLayer N)) (K : Finset (Fin N)) :
    K ⊆ lightCone ls K := by
  induction ls with
  | nil => exact Finset.Subset.rfl
  | cons L rest ih => exact ih.trans (subset_layerCone L _)

private theorem mem_layerCone_iff {N : ℕ} (L : CircuitLayer N) (K : Finset (Fin N)) (v : Fin N) :
    v ∈ layerCone L K ↔ v ∈ K ∨ ∃ g ∈ L.multis, v ∈ gateSupp g ∧ ∃ u ∈ K, u ∈ gateSupp g := by
  classical
  simp only [layerCone, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset, List.mem_filter,
    decide_eq_true_eq, Finset.not_disjoint_iff]
  constructor
  · rintro (hv | ⟨g, ⟨hg, u, hu, hug⟩, hv⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨g, hg, hv, u, hu, hug⟩
  · rintro (hv | ⟨g, hg, hv, u, hu, hug⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨g, ⟨hg, u, hu, hug⟩, hv⟩

private theorem mem_layerCone_singleton_symm {N : ℕ} (L : CircuitLayer N) (u v : Fin N) :
    v ∈ layerCone L {u} ↔ u ∈ layerCone L {v} := by
  simp only [mem_layerCone_iff, Finset.mem_singleton]
  constructor
  · rintro (rfl | ⟨g, hg, hv, u', rfl, hu⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨g, hg, hu, v, rfl, hv⟩
  · rintro (rfl | ⟨g, hg, hu, v', rfl, hv⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨g, hg, hv, u, rfl, hu⟩

private theorem mem_layerCone_exists {N : ℕ} (L : CircuitLayer N) (K : Finset (Fin N)) (v : Fin N) :
    v ∈ layerCone L K ↔ ∃ u ∈ K, v ∈ layerCone L {u} := by
  simp only [mem_layerCone_iff, Finset.mem_singleton]
  constructor
  · rintro (hv | ⟨g, hg, hv, u, hu, hug⟩)
    · exact ⟨v, hv, Or.inl rfl⟩
    · exact ⟨u, hu, Or.inr ⟨g, hg, hv, u, rfl, hug⟩⟩
  · rintro ⟨u, hu, hEq | ⟨g, hg, hv, u', hu', hug⟩⟩
    · exact Or.inl (hEq ▸ hu)
    · exact Or.inr ⟨g, hg, hv, u', hu'.symm ▸ hu, hug⟩

private theorem lightCone_append {N : ℕ} (ls₁ ls₂ : List (CircuitLayer N)) (K : Finset (Fin N)) :
    lightCone (ls₁ ++ ls₂) K = lightCone ls₁ (lightCone ls₂ K) := by
  induction ls₁ with
  | nil => rfl
  | cons L rest ih => simp [lightCone, ih]

private theorem mem_lightCone_iff {N : ℕ} (ls : List (CircuitLayer N)) (K : Finset (Fin N))
    (v : Fin N) :
    v ∈ lightCone ls K ↔ ∃ u ∈ K, u ∈ lightCone ls.reverse {v} := by
  induction ls generalizing v with
  | nil => simp [lightCone]
  | cons L rest ih =>
    rw [lightCone, mem_layerCone_exists, List.reverse_cons, lightCone_append]
    constructor
    · rintro ⟨w, hw, hvw⟩
      obtain ⟨u, hu, huw⟩ := (ih w).mp hw
      refine ⟨u, hu, ?_⟩
      have hvw' : w ∈ layerCone L {v} := (mem_layerCone_singleton_symm L w v).mp hvw
      have hmono : ∀ (ms : List (CircuitLayer N)) {A B : Finset (Fin N)},
          A ⊆ B → lightCone ms A ⊆ lightCone ms B := by
        intro ms A B hAB
        induction ms with
        | nil => exact hAB
        | cons M rs ihr =>
          intro x hx
          obtain ⟨y, hy, hxy⟩ := (mem_layerCone_exists M _ x).mp hx
          exact (mem_layerCone_exists M _ x).mpr ⟨y, ihr hy, hxy⟩
      exact hmono rest.reverse (Finset.singleton_subset_iff.mpr hvw') huw
    · rintro ⟨u, hu, hu_mem⟩
      -- `lightCone [L] {v} = layerCone L {v}`
      have hex : ∀ (ms : List (CircuitLayer N)) (A : Finset (Fin N)) (x : Fin N),
          x ∈ lightCone ms A → ∃ w ∈ A, x ∈ lightCone ms {w} := by
        intro ms A x hx
        induction ms generalizing x with
        | nil => exact ⟨x, hx, by simp [lightCone]⟩
        | cons M rs ihr =>
          obtain ⟨y, hy, hxy⟩ := (mem_layerCone_exists M _ x).mp hx
          obtain ⟨w, hw, hyw⟩ := ihr y hy
          exact ⟨w, hw, (mem_layerCone_exists M _ x).mpr ⟨y, hyw, hxy⟩⟩
      obtain ⟨w, hw, huw⟩ :=
        hex rest.reverse (layerCone L {v}) u (by simpa [lightCone] using hu_mem)
      exact ⟨w, (ih w).mpr ⟨u, hu, huw⟩, (mem_layerCone_singleton_symm L w v).mpr hw⟩

private theorem disjoint_lightCone_of_not_mem_fwdCone {N : ℕ} (C : LayeredCircuit N)
    {q₁ q₂ : Fin N} (hnot : q₂ ∉ fwdCone C (lightCone C.layers {q₁})) :
    Disjoint (lightCone C.layers {q₁}) (lightCone C.layers {q₂}) := by
  refine Finset.disjoint_left.mpr fun w hw₁ hw₂ => hnot ?_
  rw [fwdCone, mem_lightCone_iff]
  refine ⟨w, hw₁, ?_⟩
  simpa using hw₂

private theorem card_layerCone_le {N : ℕ} (L : CircuitLayer N) (K : Finset (Fin N))
    (h2 : ∀ g ∈ L.multis, g.arity ≤ 2) :
    (layerCone L K).card ≤ 2 * K.card := by
  classical
  have haux : ∀ (ms : List (PlacedGate N)),
      ms.Pairwise PlacedGateDisjoint →
      (∀ g ∈ ms, g.arity ≤ 2) →
      (K ∪ (ms.filter fun g => ¬Disjoint K (gateSupp g)).toFinset.biUnion gateSupp).card ≤
        K.card + (K ∩ ms.toFinset.biUnion gateSupp).card := by
    intro ms hpw h2m
    induction ms with
    | nil => simp
    | cons g rest ih =>
      obtain ⟨hg_disj, hrest_pw⟩ := List.pairwise_cons.mp hpw
      have hih := ih hrest_pw (fun g' hg' => h2m g' (List.mem_cons_of_mem _ hg'))
      set A := (rest.filter fun g' => ¬Disjoint K (gateSupp g')).toFinset.biUnion gateSupp
      set U := rest.toFinset.biUnion gateSupp
      have hdisjU : Disjoint (gateSupp g) U := by
        refine Finset.disjoint_right.mpr fun q hqU hqg => ?_
        obtain ⟨g', hg', hqg'⟩ := Finset.mem_biUnion.mp hqU
        exact Finset.disjoint_left.mp
          (disjoint_gateSupp_of_placedGateDisjoint (hg_disj g' (List.mem_toFinset.mp hg')))
          hqg hqg'
      have hU_eq : (g :: rest).toFinset.biUnion gateSupp = gateSupp g ∪ U := by
        simp [U, List.toFinset_cons, Finset.biUnion_insert]
      have hinter_eq : K ∩ (gateSupp g ∪ U) = (K ∩ gateSupp g) ∪ (K ∩ U) :=
        Finset.inter_union_distrib_left ..
      have hdisjK : Disjoint (K ∩ gateSupp g) (K ∩ U) :=
        hdisjU.mono Finset.inter_subset_right Finset.inter_subset_right
      rw [hU_eq, hinter_eq, Finset.card_union_of_disjoint hdisjK]
      by_cases hd : Disjoint K (gateSupp g)
      · have hfilt : ((g :: rest).filter fun g' => ¬Disjoint K (gateSupp g')) =
            rest.filter fun g' => ¬Disjoint K (gateSupp g') := by
          simp [hd]
        rw [hfilt]; dsimp only [A, U] at hih ⊢; omega
      · have hfilt : ((g :: rest).filter fun g' => ¬Disjoint K (gateSupp g')) =
            g :: (rest.filter fun g' => ¬Disjoint K (gateSupp g')) := by
          simp [hd]
        rw [hfilt, List.toFinset_cons, Finset.biUnion_insert]
        have hstep : (K ∪ (gateSupp g ∪ A)).card ≤ (K ∪ A).card + (gateSupp g \ K).card := by
          have hsub : K ∪ (gateSupp g ∪ A) ⊆ (K ∪ A) ∪ (gateSupp g \ K) := by
            intro q hq
            simp only [Finset.mem_union, Finset.mem_sdiff] at hq ⊢
            rcases hq with hqK | hqg | hqA
            · exact Or.inl (Or.inl hqK)
            · by_cases hK : q ∈ K
              · exact Or.inl (Or.inl hK)
              · exact Or.inr ⟨hqg, hK⟩
            · exact Or.inl (Or.inr hqA)
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hpos : 1 ≤ (K ∩ gateSupp g).card := by
          rw [Finset.one_le_card]
          obtain ⟨q, hqK, hqg⟩ := Finset.not_disjoint_iff.mp hd
          exact ⟨q, Finset.mem_inter.mpr ⟨hqK, hqg⟩⟩
        have hgs : (gateSupp g).card ≤ 2 := (card_gateSupp_le g).trans (h2m g List.mem_cons_self)
        have hsdiff : (gateSupp g \ K).card + (K ∩ gateSupp g).card = (gateSupp g).card := by
          rw [Finset.inter_comm, Finset.card_sdiff_add_card_inter]
        dsimp only [A, U] at hih hstep ⊢
        omega
  have h1 := haux L.multis L.multis_disjoint h2
  have h2le : (K ∩ L.multis.toFinset.biUnion gateSupp).card ≤ K.card :=
    Finset.card_le_card Finset.inter_subset_left
  dsimp only [layerCone]
  omega

theorem card_lightCone_le {N : ℕ} (ls : List (CircuitLayer N)) (K : Finset (Fin N))
    (h2 : ∀ L ∈ ls, ∀ g ∈ L.multis, g.arity ≤ 2) :
    (lightCone ls K).card ≤ 2 ^ ls.length * K.card := by
  induction ls with
  | nil => simp [lightCone]
  | cons L rest ih =>
    rw [lightCone, List.length_cons, pow_succ', mul_assoc]
    have hL := card_layerCone_le L (lightCone rest K) (h2 L List.mem_cons_self)
    have hR := ih (fun L' hL' => h2 L' (List.mem_cons_of_mem _ hL'))
    exact hL.trans (Nat.mul_le_mul_left 2 hR)

/-- Operator support on a subset of qubits `K`: acts as identity outside `K` and depends only on
the qubits inside `K`. -/
private def OpSupportedOn {N : ℕ} (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (K : Finset (Fin N)) : Prop :=
  (∀ y x : Fin N → Bool, (∃ i, i ∉ K ∧ y i ≠ x i) → A y x = 0) ∧
  (∀ y₁ x₁ y₂ x₂ : Fin N → Bool,
    (∀ i ∈ K, y₁ i = y₂ i ∧ x₁ i = x₂ i) →
    (∀ i, i ∉ K → y₁ i = x₁ i ∧ y₂ i = x₂ i) →
    A y₁ x₁ = A y₂ x₂)

private theorem opSupportedOn_mono {N : ℕ} {A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    {K K' : Finset (Fin N)} (hsub : K ⊆ K') (hA : OpSupportedOn A K) : OpSupportedOn A K' := by
  refine ⟨fun y x ⟨i, hi, hne⟩ => hA.1 y x ⟨i, fun h => hi (hsub h), hne⟩,
    fun y₁ x₁ y₂ x₂ hK' hoff' => ?_⟩
  by_cases hex : ∃ i, i ∉ K ∧ y₁ i ≠ x₁ i
  · obtain ⟨i, hi, hne⟩ := hex
    have h1 : A y₁ x₁ = 0 := hA.1 y₁ x₁ ⟨i, hi, hne⟩
    have h2 : A y₂ x₂ = 0 := by
      refine hA.1 y₂ x₂ ⟨i, hi, ?_⟩
      by_cases hi' : i ∈ K'
      · obtain ⟨hy, hx⟩ := hK' i hi'; rw [← hy, ← hx]; exact hne
      · exact absurd (hoff' i hi').1 hne
    rw [h1, h2]
  · push Not at hex
    refine hA.2 y₁ x₁ y₂ x₂ (fun i hi => hK' i (hsub hi)) fun i hi => ⟨hex i hi, ?_⟩
    by_cases hi' : i ∈ K'
    · obtain ⟨hy, hx⟩ := hK' i hi'; rw [← hy, ← hx]; exact hex i hi
    · exact (hoff' i hi').2

private theorem opSupportedOn_mul {N : ℕ} {A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    {K : Finset (Fin N)} (hA : OpSupportedOn A K) (hB : OpSupportedOn B K) :
    OpSupportedOn (A * B) K := by
  refine ⟨fun y x ⟨i, hi, hne⟩ => ?_, fun y₁ x₁ y₂ x₂ hK hoff => ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : y i = z i
    · rw [hB.1 z x ⟨i, hi, h1 ▸ hne⟩, mul_zero]
    · rw [hA.1 y z ⟨i, hi, h1⟩, zero_mul]
  · rw [Matrix.mul_apply, Matrix.mul_apply]
    let τ : (Fin N → Bool) ≃ (Fin N → Bool) :=
      { toFun := fun z i => if i ∈ K then z i else z i ^^ x₁ i ^^ x₂ i
        invFun := fun z i => if i ∈ K then z i else z i ^^ x₂ i ^^ x₁ i
        left_inv := fun z => funext fun i => by by_cases hi : i ∈ K <;> simp [hi]
        right_inv := fun z => funext fun i => by by_cases hi : i ∈ K <;> simp [hi] }
    have hτ_apply (z : Fin N → Bool) (i : Fin N) :
        τ z i = if i ∈ K then z i else z i ^^ x₁ i ^^ x₂ i := rfl
    refine Fintype.sum_equiv τ _ _ fun z => ?_
    by_cases hz : ∃ i, i ∉ K ∧ z i ≠ x₁ i
    · obtain ⟨i, hi, hne⟩ := hz
      have hne' : τ z i ≠ x₂ i := by
        rw [hτ_apply, ite_eq_right hi]
        cases hzi : z i <;> cases hx1 : x₁ i <;> cases hx2 : x₂ i <;> simp_all
      rw [hB.1 z x₁ ⟨i, hi, hne⟩, hB.1 (τ z) x₂ ⟨i, hi, hne'⟩, mul_zero, mul_zero]
    · push Not at hz
      have hτz : ∀ i, i ∉ K → τ z i = x₂ i := fun i hi => by
        rw [hτ_apply, ite_eq_right hi, hz i hi]
        cases x₁ i <;> cases x₂ i <;> decide
      have hAeq : A y₁ z = A y₂ (τ z) :=
        hA.2 y₁ z y₂ (τ z)
          (fun i hi => ⟨(hK i hi).1, by rw [hτ_apply, ite_eq_left hi]⟩)
          (fun i hi => ⟨(hoff i hi).1.trans (hz i hi).symm, (hoff i hi).2.trans (hτz i hi).symm⟩)
      have hBeq : B z x₁ = B (τ z) x₂ :=
        hB.2 z x₁ (τ z) x₂
          (fun i hi => ⟨by rw [hτ_apply, ite_eq_left hi], (hK i hi).2⟩)
          (fun i hi => ⟨hz i hi, hτz i hi⟩)
      rw [hAeq, hBeq]

private theorem opSupportedOn_placedGate {N : ℕ} (g : PlacedGate N) :
    OpSupportedOn (g.matrix : Matrix _ _ ℂ) (gateSupp g) := by
  refine ⟨fun y x ⟨i, hi, hne⟩ => ?_, fun y₁ x₁ y₂ x₂ hK hoff => ?_⟩
  · rw [PlacedGate.matrix_apply]
    refine ite_eq_right fun h => hne (h i fun hEx => hi (mem_gateSupp_iff.mpr hEx))
  · rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
    have h1 : ∀ j, (¬∃ i, g.wires i = j) → y₁ j = x₁ j := fun j hj =>
      (hoff j fun h => hj (mem_gateSupp_iff.mp h)).1
    have h2 : ∀ j, (¬∃ i, g.wires i = j) → y₂ j = x₂ j := fun j hj =>
      (hoff j fun h => hj (mem_gateSupp_iff.mp h)).2
    rw [ite_eq_left h1, ite_eq_left h2]
    have hy : y₁ ∘ g.wires = y₂ ∘ g.wires := funext fun i =>
      (hK (g.wires i) (mem_gateSupp_iff.mpr ⟨i, rfl⟩)).1
    have hx : x₁ ∘ g.wires = x₂ ∘ g.wires := funext fun i =>
      (hK (g.wires i) (mem_gateSupp_iff.mpr ⟨i, rfl⟩)).2
    rw [hy, hx]

private theorem opSupportedOn_conjTranspose {N : ℕ} {A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    {K : Finset (Fin N)} (hA : OpSupportedOn A K) : OpSupportedOn Aᴴ K := by
  refine ⟨fun y x ⟨i, hi, hne⟩ => ?_, fun y₁ x₁ y₂ x₂ hK hoff => ?_⟩
  · rw [Matrix.conjTranspose_apply, hA.1 x y ⟨i, hi, hne.symm⟩, star_zero]
  · rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
    congr 1
    exact hA.2 x₁ y₁ x₂ y₂ (fun i hi => ⟨(hK i hi).2, (hK i hi).1⟩)
      (fun i hi => ⟨(hoff i hi).1.symm, (hoff i hi).2.symm⟩)

private theorem opSupportedOn_comm_of_disjoint {N : ℕ}
    {A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} {K₁ K₂ : Finset (Fin N)}
    (hA : OpSupportedOn A K₁) (hB : OpSupportedOn B K₂) (hdisj : Disjoint K₁ K₂) :
    A * B = B * A := by
  ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hex : ∃ i, i ∉ K₁ ∧ i ∉ K₂ ∧ y i ≠ x i
  · obtain ⟨i, h1, h2, hne⟩ := hex
    have hL : (∑ z, A y z * B z x) = 0 := Finset.sum_eq_zero fun z _ => by
      by_cases hyz : y i = z i
      · rw [hB.1 z x ⟨i, h2, hyz ▸ hne⟩, mul_zero]
      · rw [hA.1 y z ⟨i, h1, hyz⟩, zero_mul]
    have hR : (∑ z, B y z * A z x) = 0 := Finset.sum_eq_zero fun z _ => by
      by_cases hyz : y i = z i
      · rw [hA.1 z x ⟨i, h1, hyz ▸ hne⟩, mul_zero]
      · rw [hB.1 y z ⟨i, h2, hyz⟩, zero_mul]
    rw [hL, hR]
  · push Not at hex
    let zL : Fin N → Bool := fun i => if i ∈ K₁ then x i else y i
    let zR : Fin N → Bool := fun i => if i ∈ K₁ then y i else x i
    rw [Finset.sum_eq_single zL, Finset.sum_eq_single zR]
    · have hAeq : A y zL = A zR x :=
        hA.2 y zL zR x
          (fun i hi => ⟨by dsimp only [zR]; rw [ite_eq_left hi],
            by dsimp only [zL]; rw [ite_eq_left hi]⟩)
          (fun i hi => ⟨by dsimp only [zL]; rw [ite_eq_right hi],
            by dsimp only [zR]; rw [ite_eq_right hi]⟩)
      have hBeq : B zL x = B y zR :=
        hB.2 zL x y zR
          (fun i hi => by
            have hnot1 : i ∉ K₁ := Finset.disjoint_right.mp hdisj hi
            exact ⟨by dsimp only [zL]; rw [ite_eq_right hnot1],
              by dsimp only [zR]; rw [ite_eq_right hnot1]⟩)
          (fun i hi => by
            by_cases h1 : i ∈ K₁
            · exact ⟨by dsimp only [zL]; rw [ite_eq_left h1],
                by dsimp only [zR]; rw [ite_eq_left h1]⟩
            · exact ⟨by dsimp only [zL]; rw [ite_eq_right h1]; exact hex i h1 hi,
                by dsimp only [zR]; rw [ite_eq_right h1]; exact hex i h1 hi⟩)
      rw [hAeq, hBeq, mul_comm]
    · intro z _ hne
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      by_cases h1 : i ∈ K₁
      · have hyz : y i ≠ z i := by
          intro heq; apply hi; dsimp only [zR]; rw [ite_eq_left h1]; exact heq.symm
        rw [hB.1 y z ⟨i, Finset.disjoint_left.mp hdisj h1, hyz⟩, zero_mul]
      · have hzx : z i ≠ x i := by
          intro heq; apply hi; dsimp only [zR]; rw [ite_eq_right h1]; exact heq
        rw [hA.1 z x ⟨i, h1, hzx⟩, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hne
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      by_cases h1 : i ∈ K₁
      · have hzx : z i ≠ x i := by
          intro heq; apply hi; dsimp only [zL]; rw [ite_eq_left h1]; exact heq
        rw [hB.1 z x ⟨i, Finset.disjoint_left.mp hdisj h1, hzx⟩, mul_zero]
      · have hyz : y i ≠ z i := by
          intro heq; apply hi; dsimp only [zL]; rw [ite_eq_right h1]; exact heq.symm
        rw [hA.1 y z ⟨i, h1, hyz⟩, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem opSupportedOn_mul_diag_of_disjoint {N : ℕ}
    {A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} {K₁ K₂ : Finset (Fin N)}
    (hA : OpSupportedOn A K₁) (hB : OpSupportedOn B K₂) (hdisj : Disjoint K₁ K₂)
    (x : Fin N → Bool) :
    (A * B) x x = A x x * B x x := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · intro z _ hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    by_cases h1 : i ∈ K₁
    · rw [hB.1 z x ⟨i, Finset.disjoint_left.mp hdisj h1, hi⟩, mul_zero]
    · rw [hA.1 x z ⟨i, h1, hi.symm⟩, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem opSupportedOn_conj_placedGate {N : ℕ}
    {A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} {K : Finset (Fin N)} (hA : OpSupportedOn A K)
    (g : PlacedGate N) :
    (Disjoint K (gateSupp g) →
      (g.matrix : Matrix _ _ ℂ)ᴴ * A * (g.matrix : Matrix _ _ ℂ) = A) ∧
    OpSupportedOn ((g.matrix : Matrix _ _ ℂ)ᴴ * A * (g.matrix : Matrix _ _ ℂ)) (K ∪ gateSupp g)
      := by
  have hg : OpSupportedOn (g.matrix : Matrix _ _ ℂ) (gateSupp g) := opSupportedOn_placedGate g
  have hgs : OpSupportedOn (g.matrix : Matrix _ _ ℂ)ᴴ (gateSupp g) :=
    opSupportedOn_conjTranspose hg
  refine ⟨fun hdisj => ?_, ?_⟩
  · rw [Matrix.mul_assoc, opSupportedOn_comm_of_disjoint hA hg hdisj, ← Matrix.mul_assoc]
    have hu : (g.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ *
        (g.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp g.matrix.2
    rw [hu, Matrix.one_mul]
  · exact opSupportedOn_mul
      (opSupportedOn_mul (opSupportedOn_mono Finset.subset_union_right hgs)
        (opSupportedOn_mono Finset.subset_union_left hA))
      (opSupportedOn_mono Finset.subset_union_right hg)

private theorem opSupportedOn_conj_singles {N : ℕ}
    {A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} {K : Finset (Fin N)} (hA : OpSupportedOn A K)
    (S : List (PlacedGate N)) (hS : ∀ g ∈ S, g.arity = 1) :
    OpSupportedOn
      ((Circuit.matrix S : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * A *
        (Circuit.matrix S : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) K := by
  induction S generalizing A with
  | nil => simpa using hA
  | cons g rest ih =>
    have hM : (Circuit.matrix (g :: rest) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
        (Circuit.matrix rest : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
          (g.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := by
      rw [Circuit.matrix_cons, Submonoid.coe_mul]
    rw [hM, Matrix.conjTranspose_mul]
    have hrew : (g.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ *
        (Circuit.matrix rest : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * A *
        ((Circuit.matrix rest : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
          (g.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) =
        (g.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ *
          ((Circuit.matrix rest : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * A *
            (Circuit.matrix rest : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) *
          (g.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := by
      simp only [Matrix.mul_assoc]
    rw [hrew]
    have hR := ih hA (fun g' hg' => hS g' (List.mem_cons_of_mem _ hg'))
    by_cases hd : Disjoint K (gateSupp g)
    · rw [(opSupportedOn_conj_placedGate hR g).1 hd]; exact hR
    · have hsub : gateSupp g ⊆ K := by
        obtain ⟨q, hqK, hqg⟩ := Finset.not_disjoint_iff.mp hd
        intro r hr
        obtain ⟨i, rfl⟩ := mem_gateSupp_iff.mp hqg
        obtain ⟨j, rfl⟩ := mem_gateSupp_iff.mp hr
        have h1 : g.arity = 1 := hS g List.mem_cons_self
        have hij : i = j := Fin.ext (by omega)
        rwa [← hij]
      have hunion : K ∪ gateSupp g = K := Finset.union_eq_left.mpr hsub
      simpa [hunion] using (opSupportedOn_conj_placedGate hR g).2

private theorem opSupportedOn_conj_layer {N : ℕ}
    {A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} {K : Finset (Fin N)} (hA : OpSupportedOn A K)
    (L : CircuitLayer N) :
    OpSupportedOn
      ((Circuit.matrix (L.singles ++ L.multis) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * A *
        (Circuit.matrix (L.singles ++ L.multis) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ))
      (layerCone L K) := by
  classical
  have hM : (Circuit.matrix (L.singles ++ L.multis) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
      (Circuit.matrix L.multis : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
        (Circuit.matrix L.singles : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := by
    rw [Circuit.matrix_append, Submonoid.coe_mul]
  rw [hM, Matrix.conjTranspose_mul]
  have hrew : (Circuit.matrix L.singles : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ *
      (Circuit.matrix L.multis : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * A *
      ((Circuit.matrix L.multis : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
        (Circuit.matrix L.singles : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) =
      (Circuit.matrix L.singles : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ *
        ((Circuit.matrix L.multis : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * A *
          (Circuit.matrix L.multis : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) *
        (Circuit.matrix L.singles : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := by
    simp only [Matrix.mul_assoc]
  rw [hrew]
  refine opSupportedOn_conj_singles ?_ L.singles L.singles_arity
  have hmultis : ∀ (ms : List (PlacedGate N)),
      ms.Pairwise PlacedGateDisjoint →
      OpSupportedOn
        ((Circuit.matrix ms : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * A *
          (Circuit.matrix ms : Matrix (Fin N → Bool) (Fin N → Bool) ℂ))
        (K ∪ (ms.filter fun g => ¬Disjoint K (gateSupp g)).toFinset.biUnion gateSupp) := by
    intro ms hpw
    induction ms with
    | nil => simpa using hA
    | cons g rest ih =>
      obtain ⟨hg_disj, hrest_pw⟩ := List.pairwise_cons.mp hpw
      have hR := ih hrest_pw
      have hMc : (Circuit.matrix (g :: rest) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
          (Circuit.matrix rest : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
            (g.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := by
        rw [Circuit.matrix_cons, Submonoid.coe_mul]
      rw [hMc, Matrix.conjTranspose_mul]
      have hrew2 : (g.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ *
          (Circuit.matrix rest : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * A *
          ((Circuit.matrix rest : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
            (g.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) =
          (g.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ *
            ((Circuit.matrix rest : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * A *
              (Circuit.matrix rest : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) *
            (g.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := by
        simp only [Matrix.mul_assoc]
      rw [hrew2]
      by_cases hd : Disjoint K (gateSupp g)
      · have hfilt : ((g :: rest).filter fun g' => ¬Disjoint K (gateSupp g')) =
            rest.filter fun g' => ¬Disjoint K (gateSupp g') := by
          simp [hd]
        rw [hfilt]
        have hdisj_all : Disjoint
            (K ∪ (rest.filter fun g' => ¬Disjoint K (gateSupp g')).toFinset.biUnion gateSupp)
            (gateSupp g) := by
          refine Finset.disjoint_union_left.mpr ⟨hd, Finset.disjoint_left.mpr fun q hq1 hq2 => ?_⟩
          obtain ⟨g', hg', hqg'⟩ := Finset.mem_biUnion.mp hq1
          have hg'm : g' ∈ rest := (List.mem_filter.mp (List.mem_toFinset.mp hg')).1
          exact Finset.disjoint_left.mp
            (disjoint_gateSupp_of_placedGateDisjoint (hg_disj g' hg'm)) hq2 hqg'
        rw [(opSupportedOn_conj_placedGate hR g).1 hdisj_all]
        exact hR
      · have hfilt : ((g :: rest).filter fun g' => ¬Disjoint K (gateSupp g')) =
            g :: (rest.filter fun g' => ¬Disjoint K (gateSupp g')) := by
          simp [hd]
        rw [hfilt, List.toFinset_cons, Finset.biUnion_insert]
        have hEq : K ∪ (gateSupp g ∪
            (rest.filter fun g' => ¬Disjoint K (gateSupp g')).toFinset.biUnion gateSupp) =
            (K ∪ (rest.filter fun g' => ¬Disjoint K (gateSupp g')).toFinset.biUnion gateSupp) ∪
              gateSupp g := by
          ext q; simp only [Finset.mem_union]; tauto
        rw [hEq]
        exact (opSupportedOn_conj_placedGate hR g).2
  exact hmultis L.multis L.multis_disjoint

private theorem opSupportedOn_conj_circuit {N : ℕ}
    {A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} {K : Finset (Fin N)} (hA : OpSupportedOn A K)
    (C : LayeredCircuit N) :
    OpSupportedOn
      ((C.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * A *
        (C.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ))
      (lightCone C.layers K) := by
  have hM : (C.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
      (Circuit.matrix C.finalSingles : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
        (Circuit.matrix (C.layers.flatMap fun L => L.singles ++ L.multis) :
          Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := by
    rw [LayeredCircuit.matrix_eq, LayeredCircuit.toCircuit_eq, Circuit.matrix_append,
      Submonoid.coe_mul]
  rw [hM, Matrix.conjTranspose_mul]
  have hrew : (Circuit.matrix (C.layers.flatMap fun L => L.singles ++ L.multis) :
        Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ *
      (Circuit.matrix C.finalSingles : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * A *
      ((Circuit.matrix C.finalSingles : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
        (Circuit.matrix (C.layers.flatMap fun L => L.singles ++ L.multis) :
          Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) =
      (Circuit.matrix (C.layers.flatMap fun L => L.singles ++ L.multis) :
        Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ *
        ((Circuit.matrix C.finalSingles : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * A *
          (Circuit.matrix C.finalSingles : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) *
        (Circuit.matrix (C.layers.flatMap fun L => L.singles ++ L.multis) :
          Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := by
    simp only [Matrix.mul_assoc]
  rw [hrew]
  have hfs := opSupportedOn_conj_singles hA C.finalSingles C.finalSingles_arity
  have hlayers : ∀ (ls : List (CircuitLayer N)) (B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ),
      OpSupportedOn B K →
      OpSupportedOn
        ((Circuit.matrix (ls.flatMap fun L => L.singles ++ L.multis) :
            Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * B *
          (Circuit.matrix (ls.flatMap fun L => L.singles ++ L.multis) :
            Matrix (Fin N → Bool) (Fin N → Bool) ℂ))
        (lightCone ls K) := by
    intro ls
    induction ls with
    | nil => intro B hB; simpa [lightCone] using hB
    | cons L rest ih =>
      intro B hB
      have hL : (Circuit.matrix ((L :: rest).flatMap fun L' => L'.singles ++ L'.multis) :
            Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
          (Circuit.matrix (rest.flatMap fun L' => L'.singles ++ L'.multis) :
            Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
            (Circuit.matrix (L.singles ++ L.multis) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := by
        rw [List.flatMap_cons, Circuit.matrix_append, Submonoid.coe_mul]
      rw [hL, Matrix.conjTranspose_mul, lightCone]
      have hrew2 : (Circuit.matrix (L.singles ++ L.multis) :
            Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ *
          (Circuit.matrix (rest.flatMap fun L' => L'.singles ++ L'.multis) :
            Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * B *
          ((Circuit.matrix (rest.flatMap fun L' => L'.singles ++ L'.multis) :
            Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
            (Circuit.matrix (L.singles ++ L.multis) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) =
          (Circuit.matrix (L.singles ++ L.multis) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ *
            ((Circuit.matrix (rest.flatMap fun L' => L'.singles ++ L'.multis) :
              Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * B *
              (Circuit.matrix (rest.flatMap fun L' => L'.singles ++ L'.multis) :
                Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) *
            (Circuit.matrix (L.singles ++ L.multis) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := by
        simp only [Matrix.mul_assoc]
      rw [hrew2]
      exact opSupportedOn_conj_layer (ih B hB) L
  exact hlayers C.layers _ hfs

/-- Diagonal projector `|b⟩⟨b|` on qubit `q`. -/
private def projBit {N : ℕ} (q : Fin N) (b : Bool) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun y x => if y = x ∧ x q = b then 1 else 0

private theorem opSupportedOn_projBit {N : ℕ} (q : Fin N) (b : Bool) :
    OpSupportedOn (projBit q b) {q} := by
  refine ⟨fun y x ⟨i, hi, hne⟩ => ?_, fun y₁ x₁ y₂ x₂ hK hoff => ?_⟩
  · simp only [projBit, Matrix.of_apply]
    exact ite_eq_right fun h => hne (congrFun h.1 i)
  · simp only [projBit, Matrix.of_apply]
    have hyx : y₁ = x₁ ↔ y₂ = x₂ := by
      constructor <;> intro h <;> funext i <;> by_cases hi : i = q
      · rw [hi]; obtain ⟨hy, hx⟩ := hK q (Finset.mem_singleton_self q)
        rw [← hy, ← hx, congrFun h q]
      · exact (hoff i (by simpa using hi)).2
      · rw [hi]; obtain ⟨hy, hx⟩ := hK q (Finset.mem_singleton_self q)
        rw [hy, hx, congrFun h q]
      · exact (hoff i (by simpa using hi)).1
    have hxq : x₁ q = b ↔ x₂ q = b := by
      rw [(hK q (Finset.mem_singleton_self q)).2]
    exact if_congr (and_congr hyx hxq) rfl rfl

private theorem conj_diag_eq_sum {N : ℕ} (C : LayeredCircuit N) (P : (Fin N → Bool) → Bool)
    (x : Fin N → Bool) :
    ((C.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ *
        Matrix.of (fun y z : Fin N → Bool => if y = z ∧ P z = true then (1 : ℂ) else 0) *
        (C.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) x x =
      ((∑ y ∈ Finset.univ.filter fun y => P y = true,
        ‖(C.eval (ket x)).ofLp y‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.mul_apply]
  have hterm (z : Fin N → Bool) :
      ((C.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ *
        Matrix.of (fun y z : Fin N → Bool => if y = z ∧ P z = true then (1 : ℂ) else 0)) x z *
        (C.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) z x =
      if P z = true then ((‖(C.eval (ket x)).ofLp z‖ ^ 2 : ℝ) : ℂ) else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single z]
    · by_cases hPz : P z = true
      · simp only [Matrix.of_apply, hPz, and_self, ↓reduceIte, mul_one, Matrix.conjTranspose_apply,
          LayeredCircuit.eval_ket_apply, RCLike.star_def]
        rw [Complex.conj_mul', Complex.ofReal_pow]
      · simp [Matrix.of_apply, hPz]
    · intro y _ hyz; simp [Matrix.of_apply, hyz]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun z _ => hterm z, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Complex.ofReal_sum]

/-- **Case-2 Refutation of Branch 1 for Parity (`main.tex:109, 413, 426, 440-442`)**:
for `S_m = ℰ_m` (the full even-weight set, `|ℰ_m| = 2^{m-1}`), any depth-`d` `QNC_{{ℰ_m}}` circuit
on `n + a` qubits with `2 ^ d < n` fails to approximate `Parity_n` on any fixed output wire `out`
with error `< 1 / 2`. -/
theorem disproof_branch1_parity {n a : ℕ} (C : LayeredCircuit (n + a))
    (hOver : C.IsOver (qncParityFamilyGates evenWeightSet)) (out : Fin (n + a)) {ε : ℝ}
    (hDepth : 2 ^ C.depth < n)
    (hApprox : ∀ x : Fin n → Bool,
      |measureProb (C.eval (embedZero (a := a) (ket x)))
          (Finset.univ.filter fun y : Fin (n + a) → Bool => y out = true) -
        (if hammingWeight x % 2 = 1 then (1 : ℝ) else 0)| ≤ ε) :
    (1 / 2 : ℝ) ≤ ε := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hDepth
  obtain ⟨C', hdepth', hOver', hmat'⟩ :=
    exists_qnc_eq_of_evenWeightFamily (by omega : 0 < n + a) C hOver
  have h2 : ∀ L ∈ C'.layers, ∀ g ∈ L.multis, g.arity ≤ 2 := fun L hL g hg => by
    rcases mem_qncGates_iff.mp ((LayeredCircuit.isOver_iff.mp hOver') L hL g hg) with h1 | h2
    · change g.arity = 1 at h1; omega
    · change g.arity = 2 at h2; omega
  let K := lightCone C'.layers {out}
  have hKcard : K.card < n := by
    have hle := card_lightCone_le C'.layers {out} h2
    rw [Finset.card_singleton, mul_one] at hle
    have hlen : C'.layers.length = C.depth := by rw [← LayeredCircuit.depth_eq, hdepth']
    rw [hlen] at hle
    dsimp only [K]; omega
  have hex : ∃ i₀ : Fin n, Fin.castAdd a i₀ ∉ K := by
    by_contra hall; push Not at hall
    have hsub : Finset.univ.image (Fin.castAdd a) ⊆ K := by
      intro q hq; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq; exact hall i
    have hcard : n ≤ K.card := by
      calc
        n = (Finset.univ : Finset (Fin n)).card := by simp
        _ = (Finset.univ.image (Fin.castAdd a)).card :=
            (Finset.card_image_of_injective _ (Fin.castAdd_injective n a)).symm
        _ ≤ K.card := Finset.card_le_card hsub
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  let x₀ : Fin n → Bool := fun _ => false
  let x₁ : Fin n → Bool := Function.update x₀ i₀ true
  have hA : OpSupportedOn
      ((C'.matrix : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ)ᴴ * projBit out true *
        (C'.matrix : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ)) K :=
    opSupportedOn_conj_circuit (opSupportedOn_projBit out true) C'
  have hEqDiag :
      ((C'.matrix : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ)ᴴ * projBit out true *
        (C'.matrix : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ))
        (inputPad n a x₀) (inputPad n a x₀) =
      ((C'.matrix : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ)ᴴ * projBit out true *
        (C'.matrix : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ))
        (inputPad n a x₁) (inputPad n a x₁) := by
    refine hA.2 _ _ _ _ (fun q hq => ?_) (fun _ _ => ⟨rfl, rfl⟩)
    have hne : q ≠ Fin.castAdd a i₀ := fun h => hi₀ (h ▸ hq)
    have hbit : inputPad n a x₀ q = inputPad n a x₁ q := by
      rw [inputPad_apply, inputPad_apply]
      by_cases hlt : q.1 < n
      · rw [dite_eq_left hlt, dite_eq_left hlt]
        have hi : (⟨q.1, hlt⟩ : Fin n) ≠ i₀ := fun h =>
          hne (Fin.ext (by simpa [Fin.val_castAdd] using congrArg Fin.val h))
        simp [x₁, Function.update_of_ne hi]
      · rw [dite_eq_right hlt, dite_eq_right hlt]
    exact ⟨hbit, hbit⟩
  have hprob_eq (x : Fin n → Bool) :
      ((measureProb (C.eval (embedZero (a := a) (ket x)))
          (Finset.univ.filter fun y : Fin (n + a) → Bool => y out = true) : ℝ) : ℂ) =
      ((C'.matrix : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ)ᴴ * projBit out true *
        (C'.matrix : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ))
        (inputPad n a x) (inputPad n a x) := by
    have hev : C.eval (embedZero (a := a) (ket x)) = C'.eval (ket (inputPad n a x)) := by
      rw [embedZero_ket, LayeredCircuit.eval_eq_unitaryEquiv, LayeredCircuit.eval_eq_unitaryEquiv,
        hmat']
    rw [hev]
    have hproj : projBit out true =
        Matrix.of (fun y z : Fin (n + a) → Bool => if y = z ∧ z out = true then (1 : ℂ) else 0) :=
      rfl
    rw [hproj, conj_diag_eq_sum]
    rfl
  have hp : measureProb (C.eval (embedZero (a := a) (ket x₀)))
        (Finset.univ.filter fun y : Fin (n + a) → Bool => y out = true) =
      measureProb (C.eval (embedZero (a := a) (ket x₁)))
        (Finset.univ.filter fun y : Fin (n + a) → Bool => y out = true) :=
    Complex.ofReal_injective (by rw [hprob_eq x₀, hprob_eq x₁, hEqDiag])
  have hw0 : hammingWeight x₀ = 0 := hammingWeight_false n
  have hw1 : hammingWeight x₁ = 1 := by
    have hfilt : (Finset.univ.filter fun i : Fin n => x₁ i = true) = {i₀} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, x₁]
      by_cases hi : i = i₀
      · subst hi; simp
      · simp [x₀, hi]
    rw [hammingWeight_eq, hfilt, Finset.card_singleton]
  have h0 := hApprox x₀
  have h1 := hApprox x₁
  rw [hw0] at h0; rw [hw1, ← hp] at h1
  simp only [Nat.zero_mod, zero_ne_one, ↓reduceIte, sub_zero, Nat.one_mod] at h0 h1
  have habs0 := abs_le.mp h0
  have habs1 := abs_le.mp h1
  linarith

/-- **Case-2 Refutation of Branch 1 for Nekomata (`main.tex:109, 413, 426, 440-442`)**:
on the full even-weight family `S_m = ℰ_m` (`|ℰ_m| = 2^{m-1} = Ω(2^m)`), any depth-`d`
`QNC_{{ℰ_m}}` circuit on `n + a` qubits with `4 ^ d < n` cannot prepare an `ε`-approximate
`n`-nekomata for any `ε < 1 / 2` (under arbitrary qubit ordering `σ`). -/
theorem disproof_branch1_nekomata {n a : ℕ} (C : LayeredCircuit (n + a))
    (hOver : C.IsOver (qncParityFamilyGates evenWeightSet)) {ε : ℝ}
    (hDepth : 4 ^ C.depth < n)
    (hNek : IsApproxNekomata n a ε (C.eval (ket fun _ => false))) :
    (1 / 2 : ℝ) ≤ ε := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hDepth
  obtain ⟨C', hdepth', hOver', hmat'⟩ :=
    exists_qnc_eq_of_evenWeightFamily (by omega : 0 < n + a) C hOver
  have h2 : ∀ L ∈ C'.layers, ∀ g ∈ L.multis, g.arity ≤ 2 := fun L hL g hg => by
    rcases mem_qncGates_iff.mp ((LayeredCircuit.isOver_iff.mp hOver') L hL g hg) with h1 | h2
    · change g.arity = 1 at h1; omega
    · change g.arity = 2 at h2; omega
  obtain ⟨ν, hν_nek, hε⟩ := isApproxNekomata_iff.mp hNek
  obtain ⟨σ, ψ₀, ψ₁, hψ₀, hψ₁, hν_eq⟩ := isNekomata_iff.mp hν_nek
  let φ : Qubits (n + a) := C'.eval (ket fun _ => false)
  have hφ_eq : C.eval (ket fun _ => false) = φ := by
    dsimp only [φ]
    rw [LayeredCircuit.eval_eq_unitaryEquiv, LayeredCircuit.eval_eq_unitaryEquiv, hmat']
  rw [hφ_eq] at hε
  let q₁ : Fin (n + a) := σ.symm (Fin.castAdd a ⟨0, hn⟩)
  let B : Finset (Fin (n + a)) := fwdCone C' (lightCone C'.layers {q₁})
  have hBcard : B.card < n := by
    have h1 := card_lightCone_le C'.layers {q₁} h2
    rw [Finset.card_singleton, mul_one] at h1
    have h2r : ∀ L ∈ C'.layers.reverse, ∀ g ∈ L.multis, g.arity ≤ 2 := fun L hL =>
      h2 L (List.mem_reverse.mp hL)
    have h3 := card_lightCone_le C'.layers.reverse (lightCone C'.layers {q₁}) h2r
    rw [List.length_reverse] at h3
    have h4 : 2 ^ C'.layers.length * 2 ^ C'.layers.length = 4 ^ C.depth := by
      have hl : C'.layers.length = C.depth := by rw [← LayeredCircuit.depth_eq, hdepth']
      rw [hl, ← mul_pow]; norm_num
    have hle : B.card ≤ 4 ^ C.depth := by
      calc
        B.card ≤ 2 ^ C'.layers.length * (lightCone C'.layers {q₁}).card := h3
        _ ≤ 2 ^ C'.layers.length * 2 ^ C'.layers.length := Nat.mul_le_mul_left _ h1
        _ = 4 ^ C.depth := h4
    omega
  have hex2 : ∃ i₂ : Fin n, σ.symm (Fin.castAdd a i₂) ∉ B := by
    by_contra hall; push Not at hall
    let f : Fin n → Fin (n + a) := fun i => σ.symm (Fin.castAdd a i)
    have hfinj : Function.Injective f := fun i j h =>
      Fin.castAdd_injective n a (σ.symm.injective h)
    have hsub : Finset.univ.image f ⊆ B := by
      intro q hq; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq; exact hall i
    have hcard : n ≤ B.card := by
      calc
        n = (Finset.univ : Finset (Fin n)).card := by simp
        _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hfinj).symm
        _ ≤ B.card := Finset.card_le_card hsub
    omega
  obtain ⟨i₂, hi₂⟩ := hex2
  let q₂ : Fin (n + a) := σ.symm (Fin.castAdd a i₂)
  have hdisj : Disjoint (lightCone C'.layers {q₁}) (lightCone C'.layers {q₂}) :=
    disjoint_lightCone_of_not_mem_fwdCone C' hi₂
  -- Product factorization for joint measurement probabilities on `q₁, q₂`!
  let p₁ : ℝ := ∑ y ∈ Finset.univ.filter (fun y : Fin (n + a) → Bool => y q₁ = true),
    ‖φ.ofLp y‖ ^ 2
  let p₂ : ℝ := ∑ y ∈ Finset.univ.filter (fun y : Fin (n + a) → Bool => y q₂ = true),
    ‖φ.ofLp y‖ ^ 2
  have hφ_norm : ∑ y : Fin (n + a) → Bool, ‖φ.ofLp y‖ ^ 2 = 1 := by
    have hn1 : ‖φ‖ = 1 := by
      dsimp only [φ]
      rw [LayeredCircuit.eval_eq_unitaryEquiv, (unitaryEquiv C'.matrix).norm_map, norm_ket]
    have hsq := EuclideanSpace.norm_sq_eq φ
    rw [hn1, one_pow] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq.symm
  have hcomp_prob (q : Fin (n + a)) :
      (∑ y ∈ Finset.univ.filter (fun y : Fin (n + a) → Bool => y q = false), ‖φ.ofLp y‖ ^ 2) +
      (∑ y ∈ Finset.univ.filter (fun y : Fin (n + a) →
        Bool => y q = true), ‖φ.ofLp y‖ ^ 2) = 1 := by
    have hfilt : (Finset.univ.filter (fun y : Fin (n + a) → Bool => y q = false)) =
        (Finset.univ.filter (fun y : Fin (n + a) → Bool => ¬(y q = true))) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; cases y q <;> decide
    rw [hfilt, add_comm, Finset.sum_filter_add_sum_filter_not, hφ_norm]
  have hp₁_ge : 0 ≤ p₁ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp₂_ge : 0 ≤ p₂ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp₁_le : p₁ ≤ 1 := by
    have := hcomp_prob q₁
    have h0 : 0 ≤ ∑ y ∈ Finset.univ.filter (fun y : Fin (n + a) → Bool => y q₁ = false),
        ‖φ.ofLp y‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hp₂_le : p₂ ≤ 1 := by
    have := hcomp_prob q₂
    have h0 : 0 ≤ ∑ y ∈ Finset.univ.filter (fun y : Fin (n + a) → Bool => y q₂ = false),
        ‖φ.ofLp y‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hfactor (b₁ b₂ : Bool) :
      (∑ y ∈ Finset.univ.filter (fun y : Fin (n + a) → Bool => y q₁ = b₁ ∧ y q₂ = b₂),
        ‖φ.ofLp y‖ ^ 2) =
      (∑ y ∈ Finset.univ.filter (fun y : Fin (n + a) → Bool => y q₁ = b₁), ‖φ.ofLp y‖ ^ 2) *
      (∑ y ∈ Finset.univ.filter (fun y : Fin (n + a) → Bool => y q₂ = b₂), ‖φ.ofLp y‖ ^ 2) := by
    let A₁ := (C'.matrix : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ)ᴴ * projBit q₁ b₁ *
      (C'.matrix : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ)
    let A₂ := (C'.matrix : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ)ᴴ * projBit q₂ b₂ *
      (C'.matrix : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ)
    have hA₁ : OpSupportedOn A₁ (lightCone C'.layers {q₁}) :=
      opSupportedOn_conj_circuit (opSupportedOn_projBit q₁ b₁) C'
    have hA₂ : OpSupportedOn A₂ (lightCone C'.layers {q₂}) :=
      opSupportedOn_conj_circuit (opSupportedOn_projBit q₂ b₂) C'
    have hprod_mat : A₁ * A₂ =
        (C'.matrix : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ)ᴴ *
          (projBit q₁ b₁ * projBit q₂ b₂) *
          (C'.matrix : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ) := by
      have hCC : (C'.matrix : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ) *
          (C'.matrix : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ)ᴴ = 1 := by
        rw [← Matrix.star_eq_conjTranspose]
        exact Matrix.mem_unitaryGroup_iff.mp C'.matrix.2
      calc
        A₁ * A₂ = (C'.matrix : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ)ᴴ *
            projBit q₁ b₁ *
            ((C'.matrix : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ) *
              (C'.matrix : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ)ᴴ) *
            projBit q₂ b₂ * (C'.matrix : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ) := by
          simp only [A₁, A₂, Matrix.mul_assoc]
        _ = (C'.matrix : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ)ᴴ *
            (projBit q₁ b₁ * projBit q₂ b₂) *
            (C'.matrix : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ) := by
          rw [hCC, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hproj_prod : projBit q₁ b₁ * projBit q₂ b₂ =
        Matrix.of (fun y z : Fin (n + a) → Bool =>
          if y = z ∧ decide (z q₁ = b₁ ∧ z q₂ = b₂) = true then (1 : ℂ) else 0) := by
      ext y z
      rw [Matrix.mul_apply, Finset.sum_eq_single z]
      · simp only [projBit, Matrix.of_apply]; by_cases hyz : y = z <;> by_cases h1 : z q₁ = b₁ <;>
          by_cases h2 : z q₂ = b₂ <;> simp [hyz, h1, h2]
      · intro w _ hwz; simp [projBit, hwz]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hdiag := opSupportedOn_mul_diag_of_disjoint hA₁ hA₂ hdisj (fun _ => false)
    rw [hprod_mat, hproj_prod, conj_diag_eq_sum] at hdiag
    have hA1v : A₁ (fun _ => false) (fun _ => false) =
        ((∑ y ∈ Finset.univ.filter (fun y : Fin (n + a) → Bool => y q₁ = b₁),
          ‖φ.ofLp y‖ ^ 2 : ℝ) : ℂ) := by
      have hp1 : projBit q₁ b₁ =
          Matrix.of (fun y z : Fin (n + a) → Bool =>
            if y = z ∧ (z q₁ == b₁) = true then (1 : ℂ) else 0) := by
        ext y z; simp [projBit]
      have := conj_diag_eq_sum C' (fun z => z q₁ == b₁) (fun _ => false)
      simpa [A₁, hp1, φ] using this
    have hA2v : A₂ (fun _ => false) (fun _ => false) =
        ((∑ y ∈ Finset.univ.filter (fun y : Fin (n + a) → Bool => y q₂ = b₂),
          ‖φ.ofLp y‖ ^ 2 : ℝ) : ℂ) := by
      have hp2 : projBit q₂ b₂ =
          Matrix.of (fun y z : Fin (n + a) → Bool =>
            if y = z ∧ (z q₂ == b₂) = true then (1 : ℂ) else 0) := by
        ext y z; simp [projBit]
      have := conj_diag_eq_sum C' (fun z => z q₂ == b₂) (fun _ => false)
      simpa [A₂, hp2, φ] using this
    rw [hA1v, hA2v, ← Complex.ofReal_mul] at hdiag
    have hr := Complex.ofReal_injective hdiag
    simpa [φ] using hr
  have h00 : (∑ y ∈ Finset.univ.filter (fun y : Fin (n + a) → Bool => y q₁ = false ∧ y q₂ = false),
      ‖φ.ofLp y‖ ^ 2) = (1 - p₁) * (1 - p₂) := by
    rw [hfactor false false]
    have h1 := hcomp_prob q₁; have h2 := hcomp_prob q₂
    have hf1 : (∑ y ∈ Finset.univ.filter (fun y : Fin (n + a) → Bool => y q₁ = false),
        ‖φ.ofLp y‖ ^ 2) = 1 - p₁ := by linarith
    have hf2 : (∑ y ∈ Finset.univ.filter (fun y : Fin (n + a) → Bool => y q₂ = false),
        ‖φ.ofLp y‖ ^ 2) = 1 - p₂ := by linarith
    rw [hf1, hf2]
  have h11 : (∑ y ∈ Finset.univ.filter (fun y : Fin (n + a) → Bool => y q₁ = true ∧ y q₂ = true),
      ‖φ.ofLp y‖ ^ 2) = p₁ * p₂ := hfactor true true
  -- Upper bound `‖inner ℂ ν φ‖` via the two branches `|0^n⟩ ⊗ ψ₀` and `|1^n⟩ ⊗ ψ₁`!
  let φ' : Qubits (n + a) := permuteQubits σ φ
  let joinBits (b : Bool) (z : Fin a → Bool) : Fin (n + a) → Bool :=
    fun j => if hj : j.1 < n then b else z ⟨j.1 - n, by omega⟩
  let u₀ : Qubits a := WithLp.toLp 2 fun z => φ'.ofLp (joinBits false z)
  let u₁ : Qubits a := WithLp.toLp 2 fun z => φ'.ofLp (joinBits true z)
  have hinner_branch (b : Bool) (ψ : Qubits a) :
      inner ℂ (tensorQubits (ket fun _ : Fin n => b) ψ) φ' =
        inner ℂ ψ (WithLp.toLp 2 fun z => φ'.ofLp (joinBits b z)) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
      tensorQubits_apply, ket_apply]
    have hsum : (∑ y : Fin (n + a) → Bool,
        φ'.ofLp y * star ((if (fun i : Fin n => y (Fin.castAdd a i)) = fun _ => b then (1 : ℂ)
          else 0) * ψ.ofLp fun j => y (Fin.natAdd n j))) =
        ∑ p : (Fin n → Bool) × (Fin a → Bool),
          φ'.ofLp ((splitFinAdd n a).symm p) *
            star ((if p.1 = fun _ => b then (1 : ℂ) else 0) * ψ.ofLp p.2) := by
      refine Fintype.sum_equiv (splitFinAdd n a) _ _ fun y => ?_
      rw [Equiv.symm_apply_apply, splitFinAdd_apply]
    rw [hsum, Fintype.sum_prod_type, Finset.sum_eq_single (fun _ : Fin n => b)]
    · refine Finset.sum_congr rfl fun z _ => ?_
      have hj : (splitFinAdd n a).symm (fun _ => b, z) = joinBits b z := by
        funext k
        rw [splitFinAdd_symm_apply]
        dsimp only [joinBits]
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k
        · simp
        · simp [not_lt.mpr (Nat.le_add_right n j.1)]
      rw [ite_eq_left rfl, one_mul, hj]
    · intro w _ hw; refine Finset.sum_eq_zero fun z _ => by simp [hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hu_le (b : Bool) :
      ‖(WithLp.toLp 2 fun z => φ'.ofLp (joinBits b z) : Qubits a)‖ ^ 2 ≤
        ∑ y ∈ Finset.univ.filter (fun y : Fin (n + a) → Bool => y q₁ = b ∧ y q₂ = b),
          ‖φ.ofLp y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    let emb : (Fin a → Bool) → (Fin (n + a) → Bool) := fun z => joinBits b z ∘ σ
    have hinj : Function.Injective emb := fun z₁ z₂ h => funext fun j => by
      have h1 := congrFun h (σ.symm (Fin.natAdd n j))
      simp only [emb, Function.comp_apply, Equiv.apply_symm_apply, joinBits, Fin.val_natAdd,
        not_lt.mpr (Nat.le_add_right n j.1), ↓reduceDIte] at h1
      simpa [Nat.add_sub_cancel_left] using h1
    have hmem (z : Fin a → Bool) : emb z ∈
        Finset.univ.filter (fun y : Fin (n + a) → Bool => y q₁ = b ∧ y q₂ = b) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, emb, Function.comp_apply,
        q₁, q₂, Equiv.apply_symm_apply, joinBits, Fin.val_castAdd, Fin.isLt, ↓reduceDIte, hn]
    have hval (z : Fin a → Bool) : ‖φ'.ofLp (joinBits b z)‖ ^ 2 = ‖φ.ofLp (emb z)‖ ^ 2 := by
      dsimp only [φ', emb]
      rw [permuteQubits_apply]
    rw [Finset.sum_congr rfl fun z _ => hval z,
      ← Finset.sum_image (f := fun y => ‖φ.ofLp y‖ ^ 2) (fun z₁ _ z₂ _ h => hinj h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) (fun _ _ _ => sq_nonneg _)
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
    exact hmem z
  have hu0_sq : ‖u₀‖ ^ 2 ≤ (1 - p₁) * (1 - p₂) := (hu_le false).trans_eq h00
  have hu1_sq : ‖u₁‖ ^ 2 ≤ p₁ * p₂ := (hu_le true).trans_eq h11
  have hinner_le : ‖inner ℂ ν φ‖ ≤ (Real.sqrt 2)⁻¹ * (‖u₀‖ + ‖u₁‖) := by
    have hperm : inner ℂ ν φ = inner ℂ (mkNekomata (n := n) ψ₀ ψ₁) φ' := by
      rw [← hν_eq]
      exact ((permuteQubits σ).inner_map_map ν φ).symm
    rw [hperm, mkNekomata_eq, inner_smul_left, inner_add_left, hinner_branch false ψ₀,
      hinner_branch true ψ₁, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have htri := norm_add_le (inner ℂ ψ₀ u₀) (inner ℂ ψ₁ u₁)
    have hc0 : ‖inner ℂ ψ₀ u₀‖ ≤ ‖u₀‖ := by
      have := norm_inner_le_norm (𝕜 := ℂ) ψ₀ u₀; rwa [hψ₀, one_mul] at this
    have hc1 : ‖inner ℂ ψ₁ u₁‖ ≤ ‖u₁‖ := by
      have := norm_inner_le_norm (𝕜 := ℂ) ψ₁ u₁; rwa [hψ₁, one_mul] at this
    gcongr; linarith
  have h2prod : 2 * ‖u₀‖ * ‖u₁‖ ≤ (1 - p₁) * p₂ + p₁ * (1 - p₂) := by
    have hA_nn : 0 ≤ (1 - p₁) * p₂ := by nlinarith
    have hB_nn : 0 ≤ p₁ * (1 - p₂) := by nlinarith
    have hsq : (2 * ‖u₀‖ * ‖u₁‖) ^ 2 ≤ ((1 - p₁) * p₂ + p₁ * (1 - p₂)) ^ 2 := by
      have hmul : ‖u₀‖ ^ 2 * ‖u₁‖ ^ 2 ≤ ((1 - p₁) * (1 - p₂)) * (p₁ * p₂) :=
        mul_le_mul hu0_sq hu1_sq (sq_nonneg _) (by nlinarith)
      nlinarith [sq_nonneg ((1 - p₁) * p₂ - p₁ * (1 - p₂))]
    exact (sq_le_sq₀ (by positivity) (by linarith)).mp hsq
  have hsum_sq : (‖u₀‖ + ‖u₁‖) ^ 2 ≤ 1 := by nlinarith
  have hfid_le : ‖inner ℂ ν φ‖ ^ 2 ≤ 1 / 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hinner_le 2
    rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num)] at h1
    linarith
  linarith

/-- **Case-2 Literal Negation of Corollary 23 Branch 1 (`main.tex:109, 413, 426, 440-442`)**:
for the parity-restricted family `S_m = evenWeightSet m` (`|S_m| = 2^{m-1} ≥ (1/2) 2^m`), there
is no constant depth `d` such that every `n ≥ 1` admits a depth-`≤ d` `QNC_{{ℰ_m}}` circuit
preparing an `ε`-approximate `n`-nekomata with `ε < 1 / 2`. -/
theorem not_branch1_nekomata_const_depth :
    ¬∃ (d : ℕ) (ε : ℝ), ε < 1 / 2 ∧
      ∀ n : ℕ, 1 ≤ n → ∃ (a : ℕ) (C : LayeredCircuit (n + a)),
        C.depth ≤ d ∧ C.IsOver (qncParityFamilyGates evenWeightSet) ∧
        IsApproxNekomata n a ε (C.eval (ket fun _ => false)) := by
  rintro ⟨d, ε, hε, h⟩
  obtain ⟨a, C, hd, hOver, hNek⟩ := h (4 ^ d + 1) (Nat.succ_pos _)
  have hdepth : 4 ^ C.depth < 4 ^ d + 1 :=
    Nat.lt_succ_of_le (Nat.pow_le_pow_right (by norm_num) hd)
  linarith [disproof_branch1_nekomata C hOver hdepth hNek]

/-- **Case-2 Literal Negation of Branch 1 Parity (`main.tex:109, 413, 426`)**:
for `S_m = evenWeightSet m`, no constant depth `d` suffices for `QNC_{{ℰ_m}}` circuits to
approximate `Parity_n` with error `< 1 / 2` for all `n ≥ 1`. -/
theorem not_branch1_parity_const_depth :
    ¬∃ (d : ℕ) (ε : ℝ), ε < 1 / 2 ∧
      ∀ n : ℕ, 1 ≤ n → ∃ (a : ℕ) (C : LayeredCircuit (n + a)) (out : Fin (n + a)),
        C.depth ≤ d ∧ C.IsOver (qncParityFamilyGates evenWeightSet) ∧
        ∀ x : Fin n → Bool,
          |measureProb (C.eval (embedZero (a := a) (ket x)))
              (Finset.univ.filter fun y : Fin (n + a) → Bool => y out = true) -
            (if hammingWeight x % 2 = 1 then (1 : ℝ) else 0)| ≤ ε := by
  rintro ⟨d, ε, hε, h⟩
  obtain ⟨a, C, out, hd, hOver, hApprox⟩ := h (2 ^ d + 1) (Nat.succ_pos _)
  have hdepth : 2 ^ C.depth < 2 ^ d + 1 :=
    Nat.lt_succ_of_le (Nat.pow_le_pow_right (by norm_num) hd)
  linarith [disproof_branch1_parity C hOver out hdepth hApprox]

/-- Joint non-vacuity witness for the standing hypotheses of Lemma `SUBS` (`c = 2`, `n = 5`,
`S ⊆ ℰ_5`, `|S| = 2^{5-2} = 8`) and Branch 1 (`S_m = ℰ_m`, `|ℰ_m| = 2^{m-1} ≥ (1/2) 2^m`,
constant-depth `QNC_{{ℰ_m}}` circuit with `4 ^ d < n`). -/
theorem branch1_and_subs_standing_hypotheses_nonvacuous :
    (∀ m : ℕ, 0 < m → IsParityRestricted (evenWeightSet m) ∧
      (evenWeightSet m).card = 2 ^ (m - 1)) ∧
    ∃ (C : LayeredCircuit 2), C.depth = 0 ∧
      C.IsOver (qncParityFamilyGates evenWeightSet) ∧ 4 ^ C.depth < 2 := by
  refine ⟨fun m hm => ⟨isParityRestricted_evenWeightSet m, card_evenWeightSet hm⟩,
    LayeredCircuit.empty 2, LayeredCircuit.depth_empty 2, LayeredCircuit.isOver_empty _ _,
    by rw [LayeredCircuit.depth_empty]; norm_num⟩

end Papers.arxiv_2411_04953

