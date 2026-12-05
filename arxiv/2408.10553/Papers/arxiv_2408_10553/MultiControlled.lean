module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoyang Chen, Guanzhong Li, Lvzhou Li,
   "Implementation of Continuous-Time Quantum Walk on Sparse Graph", arXiv:2408.10553,
   https://arxiv.org/abs/2408.10553, DOI: https://doi.org/10.1103/PhysRevA.110.052215. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10553.SingleQubitAlgebra

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Linear-Size Elementary Multi-Controlled Quantum Gates (`arXiv:2408.10553`)

Constructs elementary (1- and 2-qubit) quantum circuits for:
- Sleator–Weinfurter 5-gate decomposition of doubly-controlled gates `C²(W)` (including Toffoli).
- Controlling any elementary circuit on a fresh control qubit with `≤ 5×` gate overhead.
- Barenco et al. (1995) Lemma 7.2 & Lemma 7.3 linear-size `C^m(X)` decompositions with dirty
  ancillas.
- Zero-ancilla linear-size `C^m(U)` decomposition for any `U ∈ SU(2)` in `O(m)` elementary gates.
-/

public section

namespace Papers.arxiv_2408_10553

open Matrix Complex Cslib.Quantum

/-! ### Multi-controlled elementary gate decompositions -/

section MultiControlledDecomp

private lemma ite_pos_eq {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  split_ifs; rfl

private lemma ite_neg_eq {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  split_ifs; rfl

/-- Specification of a multi-controlled single-qubit unitary `C^m(U)` with control set `ctrls`
and target wire `tgt`: applies `U` to wire `tgt` iff all control wires equal `true`, leaving
all other basis states unchanged. -/
def ImplementsMultiCtrl {n : ℕ} (C : Circuit n) (ctrls : Finset (Fin n)) (tgt : Fin n)
    (U : Gate 1) : Prop :=
  ∀ x : Fin n → Bool,
    C.eval (ket x) = if ∀ c ∈ ctrls, x c = true then (placeOne U tgt).eval (ket x) else ket x

/-- Single-qubit placement implements 0-controlled `U`. -/
theorem placeOne_implementsMultiCtrl {n : ℕ} (U : Gate 1) (tgt : Fin n) :
    ImplementsMultiCtrl [placeOne U tgt] ∅ tgt U := by
  intro x; simp

/-- Controlled single-qubit placement implements 1-controlled `U`. -/
theorem placeCtrl_implementsMultiCtrl {n : ℕ} (V : Gate 1) (c tgt : Fin n) (hct : c ≠ tgt) :
    ImplementsMultiCtrl [placeCtrl V c tgt hct] {c} tgt V := by
  intro x
  simp only [Circuit.eval_cons, Circuit.eval_nil, placeCtrl_eval_ket, Finset.mem_singleton,
    forall_eq]

/-- Sleator–Weinfurter 5-gate elementary decomposition of a doubly-controlled single-qubit gate
`C²(U)` given `V` with `V * V = U`. -/
noncomputable def twoCtrlCircuitOfSqrt {n : ℕ} (c₁ c₂ tgt : Fin n)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ tgt) (h2t : c₂ ≠ tgt) (V : Gate 1) : Circuit n :=
  [placeCtrl V c₂ tgt h2t, placeCnot c₁ c₂ h12, placeCtrl (star V) c₂ tgt h2t,
    placeCnot c₁ c₂ h12, placeCtrl V c₁ tgt h1t]

/-- `twoCtrlCircuitOfSqrt` is elementary. -/
theorem isElementaryCircuit_twoCtrlCircuitOfSqrt {n : ℕ} (c₁ c₂ tgt : Fin n)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ tgt) (h2t : c₂ ≠ tgt) (V : Gate 1) :
    IsElementaryCircuit (twoCtrlCircuitOfSqrt c₁ c₂ tgt h12 h1t h2t V) := by
  refine isElementaryCircuit_cons (placeCtrl_mem_elementary _ _ _ _)
    (isElementaryCircuit_cons (placeCnot_mem_elementary _ _ _)
      (isElementaryCircuit_cons (placeCtrl_mem_elementary _ _ _ _)
        (isElementaryCircuit_cons (placeCnot_mem_elementary _ _ _)
          (isElementaryCircuit_cons (placeCtrl_mem_elementary _ _ _ _)
            isElementaryCircuit_nil))))

/-- `twoCtrlCircuitOfSqrt` uses exactly 5 elementary gates. -/
@[simp]
theorem length_twoCtrlCircuitOfSqrt {n : ℕ} (c₁ c₂ tgt : Fin n)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ tgt) (h2t : c₂ ≠ tgt) (V : Gate 1) :
    (twoCtrlCircuitOfSqrt c₁ c₂ tgt h12 h1t h2t V).length = 5 := by
  unfold twoCtrlCircuitOfSqrt
  rfl

private lemma placeCnot_eval_placeOne_comm {n : ℕ} (U : Gate 1) (c₁ c₂ tgt : Fin n)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ tgt) (h2t : c₂ ≠ tgt) (x : Fin n → Bool) :
    (placeCnot c₁ c₂ h12).eval ((placeOne U tgt).eval (ket x)) =
      (placeOne U tgt).eval ((placeCnot c₁ c₂ h12).eval (ket x)) := by
  rw [placeOne_eval_ket, map_sum, placeCnot_eval_ket]
  split_ifs with h1
  · rw [placeOne_eval_ket]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, placeCnot_eval_ket]
    have hx1 : Function.update x tgt b c₁ = true := by
      rw [Function.update_of_ne h1t, h1]
    rw [ite_pos_eq hx1, Function.update_of_ne h2t, Function.update_of_ne h2t.symm,
      Function.update_comm h2t.symm]
  · rw [placeOne_eval_ket]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, placeCnot_eval_ket]
    have hx1 : Function.update x tgt b c₁ ≠ true := by
      rw [Function.update_of_ne h1t]; exact h1
    rw [ite_neg_eq hx1]

private lemma placeCtrl_eval_placeOne_same_tgt {n : ℕ} (U V : Gate 1) (c tgt : Fin n)
    (hct : c ≠ tgt) (x : Fin n → Bool) :
    (placeCtrl V c tgt hct).eval ((placeOne U tgt).eval (ket x)) =
      if x c = true then (placeOne (V * U) tgt).eval (ket x) else (placeOne U tgt).eval (ket x)
        := by
  rw [placeOne_eval_ket, map_sum]
  split_ifs with hxc
  · rw [← placeOne_eval_placeOne, placeOne_eval_ket, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, map_smul, placeCtrl_eval_ket, Function.update_of_ne hct, ite_pos_eq hxc]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, placeCtrl_eval_ket, Function.update_of_ne hct, ite_neg_eq hxc]

/-- Correctness of the Sleator–Weinfurter 5-gate circuit for `C²(V²)`. -/
theorem twoCtrlCircuitOfSqrt_implementsMultiCtrl {n : ℕ} (c₁ c₂ tgt : Fin n)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ tgt) (h2t : c₂ ≠ tgt) (V : Gate 1) :
    ImplementsMultiCtrl (twoCtrlCircuitOfSqrt c₁ c₂ tgt h12 h1t h2t V) {c₁, c₂} tgt (V * V) := by
  intro x
  simp only [twoCtrlCircuitOfSqrt, Circuit.eval_cons, Circuit.eval_nil]
  have hcond : (∀ c ∈ ({c₁, c₂} : Finset (Fin n)), x c = true) ↔
      (x c₁ = true ∧ x c₂ = true) := by simp
  rw [if_congr hcond rfl rfl]
  have hVstar : star V * V = 1 := Subtype.ext (Unitary.star_mul_self_of_mem V.2)
  have hVstar' : V * star V = 1 := Subtype.ext (Unitary.mul_star_self_of_mem V.2)
  cases hx1 : x c₁ <;> cases hx2 : x c₂
  · simp [placeCtrl_eval_ket, placeCnot_eval_ket, hx1, hx2]
  · rw [placeCtrl_eval_ket, ite_pos_eq hx2,
      placeCnot_eval_placeOne_comm V c₁ c₂ tgt h12 h1t h2t x,
      placeCnot_eval_ket, ite_neg_eq (by simp [hx1]),
      placeCtrl_eval_placeOne_same_tgt V (star V) c₂ tgt h2t x, ite_pos_eq hx2,
      hVstar, placeOne_one_eval, placeCnot_eval_ket, ite_neg_eq (by simp [hx1]),
      placeCtrl_eval_ket, ite_neg_eq (by simp [hx1])]
    simp
  · rw [placeCtrl_eval_ket, ite_neg_eq (by simp [hx2]),
      placeCnot_eval_ket, ite_pos_eq hx1,
      placeCtrl_eval_ket, Function.update_self, hx2, Bool.not_false, ite_pos_eq rfl,
      placeCnot_eval_placeOne_comm (star V) c₁ c₂ tgt h12 h1t h2t _,
      placeCnot_eval_ket, Function.update_of_ne h12, ite_pos_eq hx1,
      Function.update_idem, Function.update_self, Bool.not_true,
      show Function.update x c₂ false = x by ext j; by_cases hj : j = c₂ <;> simp [hj, hx2],
      placeCtrl_eval_placeOne_same_tgt (star V) V c₁ tgt h1t x, ite_pos_eq hx1,
      hVstar', placeOne_one_eval]
    simp
  · rw [placeCtrl_eval_ket, ite_pos_eq hx2,
      placeCnot_eval_placeOne_comm V c₁ c₂ tgt h12 h1t h2t x,
      placeCnot_eval_ket, ite_pos_eq hx1,
      placeCtrl_eval_placeOne_same_tgt V (star V) c₂ tgt h2t _,
      Function.update_self, hx2, Bool.not_true, ite_neg_eq (by decide),
      placeCnot_eval_placeOne_comm V c₁ c₂ tgt h12 h1t h2t _,
      placeCnot_eval_ket, Function.update_of_ne h12, ite_pos_eq hx1,
      Function.update_idem, Function.update_self, Bool.not_false,
      show Function.update x c₂ true = x by ext j; by_cases hj : j = c₂ <;> simp [hj, hx2],
      placeCtrl_eval_placeOne_same_tgt V V c₁ tgt h1t x, ite_pos_eq hx1]
    simp

/-- Elementary 5-gate circuit for `C²(U)` for any `U : Gate 1`. -/
noncomputable def twoCtrlCircuit {n : ℕ} (c₁ c₂ tgt : Fin n)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ tgt) (h2t : c₂ ≠ tgt) (U : Gate 1) : Circuit n :=
  twoCtrlCircuitOfSqrt c₁ c₂ tgt h12 h1t h2t (exists_sq_eq U).choose

theorem isElementaryCircuit_twoCtrlCircuit {n : ℕ} (c₁ c₂ tgt : Fin n)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ tgt) (h2t : c₂ ≠ tgt) (U : Gate 1) :
    IsElementaryCircuit (twoCtrlCircuit c₁ c₂ tgt h12 h1t h2t U) :=
  isElementaryCircuit_twoCtrlCircuitOfSqrt _ _ _ _ _ _ _

@[simp]
theorem length_twoCtrlCircuit {n : ℕ} (c₁ c₂ tgt : Fin n)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ tgt) (h2t : c₂ ≠ tgt) (U : Gate 1) :
    (twoCtrlCircuit c₁ c₂ tgt h12 h1t h2t U).length = 5 := by
  unfold twoCtrlCircuit twoCtrlCircuitOfSqrt
  rfl

theorem twoCtrlCircuit_implementsMultiCtrl {n : ℕ} (c₁ c₂ tgt : Fin n)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ tgt) (h2t : c₂ ≠ tgt) (U : Gate 1) :
    ImplementsMultiCtrl (twoCtrlCircuit c₁ c₂ tgt h12 h1t h2t U) {c₁, c₂} tgt U := by
  have hsq : (exists_sq_eq U).choose * (exists_sq_eq U).choose = U := (exists_sq_eq U).choose_spec
  simpa [twoCtrlCircuit, hsq] using
    twoCtrlCircuitOfSqrt_implementsMultiCtrl c₁ c₂ tgt h12 h1t h2t (exists_sq_eq U).choose

/-- Elementary 5-gate Toffoli (`CCNOT`) circuit. -/
noncomputable def toffoliCircuit {n : ℕ} (c₁ c₂ tgt : Fin n)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ tgt) (h2t : c₂ ≠ tgt) : Circuit n :=
  twoCtrlCircuit c₁ c₂ tgt h12 h1t h2t Gate.not

theorem toffoliCircuit_eval_ket {n : ℕ} (c₁ c₂ tgt : Fin n)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ tgt) (h2t : c₂ ≠ tgt) (x : Fin n → Bool) :
    (toffoliCircuit c₁ c₂ tgt h12 h1t h2t).eval (ket x) =
      ket (if x c₁ = true ∧ x c₂ = true then Function.update x tgt (!x tgt) else x) := by
  have h := twoCtrlCircuit_implementsMultiCtrl c₁ c₂ tgt h12 h1t h2t Gate.not x
  change (toffoliCircuit c₁ c₂ tgt h12 h1t h2t).eval (ket x) = _ at h
  rw [h]
  have hcond : (∀ c ∈ ({c₁, c₂} : Finset (Fin n)), x c = true) ↔ (x c₁ = true ∧ x c₂ = true) := by
    simp
  rw [if_congr hcond rfl rfl]
  split_ifs
  · exact placeOne_not_eval_ket tgt x
  · rfl

theorem toffoliCircuit_involutive {n : ℕ} (c₁ c₂ tgt : Fin n)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ tgt) (h2t : c₂ ≠ tgt) (ψ : Qubits n) :
    (toffoliCircuit c₁ c₂ tgt h12 h1t h2t).eval
      ((toffoliCircuit c₁ c₂ tgt h12 h1t h2t).eval ψ) = ψ := by
  rw [← sum_smul_ket ψ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, map_smul, toffoliCircuit_eval_ket, toffoliCircuit_eval_ket]
  split_ifs with h1 h2
  · simp [Function.update_idem]
  · exfalso; exact h2 ⟨by rw [Function.update_of_ne h1t]; exact h1.1,
      by rw [Function.update_of_ne h2t]; exact h1.2⟩
  · rfl

/-! ### Controlling an arbitrary elementary circuit on a fresh wire -/

/-- Add a single control wire `ctrl` (unused by `C`) to an elementary circuit `C`, using at most
`5 * C.length` elementary gates. -/
theorem exists_controlled_elementary {n : ℕ} (C : Circuit n) (hC : IsElementaryCircuit C)
    (ctrl : Fin n) (hfree : ∀ g ∈ C, ∀ i : Fin g.arity, g.wires i ≠ ctrl) :
    ∃ D : Circuit n, IsElementaryCircuit D ∧ D.length ≤ 5 * C.length ∧
      ∀ x : Fin n → Bool,
        D.eval (ket x) = if x ctrl = true then C.eval (ket x) else ket x := by
  induction C with
  | nil =>
    exact ⟨[], isElementaryCircuit_nil, by simp, fun x ↦ by simp⟩
  | cons g C ih =>
    rw [isElementaryCircuit_iff] at hC
    have hg_elem : (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ elementaryGateSet :=
      hC g List.mem_cons_self
    have hC_elem : IsElementaryCircuit C :=
      (isElementaryCircuit_iff C).mpr fun x hx ↦ hC x (List.mem_cons_of_mem g hx)
    have hg_free : ∀ i : Fin g.arity, g.wires i ≠ ctrl := hfree g List.mem_cons_self
    have hC_free : ∀ x ∈ C, ∀ i : Fin x.arity, x.wires i ≠ ctrl :=
      fun x hx ↦ hfree x (List.mem_cons_of_mem g hx)
    obtain ⟨DC, hDC_elem, hDC_len, hDC_eval⟩ := ih hC_elem hC_free
    -- Build controlled version `Dg` of the single elementary gate `g`.
    have hDg : ∃ Dg : Circuit n, IsElementaryCircuit Dg ∧ Dg.length ≤ 5 ∧
        ∀ x : Fin n → Bool,
          Dg.eval (ket x) = if x ctrl = true then g.eval (ket x) else ket x := by
      rcases (mem_elementaryGateSet_iff _).mp hg_elem with h1 | ⟨h2, V, hV⟩
      · rcases g with ⟨arity, gate, wires⟩
        dsimp only at h1 hg_free
        subst h1
        let t := wires 0
        have hct : ctrl ≠ t := (hg_free 0).symm
        have hg_eq : (⟨1, gate, wires⟩ : PlacedGate n) = placeOne gate t :=
          placedGate_eq_placeOne gate wires
        refine ⟨[placeCtrl gate ctrl t hct],
          isElementaryCircuit_cons (placeCtrl_mem_elementary _ _ _ _) isElementaryCircuit_nil,
          by simp, fun x ↦ ?_⟩
        rw [hg_eq, Circuit.eval_cons, Circuit.eval_nil, placeCtrl_eval_ket]
      · rcases g with ⟨arity, gate, wires⟩
        dsimp only at h2 hV hg_free
        subst h2
        have hV' : gate = Gate.controlled V := hV
        subst hV'
        let c₁ := wires 0
        let t := wires 1
        have hct1 : ctrl ≠ c₁ := (hg_free 0).symm
        have hct2 : ctrl ≠ t := (hg_free 1).symm
        have h12 : c₁ ≠ t := fun h ↦ absurd (wires.injective h) (by decide)
        have hg_eq : (⟨2, Gate.controlled V, wires⟩ : PlacedGate n) = placeCtrl V c₁ t h12 :=
          placedGate_eq_placeCtrl V wires
        refine ⟨twoCtrlCircuit ctrl c₁ t hct1 hct2 h12 V,
          isElementaryCircuit_twoCtrlCircuit _ _ _ _ _ _ _, by simp, fun x ↦ ?_⟩
        rw [hg_eq, twoCtrlCircuit_implementsMultiCtrl, placeCtrl_eval_ket]
        have hcond : (∀ c ∈ ({ctrl, c₁} : Finset (Fin n)), x c = true) ↔
            (x ctrl = true ∧ x c₁ = true) := by simp
        rw [if_congr hcond rfl rfl]
        cases x ctrl <;> cases x c₁ <;> simp
    obtain ⟨Dg, hDg_elem, hDg_len, hDg_eval⟩ := hDg
    refine ⟨Dg ++ DC, isElementaryCircuit_append hDg_elem hDC_elem, by simp; omega, fun x ↦ ?_⟩
    rw [Circuit.eval_append, hDg_eval x]
    split_ifs with hxc
    · -- `g` does not touch `ctrl`, so every basis state in `g.eval (ket x)` keeps `y ctrl = true`.
      rw [Circuit.eval_cons]
      have hpres : ∀ y : Fin n → Bool, y ctrl ≠ true → (g.eval (ket x)).ofLp y = 0 := by
        intro y hy
        rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
        have hnot : ¬ ∀ j, (¬ ∃ i, g.wires i = j) → y j = x j := by
          intro h
          have heq := h ctrl (fun ⟨i, hi⟩ ↦ hg_free i hi)
          exact hy (heq.trans hxc)
        rw [ite_neg_eq hnot]
      rw [← sum_smul_ket (g.eval (ket x)), map_sum, map_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [map_smul, map_smul, hDC_eval y]
      by_cases hy : y ctrl = true
      · simp [hy]
      · simp [hpres y hy]
    · exact (hDC_eval x).trans (ite_neg_eq hxc)

/-! ### Barenco Lemma 7.2 & Lemma 7.3: linear-size `C^m(X)` with dirty ancillas -/

/-- Recursive V-ladder `W_m` implementing `t ↦ t ⊕ (∧ cs)` with dirty ancillas `ancs`
(`ancs.length = cs.length - 2`) in `2 * cs.length - 3` Toffoli gates (`5 * (2 * cs.length - 3)`
elementary gates). Because `W_m` is palindromic, `W_m ++ W_m = I`. -/
private noncomputable def dirtyLadder {n : ℕ} :
    (cs : List (Fin n)) → (tgt : Fin n) → (ancs : List (Fin n)) →
    (hnd : (tgt :: cs ++ ancs).Nodup) →
    (hlen : 2 ≤ cs.length) →
    (hanc : ancs.length + 2 = cs.length) →
    Circuit n
  | [c₀, c₁], tgt, [], hnd, _, _ =>
      have h12 : c₀ ≠ c₁ := by
        simp only [List.append_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
          or_false, not_or] at hnd
        exact hnd.2.1
      have h1t : c₀ ≠ tgt := by
        simp only [List.append_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
          or_false, not_or] at hnd
        exact Ne.symm hnd.1.1
      have h2t : c₁ ≠ tgt := by
        simp only [List.append_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
          or_false, not_or] at hnd
        exact Ne.symm hnd.1.2
      toffoliCircuit c₀ c₁ tgt h12 h1t h2t
  | c₀ :: c₁ :: c₂ :: rest, tgt, a :: ancs', hnd, _, hanc =>
      have hc₀a : c₀ ≠ a := by
        intro h; subst h
        simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append] at hnd
        tauto
      have hc₀t : c₀ ≠ tgt := by
        intro h; subst h
        simp only [List.cons_append, List.nodup_cons, List.mem_cons] at hnd
        tauto
      have hat : a ≠ tgt := by
        intro h; subst h
        simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append] at hnd
        tauto
      have hnd' : (a :: (c₁ :: c₂ :: rest) ++ ancs').Nodup := by
        have hnd2 : ((c₁ :: c₂ :: rest) ++ (a :: ancs')).Nodup :=
          (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
        have hperm : ((c₁ :: c₂ :: rest) ++ (a :: ancs')).Perm
            (a :: (c₁ :: c₂ :: rest) ++ ancs') :=
          List.perm_middle
        exact hperm.nodup_iff.mp hnd2
      let T := toffoliCircuit c₀ a tgt hc₀a hc₀t hat
      let inner := dirtyLadder (c₁ :: c₂ :: rest) a ancs' hnd' (by simp) (by simp at hanc ⊢; omega)
      T ++ inner ++ T
  | [], _, _, _, hlen, _ => by simp at hlen
  | [_], _, _, _, hlen, _ => by simp at hlen
  | _ :: _ :: _ :: _, _, [], _, _, hanc => by simp at hanc
  | [_, _], _, _ :: _, _, _, hanc => by simp at hanc

private lemma dirtyLadder_elementary {n : ℕ} (cs : List (Fin n)) (tgt : Fin n)
    (ancs : List (Fin n)) (hnd : (tgt :: cs ++ ancs).Nodup) (hlen : 2 ≤ cs.length)
    (hanc : ancs.length + 2 = cs.length) :
    IsElementaryCircuit (dirtyLadder cs tgt ancs hnd hlen hanc) := by
  match cs, ancs with
  | [c₀, c₁], [] =>
    exact isElementaryCircuit_twoCtrlCircuit _ _ _ _ _ _ _
  | c₀ :: c₁ :: c₂ :: rest, a :: ancs' =>
    simp only [dirtyLadder]
    exact isElementaryCircuit_append
      (isElementaryCircuit_append (isElementaryCircuit_twoCtrlCircuit _ _ _ _ _ _ _)
        (dirtyLadder_elementary (c₁ :: c₂ :: rest) a ancs' _ _ _))
      (isElementaryCircuit_twoCtrlCircuit _ _ _ _ _ _ _)
  | [], _ => simp at hlen
  | [_], _ => simp at hlen
  | _ :: _ :: _ :: _, [] => simp at hanc
  | [_, _], _ :: _ => simp at hanc

private lemma dirtyLadder_length {n : ℕ} (cs : List (Fin n)) (tgt : Fin n)
    (ancs : List (Fin n)) (hnd : (tgt :: cs ++ ancs).Nodup) (hlen : 2 ≤ cs.length)
    (hanc : ancs.length + 2 = cs.length) :
    (dirtyLadder cs tgt ancs hnd hlen hanc).length = 5 * (2 * cs.length - 3) := by
  match cs, ancs with
  | [c₀, c₁], [] => rfl
  | c₀ :: c₁ :: c₂ :: rest, a :: ancs' =>
    simp only [dirtyLadder, List.length_append, toffoliCircuit, length_twoCtrlCircuit]
    rw [dirtyLadder_length (c₁ :: c₂ :: rest) a ancs' _ _ _]
    simp only [List.length_cons]
    omega
  | [], _ => simp at hlen
  | [_], _ => simp at hlen
  | _ :: _ :: _ :: _, [] => simp at hanc
  | [_, _], _ :: _ => simp at hanc

private lemma dirtyLadder_involutive {n : ℕ} (cs : List (Fin n)) (tgt : Fin n)
    (ancs : List (Fin n)) (hnd : (tgt :: cs ++ ancs).Nodup) (hlen : 2 ≤ cs.length)
    (hanc : ancs.length + 2 = cs.length) (ψ : Qubits n) :
    (dirtyLadder cs tgt ancs hnd hlen hanc).eval
      ((dirtyLadder cs tgt ancs hnd hlen hanc).eval ψ) = ψ := by
  match cs, ancs with
  | [c₀, c₁], [] =>
    exact toffoliCircuit_involutive _ _ _ _ _ _ ψ
  | c₀ :: c₁ :: c₂ :: rest, a :: ancs' =>
    simp only [dirtyLadder, Circuit.eval_append]
    rw [toffoliCircuit_involutive, dirtyLadder_involutive, toffoliCircuit_involutive]
  | [], _ => simp at hlen
  | [_], _ => simp at hlen
  | _ :: _ :: _ :: _, [] => simp at hanc
  | [_, _], _ :: _ => simp at hanc

private lemma ket_injective_aux {n : ℕ} {x y : Fin n → Bool} (h : ket x = ket y) : x = y := by
  have h1 := congrArg (fun φ : Qubits n ↦ φ.ofLp x) h
  simp only [ket_apply, ↓reduceIte] at h1
  by_contra hne
  simp [hne] at h1

private lemma forall₂_congr_iff_aux {n : ℕ} (l : List (Fin n)) (f g : Fin n → Bool)
    (h : ∀ c ∈ l, f c = g c) :
    (∀ c ∈ l, f c = true) ↔ (∀ c ∈ l, g c = true) :=
  ⟨fun hf c hc ↦ (h c hc) ▸ hf c hc, fun hg c hc ↦ (h c hc).symm ▸ hg c hc⟩

private lemma dirtyLadder_eval_ket {n : ℕ} (cs : List (Fin n)) (tgt : Fin n)
    (ancs : List (Fin n)) (hnd : (tgt :: cs ++ ancs).Nodup) (hlen : 2 ≤ cs.length)
    (hanc : ancs.length + 2 = cs.length) (x : Fin n → Bool) :
    ∃ y : Fin n → Bool,
      (dirtyLadder cs tgt ancs hnd hlen hanc).eval (ket x) = ket y ∧
      (∀ j : Fin n, j ≠ tgt → j ∉ ancs → y j = x j) ∧
      y tgt = (if ∀ c ∈ cs, x c = true then !x tgt else x tgt) := by
  match cs, ancs with
  | [c₀, c₁], [] =>
    refine ⟨if x c₀ = true ∧ x c₁ = true then Function.update x tgt (!x tgt) else x, ?_, ?_, ?_⟩
    · exact toffoliCircuit_eval_ket _ _ _ _ _ _ x
    · intro j hjt _
      split_ifs <;> simp [Function.update_of_ne hjt]
    · have hcond : (∀ c ∈ [c₀, c₁], x c = true) ↔ (x c₀ = true ∧ x c₁ = true) := by simp
      rw [if_congr hcond rfl rfl]
      split_ifs <;> simp
  | c₀ :: c₁ :: c₂ :: rest, a :: ancs' =>
    simp only [dirtyLadder]
    have hc₀_not_ancs : c₀ ∉ a :: ancs' := by
      simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append] at hnd ⊢
      tauto
    have htgt_not_cs : tgt ∉ c₀ :: c₁ :: c₂ :: rest := by
      simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append] at hnd ⊢
      tauto
    have htgt_not_ancs : tgt ∉ a :: ancs' := by
      simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append] at hnd ⊢
      tauto
    have ha_ne_tgt : a ≠ tgt := fun h ↦ htgt_not_ancs (h ▸ List.mem_cons_self)
    have hc₀_ne_tgt : c₀ ≠ tgt := fun h ↦ htgt_not_cs (h ▸ List.mem_cons_self)
    have hc₀_ne_a : c₀ ≠ a := fun h ↦ hc₀_not_ancs (h ▸ List.mem_cons_self)
    set x₁ := if x c₀ = true ∧ x a = true then Function.update x tgt (!x tgt) else x
    have hx₁_eval : (toffoliCircuit c₀ a tgt hc₀_ne_a hc₀_ne_tgt ha_ne_tgt).eval (ket x) =
        ket x₁ := toffoliCircuit_eval_ket _ _ _ _ _ _ x
    have hx₁_ne_tgt : ∀ k ≠ tgt, x₁ k = x k := fun k hk ↦ by
      simp only [x₁]; split_ifs <;> simp [Function.update_of_ne hk]
    have hnd' : (a :: (c₁ :: c₂ :: rest) ++ ancs').Nodup :=
      List.perm_middle.nodup_iff.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
    obtain ⟨x₂, hx₂_eval, hx₂_keep, hx₂_a⟩ :=
      dirtyLadder_eval_ket (c₁ :: c₂ :: rest) a ancs' hnd' (by simp) (by simp at hanc ⊢; omega) x₁
    have hx₂_tgt : x₂ tgt = x₁ tgt :=
      hx₂_keep tgt ha_ne_tgt.symm (fun h ↦ htgt_not_ancs (List.mem_cons_of_mem a h))
    have hx₂_c₀ : x₂ c₀ = x c₀ := by
      rw [hx₂_keep c₀ hc₀_ne_a (fun h ↦ hc₀_not_ancs (List.mem_cons_of_mem a h)),
        hx₁_ne_tgt c₀ hc₀_ne_tgt]
    have hx₂_a_eq : x₂ a = (if ∀ c ∈ c₁ :: c₂ :: rest, x c = true then !x a else x a) := by
      rw [hx₂_a, hx₁_ne_tgt a ha_ne_tgt]
      refine if_congr ?_ rfl rfl
      refine forall₂_congr_iff_aux (c₁ :: c₂ :: rest) x₁ x fun c hc ↦ ?_
      exact hx₁_ne_tgt c (fun h ↦ htgt_not_cs (List.mem_cons_of_mem c₀ (h ▸ hc)))
    set y := if x₂ c₀ = true ∧ x₂ a = true then Function.update x₂ tgt (!x₂ tgt) else x₂
    have hy_eval : (toffoliCircuit c₀ a tgt hc₀_ne_a hc₀_ne_tgt ha_ne_tgt).eval (ket x₂) =
        ket y := toffoliCircuit_eval_ket _ _ _ _ _ _ x₂
    refine ⟨y, ?_, ?_, ?_⟩
    · simp only [Circuit.eval_append, hx₁_eval, hx₂_eval, hy_eval]
    · intro j hjt hjanc
      have hja : j ≠ a := fun h ↦ hjanc (h ▸ List.mem_cons_self)
      have hjanc' : j ∉ ancs' := fun h ↦ hjanc (List.mem_cons_of_mem a h)
      have hyj : y j = x₂ j := by simp only [y]; split_ifs <;> simp [Function.update_of_ne hjt]
      rw [hyj, hx₂_keep j hja hjanc', hx₁_ne_tgt j hjt]
    · have hall_iff : (∀ c ∈ c₀ :: c₁ :: c₂ :: rest, x c = true) ↔
          (x c₀ = true ∧ ∀ c ∈ c₁ :: c₂ :: rest, x c = true) := by simp
      rw [if_congr hall_iff rfl rfl]
      by_cases hc₀ : x c₀ = true
      · by_cases hrest : ∀ c ∈ c₁ :: c₂ :: rest, x c = true
        · rw [ite_pos_eq ⟨hc₀, hrest⟩]
          simp only [y, hx₂_c₀, hx₂_a_eq, ite_pos_eq hrest, hc₀, true_and]
          cases hxa : x a <;> simp [hx₂_tgt, x₁, hc₀, hxa]
        · rw [ite_neg_eq (fun h ↦ hrest h.2)]
          simp only [y, hx₂_c₀, hx₂_a_eq, ite_neg_eq hrest, hc₀, true_and]
          cases hxa : x a <;> simp [hx₂_tgt, x₁, hc₀, hxa]
      · rw [ite_neg_eq (fun h ↦ hc₀ h.1)]
        simp only [y, hx₂_c₀, ite_neg_eq (fun h : x c₀ = true ∧ _ ↦ hc₀ h.1), hx₂_tgt, x₁]
  | [], _ => simp at hlen
  | [_], _ => simp at hlen
  | _ :: _ :: _ :: _, [] => simp at hanc
  | [_, _], _ :: _ => simp at hanc

private lemma dirtyLadder_eval_ket_agree_ancs {n : ℕ} (cs : List (Fin n)) (tgt : Fin n)
    (ancs : List (Fin n)) (hnd : (tgt :: cs ++ ancs).Nodup) (hlen : 2 ≤ cs.length)
    (hanc : ancs.length + 2 = cs.length) (u v : Fin n → Bool)
    (huv : ∀ k, (k ∈ cs ∨ k ∈ tgt :: ancs) → u k = v k) (u' v' : Fin n → Bool)
    (hu : (dirtyLadder cs tgt ancs hnd hlen hanc).eval (ket u) = ket u')
    (hv : (dirtyLadder cs tgt ancs hnd hlen hanc).eval (ket v) = ket v') :
    ∀ j ∈ tgt :: ancs, u' j = v' j := by
  match cs, ancs with
  | [c₀, c₁], [] =>
    have hu' : u' = if u c₀ = true ∧ u c₁ = true then Function.update u tgt (!u tgt) else u :=
      ket_injective_aux (hu.symm.trans (toffoliCircuit_eval_ket _ _ _ _ _ _ u))
    have hv' : v' = if v c₀ = true ∧ v c₁ = true then Function.update v tgt (!v tgt) else v :=
      ket_injective_aux (hv.symm.trans (toffoliCircuit_eval_ket _ _ _ _ _ _ v))
    intro j hj
    simp only [List.mem_singleton] at hj
    subst hj
    rw [hu', hv', huv c₀ (Or.inl (by simp)), huv c₁ (Or.inl (by simp)),
      huv j (Or.inr (by simp))]
    split_ifs
    · simp
    · exact huv j (Or.inr (by simp))
  | c₀ :: c₁ :: c₂ :: rest, a :: ancs' =>
    simp only [dirtyLadder, Circuit.eval_append] at hu hv
    have hc₀a : c₀ ≠ a := by
      intro h; subst h
      simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append] at hnd; tauto
    have hc₀t : c₀ ≠ tgt := by
      intro h; subst h
      simp only [List.cons_append, List.nodup_cons, List.mem_cons] at hnd; tauto
    have hat : a ≠ tgt := by
      intro h; subst h
      simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append] at hnd; tauto
    set u₁ := if u c₀ = true ∧ u a = true then Function.update u tgt (!u tgt) else u
    set v₁ := if v c₀ = true ∧ v a = true then Function.update v tgt (!v tgt) else v
    rw [toffoliCircuit_eval_ket] at hu hv
    change (toffoliCircuit c₀ a tgt hc₀a hc₀t hat).eval
      ((dirtyLadder (c₁ :: c₂ :: rest) a ancs' _ _ _).eval (ket u₁)) = ket u' at hu
    change (toffoliCircuit c₀ a tgt hc₀a hc₀t hat).eval
      ((dirtyLadder (c₁ :: c₂ :: rest) a ancs' _ _ _).eval (ket v₁)) = ket v' at hv
    have hu₁v₁ : ∀ k, (k ∈ c₁ :: c₂ :: rest ∨ k ∈ a :: ancs') → u₁ k = v₁ k := by
      intro k hk
      have hkt : k ≠ tgt := by
        intro h; subst h
        simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append] at hnd
        rcases hk with h1 | h2
        · simp only [List.mem_cons] at h1; tauto
        · simp only [List.mem_cons] at h2; tauto
      have h1 : u₁ k = u k := by simp only [u₁]; split_ifs <;> simp [Function.update_of_ne hkt]
      have h2 : v₁ k = v k := by simp only [v₁]; split_ifs <;> simp [Function.update_of_ne hkt]
      rw [h1, h2]
      exact huv k
        (hk.imp (fun h ↦ List.mem_cons_of_mem c₀ h) (fun h ↦ List.mem_cons_of_mem tgt h))
    have hnd' : (a :: (c₁ :: c₂ :: rest) ++ ancs').Nodup :=
      List.perm_middle.nodup_iff.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
    obtain ⟨u₂, hu₂, hu₂_keep, _⟩ :=
      dirtyLadder_eval_ket (c₁ :: c₂ :: rest) a ancs' hnd' (by simp) (by simp at hanc ⊢; omega) u₁
    obtain ⟨v₂, hv₂, hv₂_keep, _⟩ :=
      dirtyLadder_eval_ket (c₁ :: c₂ :: rest) a ancs' hnd' (by simp) (by simp at hanc ⊢; omega) v₁
    have hu₂v₂ := dirtyLadder_eval_ket_agree_ancs (c₁ :: c₂ :: rest) a ancs' hnd' (by simp)
      (by simp at hanc ⊢; omega) u₁ v₁ hu₁v₁ u₂ v₂ hu₂ hv₂
    rw [hu₂, toffoliCircuit_eval_ket] at hu
    rw [hv₂, toffoliCircuit_eval_ket] at hv
    have hu'_eq : u' = if u₂ c₀ = true ∧
      u₂ a = true then Function.update u₂ tgt (!u₂ tgt) else u₂ :=
      ket_injective_aux hu.symm
    have hv'_eq : v' = if v₂ c₀ = true ∧
      v₂ a = true then Function.update v₂ tgt (!v₂ tgt) else v₂ :=
      ket_injective_aux hv.symm
    intro j hj
    rw [hu'_eq, hv'_eq]
    rcases List.mem_cons.mp hj with rfl | hjanc
    · have hu₂c₀ : u₂ c₀ = u c₀ := by
        have hnot : c₀ ∉ ancs' := by
          simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append] at hnd
          tauto
        rw [hu₂_keep c₀ hc₀a hnot]
        simp only [u₁]; split_ifs <;> simp [Function.update_of_ne hc₀t]
      have hv₂c₀ : v₂ c₀ = v c₀ := by
        have hnot : c₀ ∉ ancs' := by
          simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append] at hnd
          tauto
        rw [hv₂_keep c₀ hc₀a hnot]
        simp only [v₁]; split_ifs <;> simp [Function.update_of_ne hc₀t]
      have hu₂t : u₂ j = u₁ j := by
        have hnot : j ∉ ancs' := by
          simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append] at hnd
          tauto
        exact hu₂_keep j hat.symm hnot
      have hv₂t : v₂ j = v₁ j := by
        have hnot : j ∉ ancs' := by
          simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append] at hnd
          tauto
        exact hv₂_keep j hat.symm hnot
      have hu₁v₁t : u₁ j = v₁ j := by
        simp only [u₁, v₁, huv c₀ (Or.inl (by simp)), huv a (Or.inr (by simp))]
        split_ifs
        · simp [huv j (Or.inr (by simp))]
        · exact huv j (Or.inr (by simp))
      rw [hu₂c₀, hv₂c₀, huv c₀ (Or.inl (by simp)), hu₂v₂ a (by simp)]
      split_ifs <;> simp [hu₂t, hv₂t, hu₁v₁t]
    · have hjt : j ≠ tgt := by
        intro h; subst h
        simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append] at hnd
        simp only [List.mem_cons] at hjanc
        tauto
      have h1 : (if u₂ c₀ = true ∧ u₂ a = true then Function.update u₂ tgt (!u₂ tgt) else u₂) j =
          u₂ j := by split_ifs <;> simp [Function.update_of_ne hjt]
      have h2 : (if v₂ c₀ = true ∧ v₂ a = true then Function.update v₂ tgt (!v₂ tgt) else v₂) j =
          v₂ j := by split_ifs <;> simp [Function.update_of_ne hjt]
      rw [h1, h2]
      exact hu₂v₂ j hjanc
  | [], _ => simp at hlen
  | [_], _ => simp at hlen
  | _ :: _ :: _ :: _, [] => simp at hanc
  | [_, _], _ :: _ => simp at hanc

/-- **Barenco Lemma 7.2:** Elementary `C^k(X)` circuit with `k ≥ 2` controls and `k - 2` dirty
ancillas, using at most `20 * k` elementary gates and restoring all ancillas exactly. -/
theorem exists_multiCtrlNot_manyAnc {n : ℕ} (cs : List (Fin n)) (tgt : Fin n)
    (ancs : List (Fin n)) (hnd : (tgt :: cs ++ ancs).Nodup) (hlen : 2 ≤ cs.length)
    (hanc : ancs.length + 2 = cs.length) :
    ∃ C : Circuit n, IsElementaryCircuit C ∧ C.length ≤ 20 * cs.length ∧
      ImplementsMultiCtrl C cs.toFinset tgt Gate.not := by
  match cs, ancs with
  | [c₀, c₁], [] =>
    have h12 : c₀ ≠ c₁ := by
      simp only [List.append_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or] at hnd
      exact hnd.2.1
    have h1t : c₀ ≠ tgt := by
      simp only [List.append_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or] at hnd
      exact Ne.symm hnd.1.1
    have h2t : c₁ ≠ tgt := by
      simp only [List.append_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or] at hnd
      exact Ne.symm hnd.1.2
    refine ⟨toffoliCircuit c₀ c₁ tgt h12 h1t h2t,
      isElementaryCircuit_twoCtrlCircuit _ _ _ _ _ _ _,
      by simp [toffoliCircuit], ?_⟩
    simpa [toffoliCircuit, List.toFinset_cons] using
      twoCtrlCircuit_implementsMultiCtrl c₀ c₁ tgt h12 h1t h2t Gate.not
  | c₀ :: c₁ :: c₂ :: rest, a :: ancs' =>
    have hnd' : (a :: (c₁ :: c₂ :: rest) ++ ancs').Nodup := by
      have hnd2 : ((c₁ :: c₂ :: rest) ++ (a :: ancs')).Nodup :=
        (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
      have hperm : ((c₁ :: c₂ :: rest) ++ (a :: ancs')).Perm
          (a :: (c₁ :: c₂ :: rest) ++ ancs') :=
        List.perm_middle
      exact hperm.nodup_iff.mp hnd2
    let W := dirtyLadder (c₀ :: c₁ :: c₂ :: rest) tgt (a :: ancs') hnd hlen hanc
    let W_inner := dirtyLadder (c₁ :: c₂ :: rest) a ancs' hnd' (by simp) (by simp at hanc ⊢; omega)
    refine ⟨W ++ W_inner,
      isElementaryCircuit_append (dirtyLadder_elementary _ _ _ _ _ _)
        (dirtyLadder_elementary _ _ _ _ _ _), ?_, ?_⟩
    · simp only [W, W_inner, List.length_append, dirtyLadder_length, List.length_cons]
      omega
    · intro x
      have hc₀a : c₀ ≠ a := by
        intro h; subst h
        simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append] at hnd; tauto
      have hc₀t : c₀ ≠ tgt := by
        intro h; subst h
        simp only [List.cons_append, List.nodup_cons, List.mem_cons] at hnd; tauto
      have hat : a ≠ tgt := by
        intro h; subst h
        simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append] at hnd; tauto
      have htgt_not_cs : tgt ∉ c₁ :: c₂ :: rest := by
        simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append] at hnd ⊢
        tauto
      have htgt_not_ancs' : tgt ∉ ancs' := by
        simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append] at hnd; tauto
      have hT_W_comm : ∀ u : Fin n → Bool,
          W_inner.eval (ket (Function.update u tgt (!u tgt))) =
            (placeNot tgt).eval (W_inner.eval (ket u)) := by
        intro u
        obtain ⟨y, hy_eval, hy_keep, _⟩ :=
          dirtyLadder_eval_ket (c₁ :: c₂ :: rest) a ancs' hnd' (by simp)
            (by simp at hanc ⊢; omega) u
        obtain ⟨y', hy'_eval, hy'_keep, _⟩ :=
          dirtyLadder_eval_ket (c₁ :: c₂ :: rest) a ancs' hnd' (by simp) (by simp at hanc ⊢; omega)
            (Function.update u tgt (!u tgt))
        rw [hy_eval, hy'_eval, placeNot_eval_ket]
        congr 1
        ext j
        by_cases hjt : j = tgt
        · subst hjt
          rw [hy'_keep j hat.symm htgt_not_ancs', Function.update_self, Function.update_self,
            hy_keep j hat.symm htgt_not_ancs']
        · rw [Function.update_of_ne hjt]
          by_cases hj : j ∈ a :: ancs'
          · exact dirtyLadder_eval_ket_agree_ancs (c₁ :: c₂ :: rest) a ancs'
              hnd' (by simp) (by simp at hanc ⊢; omega) (Function.update u tgt (!u tgt)) u
              (fun k hk ↦ by
                have hkt : k ≠ tgt := by
                  intro h; subst h
                  rcases hk with h1 | h2
                  · exact htgt_not_cs h1
                  · rcases List.mem_cons.mp h2 with h3 | h4
                    · exact hat h3.symm
                    · exact htgt_not_ancs' h4
                exact Function.update_of_ne hkt _ _)
              y' y hy'_eval hy_eval j hj
          · have hja : j ≠ a := fun h ↦ hj (h ▸ List.mem_cons_self)
            have hj' : j ∉ ancs' := fun h ↦ hj (List.mem_cons_of_mem a h)
            rw [hy'_keep j hja hj', Function.update_of_ne hjt, hy_keep j hja hj']
      obtain ⟨y, hy_eval, hy_keep, hy_tgt⟩ :=
        dirtyLadder_eval_ket (c₀ :: c₁ :: c₂ :: rest) tgt (a :: ancs') hnd hlen hanc x
      obtain ⟨z, hz_eval, hz_keep, _⟩ :=
        dirtyLadder_eval_ket (c₁ :: c₂ :: rest) a ancs' hnd' (by simp) (by simp at hanc ⊢; omega) x
      have hy_eq_upd : y = if ∀ c ∈ c₀ :: c₁ :: c₂ :: rest, x c = true then
          Function.update z tgt (!z tgt) else z := by
        have hz_tgt : z tgt = x tgt := hz_keep tgt hat.symm htgt_not_ancs'
        set x₁ := if x c₀ = true ∧ x a = true then Function.update x tgt (!x tgt) else x
        obtain ⟨x₂, hx₂_eval, hx₂_keep, _⟩ :=
          dirtyLadder_eval_ket (c₁ :: c₂ :: rest) a ancs' hnd' (by simp) (by simp at hanc ⊢; omega)
            x₁
        have hy_from_W : (toffoliCircuit c₀ a tgt hc₀a hc₀t hat).eval (ket x₂) = ket y := by
          have hW : W.eval (ket x) = ket y := hy_eval
          simpa [W, dirtyLadder, Circuit.eval_append, toffoliCircuit_eval_ket, x₁,
            hx₂_eval] using hW
        have hy_T : y = if x₂ c₀ = true ∧
          x₂ a = true then Function.update x₂ tgt (!x₂ tgt) else x₂ :=
          ket_injective_aux (hy_from_W.symm.trans (toffoliCircuit_eval_ket _ _ _ _ _ _ x₂))
        have hx₂_eq_z_off : ∀ j ≠ tgt, x₂ j = z j := by
          intro j hjt
          by_cases hj : j ∈ a :: ancs'
          · exact dirtyLadder_eval_ket_agree_ancs (c₁ :: c₂ :: rest) a ancs'
              hnd' (by simp) (by simp at hanc ⊢; omega) x₁ x
              (fun k hk ↦ by
                have hkt : k ≠ tgt := by
                  intro h; subst h
                  rcases hk with h1 | h2
                  · exact htgt_not_cs h1
                  · rcases List.mem_cons.mp h2 with h3 | h4
                    · exact hat h3.symm
                    · exact htgt_not_ancs' h4
                simp only [x₁]; split_ifs <;> simp [Function.update_of_ne hkt])
              x₂ z hx₂_eval hz_eval j hj
          · have hja : j ≠ a := fun h ↦ hj (h ▸ List.mem_cons_self)
            have hj' : j ∉ ancs' := fun h ↦ hj (List.mem_cons_of_mem a h)
            rw [hx₂_keep j hja hj', hz_keep j hja hj']
            simp only [x₁]; split_ifs <;> simp [Function.update_of_ne hjt]
        ext j
        by_cases hjt : j = tgt
        · subst hjt
          rw [hy_tgt]
          split_ifs
          · rw [Function.update_self, hz_tgt]
          · exact hz_tgt.symm
        · have hyj : y j = x₂ j := by rw [hy_T]; split_ifs <;> simp [Function.update_of_ne hjt]
          rw [hyj, hx₂_eq_z_off j hjt]
          split_ifs <;> simp [Function.update_of_ne hjt]
      rw [Circuit.eval_append, hy_eval, hy_eq_upd]
      have hmem_iff : (∀ c ∈ (c₀ :: c₁ :: c₂ :: rest).toFinset, x c = true) ↔
          (∀ c ∈ c₀ :: c₁ :: c₂ :: rest, x c = true) := by simp
      rw [if_congr hmem_iff rfl rfl]
      split_ifs with hall
      · rw [hT_W_comm z, ← hz_eval, dirtyLadder_involutive, placeNot_eval_ket,
          placeOne_not_eval_ket]
      · rw [← hz_eval, dirtyLadder_involutive]
  | [], _ => simp at hlen
  | [_], _ => simp at hlen
  | _ :: _ :: _ :: _, [] => simp at hanc
  | [_, _], _ :: _ => simp at hanc

/-- **Barenco Lemma 7.3:** Elementary `C^m(X)` circuit with ANY control set `ctrls`, target
`tgt ∉ ctrls`, and **1** dirty ancilla `anc ∉ insert tgt ctrls`, using at most
`80 * ctrls.card + 20` elementary gates and restoring `anc` exactly. -/
theorem exists_multiCtrlNot_oneAnc {n : ℕ} (ctrls : Finset (Fin n)) (tgt anc : Fin n)
    (htgt : tgt ∉ ctrls) (hanc : anc ∉ ctrls) (hta : tgt ≠ anc) :
    ∃ C : Circuit n, IsElementaryCircuit C ∧ C.length ≤ 80 * ctrls.card + 20 ∧
      ImplementsMultiCtrl C ctrls tgt Gate.not := by
  by_cases hm0 : ctrls.card = 0
  · rw [Finset.card_eq_zero] at hm0; subst hm0
    exact ⟨[placeOne Gate.not tgt],
      isElementaryCircuit_cons (placeOne_mem_elementary _ _) isElementaryCircuit_nil, by simp,
      placeOne_implementsMultiCtrl Gate.not tgt⟩
  by_cases hm1 : ctrls.card = 1
  · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hm1
    have hct : c ≠ tgt := fun h ↦ htgt (by simp [h])
    exact ⟨[placeCtrl Gate.not c tgt hct],
      isElementaryCircuit_cons (placeCtrl_mem_elementary _ _ _ _) isElementaryCircuit_nil, by simp,
      placeCtrl_implementsMultiCtrl Gate.not c tgt hct⟩
  by_cases hm2 : ctrls.card = 2
  · obtain ⟨c₁, c₂, h12, rfl⟩ := Finset.card_eq_two.mp hm2
    have h1t : c₁ ≠ tgt := fun h ↦ htgt (by simp [h])
    have h2t : c₂ ≠ tgt := fun h ↦ htgt (by simp [h])
    exact ⟨toffoliCircuit c₁ c₂ tgt h12 h1t h2t,
      isElementaryCircuit_twoCtrlCircuit _ _ _ _ _ _ _,
      by rw [toffoliCircuit, length_twoCtrlCircuit, Finset.card_pair h12]; norm_num,
      twoCtrlCircuit_implementsMultiCtrl c₁ c₂ tgt h12 h1t h2t Gate.not⟩
  have hm3 : 3 ≤ ctrls.card := by omega
  let L : List (Fin n) := ctrls.toList
  have hL_nodup : L.Nodup := Finset.nodup_toList ctrls
  have hL_len : L.length = ctrls.card := Finset.length_toList ctrls
  have hL_toFinset : L.toFinset = ctrls := Finset.toList_toFinset ctrls
  let m₁ : ℕ := (ctrls.card + 1) / 2
  let L₁ : List (Fin n) := L.take m₁
  let L₂ : List (Fin n) := L.drop m₁
  have hL_eq : L₁ ++ L₂ = L := List.take_append_drop m₁ L
  have hL₁_len : L₁.length = m₁ := by rw [List.length_take]; omega
  have hL₂_len : L₂.length = ctrls.card - m₁ := by rw [List.length_drop, hL_len]
  have hm₁_ge : 2 ≤ L₁.length := by omega
  have hm₂_ge : 1 ≤ L₂.length := by omega
  let A₁ : List (Fin n) := (tgt :: L₂).take (L₁.length - 2)
  have hA₁_len : A₁.length + 2 = L₁.length := by
    have : L₁.length - 2 ≤ (tgt :: L₂).length := by simp only [List.length_cons]; omega
    rw [List.length_take, Nat.min_eq_left this]; omega
  have hnd_all : (tgt :: anc :: L).Nodup := by
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, hL_nodup⟩
    · simp [hta, L, htgt]
    · simp [L, hanc]
  have hnd₁ : (anc :: L₁ ++ A₁).Nodup := by
    have hsub : (anc :: L₁ ++ A₁).Sublist (anc :: L₁ ++ (tgt :: L₂)) := by
      simpa only [List.cons_append] using
        (List.Sublist.refl (anc :: L₁)).append (List.take_sublist _ _)
    have hperm : (tgt :: anc :: (L₁ ++ L₂)).Perm (anc :: L₁ ++ (tgt :: L₂)) :=
      (List.Perm.swap anc tgt (L₁ ++ L₂)).trans (List.Perm.cons anc List.perm_middle.symm)
    have hnd_big : (anc :: L₁ ++ (tgt :: L₂)).Nodup :=
      hperm.nodup_iff.mp (by rwa [hL_eq])
    exact hnd_big.sublist hsub
  obtain ⟨C₁, hC₁_elem, hC₁_len, hC₁_spec⟩ :=
    exists_multiCtrlNot_manyAnc L₁ anc A₁ hnd₁ hm₁_ge hA₁_len
  -- Ancillas for `(anc :: L₂) → tgt`: take `(m₂ + 1) - 2 = m₂ - 1` elements from `L₁` (`m₁ ≥ m₂`).
  let A₂ : List (Fin n) := L₁.take (L₂.length - 1)
  have hA₂_len : A₂.length + 2 = (anc :: L₂).length := by
    have : L₂.length - 1 ≤ L₁.length := by omega
    rw [List.length_take, Nat.min_eq_left this, List.length_cons]; omega
  have hnd₂ : (tgt :: (anc :: L₂) ++ A₂).Nodup := by
    have hsub : (tgt :: (anc :: L₂) ++ A₂).Sublist (tgt :: anc :: (L₂ ++ L₁)) := by
      simpa only [List.cons_append] using
        List.Sublist.cons_cons tgt (List.Sublist.cons_cons anc
          ((List.Sublist.refl L₂).append (List.take_sublist _ _)))
    have hperm : (tgt :: anc :: (L₁ ++ L₂)).Perm (tgt :: anc :: (L₂ ++ L₁)) :=
      List.Perm.cons tgt (List.Perm.cons anc List.perm_append_comm)
    have hnd_big : (tgt :: anc :: (L₂ ++ L₁)).Nodup :=
      hperm.nodup_iff.mp (by rwa [hL_eq])
    exact hnd_big.sublist hsub
  obtain ⟨C₂, hC₂_elem, hC₂_len, hC₂_spec⟩ :=
    exists_multiCtrlNot_manyAnc (anc :: L₂) tgt A₂ hnd₂ (by simp; omega) hA₂_len
  -- Standard 4-step dirty-ancilla toggle `C₁ ++ C₂ ++ C₁ ++ C₂`!
  refine ⟨C₁ ++ C₂ ++ C₁ ++ C₂,
    isElementaryCircuit_append (isElementaryCircuit_append
      (isElementaryCircuit_append hC₁_elem hC₂_elem) hC₁_elem) hC₂_elem, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons] at hC₁_len hC₂_len ⊢
    omega
  · intro x
    have hC₁_ket : ∀ u : Fin n → Bool,
        C₁.eval (ket u) =
          ket (if ∀ c ∈ L₁, u c = true then Function.update u anc (!u anc) else u) := by
      intro u
      rw [hC₁_spec u]
      have : (∀ c ∈ L₁.toFinset, u c = true) ↔ (∀ c ∈ L₁, u c = true) := by simp
      rw [if_congr this rfl rfl]
      split_ifs
      · exact placeOne_not_eval_ket anc u
      · rfl
    have hC₂_ket : ∀ u : Fin n → Bool,
        C₂.eval (ket u) =
          ket (if u anc = true ∧ ∀ c ∈ L₂, u c = true then
            Function.update u tgt (!u tgt) else u) := by
      intro u
      rw [hC₂_spec u]
      have : (∀ c ∈ (anc :: L₂).toFinset, u c = true) ↔
          (u anc = true ∧ ∀ c ∈ L₂, u c = true) := by simp
      rw [if_congr this rfl rfl]
      split_ifs
      · exact placeOne_not_eval_ket tgt u
      · rfl
    have hL₁_no_anc : anc ∉ L₁ := fun h ↦ hanc (by
      rw [← hL_toFinset, List.mem_toFinset, ← hL_eq]; exact List.mem_append_left L₂ h)
    have hL₁_no_tgt : tgt ∉ L₁ := fun h ↦ htgt (by
      rw [← hL_toFinset, List.mem_toFinset, ← hL_eq]; exact List.mem_append_left L₂ h)
    have hL₂_no_anc : anc ∉ L₂ := fun h ↦ hanc (by
      rw [← hL_toFinset, List.mem_toFinset, ← hL_eq]; exact List.mem_append_right L₁ h)
    have hL₂_no_tgt : tgt ∉ L₂ := fun h ↦ htgt (by
      rw [← hL_toFinset, List.mem_toFinset, ← hL_eq]; exact List.mem_append_right L₁ h)
    have hctrls_iff : (∀ c ∈ ctrls, x c = true) ↔
        ((∀ c ∈ L₁, x c = true) ∧ (∀ c ∈ L₂, x c = true)) := by
      rw [← hL_toFinset]
      simp only [List.mem_toFinset, ← hL_eq, List.mem_append]
      exact ⟨fun h ↦ ⟨fun c hc ↦ h c (Or.inl hc), fun c hc ↦ h c (Or.inr hc)⟩,
        fun ⟨h1, h2⟩ c hc ↦ hc.elim (h1 c) (h2 c)⟩
    rw [if_congr hctrls_iff rfl rfl]
    simp only [Circuit.eval_append]
    by_cases h1 : ∀ c ∈ L₁, x c = true
    · by_cases h2 : ∀ c ∈ L₂, x c = true
      · rw [ite_pos_eq ⟨h1, h2⟩, placeOne_not_eval_ket, hC₁_ket, ite_pos_eq h1]
        have h1_upd_a : ∀ c ∈ L₁, Function.update x anc (!x anc) c = true := fun c hc ↦ by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hc hL₁_no_anc)]; exact h1 c hc
        have h2_upd_a : ∀ c ∈ L₂, Function.update x anc (!x anc) c = true := fun c hc ↦ by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hc hL₂_no_anc)]; exact h2 c hc
        rcases (Bool.eq_false_or_eq_true (x anc)).symm with hxa | hxa
        · have hcond2 : Function.update x anc (!x anc) anc = true ∧
              ∀ c ∈ L₂, Function.update x anc (!x anc) c = true :=
            ⟨by simp [hxa], h2_upd_a⟩
          rw [hC₂_ket, ite_pos_eq hcond2]
          simp only [hxa, Bool.not_false]
          have h1_upd_at : ∀ c ∈ L₁,
              Function.update (Function.update x anc true) tgt (!x tgt) c = true := by
            intro c hc
            rw [Function.update_of_ne (ne_of_mem_of_not_mem hc hL₁_no_tgt),
              Function.update_of_ne (ne_of_mem_of_not_mem hc hL₁_no_anc)]
            exact h1 c hc
          have hxt_eq : Function.update x anc true tgt = x tgt :=
            Function.update_of_ne hta true x
          rw [hxt_eq, hC₁_ket, ite_pos_eq h1_upd_at]
          have hanc_back :
              Function.update (Function.update (Function.update x anc true) tgt (!x tgt))
              anc (!(Function.update (Function.update x anc true) tgt (!x tgt) anc)) =
              Function.update x tgt (!x tgt) := by
            ext j
            by_cases hja : j = anc
            · subst hja
              rw [Function.update_self, Function.update_of_ne hta.symm, Function.update_self,
                Bool.not_true, Function.update_of_ne hta.symm, hxa]
            · rw [Function.update_of_ne hja]
              by_cases hjt : j = tgt
              · subst hjt; simp
              · simp [Function.update_of_ne hjt, Function.update_of_ne hja]
          rw [hanc_back]
          have hcond_last : ¬ (Function.update x tgt (!x tgt) anc = true ∧
              ∀ c ∈ L₂, Function.update x tgt (!x tgt) c = true) := by
            intro h
            have h1' := h.1
            rw [Function.update_of_ne hta.symm, hxa] at h1'
            exact Bool.false_ne_true h1'
          rw [hC₂_ket, ite_neg_eq hcond_last]
        · have hcond2 : ¬ (Function.update x anc (!x anc) anc = true ∧
              ∀ c ∈ L₂, Function.update x anc (!x anc) c = true) := by
            intro h
            have h1' := h.1
            rw [Function.update_self, hxa] at h1'
            exact Bool.false_ne_true h1'
          rw [hC₂_ket, ite_neg_eq hcond2, hC₁_ket, ite_pos_eq h1_upd_a]
          have hx_back : Function.update (Function.update x anc (!x anc)) anc
              (!Function.update x anc (!x anc) anc) = x := by
            ext j
            by_cases hj : j = anc
            · subst hj; simp
            · simp [Function.update_of_ne hj]
          rw [hx_back, hC₂_ket, ite_pos_eq ⟨hxa, h2⟩]
      · rw [ite_neg_eq (fun h ↦ h2 h.2), hC₁_ket, ite_pos_eq h1]
        have h2_upd_a : ¬ (Function.update x anc (!x anc) anc = true ∧
            ∀ c ∈ L₂, Function.update x anc (!x anc) c = true) := by
          intro h; apply h2; intro c hc
          have := h.2 c hc
          rwa [Function.update_of_ne (ne_of_mem_of_not_mem hc hL₂_no_anc)] at this
        have h1_upd_a : ∀ c ∈ L₁, Function.update x anc (!x anc) c = true := fun c hc ↦ by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hc hL₁_no_anc)]; exact h1 c hc
        rw [hC₂_ket, ite_neg_eq h2_upd_a, hC₁_ket, ite_pos_eq h1_upd_a]
        have hx_back : Function.update (Function.update x anc (!x anc)) anc
            (!Function.update x anc (!x anc) anc) = x := by
          ext j
          by_cases hj : j = anc
          · subst hj; simp
          · simp [Function.update_of_ne hj]
        rw [hx_back, hC₂_ket, ite_neg_eq (fun h ↦ h2 h.2)]
    · rw [ite_neg_eq (fun h ↦ h1 h.1), hC₁_ket, ite_neg_eq h1]
      by_cases h2a : x anc = true ∧ ∀ c ∈ L₂, x c = true
      · rw [hC₂_ket, ite_pos_eq h2a]
        have h1_upd_t : ¬ ∀ c ∈ L₁, Function.update x tgt (!x tgt) c = true := by
          intro h; apply h1; intro c hc
          have := h c hc
          rwa [Function.update_of_ne (ne_of_mem_of_not_mem hc hL₁_no_tgt)] at this
        have h2a_upd_t : Function.update x tgt (!x tgt) anc = true ∧
            ∀ c ∈ L₂, Function.update x tgt (!x tgt) c = true :=
          ⟨by rw [Function.update_of_ne hta.symm]; exact h2a.1,
            fun c hc ↦ by
              rw [Function.update_of_ne (ne_of_mem_of_not_mem hc hL₂_no_tgt)]; exact h2a.2 c hc⟩
        rw [hC₁_ket, ite_neg_eq h1_upd_t, hC₂_ket, ite_pos_eq h2a_upd_t]
        congr 1
        ext j
        by_cases hj : j = tgt
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      · rw [hC₂_ket, ite_neg_eq h2a, hC₁_ket, ite_neg_eq h1, hC₂_ket, ite_neg_eq h2a]

/-! ### Zero-ancilla linear-size `C^m(U)` for any `U ∈ SU(2)` -/

/-- **Zero-ancilla linear-size multi-controlled `SU(2)` gate:**
For any control set `ctrls : Finset (Fin n)`, target `tgt ∉ ctrls`, and `U ∈ SU(2)`, there exists
an elementary `n`-qubit circuit (using **zero** ancilla qubits!) implementing `C^{|ctrls|}(U)`
with at most `340 * ctrls.card + 1` elementary gates. -/
theorem exists_multiCtrlSU2 {n : ℕ} (ctrls : Finset (Fin n)) (tgt : Fin n) (htgt : tgt ∉ ctrls)
    (U : Gate 1) (hU : IsSU2 U) :
    ∃ C : Circuit n, IsElementaryCircuit C ∧ C.length ≤ 340 * ctrls.card + 1 ∧
      ImplementsMultiCtrl C ctrls tgt U := by
  by_cases hm0 : ctrls.card = 0
  · rw [Finset.card_eq_zero] at hm0; subst hm0
    exact ⟨[placeOne U tgt],
      isElementaryCircuit_cons (placeOne_mem_elementary _ _) isElementaryCircuit_nil, by simp,
      placeOne_implementsMultiCtrl U tgt⟩
  by_cases hm1 : ctrls.card = 1
  · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hm1
    have hct : c ≠ tgt := fun h ↦ htgt (by simp [h])
    exact ⟨[placeCtrl U c tgt hct],
      isElementaryCircuit_cons (placeCtrl_mem_elementary _ _ _ _) isElementaryCircuit_nil, by simp,
      placeCtrl_implementsMultiCtrl U c tgt hct⟩
  by_cases hm2 : ctrls.card = 2
  · obtain ⟨c₁, c₂, h12, rfl⟩ := Finset.card_eq_two.mp hm2
    have h1t : c₁ ≠ tgt := fun h ↦ htgt (by simp [h])
    have h2t : c₂ ≠ tgt := fun h ↦ htgt (by simp [h])
    exact ⟨twoCtrlCircuit c₁ c₂ tgt h12 h1t h2t U,
      isElementaryCircuit_twoCtrlCircuit _ _ _ _ _ _ _,
      by rw [length_twoCtrlCircuit, Finset.card_pair h12]; norm_num,
      twoCtrlCircuit_implementsMultiCtrl c₁ c₂ tgt h12 h1t h2t U⟩
  -- General case `ctrls.card ≥ 3`: split off one control `c₀ ∈ ctrls`, write `U = V²` (`V ∈
  -- SU(2)`),
  -- and combine Sleator–Weinfurter with `A X B X C = V` using `tgt` and `c₀` as each other's
  -- single dirty ancilla!
  have hm3 : 3 ≤ ctrls.card := by omega
  obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by omega : 0 < ctrls.card)
  let C' : Finset (Fin n) := ctrls.erase c₀
  have hC'_card : C'.card + 1 = ctrls.card := Finset.card_erase_add_one hc₀
  have hc₀_ne_tgt : c₀ ≠ tgt := fun h ↦ htgt (h ▸ hc₀)
  have htgt_C' : tgt ∉ C' := fun h ↦ htgt (Finset.mem_of_mem_erase h)
  have hc₀_C' : c₀ ∉ C' := Finset.notMem_erase c₀ ctrls
  obtain ⟨V, hV_su2, hV_sq⟩ := exists_sq_eq_of_isSU2 U hU
  obtain ⟨A, B, Cg, hABC, hAXBXC⟩ := exists_abc_decomp_of_isSU2 V hV_su2
  obtain ⟨X_c₀, hXc₀_elem, hXc₀_len, hXc₀_spec⟩ :=
    exists_multiCtrlNot_oneAnc C' c₀ tgt hc₀_C' htgt_C' hc₀_ne_tgt
  obtain ⟨X_tgt, hXtgt_elem, hXtgt_len, hXtgt_spec⟩ :=
    exists_multiCtrlNot_oneAnc C' tgt c₀ htgt_C' hc₀_C' hc₀_ne_tgt.symm
  let CV : Circuit n :=
    [placeOne Cg tgt] ++ X_tgt ++ [placeOne B tgt] ++ X_tgt ++ [placeOne A tgt]
  let total : Circuit n :=
    [placeCtrl V c₀ tgt hc₀_ne_tgt] ++ X_c₀ ++ [placeCtrl (star V) c₀ tgt hc₀_ne_tgt] ++
      X_c₀ ++ CV
  have hCV_elem : IsElementaryCircuit CV :=
    isElementaryCircuit_append (isElementaryCircuit_append (isElementaryCircuit_append
      (isElementaryCircuit_append
        (isElementaryCircuit_cons (placeOne_mem_elementary _ _) isElementaryCircuit_nil)
        hXtgt_elem)
      (isElementaryCircuit_cons (placeOne_mem_elementary _ _) isElementaryCircuit_nil))
      hXtgt_elem)
      (isElementaryCircuit_cons (placeOne_mem_elementary _ _) isElementaryCircuit_nil)
  have htot_elem : IsElementaryCircuit total :=
    isElementaryCircuit_append (isElementaryCircuit_append (isElementaryCircuit_append
      (isElementaryCircuit_append
        (isElementaryCircuit_cons (placeCtrl_mem_elementary _ _ _ _) isElementaryCircuit_nil)
        hXc₀_elem)
      (isElementaryCircuit_cons (placeCtrl_mem_elementary _ _ _ _) isElementaryCircuit_nil))
      hXc₀_elem) hCV_elem
  have htot_len : total.length ≤ 340 * ctrls.card + 1 := by
    simp only [total, CV, List.length_append, List.length_cons, List.length_nil]
    omega
  -- Helper: `X_tgt` commutes with `placeOne W tgt` appropriately:
  have hXtgt_placeOne : ∀ (W : Gate 1) (x : Fin n → Bool),
      X_tgt.eval ((placeOne W tgt).eval (ket x)) =
        if ∀ c ∈ C', x c = true then (placeOne (Gate.not * W) tgt).eval (ket x)
        else (placeOne W tgt).eval (ket x) := by
    intro W x
    rw [placeOne_eval_ket, map_sum]
    split_ifs with hC'
    · rw [← placeOne_eval_placeOne, placeOne_eval_ket, map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_smul, map_smul, hXtgt_spec]
      have hC'_upd : ∀ c ∈ C', Function.update x tgt b c = true :=
        fun c hc ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem hc htgt_C')]; exact hC' c hc
      rw [ite_pos_eq hC'_upd]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_smul, hXtgt_spec]
      have hC'_upd : ¬ ∀ c ∈ C', Function.update x tgt b c = true := by
        intro h; apply hC'; intro c hc
        have := h c hc
        rwa [Function.update_of_ne (ne_of_mem_of_not_mem hc htgt_C')] at this
      rw [ite_neg_eq hC'_upd]
  -- Helper: `X_c₀` commutes with `placeOne W tgt`!
  have hXc₀_placeOne : ∀ (W : Gate 1) (x : Fin n → Bool),
      X_c₀.eval ((placeOne W tgt).eval (ket x)) =
        (placeOne W tgt).eval (X_c₀.eval (ket x)) := by
    intro W x
    rw [placeOne_eval_ket, map_sum, hXc₀_spec x]
    split_ifs with hC'
    · rw [placeOne_not_eval_ket, placeOne_eval_ket]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_smul, hXc₀_spec]
      have hC'_upd : ∀ c ∈ C', Function.update x tgt b c = true :=
        fun c hc ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem hc htgt_C')]; exact hC' c hc
      rw [ite_pos_eq hC'_upd, placeOne_not_eval_ket, Function.update_of_ne hc₀_ne_tgt,
        Function.update_of_ne hc₀_ne_tgt.symm, Function.update_comm hc₀_ne_tgt.symm]
    · rw [placeOne_eval_ket]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_smul, hXc₀_spec]
      have hC'_upd : ¬ ∀ c ∈ C', Function.update x tgt b c = true := by
        intro h; apply hC'; intro c hc
        have := h c hc
        rwa [Function.update_of_ne (ne_of_mem_of_not_mem hc htgt_C')] at this
      rw [ite_neg_eq hC'_upd]
  -- Correctness of `CV`: implements `C^{|C'|}(V)` on target `tgt`!
  have hCV_eval : ∀ (W : Gate 1) (x : Fin n → Bool),
      CV.eval ((placeOne W tgt).eval (ket x)) =
        if ∀ c ∈ C', x c = true then (placeOne (V * W) tgt).eval (ket x)
        else (placeOne W tgt).eval (ket x) := by
    intro W x
    simp only [CV, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
    rw [placeOne_eval_placeOne, hXtgt_placeOne]
    split_ifs with hC'
    · rw [placeOne_eval_placeOne, hXtgt_placeOne, ite_pos_eq hC', placeOne_eval_placeOne]
      have heq : A * (Gate.not * (B * (Gate.not * (Cg * W)))) = V * W := by
        rw [← hAXBXC]; simp only [mul_assoc]
      rw [heq]
    · rw [placeOne_eval_placeOne, hXtgt_placeOne, ite_neg_eq hC', placeOne_eval_placeOne]
      have heq : A * (B * (Cg * W)) = W := by
        calc A * (B * (Cg * W)) = (A * B * Cg) * W := by simp only [mul_assoc]
          _ = W := by rw [hABC, one_mul]
      rw [heq]
  refine ⟨total, htot_elem, htot_len, fun x ↦ ?_⟩
  have hctrls_iff : (∀ c ∈ ctrls, x c = true) ↔ (x c₀ = true ∧ ∀ c ∈ C', x c = true) := by
    constructor
    · intro h; exact ⟨h c₀ hc₀, fun c hc ↦ h c (Finset.mem_of_mem_erase hc)⟩
    · rintro ⟨h0, h'⟩ c hc
      by_cases hcc₀ : c = c₀
      · exact hcc₀ ▸ h0
      · exact h' c (Finset.mem_erase.mpr ⟨hcc₀, hc⟩)
  rw [if_congr hctrls_iff rfl rfl]
  simp only [total, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
  have hVstar : star V * V = 1 := Subtype.ext (Unitary.star_mul_self_of_mem V.2)
  have hVstar' : V * star V = 1 := Subtype.ext (Unitary.mul_star_self_of_mem V.2)
  by_cases hC' : ∀ c ∈ C', x c = true
  · cases hx0 : x c₀
    · rw [placeCtrl_eval_ket, ite_neg_eq (by simp [hx0]), hXc₀_spec x, ite_pos_eq hC',
        placeOne_not_eval_ket, hx0, Bool.not_false,
        placeCtrl_eval_ket, Function.update_self, ite_pos_eq rfl,
        hXc₀_placeOne (star V) (Function.update x c₀ true), hXc₀_spec]
      have hC'_upd : ∀ c ∈ C', Function.update x c₀ true c = true :=
        fun c hc ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem hc hc₀_C')]; exact hC' c hc
      rw [ite_pos_eq hC'_upd, placeOne_not_eval_ket, Function.update_idem, Function.update_self,
        Bool.not_true,
        show Function.update x c₀ false = x by ext j; by_cases hj : j = c₀ <;> simp [hj, hx0],
        hCV_eval (star V) x, ite_pos_eq hC', hVstar', placeOne_one_eval]
      simp
    · rw [placeCtrl_eval_ket, ite_pos_eq hx0,
        hXc₀_placeOne V x, hXc₀_spec x, ite_pos_eq hC', placeOne_not_eval_ket, hx0, Bool.not_true,
        placeCtrl_eval_placeOne_same_tgt V (star V) c₀ tgt hc₀_ne_tgt _,
        Function.update_self, ite_neg_eq (by decide),
        hXc₀_placeOne V (Function.update x c₀ false), hXc₀_spec]
      have hC'_upd : ∀ c ∈ C', Function.update x c₀ false c = true :=
        fun c hc ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem hc hc₀_C')]; exact hC' c hc
      rw [ite_pos_eq hC'_upd, placeOne_not_eval_ket, Function.update_idem, Function.update_self,
        Bool.not_false,
        show Function.update x c₀ true = x by ext j; by_cases hj : j = c₀ <;> simp [hj, hx0],
        hCV_eval V x, ite_pos_eq hC', hV_sq, ite_pos_eq ⟨rfl, hC'⟩]
  · cases hx0 : x c₀
    · rw [placeCtrl_eval_ket, ite_neg_eq (by simp [hx0]), hXc₀_spec x, ite_neg_eq hC',
        placeCtrl_eval_ket, ite_neg_eq (by simp [hx0]), hXc₀_spec x, ite_neg_eq hC',
        ← placeOne_one_eval tgt (ket x), hCV_eval 1 x, ite_neg_eq hC', placeOne_one_eval]
      simp
    · rw [placeCtrl_eval_ket, ite_pos_eq hx0,
        hXc₀_placeOne V x, hXc₀_spec x, ite_neg_eq hC',
        placeCtrl_eval_placeOne_same_tgt V (star V) c₀ tgt hc₀_ne_tgt x, ite_pos_eq hx0,
        hVstar, placeOne_one_eval, hXc₀_spec x, ite_neg_eq hC',
        ← placeOne_one_eval tgt (ket x), hCV_eval 1 x, ite_neg_eq hC', placeOne_one_eval,
        ite_neg_eq (fun h ↦ hC' h.2)]

/-- Flip a finite set `s` of qubits with Pauli-`X` gates. -/
noncomputable def flipBitsCircuit {n : ℕ} (s : List (Fin n)) : Circuit n :=
  s.map placeNot

theorem isElementaryCircuit_flipBitsCircuit {n : ℕ} (s : List (Fin n)) :
    IsElementaryCircuit (flipBitsCircuit s) := by
  induction s with
  | nil => exact isElementaryCircuit_nil
  | cons i s ih => exact isElementaryCircuit_cons (placeNot_mem_elementary i) ih

@[simp]
theorem length_flipBitsCircuit {n : ℕ} (s : List (Fin n)) :
    (flipBitsCircuit s).length = s.length :=
  List.length_map _

theorem flipBitsCircuit_eval_ket {n : ℕ} (s : List (Fin n)) (hs : s.Nodup) (x : Fin n → Bool) :
    (flipBitsCircuit s).eval (ket x) =
      ket (fun j ↦ if j ∈ s then !x j else x j) := by
  induction s generalizing x with
  | nil => simp [flipBitsCircuit]
  | cons i s ih =>
    rw [List.nodup_cons] at hs
    change Circuit.eval (placeNot i :: flipBitsCircuit s) (ket x) = _
    rw [Circuit.eval_cons, placeNot_eval_ket, ih hs.2 (Function.update x i (!x i))]
    congr 1
    ext j
    by_cases hji : j = i
    · subst hji; simp [hs.1]
    · simp [hji]

/-- **Zero-ancilla linear-size pattern-controlled `SU(2)` gate:**
Applies `U ∈ SU(2)` to target `tgt ∉ ctrls` iff `∀ c ∈ ctrls, x c = pat c`, using at most
`342 * ctrls.card + 1` elementary gates and zero ancilla qubits. -/
theorem exists_multiCtrlSU2_pattern {n : ℕ} (ctrls : Finset (Fin n)) (pat : Fin n → Bool)
    (tgt : Fin n) (htgt : tgt ∉ ctrls) (U : Gate 1) (hU : IsSU2 U) :
    ∃ C : Circuit n, IsElementaryCircuit C ∧ C.length ≤ 342 * ctrls.card + 1 ∧
      ∀ x : Fin n → Bool,
        C.eval (ket x) =
          if ∀ c ∈ ctrls, x c = pat c then (placeOne U tgt).eval (ket x) else ket x := by
  let flips : List (Fin n) := (ctrls.filter fun c ↦ pat c = false).toList
  have hflips_nodup : flips.Nodup := Finset.nodup_toList _
  have hflips_len : flips.length ≤ ctrls.card := by
    rw [Finset.length_toList]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hflips_no_tgt : tgt ∉ flips := by
    simp only [flips, Finset.mem_toList, Finset.mem_filter]
    intro h; exact htgt h.1
  obtain ⟨M, hM_elem, hM_len, hM_spec⟩ := exists_multiCtrlSU2 ctrls tgt htgt U hU
  let F := flipBitsCircuit flips
  have hF_elem : IsElementaryCircuit F := isElementaryCircuit_flipBitsCircuit flips
  refine ⟨F ++ M ++ F,
    isElementaryCircuit_append (isElementaryCircuit_append hF_elem hM_elem) hF_elem, ?_, ?_⟩
  · simp only [List.length_append, F, length_flipBitsCircuit]
    omega
  · intro x
    let fx : Fin n → Bool := fun j ↦ if j ∈ flips then !x j else x j
    have hfx_inv : (fun j ↦ if j ∈ flips then !fx j else fx j) = x := by
      ext j; simp only [fx]; split_ifs <;> simp
    have hfx_cond : (∀ c ∈ ctrls, fx c = true) ↔ (∀ c ∈ ctrls, x c = pat c) := by
      refine forall₂_congr_aux ctrls fun c hc ↦ ?_
      simp only [fx, flips, Finset.mem_toList, Finset.mem_filter, hc, true_and]
      cases pat c <;> cases x c <;> simp
    simp only [Circuit.eval_append, F, flipBitsCircuit_eval_ket flips hflips_nodup]
    change (flipBitsCircuit flips).eval (M.eval (ket fx)) = _
    rw [hM_spec fx, if_congr hfx_cond rfl rfl]
    split_ifs with hpat
    · rw [placeOne_eval_ket, map_sum, placeOne_eval_ket]
      have hfx_tgt : fx tgt = x tgt := by simp [fx, hflips_no_tgt]
      rw [hfx_tgt]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_smul, flipBitsCircuit_eval_ket flips hflips_nodup]
      congr 2
      ext j
      by_cases hjt : j = tgt
      · subst hjt; simp [hflips_no_tgt]
      · simp only [Function.update_of_ne hjt]
        exact congrFun hfx_inv j
    · rw [flipBitsCircuit_eval_ket flips hflips_nodup, hfx_inv]
where
  forall₂_congr_aux (s : Finset (Fin n)) {p q : Fin n → Prop} (h : ∀ c ∈ s, p c ↔ q c) :
      (∀ c ∈ s, p c) ↔ (∀ c ∈ s, q c) :=
    ⟨fun hp c hc ↦ (h c hc).mp (hp c hc), fun hq c hc ↦ (h c hc).mpr (hq c hc)⟩

end MultiControlledDecomp

end Papers.arxiv_2408_10553
