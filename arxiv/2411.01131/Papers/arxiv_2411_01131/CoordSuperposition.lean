module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Guseynov, Nana Liu, "Efficient
   explicit circuit for quantum state preparation of piecewise continuous functions",
   arXiv:2411.01131, https://arxiv.org/abs/2411.01131, DOI: https://doi.org/10.1103/plc3-2jyx.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01131.WalshAnsatz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Controlled Coordinate-Superposition Unitary `U_C^x` and `U_x` (Definition 5)

Formalizes the coordinate-superposition unitary `U_x` (Definition 5, `main.tex:470-474`) and
a direct zero-clean-ancilla controlled realization `U_C^x` borrowing `n - 2` dirty ancillas:

- `ctrlFbnDirtyCircuit`: `0`-controlled finite binary norm Ansatz (`32n² + 80 - 94n` 1q,
  `24n² + 62 - 72n` CNOTs, `n - 2` dirty ancillas, `0` clean ancillas).
- `ctrlHadamardLayerCircuit`: controlled Hadamard-Walsh layer (`4n` 1q, `2n` CNOTs, `0` ancillas).
- `ctrlCoordSuperpositionCircuit`: direct `0`-controlled `U_C^x` (`32n² + 80 - 90n` 1q,
  `24n² + 62 - 70n` CNOTs, `0` clean ancillas).
- `coordSuperpositionUnitary_exists`: clean-ancilla Definition 5 realization (`8n² + 15 - 21n` 1q,
  `≤ 6n² + 10 - 6n` CNOTs, `n - 2` strict pure ancillas).
-/

public section

namespace Papers.arxiv_2411_01131

open Cslib.Quantum Matrix Finset Complex

/-! ### Helper Embeddings -/

private def csPrefixEmb {N n : ℕ} (reg : Fin n ↪ Fin N) (k : ℕ) (hk : k ≤ n) :
    Fin k ↪ Fin N where
  toFun i := reg ⟨i.1, by omega⟩
  inj' _ _ h := Fin.ext (by
    have hv := congrArg Fin.val (reg.injective h); dsimp only at hv; exact hv)

@[simp]
private theorem csPrefixEmb_apply {N n : ℕ} (reg : Fin n ↪ Fin N) (k : ℕ) (hk : k ≤ n)
    (i : Fin k) : csPrefixEmb reg k hk i = reg ⟨i.1, by omega⟩ := rfl

private def csCtrlPrefixEmb {N n : ℕ} (ctrl : Fin N) (reg : Fin n ↪ Fin N)
    (hc : ∀ i, reg i ≠ ctrl) (k : ℕ) (hk : k ≤ n) : Fin (k + 1) ↪ Fin N where
  toFun i := if h0 : i.1 = 0 then ctrl else reg ⟨i.1 - 1, by have := i.2; omega⟩
  inj' i j h := by
    have hi2 := i.2; have hj2 := j.2
    dsimp only at h
    split_ifs at h with hi hj
    · exact Fin.ext (by omega)
    · exact absurd h.symm (hc _)
    · exact absurd h (hc _)
    · have hv := congrArg Fin.val (reg.injective h); dsimp only at hv; exact Fin.ext (by omega)

@[simp]
private theorem csCtrlPrefixEmb_apply {N n : ℕ} (ctrl : Fin N) (reg : Fin n ↪ Fin N)
    (hc : ∀ i, reg i ≠ ctrl) (k : ℕ) (hk : k ≤ n) (i : Fin (k + 1)) :
    csCtrlPrefixEmb ctrl reg hc k hk i =
      if h0 : i.1 = 0 then ctrl else reg ⟨i.1 - 1, by have := i.2; omega⟩ := rfl

private def csShiftEmb {N m : ℕ} (offset : ℕ) (h : offset + m ≤ N) : Fin m ↪ Fin N where
  toFun i := ⟨offset + i.1, by omega⟩
  inj' _ _ hij := Fin.ext (by have hv := congrArg Fin.val hij; dsimp only at hv; omega)

@[simp]
private theorem csShiftEmb_apply {N m : ℕ} (offset : ℕ) (h : offset + m ≤ N) (i : Fin m) :
    csShiftEmb offset h i = ⟨offset + i.1, by omega⟩ := rfl

private theorem csCtrlPrefix_ne_reg {N n : ℕ} {ctrl : Fin N} {reg : Fin n ↪ Fin N}
    (hc : ∀ i, reg i ≠ ctrl) (k : Fin n) :
    ∀ i : Fin (k.1 + 1), csCtrlPrefixEmb ctrl reg hc k.1 (by omega) i ≠ reg k := by
  intro i h
  rw [csCtrlPrefixEmb_apply] at h
  split_ifs at h with hi0
  · exact hc k h.symm
  · have hv := congrArg Fin.val (reg.injective h); dsimp only at hv; have := i.2; omega

private theorem csCtrlPrefix_ne_dirty {N n m : ℕ} {ctrl : Fin N} {reg : Fin n ↪ Fin N}
    {dirty : Fin m ↪ Fin N} (hc : ∀ i, reg i ≠ ctrl) (hd : ∀ i j, reg i ≠ dirty j)
    (hcd : ∀ j, dirty j ≠ ctrl) (k : ℕ) (hk : k ≤ n) (r : ℕ) (hr : r ≤ m) :
    ∀ i j, csCtrlPrefixEmb ctrl reg hc k hk i ≠ csPrefixEmb dirty r hr j := by
  intro i j h
  rw [csCtrlPrefixEmb_apply, csPrefixEmb_apply] at h
  split_ifs at h with hi0
  · exact hcd ⟨j.1, by omega⟩ h.symm
  · exact hd ⟨i.1 - 1, by have := i.2; omega⟩ ⟨j.1, by omega⟩ h

private theorem csDirty_ne_reg {N n m : ℕ} {reg : Fin n ↪ Fin N} {dirty : Fin m ↪ Fin N}
    (hd : ∀ i j, reg i ≠ dirty j) (k : Fin n) (r : ℕ) (hr : r ≤ m) :
    ∀ j : Fin r, csPrefixEmb dirty r hr j ≠ reg k :=
  fun j h ↦ hd k ⟨j.1, by omega⟩ h.symm

/-! ### Direct Dirty-Ancilla Controlled `A_ψ` (`0` clean ancillas) -/

private theorem eval_rotY_sandwich_ket {N : ℕ} (θ : ℝ) (t : Fin N) (flip : Circuit N)
    (cond : (Fin N → Bool) → Bool)
    (hflip : ∀ x : Fin N → Bool,
      Circuit.eval flip (ket x) = ket (Function.update x t (x t ^^ cond x)))
    (hind : ∀ (x : Fin N → Bool) (b : Bool), cond (Function.update x t b) = cond x)
    (x : Fin N → Bool) :
    Circuit.eval
      ([placeOne (rotY (θ / 2)) t] ++ flip ++ [placeOne (rotY (-(θ / 2))) t] ++ flip)
      (ket x) =
    if cond x = true then (placeOne (rotY θ) t).eval (ket x) else ket x := by
  have hhalf : θ / 2 / 2 = θ / 4 := by ring
  have hneg : -(θ / 2) / 2 = -(θ / 4) := by ring
  rw [Circuit.eval_append, Circuit.eval_append, Circuit.eval_append]
  simp only [Circuit.eval_cons, Circuit.eval_nil]
  rw [eval_placeRotY_ket, map_add, map_smul, map_smul, hflip, hflip]
  simp only [Function.update_self, Function.update_idem, hind, Bool.false_xor, Bool.true_xor]
  by_cases hc : cond x = true
  · rw [hc, ite_eq_left rfl]
    simp only [Bool.not_true, map_add, map_smul, eval_placeRotY_ket,
      Function.update_self, Function.update_idem, hflip, hind, hc, Bool.false_xor, Bool.true_xor,
      Bool.false_eq_true, ↓reduceIte, hhalf, hneg, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg, neg_neg]
    have hcos_dbl : Real.cos (θ / 2) = Real.cos (θ / 4) * Real.cos (θ / 4) -
        Real.sin (θ / 4) * Real.sin (θ / 4) := by
      have := Real.cos_add (θ / 4) (θ / 4)
      rwa [show θ / 4 + θ / 4 = θ / 2 by ring] at this
    have hsin_dbl : Real.sin (θ / 2) = Real.sin (θ / 4) * Real.cos (θ / 4) +
        Real.cos (θ / 4) * Real.sin (θ / 4) := by
      have := Real.sin_add (θ / 4) (θ / 4)
      rwa [show θ / 4 + θ / 4 = θ / 2 by ring] at this
    cases hx : x t <;> (
      ext z
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Bool.false_eq_true, ↓reduceIte, hcos_dbl, hsin_dbl]
      push_cast; ring)
  · have hcf : cond x = false := Bool.eq_false_iff.mpr hc
    rw [hcf, ite_eq_right Bool.false_ne_true]
    simp only [Bool.not_false, map_add, map_smul, eval_placeRotY_ket,
      Function.update_self, Function.update_idem, hflip, hind, hcf, Bool.false_xor, Bool.true_xor,
      Bool.false_eq_true, ↓reduceIte, hhalf, hneg, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg, neg_neg]
    have hpyth : (Real.cos (θ / 4) : ℂ) ^ 2 + (Real.sin (θ / 4) : ℂ) ^ 2 = 1 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
        Real.cos_sq_add_sin_sq]; norm_num
    cases hx : x t
    · have hupd : Function.update x t false = x := Function.update_eq_self_iff.mpr hx.symm
      rw [hupd]
      ext z
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Bool.false_eq_true, ↓reduceIte]
      linear_combination (ket x).ofLp z * hpyth
    · have hupd : Function.update x t true = x := Function.update_eq_self_iff.mpr hx.symm
      rw [hupd]
      ext z
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        ↓reduceIte]
      linear_combination (ket x).ofLp z * hpyth

private theorem reg0_ne_regk {N n : ℕ} (hn : 2 ≤ n) (reg : Fin n ↪ Fin N)
    {k : Fin n} (hk : k.1 = 1) : reg ⟨0, by omega⟩ ≠ reg k := fun h ↦ by
  have hv := congrArg Fin.val (reg.injective h); dsimp only at hv; omega

private noncomputable def ctrlFbnDirtyStep {N n : ℕ} (hn : 2 ≤ n) (θ : Fin n → ℝ)
    (ctrl : Fin N) (reg : Fin n ↪ Fin N) (dirty : Fin (n - 2) ↪ Fin N)
    (hc : ∀ i, reg i ≠ ctrl) (hd : ∀ i j, reg i ≠ dirty j) (hcd : ∀ j, dirty j ≠ ctrl)
    (k : Fin n) : Circuit N :=
  if h0 : k.1 = 0 then
    ctrlRotYCircuit false (θ k) ctrl (reg k) (hc k).symm
  else if h1 : k.1 = 1 then
    let flip := genToffoliCircuit false false false ctrl (reg ⟨0, by omega⟩) (reg k)
      (hc ⟨0, by omega⟩).symm (hc k).symm (reg0_ne_regk hn reg h1)
    [placeOne (rotY (θ k / 2)) (reg k)] ++ flip ++ [placeOne (rotY (-(θ k / 2))) (reg k)] ++ flip
  else
    let ctrls := csCtrlPrefixEmb ctrl reg hc k.1 (by have := k.2; omega)
    let dirtyK := csPrefixEmb dirty (k.1 + 1 - 2) (by have := k.2; omega)
    let flip := multiControlNotDirty (by omega : 3 ≤ k.1 + 1) (fun _ ↦ false)
      ctrls (reg k) dirtyK (csCtrlPrefix_ne_reg hc k)
      (csCtrlPrefix_ne_dirty hc hd hcd _ _ _ _) (csDirty_ne_reg hd k _ _)
    [placeOne (rotY (θ k / 2)) (reg k)] ++ flip ++ [placeOne (rotY (-(θ k / 2))) (reg k)] ++ flip

/-- Direct dirty-ancilla `0`-controlled `A_ψ` (`C^0_{A_ψ}`) on `n ≥ 2` qubits:
uses `32n² + 80 - 94n` single-qubit gates, `24n² + 62 - 72n` CNOTs, `n - 2` dirty ancillas
(restored identically for ANY arbitrary dirty state), and ZERO clean workspace ancillas. -/
noncomputable def ctrlFbnDirtyCircuit {N n : ℕ} (hn : 2 ≤ n) (θ : Fin n → ℝ)
    (ctrl : Fin N) (reg : Fin n ↪ Fin N) (dirty : Fin (n - 2) ↪ Fin N)
    (hc : ∀ i, reg i ≠ ctrl) (hd : ∀ i j, reg i ≠ dirty j) (hcd : ∀ j, dirty j ≠ ctrl) :
    Circuit N :=
  (List.finRange n).flatMap (ctrlFbnDirtyStep hn θ ctrl reg dirty hc hd hcd)

private theorem isOver_elementary_ctrlFbnDirtyStep {N n : ℕ} (hn : 2 ≤ n) (θ : Fin n → ℝ)
    (ctrl : Fin N) (reg : Fin n ↪ Fin N) (dirty : Fin (n - 2) ↪ Fin N)
    (hc : ∀ i, reg i ≠ ctrl) (hd : ∀ i j, reg i ≠ dirty j) (hcd : ∀ j, dirty j ≠ ctrl)
    (k : Fin n) :
    (ctrlFbnDirtyStep hn θ ctrl reg dirty hc hd hcd k).IsOver elementaryGateSet := by
  unfold ctrlFbnDirtyStep
  have h1 : Circuit.IsOver elementaryGateSet [placeOne (rotY (θ k / 2)) (reg k)] := by
    intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact placeOne_mem_elementary _ _
  have h2 : Circuit.IsOver elementaryGateSet [placeOne (rotY (-(θ k / 2))) (reg k)] := by
    intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact placeOne_mem_elementary _ _
  by_cases h0 : k.1 = 0
  · rw [dite_eq_left h0]; exact isOver_elementary_ctrlRotYCircuit _ _ _ _ _
  · rw [dite_eq_right h0]
    by_cases h1k : k.1 = 1
    · rw [dite_eq_left h1k]
      have hf := isOver_elementary_genToffoliCircuit false false false ctrl (reg ⟨0, by omega⟩)
        (reg k) (hc ⟨0, by omega⟩).symm (hc k).symm (reg0_ne_regk hn reg h1k)
      exact isOver_append (isOver_append (isOver_append h1 hf) h2) hf
    · rw [dite_eq_right h1k]
      have hf := isOver_elementary_multiControlNotDirty (by omega : 3 ≤ k.1 + 1) (fun _ ↦ false)
        (csCtrlPrefixEmb ctrl reg hc k.1 (by have := k.2; omega)) (reg k)
        (csPrefixEmb dirty (k.1 + 1 - 2) (by have := k.2; omega))
        (csCtrlPrefix_ne_reg hc k) (csCtrlPrefix_ne_dirty hc hd hcd _ _ _ _)
        (csDirty_ne_reg hd k _ _)
      exact isOver_append (isOver_append (isOver_append h1 hf) h2) hf

theorem isOver_elementary_ctrlFbnDirtyCircuit {N n : ℕ} (hn : 2 ≤ n) (θ : Fin n → ℝ)
    (ctrl : Fin N) (reg : Fin n ↪ Fin N) (dirty : Fin (n - 2) ↪ Fin N)
    (hc : ∀ i, reg i ≠ ctrl) (hd : ∀ i j, reg i ≠ dirty j) (hcd : ∀ j, dirty j ≠ ctrl) :
    (ctrlFbnDirtyCircuit hn θ ctrl reg dirty hc hd hcd).IsOver elementaryGateSet := by
  unfold ctrlFbnDirtyCircuit
  intro g hg; rw [List.mem_flatMap] at hg
  rcases hg with ⟨k, _, hgk⟩
  exact isOver_elementary_ctrlFbnDirtyStep hn θ ctrl reg dirty hc hd hcd k g hgk

private theorem oneQubitCount_ctrlFbnDirtyStep {N n : ℕ} (hn : 2 ≤ n) (θ : Fin n → ℝ)
    (ctrl : Fin N) (reg : Fin n ↪ Fin N) (dirty : Fin (n - 2) ↪ Fin N)
    (hc : ∀ i, reg i ≠ ctrl) (hd : ∀ i j, reg i ≠ dirty j) (hcd : ∀ j, dirty j ≠ ctrl)
    (k : Fin n) :
    oneQubitCount (ctrlFbnDirtyStep hn θ ctrl reg dirty hc hd hcd k) =
      if k.1 = 0 then 2 else if k.1 = 1 then 18 else 64 * k.1 - 62 := by
  unfold ctrlFbnDirtyStep
  by_cases h0 : k.1 = 0
  · rw [dite_eq_left h0, ite_eq_left h0]; exact oneQubitCount_ctrlRotYCircuit _ _ _ _ _
  · rw [dite_eq_right h0, ite_eq_right h0]
    by_cases h1 : k.1 = 1
    · rw [dite_eq_left h1, ite_eq_left h1]
      simp [oneQubitCount_append, oneQubitCount_genToffoliCircuit]
    · rw [dite_eq_right h1, ite_eq_right h1]
      simp only [oneQubitCount_append, oneQubitCount_multiControlNotDirty, oneQubitCount_cons,
        oneQubitCount_nil, placeOne_arity, ↓reduceIte]
      omega

private theorem cnotCount_ctrlFbnDirtyStep {N n : ℕ} (hn : 2 ≤ n) (θ : Fin n → ℝ)
    (ctrl : Fin N) (reg : Fin n ↪ Fin N) (dirty : Fin (n - 2) ↪ Fin N)
    (hc : ∀ i, reg i ≠ ctrl) (hd : ∀ i j, reg i ≠ dirty j) (hcd : ∀ j, dirty j ≠ ctrl)
    (k : Fin n) :
    cnotCount (ctrlFbnDirtyStep hn θ ctrl reg dirty hc hd hcd k) =
      if k.1 = 0 then 2 else if k.1 = 1 then 12 else 48 * k.1 - 48 := by
  unfold ctrlFbnDirtyStep
  by_cases h0 : k.1 = 0
  · rw [dite_eq_left h0, ite_eq_left h0]; exact cnotCount_ctrlRotYCircuit _ _ _ _ _
  · rw [dite_eq_right h0, ite_eq_right h0]
    by_cases h1 : k.1 = 1
    · rw [dite_eq_left h1, ite_eq_left h1]
      simp [cnotCount_append, cnotCount_genToffoliCircuit]
    · rw [dite_eq_right h1, ite_eq_right h1]
      simp only [cnotCount_append, cnotCount_multiControlNotDirty, cnotCount_cons,
        cnotCount_nil, placeOne_arity, OfNat.one_ne_ofNat, ↓reduceIte]
      omega

theorem oneQubitCount_ctrlFbnDirtyCircuit {N n : ℕ} (hn : 2 ≤ n) (θ : Fin n → ℝ)
    (ctrl : Fin N) (reg : Fin n ↪ Fin N) (dirty : Fin (n - 2) ↪ Fin N)
    (hc : ∀ i, reg i ≠ ctrl) (hd : ∀ i j, reg i ≠ dirty j) (hcd : ∀ j, dirty j ≠ ctrl) :
    oneQubitCount (ctrlFbnDirtyCircuit hn θ ctrl reg dirty hc hd hcd) =
      32 * n ^ 2 + 80 - 94 * n := by
  unfold ctrlFbnDirtyCircuit
  rw [oneQubitCount_flatMap, list_sum_finRange]
  simp_rw [oneQubitCount_ctrlFbnDirtyStep]
  have hsum : ∀ m : ℕ, 2 ≤ m →
      (∑ k : Fin m, if k.1 = 0 then 2 else if k.1 = 1 then 18 else 64 * k.1 - 62) =
        32 * m ^ 2 + 80 - 94 * m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hm with h2 | hgt
      · have hm1 : m = 1 := by omega
        subst hm1; decide
      · rw [Fin.sum_univ_castSucc, Fin.val_last]
        simp only [Fin.val_castSucc]
        rw [ih (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        have hsq : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
        have h94 : 94 * m ≤ 32 * m ^ 2 + 80 := by nlinarith
        have h94' : 94 * (m + 1) ≤ 32 * (m + 1) ^ 2 + 80 := by nlinarith
        omega
  exact hsum n hn

theorem cnotCount_ctrlFbnDirtyCircuit {N n : ℕ} (hn : 2 ≤ n) (θ : Fin n → ℝ)
    (ctrl : Fin N) (reg : Fin n ↪ Fin N) (dirty : Fin (n - 2) ↪ Fin N)
    (hc : ∀ i, reg i ≠ ctrl) (hd : ∀ i j, reg i ≠ dirty j) (hcd : ∀ j, dirty j ≠ ctrl) :
    cnotCount (ctrlFbnDirtyCircuit hn θ ctrl reg dirty hc hd hcd) =
      24 * n ^ 2 + 62 - 72 * n := by
  unfold ctrlFbnDirtyCircuit
  rw [cnotCount_flatMap, list_sum_finRange]
  simp_rw [cnotCount_ctrlFbnDirtyStep]
  have hsum : ∀ m : ℕ, 2 ≤ m →
      (∑ k : Fin m, if k.1 = 0 then 2 else if k.1 = 1 then 12 else 48 * k.1 - 48) =
        24 * m ^ 2 + 62 - 72 * m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hm with h2 | hgt
      · have hm1 : m = 1 := by omega
        subst hm1; decide
      · rw [Fin.sum_univ_castSucc, Fin.val_last]
        simp only [Fin.val_castSucc]
        rw [ih (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        have hsq : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
        have h72 : 72 * m ≤ 24 * m ^ 2 + 62 := by nlinarith
        have h72' : 72 * (m + 1) ≤ 24 * (m + 1) ^ 2 + 62 := by nlinarith
        omega
  exact hsum n hn

private theorem eval_ctrlFbnDirtyStep_ket {N n : ℕ} (hn : 2 ≤ n) (θ : Fin n → ℝ)
    (ctrl : Fin N) (reg : Fin n ↪ Fin N) (dirty : Fin (n - 2) ↪ Fin N)
    (hc : ∀ i, reg i ≠ ctrl) (hd : ∀ i j, reg i ≠ dirty j) (hcd : ∀ j, dirty j ≠ ctrl)
    (k : Fin n) (x : Fin N → Bool) :
    Circuit.eval (ctrlFbnDirtyStep hn θ ctrl reg dirty hc hd hcd k) (ket x) =
      if x ctrl = false ∧ ∀ i : Fin n, i.1 < k.1 → x (reg i) = false then
        (placeOne (rotY (θ k)) (reg k)).eval (ket x)
      else ket x := by
  unfold ctrlFbnDirtyStep
  by_cases h0 : k.1 = 0
  · rw [dite_eq_left h0, eval_ctrlRotYCircuit_ket]
    have hiff : (x ctrl = false) ↔
        (x ctrl = false ∧ ∀ i : Fin n, i.1 < k.1 → x (reg i) = false) :=
      ⟨fun h ↦ ⟨h, fun _ hi ↦ by omega⟩, fun h ↦ h.1⟩
    by_cases hx : x ctrl = false
    · rw [ite_eq_left hx, ite_eq_left (hiff.mp hx)]
    · rw [ite_eq_right hx, ite_eq_right (mt hiff.mpr hx)]
  · rw [dite_eq_right h0]
    by_cases h1 : k.1 = 1
    · rw [dite_eq_left h1]
      set h0n : 0 < n := by omega
      set flip := genToffoliCircuit false false false ctrl (reg ⟨0, h0n⟩) (reg k)
        (hc ⟨0, h0n⟩).symm (hc k).symm (reg0_ne_regk hn reg h1)
      let cond : (Fin N → Bool) → Bool := fun y ↦
        ((y ctrl == false) && (y (reg ⟨0, h0n⟩) == false)) ^^ false
      have hflip : ∀ y : Fin N → Bool,
          Circuit.eval flip (ket y) = ket (Function.update y (reg k) (y (reg k) ^^ cond y)) :=
        fun y ↦ by
          dsimp only [flip, cond]
          rw [eval_genToffoliCircuit_ket]
          simp only [Bool.xor_false]
      have hind : ∀ (y : Fin N → Bool) (b : Bool),
          cond (Function.update y (reg k) b) = cond y := fun y b ↦ by
        simp [cond, Function.update_of_ne (hc k).symm,
          Function.update_of_ne (reg0_ne_regk hn reg h1)]
      rw [eval_rotY_sandwich_ket (θ k) (reg k) flip cond hflip hind x]
      have hiff : cond x = true ↔
          (x ctrl = false ∧ ∀ i : Fin n, i.1 < k.1 → x (reg i) = false) := by
        simp only [cond, Bool.xor_false, Bool.and_eq_true, beq_iff_eq]
        refine and_congr_right fun _ ↦
          ⟨fun h i hi ↦ ?_, fun h ↦ h ⟨0, h0n⟩ (by dsimp only; omega)⟩
        have hi0 : i = ⟨0, h0n⟩ := Fin.ext (by dsimp only; omega)
        rw [hi0]; exact h
      by_cases hcx : cond x = true
      · rw [ite_eq_left hcx, ite_eq_left (hiff.mp hcx)]
      · rw [ite_eq_right hcx, ite_eq_right (mt hiff.mpr hcx)]
    · rw [dite_eq_right h1]
      set ctrls := csCtrlPrefixEmb ctrl reg hc k.1 (by have := k.2; omega)
      set dirtyK := csPrefixEmb dirty (k.1 + 1 - 2) (by have := k.2; omega)
      set flip := multiControlNotDirty (by omega : 3 ≤ k.1 + 1) (fun _ ↦ false)
        ctrls (reg k) dirtyK (csCtrlPrefix_ne_reg hc k)
        (csCtrlPrefix_ne_dirty hc hd hcd _ _ _ _) (csDirty_ne_reg hd k _ _)
      let cond : (Fin N → Bool) → Bool := fun y ↦
        decide (∀ i : Fin (k.1 + 1), y (ctrls i) = false)
      have hflip : ∀ y : Fin N → Bool,
          Circuit.eval flip (ket y) = ket (Function.update y (reg k) (y (reg k) ^^ cond y)) :=
        fun y ↦ eval_multiControlNotDirty_ket (by omega : 3 ≤ k.1 + 1) (fun _ ↦ false)
          ctrls (reg k) dirtyK (csCtrlPrefix_ne_reg hc k)
          (csCtrlPrefix_ne_dirty hc hd hcd _ _ _ _) (csDirty_ne_reg hd k _ _) y
      have hind : ∀ (y : Fin N → Bool) (b : Bool),
          cond (Function.update y (reg k) b) = cond y := fun y b ↦ by
        simp only [cond]
        refine decide_eq_decide.mpr (forall_congr' fun i ↦ ?_)
        rw [Function.update_of_ne (csCtrlPrefix_ne_reg hc k i)]
      rw [eval_rotY_sandwich_ket (θ k) (reg k) flip cond hflip hind x]
      have hiff : cond x = true ↔
          (x ctrl = false ∧ ∀ i : Fin n, i.1 < k.1 → x (reg i) = false) := by
        simp only [cond, decide_eq_true_eq]
        constructor
        · intro h
          refine ⟨?_, fun i hi ↦ ?_⟩
          · have h0' := h ⟨0, by omega⟩; simpa [ctrls] using h0'
          · have hi' := h ⟨i.1 + 1, by omega⟩; simpa [ctrls] using hi'
        · rintro ⟨hxc, hxi⟩ i
          dsimp only [ctrls]; rw [csCtrlPrefixEmb_apply]
          split_ifs with hi0
          · exact hxc
          · exact hxi ⟨i.1 - 1, by have := i.2; have := k.2; omega⟩
              (by dsimp only; have := i.2; omega)
      by_cases hcx : cond x = true
      · rw [ite_eq_left hcx, ite_eq_left (hiff.mp hcx)]
      · rw [ite_eq_right hcx, ite_eq_right (mt hiff.mpr hcx)]

theorem eval_ctrlFbnDirtyCircuit_ket_inactive {N n : ℕ} (hn : 2 ≤ n) (θ : Fin n → ℝ)
    (ctrl : Fin N) (reg : Fin n ↪ Fin N) (dirty : Fin (n - 2) ↪ Fin N)
    (hc : ∀ i, reg i ≠ ctrl) (hd : ∀ i j, reg i ≠ dirty j) (hcd : ∀ j, dirty j ≠ ctrl)
    (x : Fin N → Bool) (hxc : x ctrl = true) :
    Circuit.eval (ctrlFbnDirtyCircuit hn θ ctrl reg dirty hc hd hcd) (ket x) = ket x := by
  unfold ctrlFbnDirtyCircuit
  have hlist : ∀ l : List (Fin n),
      Circuit.eval (l.flatMap (ctrlFbnDirtyStep hn θ ctrl reg dirty hc hd hcd)) (ket x) =
        ket x := by
    intro l
    induction l with
    | nil => simp
    | cons k t ih =>
      rw [List.flatMap_cons, Circuit.eval_append, eval_ctrlFbnDirtyStep_ket]
      have hne : ¬(x ctrl = false ∧ ∀ i : Fin n, i.1 < k.1 → x (reg i) = false) := by
        intro h; rw [hxc] at h; exact Bool.false_ne_true h.1.symm
      rw [ite_eq_right hne, ih]
  exact hlist (List.finRange n)

theorem eval_ctrlFbnDirtyCircuit_ket_active {N n : ℕ} (hn : 2 ≤ n) (β : (Fin n → Bool) → ℝ)
    (hsupp : ∀ y, 1 < binaryNorm y → β y = 0)
    (hnorm : ∑ y : Fin n → Bool, (β y) ^ 2 = 1)
    (ctrl : Fin N) (reg : Fin n ↪ Fin N) (dirty : Fin (n - 2) ↪ Fin N)
    (hc : ∀ i, reg i ≠ ctrl) (hd : ∀ i j, reg i ≠ dirty j) (hcd : ∀ j, dirty j ≠ ctrl)
    (x : Fin N → Bool) (hxc : x ctrl = false) (hreg : ∀ i : Fin n, x (reg i) = false) :
    Circuit.eval (ctrlFbnDirtyCircuit hn (fbnAngles β) ctrl reg dirty hc hd hcd) (ket x) =
      ∑ y : Fin n → Bool, (β y : ℂ) •
        ket (fun w ↦ if h : ∃ i : Fin n, reg i = w then y h.choose else x w) := by
  refine eval_fbnStepFamily_ket (by omega) β hsupp hnorm reg
    (ctrlFbnDirtyStep hn (fbnAngles β) ctrl reg dirty hc hd hcd) x hreg ?_ ?_
  · intro k
    rw [eval_ctrlFbnDirtyStep_ket, ite_eq_left ⟨hxc, fun i _ ↦ hreg i⟩]
  · intro k j hjk
    rw [eval_ctrlFbnDirtyStep_ket]
    have hnot : ¬(Function.update x (reg j) true ctrl = false ∧
        ∀ i : Fin n, i.1 < k.1 → Function.update x (reg j) true (reg i) = false) := by
      intro h; have hj := h.2 j hjk; simp at hj
    rw [ite_eq_right hnot]

/-- Controlled Hadamard-Walsh layer `C^b_{H_W^{\otimes n}}`: `4n` single-qubit gates,
`2n` CNOTs, `0` ancillas. -/
noncomputable def ctrlHadamardLayerCircuit {N n : ℕ} (b : Bool) (ctrl : Fin N)
    (reg : Fin n ↪ Fin N) (hc : ∀ i, reg i ≠ ctrl) : Circuit N :=
  (List.finRange n).flatMap fun i ↦ ctrlOneCircuit b Gate.hadamard ctrl (reg i) (hc i).symm

theorem isOver_elementary_ctrlHadamardLayerCircuit {N n : ℕ} (b : Bool) (ctrl : Fin N)
    (reg : Fin n ↪ Fin N) (hc : ∀ i, reg i ≠ ctrl) :
    (ctrlHadamardLayerCircuit b ctrl reg hc).IsOver elementaryGateSet := by
  unfold ctrlHadamardLayerCircuit
  intro g hg; rw [List.mem_flatMap] at hg
  rcases hg with ⟨i, _, hgi⟩
  exact isOver_elementary_ctrlOneCircuit b Gate.hadamard ctrl (reg i) (hc i).symm g hgi

theorem oneQubitCount_ctrlHadamardLayerCircuit {N n : ℕ} (b : Bool) (ctrl : Fin N)
    (reg : Fin n ↪ Fin N) (hc : ∀ i, reg i ≠ ctrl) :
    oneQubitCount (ctrlHadamardLayerCircuit b ctrl reg hc) = 4 * n := by
  unfold ctrlHadamardLayerCircuit
  rw [oneQubitCount_flatMap, list_sum_finRange]
  simp only [oneQubitCount_ctrlOneCircuit, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  omega

theorem cnotCount_ctrlHadamardLayerCircuit {N n : ℕ} (b : Bool) (ctrl : Fin N)
    (reg : Fin n ↪ Fin N) (hc : ∀ i, reg i ≠ ctrl) :
    cnotCount (ctrlHadamardLayerCircuit b ctrl reg hc) = 2 * n := by
  unfold ctrlHadamardLayerCircuit
  rw [cnotCount_flatMap, list_sum_finRange]
  simp only [cnotCount_ctrlOneCircuit, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  omega

theorem eval_ctrlHadamardLayerCircuit_ket {N n : ℕ} (b : Bool) (ctrl : Fin N)
    (reg : Fin n ↪ Fin N) (hc : ∀ i, reg i ≠ ctrl) (x : Fin N → Bool) :
    Circuit.eval (ctrlHadamardLayerCircuit b ctrl reg hc) (ket x) =
      if x ctrl = b then Circuit.eval (hadamardLayerCircuit reg) (ket x) else ket x := by
  induction n generalizing x with
  | zero =>
    unfold ctrlHadamardLayerCircuit
    rw [hadamardLayerCircuit_zero]
    simp
  | succ n ih =>
    let reg' : Fin n ↪ Fin N :=
      ⟨fun i ↦ reg i.castSucc, fun _ _ h ↦ Fin.castSucc_injective n (reg.injective h)⟩
    have hc' : ∀ i : Fin n, reg' i ≠ ctrl := fun i ↦ hc i.castSucc
    have hsplit : ctrlHadamardLayerCircuit b ctrl reg hc =
        ctrlHadamardLayerCircuit b ctrl reg' hc' ++
          ctrlOneCircuit b Gate.hadamard ctrl (reg (Fin.last n)) (hc (Fin.last n)).symm := by
      simp only [ctrlHadamardLayerCircuit, List.finRange_succ_last, List.flatMap_append,
        List.flatMap_map, List.flatMap_singleton]
      rfl
    have hHsplit : hadamardLayerCircuit reg =
        hadamardLayerCircuit reg' ++ [placeOne Gate.hadamard (reg (Fin.last n))] :=
      hadamardLayerCircuit_succ reg reg' (fun _ ↦ rfl)
    rw [hsplit, Circuit.eval_append, ih reg' hc' x]
    by_cases hxc : x ctrl = b
    · rw [ite_eq_left hxc, ite_eq_left hxc, hHsplit, Circuit.eval_append,
        eval_hadamardLayerCircuit_ket, map_smul, map_smul, map_sum, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [map_smul, map_smul, eval_ctrlOneCircuit_ket]
      have hnot_c : ¬∃ i : Fin n, reg' i = ctrl := fun ⟨i, hi⟩ ↦ hc' i hi
      rw [dite_eq_right hnot_c, hxc, ite_eq_left rfl]
      simp [Circuit.eval_cons, Circuit.eval_nil]
    · rw [ite_eq_right hxc, ite_eq_right hxc, eval_ctrlOneCircuit_ket, ite_eq_right hxc]

/-! ### Coordinate Superposition Unitary `U_x` and Dirty-Ancilla `U_C^x` (Def. 5) -/

/-- Real Walsh-Hadamard coefficients `β_y` of the normalized linear coordinate vector
`v_k = a + k Δx`. -/
noncomputable def coordWalshCoeffs {n : ℕ} (a Δx : ℝ) : (Fin n → Bool) → ℝ := fun y ↦
  let v : Qubits n := WithLp.toLp 2 fun k ↦ ((a + (bitsToNat k : ℝ) * Δx : ℝ) : ℂ)
  ((Real.sqrt 2)⁻¹ ^ n) * (‖v‖⁻¹) *
    ∑ κ : Fin n → Bool,
      (a + (bitsToNat κ : ℝ) * Δx) *
        ((-1 : ℝ) ^ (∑ m : Fin n, if κ m && y m then 1 else 0))

private theorem coordWalshCoeffs_support {n : ℕ} (a Δx : ℝ) :
    ∀ y : Fin n → Bool, 1 < binaryNorm y → coordWalshCoeffs (n := n) a Δx y = 0 := by
  intro y hy
  unfold coordWalshCoeffs
  have hC := walsh_monomial_zero_of_lt_binaryNorm (n := n) (q := 1) a Δx y hy
  have h0 : ∑ κ : Fin n → Bool,
      (a + (bitsToNat κ : ℝ) * Δx) *
        ((-1 : ℝ) ^ (∑ m : Fin n, if κ m && y m then 1 else 0)) = 0 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_zero, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one]
    simpa only [pow_one] using hC
  rw [h0, mul_zero]

private theorem coordWalshCoeffs_hadamard {n : ℕ} (a Δx : ℝ) :
    let v : Qubits n := WithLp.toLp 2 fun k ↦ ((a + (bitsToNat k : ℝ) * Δx : ℝ) : ℂ)
    Circuit.eval (hadamardLayerFull n) ((‖v‖⁻¹ : ℂ) • v) =
      WithLp.toLp 2 fun y ↦ (coordWalshCoeffs a Δx y : ℂ) := by
  intro v
  have h1 := (walshHadamard_poly_support (n := n) (χ := 1) a Δx (‖v‖ : ℂ)
    (fun q : Fin 2 ↦ if q.1 = 1 then 1 else 0)).2
  have hpsi : (WithLp.toLp 2 fun k : Fin n → Bool ↦
      (‖v‖ : ℂ)⁻¹ * ∑ q : Fin 2, (if q.1 = 1 then (1 : ℂ) else 0) *
        ((a + (bitsToNat k : ℝ) * Δx : ℝ) : ℂ) ^ (q : ℕ)) = (‖v‖⁻¹ : ℂ) • v := by
    ext k; simp [v, Fin.sum_univ_two]
  rw [← hpsi, h1]
  ext y
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  by_cases hy : binaryNorm y ≤ 1
  · have hmem : y ∈ Finset.univ.filter (fun z : Fin n → Bool ↦ binaryNorm z ≤ 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
    rw [ite_eq_left hmem, Fin.sum_univ_two]
    simp only [coordWalshCoeffs, Fin.val_zero, zero_ne_one, ↓reduceIte, zero_mul,
      Finset.sum_const_zero, zero_add, Fin.val_one, pow_one, one_mul]
    simp only [v, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
      Complex.ofReal_sum, Complex.ofReal_neg, Complex.ofReal_one]
  · have hnot : y ∉ Finset.univ.filter (fun z : Fin n → Bool ↦ binaryNorm z ≤ 1) := by
      simp [hy]
    rw [ite_eq_right hnot, coordWalshCoeffs_support a Δx y (by omega), Complex.ofReal_zero]

private theorem coordWalshCoeffs_norm {n : ℕ} (a Δx : ℝ)
    (hv : (WithLp.toLp 2 fun k : Fin n → Bool ↦ ((a + (bitsToNat k : ℝ) * Δx : ℝ) : ℂ)) ≠ 0) :
    ∑ y : Fin n → Bool, (coordWalshCoeffs a Δx y) ^ 2 = 1 := by
  set v : Qubits n := WithLp.toLp 2 fun k ↦ ((a + (bitsToNat k : ℝ) * Δx : ℝ) : ℂ)
  have hH := coordWalshCoeffs_hadamard (n := n) a Δx
  have hnorm_eq :
      ‖(WithLp.toLp 2 fun y : Fin n → Bool ↦ (coordWalshCoeffs a Δx y : ℂ) : Qubits n)‖ =
      ‖(‖v‖⁻¹ : ℂ) • v‖ := by
    rw [← hH, Circuit.norm_eval]
  have hunit : ‖(‖v‖⁻¹ : ℂ) • v‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  rw [hunit] at hnorm_eq
  have hsq :
      ‖(WithLp.toLp 2 fun y : Fin n → Bool ↦ (coordWalshCoeffs a Δx y : ℂ) : Qubits n)‖ ^ 2 =
      1 := by rw [hnorm_eq]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simpa only [Real.norm_eq_abs, Complex.norm_real, sq_abs] using hsq

private theorem hadamard_coordWalshCoeffs {n : ℕ} (a Δx : ℝ) :
    let v : Qubits n := WithLp.toLp 2 fun k ↦ ((a + (bitsToNat k : ℝ) * Δx : ℝ) : ℂ)
    Circuit.eval (hadamardLayerFull n)
      (WithLp.toLp 2 fun y ↦ (coordWalshCoeffs a Δx y : ℂ)) = (‖v‖⁻¹ : ℂ) • v := by
  intro v
  rw [← coordWalshCoeffs_hadamard a Δx]
  exact eval_hadamardLayerFull_involutive n _

/-- Direct dirty-ancilla controlled coordinate-superposition circuit `U_C^x` (`n ≥ 2`):
controlled on `ctrl = false`, prepares the normalized linear coordinate vector `|x⟩` on `reg`
starting from `|0⟩^n`, borrowing `n - 2` dirty ancillas from `dirty` (restored identically),
with `32n² + 80 - 90n` single-qubit gates, `24n² + 62 - 70n` CNOTs, and ZERO clean ancillas! -/
noncomputable def ctrlCoordSuperpositionCircuit {N n : ℕ} (hn : 2 ≤ n) (a Δx : ℝ)
    (ctrl : Fin N) (reg : Fin n ↪ Fin N) (dirty : Fin (n - 2) ↪ Fin N)
    (hc : ∀ i, reg i ≠ ctrl) (hd : ∀ i j, reg i ≠ dirty j) (hcd : ∀ j, dirty j ≠ ctrl) :
    Circuit N :=
  ctrlFbnDirtyCircuit hn (fbnAngles (coordWalshCoeffs a Δx)) ctrl reg dirty hc hd hcd ++
    ctrlHadamardLayerCircuit false ctrl reg hc

theorem isOver_elementary_ctrlCoordSuperpositionCircuit {N n : ℕ} (hn : 2 ≤ n) (a Δx : ℝ)
    (ctrl : Fin N) (reg : Fin n ↪ Fin N) (dirty : Fin (n - 2) ↪ Fin N)
    (hc : ∀ i, reg i ≠ ctrl) (hd : ∀ i j, reg i ≠ dirty j) (hcd : ∀ j, dirty j ≠ ctrl) :
    (ctrlCoordSuperpositionCircuit hn a Δx ctrl reg dirty hc hd hcd).IsOver
      elementaryGateSet :=
  isOver_append
    (isOver_elementary_ctrlFbnDirtyCircuit hn _ ctrl reg dirty hc hd hcd)
    (isOver_elementary_ctrlHadamardLayerCircuit false ctrl reg hc)

theorem oneQubitCount_ctrlCoordSuperpositionCircuit {N n : ℕ} (hn : 2 ≤ n) (a Δx : ℝ)
    (ctrl : Fin N) (reg : Fin n ↪ Fin N) (dirty : Fin (n - 2) ↪ Fin N)
    (hc : ∀ i, reg i ≠ ctrl) (hd : ∀ i j, reg i ≠ dirty j) (hcd : ∀ j, dirty j ≠ ctrl) :
    oneQubitCount (ctrlCoordSuperpositionCircuit hn a Δx ctrl reg dirty hc hd hcd) =
      32 * n ^ 2 + 80 - 90 * n := by
  unfold ctrlCoordSuperpositionCircuit
  rw [oneQubitCount_append, oneQubitCount_ctrlFbnDirtyCircuit,
    oneQubitCount_ctrlHadamardLayerCircuit]
  have h94 : 94 * n ≤ 32 * n ^ 2 + 80 := by nlinarith
  omega

theorem cnotCount_ctrlCoordSuperpositionCircuit {N n : ℕ} (hn : 2 ≤ n) (a Δx : ℝ)
    (ctrl : Fin N) (reg : Fin n ↪ Fin N) (dirty : Fin (n - 2) ↪ Fin N)
    (hc : ∀ i, reg i ≠ ctrl) (hd : ∀ i j, reg i ≠ dirty j) (hcd : ∀ j, dirty j ≠ ctrl) :
    cnotCount (ctrlCoordSuperpositionCircuit hn a Δx ctrl reg dirty hc hd hcd) =
      24 * n ^ 2 + 62 - 70 * n := by
  unfold ctrlCoordSuperpositionCircuit
  rw [cnotCount_append, cnotCount_ctrlFbnDirtyCircuit,
    cnotCount_ctrlHadamardLayerCircuit]
  have h72 : 72 * n ≤ 24 * n ^ 2 + 62 := by nlinarith
  omega

theorem eval_ctrlCoordSuperpositionCircuit_ket_inactive {N n : ℕ} (hn : 2 ≤ n) (a Δx : ℝ)
    (ctrl : Fin N) (reg : Fin n ↪ Fin N) (dirty : Fin (n - 2) ↪ Fin N)
    (hc : ∀ i, reg i ≠ ctrl) (hd : ∀ i j, reg i ≠ dirty j) (hcd : ∀ j, dirty j ≠ ctrl)
    (x : Fin N → Bool) (hxc : x ctrl = true) :
    Circuit.eval (ctrlCoordSuperpositionCircuit hn a Δx ctrl reg dirty hc hd hcd) (ket x) =
      ket x := by
  unfold ctrlCoordSuperpositionCircuit
  rw [Circuit.eval_append,
    eval_ctrlFbnDirtyCircuit_ket_inactive hn _ ctrl reg dirty hc hd hcd x hxc,
    eval_ctrlHadamardLayerCircuit_ket, hxc, ite_eq_right Bool.false_ne_true.symm]

theorem eval_ctrlCoordSuperpositionCircuit_ket_active {N n : ℕ} (hn : 2 ≤ n) (a Δx : ℝ)
    (hv : (WithLp.toLp 2 fun k : Fin n → Bool ↦ ((a + (bitsToNat k : ℝ) * Δx : ℝ) : ℂ)) ≠ 0)
    (ctrl : Fin N) (reg : Fin n ↪ Fin N) (dirty : Fin (n - 2) ↪ Fin N)
    (hc : ∀ i, reg i ≠ ctrl) (hd : ∀ i j, reg i ≠ dirty j) (hcd : ∀ j, dirty j ≠ ctrl)
    (x : Fin N → Bool) (hxc : x ctrl = false) (hreg : ∀ i : Fin n, x (reg i) = false) :
    let v : Qubits n := WithLp.toLp 2 fun k ↦ ((a + (bitsToNat k : ℝ) * Δx : ℝ) : ℂ)
    Circuit.eval (ctrlCoordSuperpositionCircuit hn a Δx ctrl reg dirty hc hd hcd) (ket x) =
      ∑ k : Fin n → Bool, (((‖v‖⁻¹ : ℂ) * (a + (bitsToNat k : ℝ) * Δx : ℝ)) •
        ket (fun w ↦ if h : ∃ i : Fin n, reg i = w then k h.choose else x w)) := by
  intro v
  unfold ctrlCoordSuperpositionCircuit
  rw [Circuit.eval_append,
    eval_ctrlFbnDirtyCircuit_ket_active hn (coordWalshCoeffs a Δx)
      (coordWalshCoeffs_support a Δx) (coordWalshCoeffs_norm a Δx hv)
      ctrl reg dirty hc hd hcd x hxc hreg,
    map_sum]
  have hstep : ∀ y : Fin n → Bool,
      Circuit.eval (ctrlHadamardLayerCircuit false ctrl reg hc)
        ((coordWalshCoeffs a Δx y : ℂ) •
          ket (fun w ↦ if h : ∃ i : Fin n, reg i = w then y h.choose else x w)) =
      (coordWalshCoeffs a Δx y : ℂ) • (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n •
        ∑ k : Fin n → Bool,
          ((-1 : ℂ) ^ (∑ i : Fin n, if y i && k i then 1 else 0)) •
            ket (fun w ↦ if h : ∃ i : Fin n, reg i = w then k h.choose else x w) := by
    intro y
    rw [map_smul, eval_ctrlHadamardLayerCircuit_ket]
    have hnot_c : ¬∃ i : Fin n, reg i = ctrl := fun ⟨i, hi⟩ ↦ hc i hi
    rw [dite_eq_right hnot_c, hxc, ite_eq_left rfl, eval_hadamardLayerCircuit_ket]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have harg : ∀ i : Fin n,
        (if h : ∃ j : Fin n, reg j = reg i then y h.choose else x (reg i)) = y i := fun i ↦ by
      have hex : ∃ j : Fin n, reg j = reg i := ⟨i, rfl⟩
      rw [dite_eq_left hex, reg.injective hex.choose_spec]
    have hket_eq :
        (fun w ↦ if h : ∃ i : Fin n, reg i = w then k h.choose else
          if h' : ∃ j : Fin n, reg j = w then y h'.choose else x w) =
        fun w ↦ if h : ∃ i : Fin n, reg i = w then k h.choose else x w := by
      funext w
      by_cases hex : ∃ i : Fin n, reg i = w
      · rw [dite_eq_left hex, dite_eq_left hex]
      · rw [dite_eq_right hex, dite_eq_right hex, dite_eq_right hex]
    simp_rw [harg, hket_eq]
  simp_rw [hstep, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [smul_smul, ← Finset.sum_smul]
  congr 1
  have hH := congrArg (fun φ : Qubits n ↦ φ.ofLp k) (hadamard_coordWalshCoeffs (n := n) a Δx)
  have hdecomp : (WithLp.toLp 2 fun y : Fin n → Bool ↦ (coordWalshCoeffs a Δx y : ℂ)) =
      ∑ y : Fin n → Bool, (coordWalshCoeffs a Δx y : ℂ) • ket y := by
    ext z; simp [WithLp.ofLp_sum, ket_apply]
  rw [hdecomp, map_sum] at hH
  simp only [map_smul, eval_hadamardLayerFull_ket, Finset.smul_sum, WithLp.ofLp_sum,
    Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hH
  simpa only [v, mul_assoc] using hH

/-- Definition 5 (`def:Coordinate-superposition-unitary`, `main.tex:470-474`) existence theorem:
for any `n ≥ 2` and any non-zero affine coordinate grid `x_k = a + k Δx`, there is an explicit
elementary circuit `U_x` with `n - 2` strict pure ancillas, `8n² + 15 - 21n` single-qubit gates,
and `6n² + 10 - 16n ≤ 6n² + 10 - 6n` CNOTs implementing `IsCoordSuperpositionUnitary`. -/
theorem coordSuperpositionUnitary_exists {n : ℕ} (hn : 2 ≤ n) (a Δx : ℝ)
    (hv : (WithLp.toLp 2 fun k : Fin n → Bool ↦ ((a + (bitsToNat k : ℝ) * Δx : ℝ) : ℂ)) ≠ 0) :
    let xgrid : (Fin n → Bool) → ℝ := fun k ↦ a + (bitsToNat k : ℝ) * Δx
    ∃ C : Circuit ((n - 2) + n),
      C.IsOver elementaryGateSet ∧
      oneQubitCount C = 8 * n ^ 2 + 15 - 21 * n ∧
      cnotCount C ≤ 6 * n ^ 2 + 10 - 6 * n ∧
      HasPureAncilla (n - 2) n (Circuit.matrix C) ∧
      IsCoordSuperpositionUnitary (n - 2) n xgrid (Circuit.matrix C) := by
  intro xgrid
  obtain ⟨C_A, hA_el, hA_1q, hA_cx, hA_pure, hA_prep⟩ :=
    finiteBinaryNorm_statePrep hn (coordWalshCoeffs a Δx)
      (coordWalshCoeffs_support a Δx) (coordWalshCoeffs_norm a Δx hv)
  let reg : Fin n ↪ Fin ((n - 2) + n) := csShiftEmb (n - 2) le_rfl
  have hreg : ∀ i : Fin n, reg i = Fin.natAdd (n - 2) i := fun i ↦
    Fin.ext (by dsimp only [reg]; rw [csShiftEmb_apply]; simp)
  let C := C_A ++ hadamardLayerCircuit reg
  refine ⟨C, isOver_append hA_el (isOver_elementary_hadamardLayerCircuit reg), ?_, ?_, ?_, ?_⟩
  · rw [oneQubitCount_append, hA_1q, oneQubitCount_hadamardLayerCircuit]
    have h22 : 22 * n ≤ 8 * n ^ 2 + 15 := by nlinarith
    omega
  · rw [cnotCount_append, cnotCount_hadamardLayerCircuit, add_zero]; exact hA_cx
  · rw [hasPureAncilla_iff] at hA_pure ⊢
    intro ψ
    obtain ⟨φ, hφ⟩ := hA_pure ψ
    refine ⟨Circuit.eval (hadamardLayerFull n) φ, ?_⟩
    change Circuit.eval C (tensorState (ketZero (n - 2)) ψ) = _
    rw [Circuit.eval_append]
    change Circuit.eval (hadamardLayerCircuit reg)
      (unitaryEquiv (Circuit.matrix C_A) (tensorState (ketZero (n - 2)) ψ)) = _
    rw [hφ]
    exact eval_hadamardLayer_tensor reg hreg φ
  · rw [isCoordSuperpositionUnitary_iff]
    dsimp only
    change Circuit.eval C (tensorState (ketZero (n - 2)) (ketZero n)) = _
    rw [Circuit.eval_append, hA_prep, eval_hadamardLayer_tensor reg hreg,
      hadamard_coordWalshCoeffs a Δx]

/-! ### Exact `n`-Qubit Unitary Factorization of `ctrlCoordSuperpositionCircuit` -/

private theorem unitaryEquiv_ket_apply {n : ℕ} (U : Gate n) (x y : Fin n → Bool) :
    (unitaryEquiv U (ket x)).ofLp y = (U : Matrix _ _ ℂ) y x := by
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  simp [ket_apply]

private def stepWireEmb {n : ℕ} (k : Fin n) : Fin (k.1 + 1) ↪ Fin n where
  toFun i := ⟨i.1, by have := i.2; have := k.2; omega⟩
  inj' _ _ h := Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; exact hv)

@[simp]
private theorem stepWireEmb_apply {n : ℕ} (k : Fin n) (i : Fin (k.1 + 1)) :
    stepWireEmb k i = ⟨i.1, by have := i.2; have := k.2; omega⟩ := rfl

private noncomputable def fbnStepGate {n : ℕ} (θ : Fin n → ℝ) (k : Fin n) : Gate n :=
  place (stepWireEmb k) (multiControlOp (fun _ : Fin k.1 ↦ false) (rotY (θ k)))

private theorem eval_fbnStepGate_ket {n : ℕ} (θ : Fin n → ℝ) (k : Fin n) (y : Fin n → Bool) :
    unitaryEquiv (fbnStepGate θ k) (ket y) =
      if ∀ i : Fin n, i.1 < k.1 → y i = false then
        (placeOne (rotY (θ k)) k).eval (ket y)
      else ket y := by
  ext z
  rw [unitaryEquiv_ket_apply]
  dsimp only [fbnStepGate]
  rw [place_apply]
  have hcond_iff :
      ((splitBits (y ∘ stepWireEmb k)).1 = fun _ : Fin k.1 ↦ false) ↔
        ∀ i : Fin n, i.1 < k.1 → y i = false := by
    constructor
    · intro h i hi
      have h1 := congrFun h ⟨i.1, hi⟩
      simpa using h1
    · intro h; funext i
      simpa using h ⟨i.1, by have := i.2; have := k.2; omega⟩ i.2
  have hoff_iff :
      (∀ j : Fin n, (¬∃ i : Fin (k.1 + 1), stepWireEmb k i = j) → z j = y j) ↔
        ∀ j : Fin n, k.1 < j.1 → z j = y j := by
    constructor
    · intro h j hj
      refine h j ?_
      rintro ⟨i, hi⟩; rw [stepWireEmb_apply] at hi
      have hv := congrArg Fin.val hi; have := i.2; dsimp only at hv; omega
    · intro h j hj
      refine h j ?_
      by_contra hle
      exact hj ⟨⟨j.1, by omega⟩, Fin.ext rfl⟩
  by_cases hy : ∀ i : Fin n, i.1 < k.1 → y i = false
  · rw [ite_eq_left hy, eval_placeRotY_ket]
    have hsplit_eq :
        ((splitBits (z ∘ stepWireEmb k)).1 = (splitBits (y ∘ stepWireEmb k)).1) ↔
          ∀ i : Fin n, i.1 < k.1 → z i = y i := by
      constructor
      · intro h i hi
        have h1 := congrFun h ⟨i.1, hi⟩
        simpa using h1
      · intro h; funext i
        simpa using h ⟨i.1, by have := i.2; have := k.2; omega⟩ i.2
    rw [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, WithLp.ofLp_smul, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, ket_apply, ket_apply]
    by_cases hall_ne : ∀ j : Fin n, j ≠ k → z j = y j
    · have hoff : ∀ j : Fin n, (¬∃ i : Fin (k.1 + 1), stepWireEmb k i = j) → z j = y j :=
        hoff_iff.mpr fun j hj ↦ hall_ne j (fun h ↦ by subst h; omega)
      rw [ite_eq_left hoff, multiControlOp_apply,
        ite_eq_left (hcond_iff.mpr hy),
        ite_eq_left (hsplit_eq.mpr fun i hi ↦ hall_ne i (fun h ↦ by subst h; omega)),
        rotY_apply]
      have hzk : (splitBits (z ∘ stepWireEmb k)).2 0 = z k := by
        simp [Fin.natAdd]
      have hyk : (splitBits (y ∘ stepWireEmb k)).2 0 = y k := by
        simp [Fin.natAdd]
      rw [hzk, hyk]
      have hz_eq (b : Bool) : z = Function.update y k b ↔ z k = b := by
        constructor
        · intro h; rw [h, Function.update_self]
        · intro h; funext j
          by_cases hjk : j = k
          · subst hjk; simpa using h
          · simp [Function.update_of_ne hjk, hall_ne j hjk]
      rw [if_congr (hz_eq false) rfl rfl, if_congr (hz_eq true) rfl rfl]
      cases z k <;> cases y k <;> simp
    · have hne_upd (b : Bool) : z ≠ Function.update y k b := fun h ↦
        hall_ne fun j hj ↦ by rw [h, Function.update_of_ne hj]
      rw [ite_eq_right (hne_upd false), ite_eq_right (hne_upd true), mul_zero, mul_zero, add_zero]
      by_cases hoff : ∀ j : Fin n, (¬∃ i : Fin (k.1 + 1), stepWireEmb k i = j) → z j = y j
      · rw [ite_eq_left hoff, multiControlOp_apply, ite_eq_left (hcond_iff.mpr hy)]
        have hnot_pre : ¬(splitBits (z ∘ stepWireEmb k)).1 = (splitBits (y ∘ stepWireEmb k)).1 := by
          intro h
          apply hall_ne; intro j hjk
          by_cases hlt : j.1 < k.1
          · exact hsplit_eq.mp h j hlt
          · have hgt : k.1 < j.1 := by
              have hne : j.1 ≠ k.1 := fun heq ↦ hjk (Fin.ext heq)
              omega
            exact hoff_iff.mp hoff j hgt
        rw [ite_eq_right hnot_pre]
      · rw [ite_eq_right hoff]
  · rw [ite_eq_right hy, ket_apply]
    by_cases hzy : z = y
    · subst hzy
      simp [multiControlOp_apply, mt hcond_iff.mp hy]
    · rw [ite_eq_right hzy]
      by_cases hoff : ∀ j : Fin n, (¬∃ i : Fin (k.1 + 1), stepWireEmb k i = j) → z j = y j
      · rw [ite_eq_left hoff, multiControlOp_apply, ite_eq_right (mt hcond_iff.mp hy)]
        have hne_comp : z ∘ stepWireEmb k ≠ y ∘ stepWireEmb k := by
          intro h; apply hzy; funext j
          by_cases hle : j.1 < k.1 + 1
          · exact congrFun h ⟨j.1, hle⟩
          · exact hoff_iff.mp hoff j (by omega)
        split_ifs with h1 h2
        · exfalso; apply hne_comp
          rw [← joinBits_splitBits (z ∘ stepWireEmb k), ← joinBits_splitBits (y ∘ stepWireEmb k),
            h1, h2]
        · rfl
        · rfl
      · rw [ite_eq_right hoff]

/-- Exact `n`-qubit unitary `U_x` realized by `ctrlCoordSuperpositionCircuit` on register `reg`
when `ctrl = false` (independent of all dirty ancillas and all other wires). -/
noncomputable def coordSuperpositionGate {n : ℕ} (a Δx : ℝ) : Gate n :=
  (hadamardLayerFull n).matrix *
    ((List.finRange n).map (fbnStepGate (fbnAngles (coordWalshCoeffs a Δx)))).reverse.prod

theorem eval_ctrlCoordSuperpositionCircuit_eq_place {N n : ℕ} (hn : 2 ≤ n) (a Δx : ℝ)
    (ctrl : Fin N) (reg : Fin n ↪ Fin N) (dirty : Fin (n - 2) ↪ Fin N)
    (hc : ∀ i, reg i ≠ ctrl) (hd : ∀ i j, reg i ≠ dirty j) (hcd : ∀ j, dirty j ≠ ctrl)
    (x : Fin N → Bool) :
    Circuit.eval (ctrlCoordSuperpositionCircuit hn a Δx ctrl reg dirty hc hd hcd) (ket x) =
      if x ctrl = false then
        unitaryEquiv (place reg (coordSuperpositionGate a Δx)) (ket x)
      else ket x := by
  by_cases hxc : x ctrl = false
  · rw [ite_eq_left hxc]
    unfold ctrlCoordSuperpositionCircuit coordSuperpositionGate
    rw [Circuit.eval_append, map_mul, unitaryEquiv_mul]
    have hfbn :
        Circuit.eval
          (ctrlFbnDirtyCircuit hn (fbnAngles (coordWalshCoeffs a Δx)) ctrl reg dirty hc hd hcd)
          (ket x) =
        unitaryEquiv
          (place reg
            (((List.finRange n).map
              (fbnStepGate (fbnAngles (coordWalshCoeffs a Δx)))).reverse.prod)) (ket x) := by
      unfold ctrlFbnDirtyCircuit
      have hlist : ∀ (l : List (Fin n)) (z : Fin N → Bool), z ctrl = false →
          Circuit.eval
            (l.flatMap (ctrlFbnDirtyStep hn (fbnAngles (coordWalshCoeffs a Δx))
              ctrl reg dirty hc hd hcd)) (ket z) =
          unitaryEquiv
            (place reg ((l.map (fbnStepGate (fbnAngles (coordWalshCoeffs a Δx)))).reverse.prod))
            (ket z) := by
        intro l
        induction l with
        | nil => intro z _; simp [unitaryEquiv_one]
        | cons k t ih =>
          intro z hzc
          rw [List.flatMap_cons, Circuit.eval_append, List.map_cons, List.reverse_cons,
            List.prod_append, List.prod_singleton, map_mul, unitaryEquiv_mul]
          have hstep_eq :
              Circuit.eval (ctrlFbnDirtyStep hn (fbnAngles (coordWalshCoeffs a Δx))
                ctrl reg dirty hc hd hcd k) (ket z) =
              unitaryEquiv (place reg (fbnStepGate (fbnAngles (coordWalshCoeffs a Δx)) k))
                (ket z) := by
            rw [eval_ctrlFbnDirtyStep_ket]
            have hplace_ket :
                unitaryEquiv (place reg (fbnStepGate (fbnAngles (coordWalshCoeffs a Δx)) k))
                  (ket z) =
                if ∀ i : Fin n, i.1 < k.1 → z (reg i) = false then
                  (placeOne (rotY (fbnAngles (coordWalshCoeffs a Δx) k)) (reg k)).eval (ket z)
                else ket z := by
              ext w
              rw [unitaryEquiv_ket_apply, place_apply]
              have hgate := congrArg (fun φ : Qubits n ↦ φ.ofLp (w ∘ reg))
                (eval_fbnStepGate_ket (fbnAngles (coordWalshCoeffs a Δx)) k (z ∘ reg))
              rw [unitaryEquiv_ket_apply] at hgate
              simp only [Function.comp_apply] at hgate
              rw [hgate]
              by_cases hall : ∀ i : Fin n, i.1 < k.1 → z (reg i) = false
              · rw [ite_eq_left hall, ite_eq_left hall, eval_placeRotY_ket, eval_placeRotY_ket]
                simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply,
                  smul_eq_mul, ket_apply, Function.comp_apply]
                by_cases hoff : ∀ j, (¬∃ i : Fin n, reg i = j) → w j = z j
                · rw [ite_eq_left hoff]
                  have heq (b : Bool) :
                      (w ∘ reg = Function.update (z ∘ reg) k b) ↔
                        w = Function.update z (reg k) b := by
                    constructor
                    · intro h; funext j
                      by_cases hex : ∃ i : Fin n, reg i = j
                      · rcases hex with ⟨i, rfl⟩
                        have hi := congrFun h i
                        by_cases hik : i = k
                        · subst hik; simpa using hi
                        · have hne : reg i ≠ reg k := fun he ↦ hik (reg.injective he)
                          simpa [Function.update_of_ne hik, Function.update_of_ne hne] using hi
                      · have hne : j ≠ reg k := fun he ↦ hex ⟨k, he.symm⟩
                        rw [Function.update_of_ne hne]; exact hoff j hex
                    · intro h; funext i; rw [h]
                      by_cases hik : i = k
                      · subst hik; simp
                      · have hne : reg i ≠ reg k := fun he ↦ hik (reg.injective he)
                        simp [Function.update_of_ne hik, Function.update_of_ne hne]
                  rw [if_congr (heq false) rfl rfl, if_congr (heq true) rfl rfl]
                · rw [ite_eq_right hoff]
                  have hne (b : Bool) : w ≠ Function.update z (reg k) b := fun h ↦
                    hoff fun j hj ↦ by
                      have hjk : j ≠ reg k := fun he ↦ hj ⟨k, he.symm⟩
                      rw [h, Function.update_of_ne hjk]
                  simp [hne false, hne true]
              · rw [ite_eq_right hall, ite_eq_right hall, ket_apply, ket_apply]
                by_cases hwz : w = z
                · subst hwz; simp
                · rw [ite_eq_right hwz]
                  by_cases hoff : ∀ j, (¬∃ i : Fin n, reg i = j) → w j = z j
                  · rw [ite_eq_left hoff]
                    have hne : w ∘ reg ≠ z ∘ reg := fun h ↦ hwz (funext fun j ↦ by
                      by_cases hex : ∃ i : Fin n, reg i = j
                      · rcases hex with ⟨i, rfl⟩; exact congrFun h i
                      · exact hoff j hex)
                    rw [ite_eq_right hne]
                  · rw [ite_eq_right hoff]
            rw [hplace_ket]
            by_cases hall : ∀ i : Fin n, i.1 < k.1 → z (reg i) = false
            · rw [ite_eq_left ⟨hzc, hall⟩, ite_eq_left hall]
            · rw [ite_eq_right (fun h ↦ hall h.2), ite_eq_right hall]
          rw [hstep_eq]
          have hdecomp (φ : Qubits N) (hφ : ∀ w, w ctrl ≠ false → φ.ofLp w = 0) :
              Circuit.eval (t.flatMap (ctrlFbnDirtyStep hn (fbnAngles (coordWalshCoeffs a Δx))
                ctrl reg dirty hc hd hcd)) φ =
              unitaryEquiv
                (place reg ((t.map (fbnStepGate (fbnAngles (coordWalshCoeffs a Δx)))).reverse.prod))
                φ := by
            have hd : φ = ∑ w : Fin N → Bool, φ.ofLp w • ket w := by
              ext u; simp [WithLp.ofLp_sum, ket_apply]
            conv_lhs => rw [hd]
            conv_rhs => rw [hd]
            simp only [map_sum, map_smul]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            by_cases hwc : w ctrl = false
            · rw [ih w hwc]
            · rw [hφ w hwc, zero_smul, zero_smul]
          refine hdecomp _ fun w hwc ↦ ?_
          rw [unitaryEquiv_ket_apply, place_apply]
          have hnot_off : ¬∀ j, (¬∃ i : Fin n, reg i = j) → w j = z j := fun hoff ↦
            hwc ((hoff ctrl (fun ⟨i, hi⟩ ↦ hc i hi)).trans hzc)
          rw [ite_eq_right hnot_off]
      exact hlist (List.finRange n) x hxc
    rw [hfbn]
    have hH_place : ∀ (φ : Qubits N), (∀ w, w ctrl ≠ false → φ.ofLp w = 0) →
        Circuit.eval (ctrlHadamardLayerCircuit false ctrl reg hc) φ =
          unitaryEquiv (place reg (hadamardLayerFull n).matrix) φ := by
      intro φ hφ
      have hd : φ = ∑ w : Fin N → Bool, φ.ofLp w • ket w := by
        ext u; simp [WithLp.ofLp_sum, ket_apply]
      conv_lhs => rw [hd]
      conv_rhs => rw [hd]
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hwc : w ctrl = false
      · congr 1
        rw [eval_ctrlHadamardLayerCircuit_ket, ite_eq_left hwc, eval_hadamardLayerCircuit_ket]
        ext u
        rw [unitaryEquiv_ket_apply, place_apply]
        have hfull := congrArg (fun ψ : Qubits n ↦ ψ.ofLp (u ∘ reg))
          (eval_hadamardLayerFull_ket (w ∘ reg))
        rw [show ((hadamardLayerFull n).eval (ket (w ∘ reg))).ofLp (u ∘ reg) =
            ((hadamardLayerFull n).matrix : Matrix _ _ ℂ) (u ∘ reg) (w ∘ reg) from
          unitaryEquiv_ket_apply (hadamardLayerFull n).matrix (w ∘ reg) (u ∘ reg)] at hfull
        rw [hfull]
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
          Finset.sum_apply, ket_apply, mul_ite, mul_one, mul_zero, Function.comp_apply]
        by_cases hoff : ∀ j, (¬∃ i : Fin n, reg i = j) → u j = w j
        · rw [ite_eq_left hoff]
          congr 1
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          have heq : (u = fun j ↦ if h : ∃ i : Fin n, reg i = j then y h.choose else w j) ↔
              u ∘ reg = y := by
            constructor
            · intro h; funext i; rw [Function.comp_apply, h]; dsimp only
              have hex : ∃ j : Fin n, reg j = reg i := ⟨i, rfl⟩
              rw [dite_eq_left hex, reg.injective hex.choose_spec]
            · intro h; funext j
              by_cases hex : ∃ i : Fin n, reg i = j
              · rw [dite_eq_left hex]
                have := congrFun h hex.choose
                simpa [Function.comp_apply, hex.choose_spec] using this
              · rw [dite_eq_right hex]; exact hoff j hex
          rw [if_congr heq rfl rfl]
        · rw [ite_eq_right hoff]
          have hzero : ∀ y : Fin n → Bool,
              u ≠ (fun j ↦ if h : ∃ i : Fin n, reg i = j then y h.choose else w j) :=
            fun y h ↦ hoff fun j hj ↦ by rw [h]; dsimp only; rw [dite_eq_right hj]
          simp [hzero]
      · rw [hφ w hwc, zero_smul, zero_smul]
    refine hH_place _ fun w hwc ↦ ?_
    rw [unitaryEquiv_ket_apply, place_apply]
    have hnot_off : ¬∀ j, (¬∃ i : Fin n, reg i = j) → w j = x j := fun hoff ↦
      hwc ((hoff ctrl (fun ⟨i, hi⟩ ↦ hc i hi)).trans hxc)
    rw [ite_eq_right hnot_off]
  · rw [ite_eq_right hxc]
    have hxt : x ctrl = true := by cases hx : x ctrl <;> simp_all
    exact eval_ctrlCoordSuperpositionCircuit_ket_inactive hn a Δx ctrl reg dirty hc hd hcd x hxt

theorem unitaryEquiv_coordSuperpositionGate_zero {n : ℕ} (hn : 2 ≤ n) (a Δx : ℝ)
    (hv : (WithLp.toLp 2 fun k : Fin n → Bool ↦ ((a + (bitsToNat k : ℝ) * Δx : ℝ) : ℂ)) ≠ 0) :
    let v : Qubits n := WithLp.toLp 2 fun k ↦ ((a + (bitsToNat k : ℝ) * Δx : ℝ) : ℂ)
    unitaryEquiv (coordSuperpositionGate a Δx) (ketZero n) = (‖v‖⁻¹ : ℂ) • v := by
  intro v
  let N := 1 + n + (n - 2)
  let ctrl : Fin N := ⟨0, by omega⟩
  let reg : Fin n ↪ Fin N := csShiftEmb 1 (by omega)
  let dirty : Fin (n - 2) ↪ Fin N := csShiftEmb (1 + n) (by omega)
  have hc : ∀ i : Fin n, reg i ≠ ctrl := fun i h ↦ by
    have hv := congrArg Fin.val h; dsimp only [reg, ctrl] at hv; rw [csShiftEmb_apply] at hv
    dsimp only at hv; omega
  have hd : ∀ i j, reg i ≠ dirty j := fun i j h ↦ by
    have hv := congrArg Fin.val h; have := i.2
    dsimp only [reg, dirty] at hv; rw [csShiftEmb_apply, csShiftEmb_apply] at hv
    dsimp only at hv; omega
  have hcd : ∀ j, dirty j ≠ ctrl := fun j h ↦ by
    have hv := congrArg Fin.val h; dsimp only [dirty, ctrl] at hv; rw [csShiftEmb_apply] at hv
    dsimp only at hv; omega
  have h1 := eval_ctrlCoordSuperpositionCircuit_ket_active hn a Δx hv ctrl reg dirty hc hd hcd
    (zeroBits N) rfl (fun _ ↦ rfl)
  have h2 := eval_ctrlCoordSuperpositionCircuit_eq_place hn a Δx ctrl reg dirty hc hd hcd
    (zeroBits N)
  rw [show zeroBits N ctrl = false from rfl, ite_eq_left rfl] at h2
  ext k
  have hEq := congrArg (fun φ : Qubits N ↦
    φ.ofLp (fun w ↦ if h : ∃ i : Fin n, reg i = w then k h.choose else false)) (h2.symm.trans h1)
  rw [unitaryEquiv_ket_apply, place_apply] at hEq
  have hoff : ∀ j, (¬∃ i : Fin n, reg i = j) →
      (if h : ∃ i : Fin n, reg i = j then k h.choose else false) = zeroBits N j := fun j hj ↦ by
    rw [dite_eq_right hj]; rfl
  have hcomp_k : (fun w ↦ if h : ∃ i : Fin n, reg i = w then k h.choose else false) ∘ reg = k := by
    funext i; simp only [Function.comp_apply]
    have hex : ∃ j : Fin n, reg j = reg i := ⟨i, rfl⟩
    rw [dite_eq_left hex, reg.injective hex.choose_spec]
  have hcomp_0 : zeroBits N ∘ reg = zeroBits n := rfl
  rw [ite_eq_left hoff, hcomp_k, hcomp_0] at hEq
  rw [ketZero_eq, unitaryEquiv_ket_apply, hEq]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, mul_ite, mul_one, mul_zero]
  have hinj : ∀ y : Fin n → Bool,
      ((fun w ↦ if h : ∃ i : Fin n, reg i = w then k h.choose else false) =
        (fun w ↦ if h : ∃ i : Fin n, reg i = w then y h.choose else zeroBits N w)) ↔ k = y := by
    intro y
    constructor
    · intro h; funext i
      have hi := congrFun h (reg i)
      have hex : ∃ j : Fin n, reg j = reg i := ⟨i, rfl⟩
      rw [dite_eq_left hex, dite_eq_left hex, reg.injective hex.choose_spec] at hi; exact hi
    · intro h; subst h; rfl
  simp_rw [hinj]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ k)]

end Papers.arxiv_2411_01131
