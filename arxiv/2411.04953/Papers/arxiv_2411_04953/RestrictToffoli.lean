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

public import Papers.arxiv_2411_04953.Bootstrapping
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma `RESTRICT` and Branch 2 of Removing Toffoli Gates (`|S_N| ≤ 2^{(1-ε)N}`)

This module formalizes the positive half of Section 3.1 ("Removing Toffoli Gates",
`main.tex:427-442`) of Daniel Grier and Jackson Morris, *"Quantum Threshold is Powerful"*
(`arXiv:2411.04953`):

* **Lemma `RESTRICT` (`lemma_restrict`, `lemma_restrict_log`, `main.tex:427-433`)**: for any
  nonempty `S ⊆ {0, 1}^n`, there exist `s ∈ S` and `I ⊆ Fin n` with `2 ^ |I| ≤ |S|`
  (`|I| ≤ Nat.log 2 |S|`) such that `s` is the unique element of `S` agreeing with `s` on `I`.
* **Exact depth-`1` Toffoli simulation (`exists_exact_genToffoli_of_small_family`,
  `main.tex:434-439`)**: whenever `0 < |S_N| ≤ 2^{(1-ε)N}` (`0 < ε < 1`), every generalized
  Toffoli gate `genToffoli m` is simulated exactly in depth `1` and size `1` over
  `qncParityFamilyGates S` using `≤ ⌈(m + 1) / ε⌉` clean ancillas.
* **Branch 2 of Corollary `main.tex:440-442` (`corollary_remove_toffoli_small`)**: substituting
  these depth-`1` Toffoli simulations into `gridCircuit` yields a depth-`≤ 4`,
  size-`≤ n + 3 * gridColumns n (S n)` `QNC_{{S_m}}` circuit preparing an
  `(8 * |S n| / 2 ^ n)`-approximate `n`-nekomata (with the repaired `O(|S n| / 2 ^ n)` error
  matching Theorem `GRID`).

## Main definitions

* `restrictToffoliCircuit`: depth-`1`, size-`1` exact `QNC_{{S_N}}` implementation of
  `genToffoli m` from a restriction witness `(s, I)`.

## Main results

* `lemma_restrict`, `lemma_restrict_log`: Lemma `RESTRICT` (`main.tex:427-433`).
* `exists_exact_genToffoli_of_small_family`: exact depth-`1` Toffoli simulation over
  `qncParityFamilyGates S`.
* `corollary_remove_toffoli_small`: Branch 2 of Corollary `main.tex:440-442`.
-/

public section

namespace Papers.arxiv_2411_04953

open Cslib.Quantum Matrix

/-! ### Lemma `RESTRICT` (`main.tex:427-433`) -/

/-- **Lemma `RESTRICT` (`main.tex:427-433`)**: for every nonempty `S ⊆ {0, 1}^n`, there exist
`s ∈ S` and a subset of coordinates `I ⊆ Fin n` with `2 ^ |I| ≤ |S|` such that `s` is the unique
element of `S` agreeing with `s` on `I`. -/
theorem lemma_restrict {n : ℕ} (S : Finset (Fin n → Bool)) (hS : S.Nonempty) :
    ∃ (s : Fin n → Bool) (I : Finset (Fin n)),
      s ∈ S ∧ 2 ^ I.card ≤ S.card ∧
      ∀ x ∈ S, (∀ i ∈ I, x i = s i) → x = s := by
  classical
  have hstrong : ∀ (k : ℕ) (T : Finset (Fin n → Bool)), T.card = k → T.Nonempty →
      ∃ (s : Fin n → Bool) (I : Finset (Fin n)),
        s ∈ T ∧ 2 ^ I.card ≤ T.card ∧
        ∀ x ∈ T, (∀ i ∈ I, x i = s i) → x = s := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro T hcard hTne
      by_cases h1 : k ≤ 1
      · have hcard1 : T.card = 1 := by
          have := hTne.card_pos; omega
        obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hcard1
        exact ⟨s, ∅, Finset.mem_singleton_self s, by simp,
          fun x hx _ => Finset.mem_singleton.mp hx⟩
      · have hgt : 1 < T.card := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hab
        let T₀ := T.filter fun x => x i₀ = false
        let T₁ := T.filter fun x => x i₀ = true
        have hsum : T₀.card + T₁.card = T.card := by
          have hdisj : Disjoint T₀ T₁ := by
            rw [Finset.disjoint_left]
            intro x hx0 hx1
            have h0 := (Finset.mem_filter.mp hx0).2
            have h1 := (Finset.mem_filter.mp hx1).2
            rw [h0] at h1; exact Bool.noConfusion h1
          have hunion : T₀ ∪ T₁ = T := by
            ext x
            simp only [T₀, T₁, Finset.mem_union, Finset.mem_filter]
            cases x i₀ <;> simp
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hne0 : T₀.Nonempty := by
          cases ha0 : a i₀
          · exact ⟨a, Finset.mem_filter.mpr ⟨ha, ha0⟩⟩
          · have hb0 : b i₀ = false := Bool.eq_false_iff.mpr fun h => hi₀ (ha0.trans h.symm)
            exact ⟨b, Finset.mem_filter.mpr ⟨hb, hb0⟩⟩
        have hne1 : T₁.Nonempty := by
          cases ha0 : a i₀
          · have hb1 : b i₀ = true := Bool.eq_true_of_not_eq_false fun h => hi₀ (ha0.trans h.symm)
            exact ⟨b, Finset.mem_filter.mpr ⟨hb, hb1⟩⟩
          · exact ⟨a, Finset.mem_filter.mpr ⟨ha, ha0⟩⟩
        have hchoose : ∃ (b₀ : Bool),
            let U := T.filter fun x => x i₀ = b₀
            U.Nonempty ∧ 2 * U.card ≤ T.card := by
          by_cases hle : T₀.card ≤ T₁.card
          · exact ⟨false, hne0, by change 2 * T₀.card ≤ T.card; omega⟩
          · exact ⟨true, hne1, by change 2 * T₁.card ≤ T.card; omega⟩
        obtain ⟨b₀, hUne, hU2⟩ := hchoose
        set U := T.filter fun x => x i₀ = b₀
        have hUlt : U.card < k := by
          have := hUne.card_pos; omega
        obtain ⟨s, I', hsU, hpow, huniq⟩ := ih U.card hUlt U rfl hUne
        have hsT : s ∈ T := (Finset.mem_filter.mp hsU).1
        have hsi₀ : s i₀ = b₀ := (Finset.mem_filter.mp hsU).2
        refine ⟨s, insert i₀ I', hsT, ?_, ?_⟩
        · calc
            2 ^ (insert i₀ I').card ≤ 2 ^ (I'.card + 1) :=
              Nat.pow_le_pow_right (by decide) (Finset.card_insert_le i₀ I')
            _ = 2 * 2 ^ I'.card := by rw [pow_succ']
            _ ≤ 2 * U.card := Nat.mul_le_mul_left 2 hpow
            _ ≤ T.card := hU2
        · intro x hxT hagree
          have hxi₀ : x i₀ = b₀ := (hagree i₀ (Finset.mem_insert_self i₀ I')).trans hsi₀
          exact huniq x (Finset.mem_filter.mpr ⟨hxT, hxi₀⟩) fun i hi =>
            hagree i (Finset.mem_insert_of_mem hi)
  exact hstrong S.card S rfl hS

/-- Logarithmic form of Lemma `RESTRICT`: `|I| ≤ Nat.log 2 |S|` (`main.tex:429`). -/
theorem lemma_restrict_log {n : ℕ} (S : Finset (Fin n → Bool)) (hS : S.Nonempty) :
    ∃ (s : Fin n → Bool) (I : Finset (Fin n)),
      s ∈ S ∧ I.card ≤ Nat.log 2 S.card ∧
      ∀ x ∈ S, (∀ i ∈ I, x i = s i) → x = s := by
  obtain ⟨s, I, hs, hpow, huniq⟩ := lemma_restrict S hS
  exact ⟨s, I, hs, Nat.le_log_of_pow_le one_lt_two hpow, huniq⟩

/-! ### Exact Depth-`1` Generalized Toffoli from a Restriction Witness (`main.tex:434-439`) -/

private noncomputable def toggleLayer {N : ℕ} (mask : Fin N → Bool) : LayeredCircuit N :=
  LayeredCircuit.ofSingles
    ((List.finRange N).map fun q =>
      ⟨1, if mask q then Gate.not else 1,
        ⟨fun _ => q, fun a b _ => Subsingleton.elim a b⟩⟩)
    (fun g hg => by obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg; rfl)

private theorem eval_toggleLayer_ket {N : ℕ} (mask x : Fin N → Bool) :
    (toggleLayer mask).eval (ket x) = ket (fun q => x q ^^ mask q) := by
  have hsingle (q : Fin N) (b : Bool) (u : Fin N → Bool) :
      (⟨1, if b then Gate.not else 1,
          ⟨fun _ => q, fun a c _ => Subsingleton.elim a c⟩⟩ : PlacedGate N).eval (ket u) =
        ket (Function.update u q (u q ^^ b)) := by
    ext y
    rw [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single u]
    · rw [ket_apply, ite_eq_left rfl, mul_one, PlacedGate.matrix_apply, ket_apply]
      have hw (i : Fin 1) :
          (⟨fun _ => q, fun a c _ => Subsingleton.elim a c⟩ : Fin 1 ↪ Fin N) i = q := rfl
      by_cases hb : b = true
      · subst hb
        simp only [↓reduceIte, Gate.not_apply, Bool.xor_true, Function.comp_def, hw]
        by_cases hy : y = Function.update u q (!u q)
        · subst hy
          have hoff : ∀ j, (¬∃ _ : Fin 1, q = j) → Function.update u q (!u q) j = u j :=
            fun j hj => Function.update_of_ne (fun h => hj ⟨0, h.symm⟩) _ _
          rw [ite_eq_left rfl, ite_eq_left hoff, ite_eq_left (funext fun _ => by simp)]
        · rw [ite_eq_right hy]
          by_cases hoff : ∀ j, (¬∃ _ : Fin 1, q = j) → y j = u j
          · rw [ite_eq_left hoff]
            refine ite_eq_right fun h => hy (funext fun j => ?_)
            by_cases hj : j = q
            · subst hj; simpa using congrFun h 0
            · rw [Function.update_of_ne hj]; exact hoff j fun ⟨_, hq⟩ => hj hq.symm
          · rw [ite_eq_right hoff]
      · have hbf : b = false := Bool.eq_false_iff.mpr hb
        subst hbf
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Function.update_eq_self,
          Submonoid.coe_one, Matrix.one_apply, Function.comp_def, hw]
        by_cases hy : y = u
        · subst hy; simp
        · rw [ite_eq_right hy]
          by_cases hoff : ∀ j, (¬∃ _ : Fin 1, q = j) → y j = u j
          · rw [ite_eq_left hoff]
            refine ite_eq_right fun h => hy (funext fun j => ?_)
            by_cases hj : j = q
            · subst hj; simpa using congrFun h 0
            · exact hoff j fun ⟨_, hq⟩ => hj hq.symm
          · rw [ite_eq_right hoff]
    · intro z _ hz; rw [ket_apply, ite_eq_right hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hlist : ∀ (ls : List (Fin N)) (hnd : ls.Nodup) (u : Fin N → Bool),
      Circuit.eval (ls.map fun q =>
        (⟨1, if mask q then Gate.not else 1,
          ⟨fun _ => q, fun a c _ => Subsingleton.elim a c⟩⟩ : PlacedGate N)) (ket u) =
      ket (fun q => if q ∈ ls then u q ^^ mask q else u q) := by
    intro ls
    induction ls with
    | nil => intro _ u; simp
    | cons q rest ih =>
      intro hnd u
      obtain ⟨hqnot, hnd'⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, Circuit.eval_cons, hsingle, ih hnd']
      congr 1; funext r
      by_cases hr : r = q
      · subst hr; simp [hqnot]
      · simp [hr]
  rw [toggleLayer, LayeredCircuit.eval_eq, LayeredCircuit.toCircuit_ofSingles,
    hlist (List.finRange N) (List.nodup_finRange N) x]
  congr 1; funext q; simp

/-- Depth-`1`, size-`1` circuit on `(m + 1) + a` qubits implementing `genToffoli m` from a single
`parityRestrictedGate S` gate on `N = (m + 1) + a` qubits given a wire bijection `π` and
restriction witness `s ∈ S`. -/
noncomputable def restrictToffoliCircuit {m a N : ℕ} (S : Finset (Fin N → Bool))
    (π : Fin ((m + 1) + a) ≃ Fin N) (s : Fin N → Bool) :
    LayeredCircuit ((m + 1) + a) :=
  let mask : Fin ((m + 1) + a) → Bool := fun j =>
    if j.1 < m + 1 then !s (π j) else s (π j)
  let hWire : Fin ((m + 1) + a) := Fin.castAdd a (Fin.last m)
  let hGate : LayeredCircuit ((m + 1) + a) := LayeredCircuit.singleQubitGate Gate.hadamard hWire
  let usGate : LayeredCircuit ((m + 1) + a) :=
    LayeredCircuit.singleGate ⟨N, parityRestrictedGate S, π.symm.toEmbedding⟩
  LayeredCircuit.seq [hGate, toggleLayer mask, usGate, toggleLayer mask, hGate]

theorem depth_restrictToffoliCircuit {m a N : ℕ} (S : Finset (Fin N → Bool))
    (π : Fin ((m + 1) + a) ≃ Fin N) (s : Fin N → Bool) :
    (restrictToffoliCircuit S π s).depth = 1 := by
  simp [restrictToffoliCircuit, toggleLayer]

theorem size_restrictToffoliCircuit {m a N : ℕ} (S : Finset (Fin N → Bool))
    (π : Fin ((m + 1) + a) ≃ Fin N) (s : Fin N → Bool) :
    (restrictToffoliCircuit S π s).size = 1 := by
  simp [restrictToffoliCircuit, toggleLayer]

theorem isOver_restrictToffoliCircuit {m a N : ℕ} {B : Set (Σ k, Gate k)}
    (S : Finset (Fin N → Bool)) (hUS : (⟨N, parityRestrictedGate S⟩ : Σ k, Gate k) ∈ B)
    (π : Fin ((m + 1) + a) ≃ Fin N) (s : Fin N → Bool) :
    (restrictToffoliCircuit S π s).IsOver B := by
  refine LayeredCircuit.isOver_seq fun E hE => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl
  · exact LayeredCircuit.isOver_singleQubitGate B _ _
  · exact LayeredCircuit.isOver_ofSingles B _ _
  · exact LayeredCircuit.isOver_singleGate hUS
  · exact LayeredCircuit.isOver_ofSingles B _ _
  · exact LayeredCircuit.isOver_singleQubitGate B _ _

theorem exactImplements_restrictToffoliCircuit {m a N : ℕ} (S : Finset (Fin N → Bool))
    (π : Fin ((m + 1) + a) ≃ Fin N) (s : Fin N → Bool) (I : Finset (Fin N))
    (hs : s ∈ S) (huniq : ∀ x ∈ S, (∀ i ∈ I, x i = s i) → x = s)
    (hI_anc : ∀ i ∈ I, m + 1 ≤ (π.symm i).1) :
    ExactImplements (genToffoli m) (restrictToffoliCircuit S π s) := by
  rw [exactImplements_iff]
  intro ψ
  rw [← sum_smul_ket ψ, embedZero_eq_embedState, embedZero_eq_embedState]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun w _ => congrArg (ψ.ofLp w • ·) ?_
  rw [← embedZero_eq_embedState, ← embedZero_eq_embedState, ← snocBit_initBits_last w,
    eval_genToffoli_ket, embedZero_ket, embedZero_ket]
  set x := initBits w
  set b := w (Fin.last m)
  let mask : Fin ((m + 1) + a) → Bool := fun j => if j.1 < m + 1 then !s (π j) else s (π j)
  let hWire : Fin ((m + 1) + a) := Fin.castAdd a (Fin.last m)
  -- Action of `toggleLayer mask ; U_S ; toggleLayer mask` on `ket (inputPad (m + 1) a (snocBit x
  -- c))`.
  have hmid (c : Bool) :
      (toggleLayer mask).eval
        ((LayeredCircuit.singleGate ⟨N, parityRestrictedGate S, π.symm.toEmbedding⟩).eval
          ((toggleLayer mask).eval (ket (inputPad (m + 1) a (snocBit x c))))) =
      (if c = true ∧ ∀ i : Fin m, x i = true then (-1 : ℂ) else 1) •
        ket (inputPad (m + 1) a (snocBit x c)) := by
    rw [eval_toggleLayer_ket]
    let u : Fin ((m + 1) + a) → Bool := fun q => inputPad (m + 1) a (snocBit x c) q ^^ mask q
    have hus : (LayeredCircuit.singleGate ⟨N, parityRestrictedGate S, π.symm.toEmbedding⟩).eval
        (ket u) = (if (u ∘ π.symm) ∈ S then (-1 : ℂ) else 1) • ket u := by
      ext y
      rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_singleGate, PlacedGate.matrix_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
      have hall : ∀ j : Fin ((m + 1) + a),
          (¬∃ k : Fin N, π.symm.toEmbedding k = j) → y j = u j := fun j hj =>
        absurd ⟨π j, by simp⟩ hj
      rw [ite_eq_left hall, parityRestrictedGate_apply]
      have hyeq : y ∘ π.symm.toEmbedding = u ∘ π.symm.toEmbedding ↔ y = u :=
        ⟨fun h => funext fun q => by
          have := congrFun h (π q); simpa using this, fun h => h ▸ rfl⟩
      rw [if_congr hyeq rfl rfl]
      by_cases hyu : y = u
      · subst hyu; simp
      · simp [hyu]
    rw [hus, map_smul, eval_toggleLayer_ket]
    have hinv : (fun q => u q ^^ mask q) = inputPad (m + 1) a (snocBit x c) := by
      funext q; dsimp only [u]; cases inputPad (m + 1) a (snocBit x c) q <;> cases mask q <;> decide
    rw [hinv]
    congr 1
    have hmem_iff : (u ∘ π.symm) ∈ S ↔ c = true ∧ ∀ i : Fin m, x i = true := by
      have hIeq : ∀ i ∈ I, (u ∘ π.symm) i = s i := fun i hi => by
        dsimp only [Function.comp_apply, u, mask]
        have hge : m + 1 ≤ (π.symm i).1 := hI_anc i hi
        have hlt : ¬((π.symm i).1 < m + 1) := by omega
        rw [inputPad_apply, dite_eq_right hlt, ite_eq_right hlt, Equiv.apply_symm_apply,
          Bool.false_xor]
      constructor
      · intro hSmem
        have heqs : u ∘ π.symm = s := huniq (u ∘ π.symm) hSmem hIeq
        have hinput (k : Fin (m + 1)) : snocBit x c k = true := by
          have hk := congrFun heqs (π (Fin.castAdd a k))
          simp only [Function.comp_apply, Equiv.symm_apply_apply, u, mask, inputPad_apply,
            Fin.val_castAdd, Fin.isLt, ↓reduceDIte, ↓reduceIte] at hk
          have hfin : (⟨k.1, k.isLt⟩ : Fin (m + 1)) = k := Fin.ext rfl
          rw [hfin] at hk
          cases hsn : snocBit x c k <;> cases hs0 : s (π (Fin.castAdd a k)) <;> simp_all
        refine ⟨by simpa [snocBit_last] using hinput (Fin.last m),
          fun i => by simpa [snocBit_apply] using hinput i.castSucc⟩
      · rintro ⟨hc, hx⟩
        have heqs : u ∘ π.symm = s := funext fun q => by
          dsimp only [Function.comp_apply, u, mask]
          by_cases hlt : (π.symm q).1 < m + 1
          · rw [inputPad_apply, dite_eq_left hlt, ite_eq_left hlt, Equiv.apply_symm_apply]
            have hsn : snocBit x c ⟨(π.symm q).1, hlt⟩ = true := by
              refine Fin.lastCases ?_ (fun i => ?_) (⟨(π.symm q).1, hlt⟩ : Fin (m + 1))
              · simp [hc]
              · simp [snocBit_apply, hx i]
            rw [hsn]; cases s q <;> decide
          · rw [inputPad_apply, dite_eq_right hlt, ite_eq_right hlt, Equiv.apply_symm_apply,
              Bool.false_xor]
        rw [heqs]; exact hs
    exact if_congr hmem_iff rfl rfl
  -- Conjugate `hmid` by Hadamard on `hWire = Fin.castAdd a (Fin.last m)`.
  have hupd (c d : Bool) :
      Function.update (inputPad (m + 1) a (snocBit x c)) hWire d =
        inputPad (m + 1) a (snocBit x d) := by
    funext q
    by_cases hq : q = hWire
    · subst hq
      rw [Function.update_self, inputPad_apply, dite_eq_left (by simp [hWire])]
      have hfin : (⟨hWire.1, by simp [hWire]⟩ : Fin (m + 1)) = Fin.last m :=
        Fin.ext (by simp [hWire])
      rw [hfin, snocBit_last]
    · rw [Function.update_of_ne hq, inputPad_apply, inputPad_apply]
      by_cases hlt : q.1 < m + 1
      · rw [dite_eq_left hlt, dite_eq_left hlt]
        have hne : (⟨q.1, hlt⟩ : Fin (m + 1)) ≠ Fin.last m := fun h =>
          hq (Fin.ext (by simpa [hWire] using congrArg Fin.val h))
        obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hne
        rw [← hi, snocBit_apply, snocBit_apply, Fin.snoc_castSucc, Fin.snoc_castSucc]
      · rw [dite_eq_right hlt, dite_eq_right hlt]
  have hbit (c : Bool) : inputPad (m + 1) a (snocBit x c) hWire = c := by
    rw [inputPad_apply, dite_eq_left (by simp [hWire])]
    have hfin : (⟨hWire.1, by simp [hWire]⟩ : Fin (m + 1)) = Fin.last m :=
      Fin.ext (by simp [hWire])
    rw [hfin, snocBit_last]
  have hH_eval (z : Fin ((m + 1) + a) → Bool) :
      (LayeredCircuit.singleQubitGate Gate.hadamard hWire).eval (ket z) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          (ket (Function.update z hWire false) +
            (if z hWire then (-1 : ℂ) else 1) • ket (Function.update z hWire true)) := by
    ext y
    rw [LayeredCircuit.eval_ket_apply, singleQubitGate_matrix, WithLp.ofLp_smul, Pi.smul_apply,
      WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      ket_apply, ket_apply]
    by_cases hrest : ∀ j : Fin ((m + 1) + a), j ≠ hWire → y j = z j
    · rw [ite_eq_left hrest]
      have hyf : (y = Function.update z hWire false) ↔ y hWire = false :=
        ⟨fun h => by rw [h, Function.update_self], fun h => funext fun j => by
          by_cases hj : j = hWire
          · subst hj; simpa using h
          · rw [Function.update_of_ne hj]; exact hrest j hj⟩
      have hyt : (y = Function.update z hWire true) ↔ y hWire = true :=
        ⟨fun h => by rw [h, Function.update_self], fun h => funext fun j => by
          by_cases hj : j = hWire
          · subst hj; simpa using h
          · rw [Function.update_of_ne hj]; exact hrest j hj⟩
      rw [if_congr hyf rfl rfl, if_congr hyt rfl rfl, Gate.hadamard_apply]
      cases hy : y hWire <;> cases hz : z hWire <;> simp
    · rw [ite_eq_right hrest]
      have hF : y ≠ Function.update z hWire false := fun h => hrest fun j hj => by
        rw [h, Function.update_of_ne hj]
      have hT : y ≠ Function.update z hWire true := fun h => hrest fun j hj => by
        rw [h, Function.update_of_ne hj]
      rw [ite_eq_right hF, ite_eq_right hT]; simp
  simp only [restrictToffoliCircuit, LayeredCircuit.eval_seq_cons, LayeredCircuit.eval_seq_nil]
  change (LayeredCircuit.singleQubitGate Gate.hadamard hWire).eval
      ((toggleLayer mask).eval
        ((LayeredCircuit.singleGate ⟨N, parityRestrictedGate S, π.symm.toEmbedding⟩).eval
          ((toggleLayer mask).eval
            ((LayeredCircuit.singleQubitGate Gate.hadamard hWire).eval
              (ket (inputPad (m + 1) a (snocBit x b))))))) = _
  rw [hH_eval, hbit, hupd, hupd]
  simp only [map_smul, map_add, hmid false, hmid true]
  simp only [Bool.false_eq_true, false_and, ↓reduceIte, one_smul, true_and, hH_eval, hbit, hupd]
  have hnorm2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast; rfl
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2 = 1 := by
    rw [hnorm2]; norm_num
  by_cases hx : ∀ i : Fin m, x i = true
  · have hdec : decide (∀ i : Fin m, x i = true) = true := decide_eq_true hx
    have hite : (if ∀ i : Fin m, x i = true then (-1 : ℂ) else 1) = -1 := ite_eq_left hx
    rw [hdec, hite]
    cases b
    · simp only [Bool.false_eq_true, Bool.false_xor, ↓reduceIte, smul_smul, smul_add]
      calc
        _ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2) •
              ket (inputPad (m + 1) a (snocBit x true)) := by module
        _ = _ := by rw [h2, one_smul]
    · simp only [Bool.true_xor, Bool.not_true, ↓reduceIte, smul_smul, smul_add]
      calc
        _ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2) •
              ket (inputPad (m + 1) a (snocBit x false)) := by module
        _ = _ := by rw [h2, one_smul]
  · have hdec : decide (∀ i : Fin m, x i = true) = false := decide_eq_false hx
    have hite : (if ∀ i : Fin m, x i = true then (-1 : ℂ) else 1) = 1 := ite_eq_right hx
    rw [hdec, hite]
    cases b
    · simp only [Bool.false_eq_true, Bool.false_xor, ↓reduceIte, smul_smul, smul_add]
      calc
        _ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2) •
              ket (inputPad (m + 1) a (snocBit x false)) := by module
        _ = _ := by rw [h2, one_smul]
    · simp only [Bool.xor_false, ↓reduceIte, smul_smul, smul_add]
      calc
        _ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2) •
              ket (inputPad (m + 1) a (snocBit x true)) := by module
        _ = _ := by rw [h2, one_smul]

/-- **Exact depth-`1` generalized Toffoli simulation over `qncParityFamilyGates S`
(`main.tex:434-439`)**: whenever `0 < |S_N| ≤ 2^{(1-ε)N}` (`0 < ε < 1`), every `genToffoli m` is
implemented exactly in depth `1`, size `1` using at most `⌈(m + 1) / ε⌉` clean ancillas. -/
theorem exists_exact_genToffoli_of_small_family (S : ∀ N, Finset (Fin N → Bool))
    {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1)
    (hNe : ∀ N, 0 < N → (S N).Nonempty)
    (hSmall : ∀ N, 0 < N → ((S N).card : ℝ) ≤ (2 : ℝ) ^ ((1 - ε) * (N : ℝ)))
    (m : ℕ) :
    ∃ (a : ℕ) (C : LayeredCircuit ((m + 1) + a)),
      a ≤ Nat.ceil (((m + 1 : ℕ) : ℝ) / ε) ∧
      C.depth = 1 ∧ C.size = 1 ∧
      C.IsOver (qncParityFamilyGates S) ∧
      ExactImplements (genToffoli m) C := by
  classical
  let N : ℕ := max 1 (Nat.ceil (((m + 1 : ℕ) : ℝ) / ε))
  have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  obtain ⟨s, I, hs, hpow, huniq⟩ := lemma_restrict (S N) (hNe N hNpos)
  have hI_le : I.card + (m + 1) ≤ N := by
    have hpowR : (2 : ℝ) ^ (I.card : ℝ) ≤ (2 : ℝ) ^ ((1 - ε) * (N : ℝ)) := by
      have h1 : (2 : ℝ) ^ (I.card : ℝ) = ((2 ^ I.card : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; norm_cast
      rw [h1]
      exact (Nat.cast_le.mpr hpow).trans (hSmall N hNpos)
    have hI_real : (I.card : ℝ) ≤ (1 - ε) * (N : ℝ) :=
      (Real.rpow_le_rpow_left_iff one_lt_two).mp hpowR
    have hN_ge : (((m + 1 : ℕ) : ℝ) / ε) ≤ (N : ℝ) := by
      have h1 : (((m + 1 : ℕ) : ℝ) / ε) ≤ (Nat.ceil (((m + 1 : ℕ) : ℝ) / ε) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (((m + 1 : ℕ) : ℝ) / ε) : ℝ) ≤ (N : ℝ) :=
        Nat.cast_le.mpr (le_max_right _ _)
      linarith
    have hm_real : ((m + 1 : ℕ) : ℝ) ≤ (N : ℝ) * ε := (div_le_iff₀ hε0).mp hN_ge
    have hsum_real : ((I.card + (m + 1) : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast at hm_real ⊢; linarith
    exact_mod_cast hsum_real
  let a : ℕ := N - (m + 1)
  have hma : (m + 1) + a = N := by omega
  -- Partition `Fin N` into `F_free` of size `m + 1` disjoint from `I`, and its complement of size
  -- `a`.
  have hcompl_card : m + 1 ≤ (Finset.univ \ I).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hcompl_card
  have hFcompl_card : (Finset.univ \ F).card = a := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hFcard]
  let eF : Fin (m + 1) ≃ {q : Fin N // q ∈ F} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hFcard])).symm
  let eC : Fin a ≃ {q : Fin N // q ∈ Finset.univ \ F} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hFcompl_card])).symm
  -- Build `π'` cleanly using `F` and `Finset.univ \ F` directly so `π'.symm i` is explicit!
  let π' : Fin ((m + 1) + a) ≃ Fin N :=
    { toFun := fun j =>
        if hj : j.1 < m + 1 then (eF ⟨j.1, hj⟩).1 else (eC ⟨j.1 - (m + 1), by omega⟩).1
      invFun := fun q =>
        if hq : q ∈ F then Fin.castAdd a (eF.symm ⟨q, hq⟩)
        else Fin.natAdd (m + 1) (eC.symm ⟨q, Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hq⟩⟩)
      left_inv := fun j => by
        dsimp only
        by_cases hj : j.1 < m + 1
        · rw [dite_eq_left hj, dite_eq_left (eF ⟨j.1, hj⟩).2]
          have : eF.symm ⟨(eF ⟨j.1, hj⟩).1, (eF ⟨j.1, hj⟩).2⟩ = ⟨j.1, hj⟩ :=
            eF.symm_apply_apply _
          rw [this]; exact Fin.ext rfl
        · rw [dite_eq_right hj]
          have hnotF : (eC ⟨j.1 - (m + 1), by omega⟩).1 ∉ F :=
            (Finset.mem_sdiff.mp (eC ⟨j.1 - (m + 1), by omega⟩).2).2
          rw [dite_eq_right hnotF]
          have : eC.symm ⟨(eC ⟨j.1 - (m + 1), by omega⟩).1, _⟩ = ⟨j.1 - (m + 1), by omega⟩ :=
            eC.symm_apply_apply _
          rw [this]; exact Fin.ext (by simp; omega)
      right_inv := fun q => by
        dsimp only
        by_cases hq : q ∈ F
        · rw [dite_eq_left hq, dite_eq_left (by simp only [Fin.val_castAdd]; exact (eF.symm ⟨q,
          hq⟩).isLt)]
          have : (⟨(Fin.castAdd a (eF.symm ⟨q, hq⟩)).1,
              by simp only [Fin.val_castAdd]; exact (eF.symm ⟨q, hq⟩).isLt⟩ : Fin (m + 1)) =
              eF.symm ⟨q, hq⟩ := Fin.ext rfl
          rw [this]; exact congrArg Subtype.val (eF.apply_symm_apply ⟨q, hq⟩)
        · rw [dite_eq_right hq, dite_eq_right (by simp only [Fin.val_natAdd]; omega)]
          have hqmem : q ∈ Finset.univ \ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hq⟩
          have : (⟨(Fin.natAdd (m + 1) (eC.symm ⟨q, hqmem⟩)).1 - (m + 1),
              by simp only [Fin.val_natAdd, Nat.add_sub_cancel_left]; exact (eC.symm ⟨q,
                hqmem⟩).isLt⟩ :
              Fin a) = eC.symm ⟨q, hqmem⟩ :=
            Fin.ext (by simp)
          rw [this]; exact congrArg Subtype.val (eC.apply_symm_apply ⟨q, hqmem⟩) }
  have hI_anc : ∀ i ∈ I, m + 1 ≤ (π'.symm i).1 := fun i hi => by
    have hnotF : i ∉ F := fun hiF => (Finset.mem_sdiff.mp (hFsub hiF)).2 hi
    change m + 1 ≤ (if hq : i ∈ F then Fin.castAdd a (eF.symm ⟨i, hq⟩)
      else Fin.natAdd (m + 1) (eC.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hq⟩⟩)).1
    rw [dite_eq_right hnotF]; simp
  refine ⟨a, restrictToffoliCircuit (S N) π' s, ?_,
    depth_restrictToffoliCircuit _ _ _, size_restrictToffoliCircuit _ _ _,
    isOver_restrictToffoliCircuit (S N) (Or.inr ⟨N, rfl⟩) π' s,
    exactImplements_restrictToffoliCircuit (S N) π' s I hs huniq hI_anc⟩
  have h1 : 1 ≤ Nat.ceil (((m + 1 : ℕ) : ℝ) / ε) := by
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    have hle : (((m + 1 : ℕ) : ℝ) / ε) ≤ 0 := Nat.ceil_eq_zero.mp h0
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / ε := by positivity
    linarith
  have hN_eq : N = Nat.ceil (((m + 1 : ℕ) : ℝ) / ε) := max_eq_right h1
  omega

/-- **Branch 2 of Corollary `main.tex:440-442` (`|S_N| ≤ 2^{(1-ε)N}`)**:
for any parity-restricted family `S` with `0 < |S_N| ≤ 2^{(1-ε)N}` (`0 < ε < 1`) and any `n` with
`16 * |S n| ≤ 2 ^ n`, there exists a depth-`≤ 4`, size-`≤ n + 3 * gridColumns n (S n).card` circuit
over `qncParityFamilyGates S` (with NO generalized Toffoli gates!) preparing an
`(8 * |S n| / 2 ^ n)`-approximate `n`-nekomata. -/
theorem corollary_remove_toffoli_small (S : ∀ N, Finset (Fin N → Bool))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hNe : ∀ N, 0 < N → (S N).Nonempty)
    (hSmall : ∀ N, 0 < N → ((S N).card : ℝ) ≤ (2 : ℝ) ^ ((1 - ε) * (N : ℝ)))
    {n : ℕ} (hn : 0 < n) (hPR : IsParityRestricted (S n))
    (hBound : 16 * (S n).card ≤ 2 ^ n) :
    ∃ (a : ℕ) (C : LayeredCircuit (n + a)),
      C.depth ≤ 4 ∧
      C.size ≤ n + 3 * gridColumns n (S n).card ∧
      C.IsOver (qncParityFamilyGates S) ∧
      IsApproxNekomata n a (8 * ((S n).card : ℝ) / (2 ^ n : ℝ))
        (C.eval (ket fun _ => false)) := by
  classical
  let m := gridColumns n (S n).card
  let N := n + n * m
  let G : LayeredCircuit N := gridCircuit hn (S n) m
  let B1 : Set (Σ k, Gate k) := { g | g ∈ qacParityFamilyGates S ∧ g.1 ≤ N }
  have hG_over_qac : G.IsOver (qacParityFamilyGates S) :=
    (isOver_gridCircuit hn (S n) m).mono fun g hg => by
      rcases hg with hqac | hqnc
      · exact Or.inl hqac
      · rcases hqnc with h12 | hEq
        · exact Or.inr (Or.inl h12)
        · exact Or.inr (Or.inr ⟨n, Set.mem_singleton_iff.mp hEq⟩)
  have hG_over : G.IsOver B1 := by
    rw [LayeredCircuit.isOver_iff]
    intro L hL g hg
    refine ⟨(LayeredCircuit.isOver_iff.mp hG_over_qac) L hL g hg, ?_⟩
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g.wires g.wires.injective
  let aMax : ℕ := Nat.ceil ((N : ℝ) / ε)
  have hsim : ∀ {k : ℕ} (U : Gate k),
      (⟨k, U⟩ : Σ r, Gate r) ∈ B1 →
      ∃ (aG : ℕ) (CG : LayeredCircuit (k + aG)),
        aG ≤ aMax ∧ CG.depth ≤ 1 ∧ CG.size ≤ 1 ∧
        CG.IsOver (qncParityFamilyGates S) ∧ ExactImplements U CG := by
    intro k U ⟨hg, hkN⟩
    rcases hg with hqac | hqncS
    · rcases hqac with h1 | ⟨r, hEq⟩
      · have hk1 : k = 1 := mem_singleQubitGates_iff.mp h1
        subst hk1
        refine ⟨0, LayeredCircuit.singleQubitGate U 0, Nat.zero_le _, by simp, by simp,
          LayeredCircuit.isOver_singleQubitGate _ _ _, exactImplements_iff.mpr fun ψ => ?_⟩
        rw [embedZero_zero, embedZero_zero, LayeredCircuit.eval_eq_unitaryEquiv]
        congr 2; apply Subtype.ext; ext y x
        have hA : ∀ j : Fin (1 + 0), j ≠ 0 → y j = x j :=
          fun j hj => absurd (Fin.ext (by omega)) hj
        rw [singleQubitGate_matrix, ite_eq_left hA]
        have hy : (fun _ : Fin 1 => y 0) = y := funext fun i => congrArg y (Fin.ext (by omega))
        have hx : (fun _ : Fin 1 => x 0) = x := funext fun i => congrArg x (Fin.ext (by omega))
        rw [hy, hx]
      · cases hEq
        obtain ⟨aT, CT, haT, hdT, hsT, hoT, hExT⟩ :=
          exists_exact_genToffoli_of_small_family S hε0 hε1 hNe hSmall r
        have haLe : aT ≤ aMax := haT.trans (Nat.ceil_mono (div_le_div_of_nonneg_right
          (by exact_mod_cast hkN) hε0.le))
        exact ⟨aT, CT, haLe, le_of_eq hdT, le_of_eq hsT, hoT, hExT⟩
    · refine ⟨0, LayeredCircuit.singleGate ⟨k, U, Function.Embedding.refl _⟩,
        Nat.zero_le _, by simp, by simp, LayeredCircuit.isOver_singleGate hqncS,
        exactImplements_iff.mpr fun ψ => ?_⟩
      have hm : (LayeredCircuit.singleGate ⟨k, U, Function.Embedding.refl _⟩).matrix = U := by
        apply Subtype.ext; ext a b
        rw [LayeredCircuit.matrix_singleGate, PlacedGate.matrix_apply,
          ite_eq_left (fun j hj => absurd ⟨j, rfl⟩ hj)]; rfl
      rw [embedZero_zero, embedZero_zero, LayeredCircuit.eval_eq_unitaryEquiv, hm]
  let spec : GateSimSpec B1 (qncParityFamilyGates S) 1 1 aMax 0 :=
    { anc := fun U hU => (hsim U hU).choose
      circ := fun U hU => (hsim U hU).choose_spec.choose
      anc_le := fun U hU => (hsim U hU).choose_spec.choose_spec.1
      depth_le := fun U hU => (hsim U hU).choose_spec.choose_spec.2.1
      size_le := fun U hU => (hsim U hU).choose_spec.choose_spec.2.2.1
      isOver := fun U hU => (hsim U hU).choose_spec.choose_spec.2.2.2.1
      approx := fun U hU => (hsim U hU).choose_spec.choose_spec.2.2.2.2.toApprox le_rfl }
  let aTot : ℕ := G.size * aMax
  let Csub : LayeredCircuit (N + aTot) := substituteLayered spec G hG_over
  have hCsub_depth : Csub.depth ≤ 4 :=
    (depth_substituteLayered_le spec G hG_over).trans (by
      rw [mul_one]; exact depth_gridCircuit_le hn (S n) m)
  have hCsub_size : Csub.size ≤ n + 3 * m :=
    (size_substituteLayered_le spec G hG_over).trans (by
      rw [mul_one]; exact size_gridCircuit_le hn (S n) m)
  have hCsub_over : Csub.IsOver (qncParityFamilyGates S) :=
    isOver_substituteLayered spec G hG_over
  have hCsub_exact : ExactImplements G.matrix Csub :=
    exactImplements_substituteLayered spec G hG_over
  -- Lift the `n`-nekomata guarantee from `G.eval |0^N⟩` to `Csub.eval |0^{N + aTot}⟩` and reindex
  -- `N + aTot = n + (n * m + aTot)`.
  have hG_nek : IsApproxNekomata n (n * m) (8 * ((S n).card : ℝ) / (2 ^ n : ℝ))
      (G.eval (ket fun _ => false)) :=
    (theorem_grid hn hPR (hNe n hn) hBound).2.2.2.2
  have hCsub_eval : Csub.eval (ket fun _ => false) =
      embedZero (a := aTot) (G.eval (ket fun _ => false)) := by
    have h0 : (ket fun _ : Fin (N + aTot) => false) =
        embedZero (a := aTot) (ket fun _ : Fin N => false) := by
      rw [embedZero_ket]; congr 1; funext i; simp [inputPad_apply]
    rw [h0, exactImplements_iff.mp hCsub_exact, ← LayeredCircuit.eval_eq_unitaryEquiv]
  let eDim : Fin ((n + n * m) + aTot) ≃ Fin (n + (n * m + aTot)) :=
    finCongr (add_assoc n (n * m) aTot)
  refine ⟨n * m + aTot, Csub.mapWires eDim.toEmbedding,
    by rw [LayeredCircuit.depth_mapWires]; exact hCsub_depth,
    by rw [LayeredCircuit.size_mapWires]; exact hCsub_size,
    LayeredCircuit.isOver_mapWires _ hCsub_over, ?_⟩
  rw [eval_mapWires_equiv_zero eDim Csub, hCsub_eval]
  exact isApproxNekomata_embedZero (a := aTot) hG_nek

end Papers.arxiv_2411_04953
