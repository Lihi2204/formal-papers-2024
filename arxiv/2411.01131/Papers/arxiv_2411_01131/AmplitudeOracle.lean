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

public import Papers.arxiv_2411_01131.CoordSuperposition
public import Papers.arxiv_2411_01131.Multiplexers
public import Papers.arxiv_2411_01131.RattewCircuit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Diagonal Block-Encoding of Amplitudes and Amplitude-Oracle `Ô_x`

Formalizes Section `From a superposition unitary to Amplitude-oracle` (`main.tex:569-600`):

- `diagonal_blockEncoding_of_amplitudes` (Theorem `theorem:Diagonal block encoding of amplitudes`,
  `main.tex:569-580`): `(2, 2, 0)` block-encoding `U'_A` using `2 ≤ 6` calls to `U_C^S / (U_C^S)†`,
  `≤ 528h - 463` 1q, `≤ 428h - 378` CNOTs, and `≤ 2h - 1` ancillas (`h ≥ 1`).
- `amplitudeOracle_x` (Corollary `Corollary: x-oracle`, `main.tex:583-599`): both the sharper
  Hermitian-unitary `(1, 1, 0)` data-basis-preserving block-encoding of `diag(x_i)` and the
  literal `(√2, 1, 0)` block-encoding within `2304n² - 1064n - 109` 1q, `1864n² - 860n - 92`
  CNOTs, and `≤ 2n - 1` ancillas (`n ≥ 1`).
-/

public section

namespace Papers.arxiv_2411_01131

open Cslib.Quantum Matrix Finset Complex

/-! ### Part 1: Theorem `diagonal_blockEncoding_of_amplitudes` (`main.tex:569-580`) -/

/-- Theorem (`theorem:Diagonal block encoding of amplitudes`, `main.tex:569-580`):
given an `h`-qubit state-preparation unitary `U_S` (`h ≥ 1`) with `U_S |0⟩^h = ∑ ψ_j^S |j⟩`
realized by an elementary controlled oracle `cCtrlS` implementing `U_C^S` (for `h ≥ 2`), there is
an explicit elementary `(2, 2, 0)` post-selected block-encoding `U'_A` of `diag(ψ_j^S)` using
at most `2 ≤ 6` calls to `cCtrlS / cCtrlS†`, `≤ 528h - 463` extra 1q gates,
`≤ 428h - 378` extra CNOTs, and `a ≤ 2h - 1` auxiliary ancillas. -/
theorem diagonal_blockEncoding_of_amplitudes {h : ℕ} (hh : 1 ≤ h) (U_S : Gate h) :
    let ψS := unitaryEquiv U_S (ketZero h)
    let A' : Matrix (Fin h → Bool) (Fin h → Bool) ℂ := Matrix.diagonal fun k ↦ ψS.ofLp k
    ∀ (cCtrlS : Circuit (1 + ((h + 1) + h))),
      cCtrlS.IsOver elementaryGateSet →
      cCtrlS.matrix = ctrlLGate (uCtrlS U_S) (uCtrlS U_S) →
      ∃ (a : ℕ) (C : Circuit (2 + (a + h))),
        a ≤ 2 * h - 1 ∧
        C.IsOver elementaryGateSet ∧
        oneQubitCount C ≤ 2 * oneQubitCount cCtrlS + (528 * h - 463) ∧
        cnotCount C ≤ 2 * cnotCount cCtrlS + (428 * h - 378) ∧
        IsPostSelectedBlockEncoding 2 a h 2 0 A' C.matrix := by
  intro ψS A' cCtrlS hcS hcS_mat
  by_cases hh1 : h = 1
  · -- Direct `0`-auxiliary-ancilla `(2, 2, 0)` block-encoding for `h = 1`.
    subst hh1
    let r : (Fin 1 → Bool) → ℝ := fun k ↦ ‖ψS.ofLp k‖
    let φ : (Fin 1 → Bool) → ℝ := fun k ↦ Complex.arg (ψS.ofLp k)
    have hr_le (k : Fin 1 → Bool) : r k ≤ 1 := by
      have h1 : ‖ψS‖ = 1 := by
        dsimp only [ψS]; rw [LinearIsometryEquiv.norm_map, ketZero_eq, norm_ket]
      have hsq := EuclideanSpace.norm_sq_eq ψS
      rw [h1, one_pow] at hsq
      have hle : ‖ψS.ofLp k‖ ^ 2 ≤ 1 := by
        rw [hsq]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖ψS.ofLp j‖) (Finset.mem_univ k)
      nlinarith [norm_nonneg (ψS.ofLp k)]
    let regD : Fin 1 ↪ Fin (2 + (0 + 1)) := aoShiftEmb 2 (by omega)
    have hD1 : ∀ i : Fin 1, regD i ≠ ⟨1, by omega⟩ := fun i heq ↦ by
      have hv := congrArg Fin.val heq; rw [aoShiftEmb_apply] at hv; dsimp only at hv; omega
    let C : Circuit (2 + (0 + 1)) :=
      [placeOne (rotY (2 * Real.arccos (2⁻¹ : ℝ))) ⟨0, by omega⟩] ++
      multiplexedRyCircuit regD ⟨1, by omega⟩ hD1 (fun k ↦ 2 * Real.arccos (r k)) ++
      multiplexedRzCircuit regD ⟨1, by omega⟩ hD1 (fun k ↦ -2 * φ k)
    refine ⟨0, C, by omega, ?_, ?_, ?_, ?_⟩
    · refine isOver_append (isOver_append ?_ (isOver_elementary_multiplexedRy _ _ _ _))
        (isOver_elementary_multiplexedRz _ _ _ _)
      intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact placeOne_mem_elementary _ _
    · simp only [C, oneQubitCount_append, oneQubitCount_multiplexedRy,
        oneQubitCount_multiplexedRz, oneQubitCount_cons, oneQubitCount_nil, placeOne_arity,
        ↓reduceIte]
      omega
    · simp only [C, cnotCount_append, cnotCount_multiplexedRy, cnotCount_multiplexedRz,
        cnotCount_cons, cnotCount_nil, placeOne_arity, OfNat.one_ne_ofNat, ↓reduceIte]
      omega
    · rw [isPostSelectedBlockEncoding_exact_iff 2 0 1 2 (by norm_num)]
      refine ⟨((2 : ℂ)⁻¹) • A', fun v ↦ ?_, by rw [smul_smul]; norm_num⟩
      ext k
      have hdec : v = ∑ j : Fin 1 → Bool, v.ofLp j • ket j := by
        ext z; simp [WithLp.ofLp_sum, ket_apply]
      change (postSelectZero 2 (0 + 1)
        (Circuit.eval C (tensorState (ketZero 2) (tensorState (ketZero 0) v)))).ofLp k = _
      rw [postSelectZero_apply, tensorState_apply]
      have h00 : (splitBits k).1 = zeroBits 0 := funext fun i ↦ Fin.elim0 i
      rw [ketZero_eq 0, ket_apply, ite_eq_left h00, one_mul]
      conv_lhs => rw [hdec]
      rw [tensorState_sum_right, tensorState_sum_right, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
      simp only [tensorState_smul_right, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        ketZero_eq, tensorState_ket]
      have hC_ket (j : Fin 1 → Bool) :
          (Circuit.eval C (ket (joinBits (zeroBits 2) (joinBits (zeroBits 0) j)))).ofLp
            (joinBits (zeroBits 2) k) =
          if (splitBits k).2 = j then (2 : ℂ)⁻¹ * ψS.ofLp j else 0 := by
        set x0 := joinBits (zeroBits 2) (joinBits (zeroBits 0) j)
        have hx00 : x0 ⟨0, by omega⟩ = false := by
          dsimp only [x0]
          have : (⟨0, by omega⟩ : Fin (2 + (0 + 1))) = Fin.castAdd (0 + 1) 0 := rfl
          rw [this, joinBits_castAdd]; rfl
        have hx01 : x0 ⟨1, by omega⟩ = false := by
          dsimp only [x0]
          have : (⟨1, by omega⟩ : Fin (2 + (0 + 1))) = Fin.castAdd (0 + 1) 1 := rfl
          rw [this, joinBits_castAdd]; rfl
        have hcomp_j (b : Bool) : (Function.update x0 ⟨0, by omega⟩ b) ∘ regD = j := by
          funext i
          rw [Function.comp_apply,
            Function.update_of_ne (aoShift_ne_zero 2 (by omega) (by omega) i)]
          dsimp only [x0]
          have hidx : regD i = Fin.natAdd 2 (Fin.natAdd 0 i) := Fin.ext (by simp [regD])
          rw [hidx, joinBits_natAdd, joinBits_natAdd]
        have hupd0 (b : Bool) : Function.update x0 ⟨0, by omega⟩ b ⟨1, by omega⟩ = false := by
          rw [Function.update_of_ne (by decide)]; exact hx01
        dsimp only [C]
        rw [Circuit.eval_append, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
          eval_placeRotY_ket, hx00]
        simp only [Bool.false_eq_true, ↓reduceIte, map_add, map_smul, eval_multiplexedRy_ket,
          hcomp_j, eval_placeRotY_ket, hupd0, eval_multiplexedRz_ket, eval_placeRotZ_ket,
          Function.update_self, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, ket_apply]
        have hne_0t (v1 : Bool) :
            joinBits (zeroBits 2) k ≠
              Function.update (Function.update x0 ⟨0, by omega⟩ true) ⟨1, by omega⟩ v1 := fun h ↦ by
          have h0 := congrFun h ⟨0, by omega⟩
          rw [Function.update_of_ne (by decide), Function.update_self] at h0
          have : (⟨0, by omega⟩ : Fin (2 + (0 + 1))) = Fin.castAdd (0 + 1) 0 := rfl
          rw [this, joinBits_castAdd] at h0
          exact Bool.false_ne_true h0
        have hne_1t :
            joinBits (zeroBits 2) k ≠
              Function.update (Function.update x0 ⟨0, by omega⟩ false) ⟨1, by omega⟩ true :=
          fun h ↦ by
            have h1 := congrFun h ⟨1, by omega⟩
            rw [Function.update_self] at h1
            have : (⟨1, by omega⟩ : Fin (2 + (0 + 1))) = Fin.castAdd (0 + 1) 1 := rfl
            rw [this, joinBits_castAdd] at h1
            exact Bool.false_ne_true h1
        have hcomp_upd :
            (Function.update (Function.update x0 ⟨0, by omega⟩ false) ⟨1, by omega⟩ false) ∘ regD =
              j := by
          funext i
          rw [Function.comp_apply, Function.update_of_ne (hD1 i)]
          exact congrFun (hcomp_j false) i
        have h00_eq :
            Function.update (Function.update x0 ⟨0, by omega⟩ false) ⟨1, by omega⟩ false = x0 := by
          rw [Function.update_eq_self_iff.mpr hx00.symm, Function.update_eq_self_iff.mpr hx01.symm]
        have heq_x0 : (joinBits (zeroBits 2) k = x0) ↔ (splitBits k).2 = j := by
          constructor
          · intro h
            have h2 := congrArg (fun u ↦ (splitBits (splitBits u).2).2) h
            simpa [x0, splitBits_joinBits] using h2
          · intro h; dsimp only [x0]; congr 1; rw [← joinBits_splitBits k, h00, h]
        rw [ite_eq_right (hne_0t false), ite_eq_right (hne_0t true), ite_eq_right hne_1t, hcomp_upd,
          h00_eq, if_congr heq_x0 rfl rfl]
        simp only [mul_zero, add_zero]
        by_cases hkj : (splitBits k).2 = j
        · simp only [hkj, ↓reduceIte, mul_one]
          rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
            mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
            Real.cos_arccos (by norm_num) (by norm_num),
            Real.cos_arccos (by linarith [norm_nonneg (ψS.ofLp j)]) (hr_le j)]
          have hexp : Complex.exp (Complex.I * ((-(-2 * φ j / 2) : ℝ) : ℂ)) =
              Complex.exp ((φ j : ℂ) * Complex.I) := by
            congr 1; push_cast; ring
          rw [hexp]
          have hpolar : (r j : ℂ) * Complex.exp ((φ j : ℂ) * Complex.I) = ψS.ofLp j :=
            Complex.norm_mul_exp_arg_mul_I (ψS.ofLp j)
          rw [hpolar]; push_cast; rfl
        · simp only [hkj, ↓reduceIte, mul_zero]
      simp_rw [hC_ket]
      rw [Finset.sum_eq_single (splitBits k).2]
      · simp only [↓reduceIte]
        rw [smul_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        change v.ofLp (splitBits k).2 * ((2 : ℂ)⁻¹ * ψS.ofLp (splitBits k).2) =
          (2 : ℂ)⁻¹ * (A' *ᵥ v.ofLp) (splitBits k).2
        simp only [A', Matrix.mulVec_diagonal]
        ring
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ _) h
  · -- General case `h ≥ 2`: multiplex `p ∈ {0, 1}` via `C^1_{S̃}` on outer wire `M = 0`,
    -- using ONLY `2 ≤ 6` calls to `cCtrlS / cCtrlS†`, `≤ 528h - 463` extra 1q,
    -- `≤ 428h - 378` extra CNOTs, and `h + 1 ≤ 2h - 1` auxiliary ancillas.
    have hh2 : 2 ≤ h := by omega
    let embInner : Fin (1 + ((h + 1) + h)) ↪ Fin (2 + ((h + 1) + h)) :=
      aoShiftEmb 1 (by omega)
    let liftCircuit : Circuit (1 + ((h + 1) + h)) → Circuit (2 + ((h + 1) + h)) :=
      fun D ↦ D.map fun g ↦ ⟨g.arity, g.gate, g.wires.trans embInner⟩
    let wM : Fin (2 + ((h + 1) + h)) := ⟨0, by omega⟩
    let wL : Fin (2 + ((h + 1) + h)) := ⟨1, by omega⟩
    let wB : Fin (2 + ((h + 1) + h)) := ⟨2 + h, by omega⟩
    let cWmux : Circuit (2 + ((h + 1) + h)) :=
      [placeOne Gate.hadamard wB] ++ liftCircuit cCtrlS ++ liftCircuit (uCopyCircuit h) ++
        ctrlOneCircuit true phaseS wM wB (fun heq ↦ by
          have := congrArg Fin.val heq; dsimp only [wM, wB] at this; omega) ++
        [placeOne Gate.hadamard wB]
    let C : Circuit (2 + ((h + 1) + h)) :=
      [placeOne Gate.hadamard wM, placeOne phaseS wM, placeOne Gate.hadamard wL] ++
      liftCircuit (ctrlReflCircuit hh2 true) ++
      cWmux ++ [placeOne Gate.pauliZ wB] ++ adjointCircuit cWmux ++
      liftCircuit (ctrlReflCircuit hh2 false) ++
      [placeOne Gate.hadamard wL, placeOne Gate.not wL, placeOne Gate.pauliZ wL,
        placeOne Gate.not wL, placeOne Gate.hadamard wM]
    have hlift_over (D : Circuit (1 + ((h + 1) + h))) (hD : D.IsOver elementaryGateSet) :
        (liftCircuit D).IsOver elementaryGateSet := by
      intro g hg; rw [List.mem_map] at hg; rcases hg with ⟨g', hg', rfl⟩; exact hD g' hg'
    have hlift_1q (D : Circuit (1 + ((h + 1) + h))) :
        oneQubitCount (liftCircuit D) = oneQubitCount D := by
      induction D with
      | nil => simp [liftCircuit]
      | cons g t ih => simp [liftCircuit, ih]
    have hlift_cx (D : Circuit (1 + ((h + 1) + h))) :
        cnotCount (liftCircuit D) = cnotCount D := by
      induction D with
      | nil => simp [liftCircuit]
      | cons g t ih => simp [liftCircuit, ih]
    refine ⟨h + 1, C, by omega, ?_, ?_, ?_, ?_⟩
    · have h1 (U : Gate 1) (w : Fin (2 + ((h + 1) + h))) :
          Circuit.IsOver elementaryGateSet [placeOne U w] := by
        intro g hg; simp only [List.mem_singleton] at hg; subst hg
        exact placeOne_mem_elementary _ _
      have hcW_el : cWmux.IsOver elementaryGateSet :=
        isOver_append (isOver_append (isOver_append (isOver_append (h1 Gate.hadamard wB)
          (hlift_over cCtrlS hcS)) (hlift_over _ (isOver_elementary_uCopyCircuit h)))
          (isOver_elementary_ctrlOneCircuit _ _ _ _ _)) (h1 Gate.hadamard wB)
      have hhead : Circuit.IsOver elementaryGateSet
          [placeOne Gate.hadamard wM, placeOne phaseS wM, placeOne Gate.hadamard wL] := by
        intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;> exact placeOne_mem_elementary _ _
      have htail : Circuit.IsOver elementaryGateSet
          [placeOne Gate.hadamard wL, placeOne Gate.not wL, placeOne Gate.pauliZ wL,
            placeOne Gate.not wL, placeOne Gate.hadamard wM] := by
        intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact placeOne_mem_elementary _ _
      exact isOver_append (isOver_append (isOver_append (isOver_append (isOver_append
        (isOver_append hhead (hlift_over _ (isOver_elementary_ctrlReflCircuit hh2 true))) hcW_el)
        (h1 Gate.pauliZ wB)) (isOver_elementary_adjointCircuit hcW_el))
        (hlift_over _ (isOver_elementary_ctrlReflCircuit hh2 false))) htail
    · simp only [C, cWmux, oneQubitCount_append, oneQubitCount_adjointCircuit, hlift_1q,
        oneQubitCount_ctrlReflCircuit, oneQubitCount_uCopyCircuit, oneQubitCount_ctrlOneCircuit,
        oneQubitCount_cons, oneQubitCount_nil, placeOne_arity, ↓reduceIte]
      omega
    · simp only [C, cWmux, cnotCount_append, cnotCount_adjointCircuit, hlift_cx,
        cnotCount_ctrlReflCircuit, cnotCount_uCopyCircuit, cnotCount_ctrlOneCircuit,
        cnotCount_cons, cnotCount_nil, placeOne_arity, OfNat.one_ne_ofNat, ↓reduceIte]
      omega
    · let liftState (b : Bool) (u : Qubits (1 + ((h + 1) + h))) :
          Qubits (2 + ((h + 1) + h)) :=
        WithLp.toLp 2 fun z ↦ if z wM = b then u.ofLp (z ∘ embInner) else 0
      let liftKet (b : Bool) (x : Fin (1 + ((h + 1) + h)) → Bool) :
          Fin (2 + ((h + 1) + h)) → Bool :=
        fun i ↦ if hi : i.1 = 0 then b else x ⟨i.1 - 1, by have := i.2; omega⟩
      have hlift_sum (b : Bool)
          (f : (Fin (1 + ((h + 1) + h)) → Bool) → Qubits (1 + ((h + 1) + h))) :
          liftState b (∑ x, f x) = ∑ x, liftState b (f x) := by
        ext z; dsimp only [liftState]
        simp only [WithLp.ofLp_sum, Finset.sum_apply]; split_ifs <;> simp
      have hlift_add (b : Bool) (u₁ u₂ : Qubits (1 + ((h + 1) + h))) :
          liftState b (u₁ + u₂) = liftState b u₁ + liftState b u₂ := by
        ext z; dsimp only [liftState]; simp only [WithLp.ofLp_add, Pi.add_apply]
        split_ifs <;> simp
      have hlift_smul (b : Bool) (c : ℂ) (u : Qubits (1 + ((h + 1) + h))) :
          liftState b (c • u) = c • liftState b u := by
        ext z; dsimp only [liftState]; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp
      have hlift_ket (b : Bool) (x : Fin (1 + ((h + 1) + h)) → Bool) :
          liftState b (ket x) = ket (liftKet b x) := by
        ext z; dsimp only [liftState]; rw [ket_apply, ket_apply]
        by_cases hzb : z wM = b
        · rw [ite_eq_left hzb]
          refine if_congr ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩ rfl rfl
          · by_cases hi0 : i.1 = 0
            · have hi : i = wM := Fin.ext hi0; subst hi
              simp only [liftKet, hi0, ↓reduceDIte]; exact hzb
            · simp only [liftKet, hi0, ↓reduceDIte]
              have hi' : embInner ⟨i.1 - 1, by have := i.2; omega⟩ = i :=
                Fin.ext (by simp only [embInner, aoShiftEmb_apply]; omega)
              have h2 := congrFun h ⟨i.1 - 1, by have := i.2; omega⟩
              rw [Function.comp_apply, hi'] at h2
              exact h2
          · have := congrFun h (embInner i)
            simpa [liftKet, embInner] using this
        · rw [ite_eq_right hzb, ite_eq_right]
          intro h; apply hzb; simpa [liftKet, wM] using congrFun h wM
      have hlift_mat (D : Circuit (1 + ((h + 1) + h))) :
          (liftCircuit D).matrix = place embInner D.matrix := by
        induction D with
        | nil => simp [liftCircuit]
        | cons g t ih =>
          simp only [liftCircuit, List.map_cons, Circuit.matrix_cons, ih, map_mul]
          congr 1
          apply Subtype.ext; ext y x
          simp only [PlacedGate.matrix, place_apply]
          have hcomp : y ∘ g.wires.trans embInner = (y ∘ embInner) ∘ g.wires := rfl
          have hcomp' : x ∘ g.wires.trans embInner = (x ∘ embInner) ∘ g.wires := rfl
          rw [hcomp, hcomp']
          by_cases h1 : ∀ j, (¬∃ i : Fin (1 + ((h + 1) + h)), embInner i = j) → y j = x j
          · rw [ite_eq_left h1]
            have hiff :
                (∀ j, (¬∃ i : Fin g.arity, (g.wires.trans embInner) i = j) → y j = x j) ↔
                  (∀ j, (¬∃ i : Fin g.arity, g.wires i = j) →
                    (y ∘ embInner) j = (x ∘ embInner) j) := by
              constructor
              · intro hall j hj
                exact hall (embInner j) fun ⟨i, hi⟩ ↦ hj ⟨i, embInner.injective hi⟩
              · intro hall j hj
                by_cases he : ∃ k, embInner k = j
                · rcases he with ⟨k, rfl⟩
                  exact hall k fun ⟨i, hi⟩ ↦ hj ⟨i, congrArg embInner hi⟩
                · exact h1 j he
            rw [if_congr hiff rfl rfl]
          · rw [ite_eq_right h1, ite_eq_right]
            intro hall; apply h1; intro j hj; exact hall j fun ⟨i, hi⟩ ↦ hj ⟨g.wires i, hi⟩
      have hlift_ctrl (D : Circuit (1 + ((h + 1) + h))) (b : Bool)
          (u : Qubits (1 + ((h + 1) + h))) :
          Circuit.eval (liftCircuit D) (liftState b u) = liftState b (Circuit.eval D u) := by
        ext y
        change (unitaryEquiv (liftCircuit D).matrix (liftState b u)).ofLp y = _
        rw [hlift_mat, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
        simp only [place_apply, liftState]
        have h0_iff (x : Fin (2 + ((h + 1) + h)) → Bool) :
            (∀ j, (¬∃ i : Fin (1 + ((h + 1) + h)), embInner i = j) → y j = x j) ↔
              y wM = x wM := by
          constructor
          · intro h0; exact h0 wM (fun ⟨i, hi⟩ ↦ aoShift_ne_zero 1 (by omega) (by omega) i hi)
          · intro h0 j hj
            have hj0 : j = wM := by
              by_contra hne
              have hne0 : j.1 ≠ 0 := fun hv ↦ hne (Fin.ext hv)
              exact hj ⟨⟨j.1 - 1, by have := j.2; omega⟩, Fin.ext (by simp [embInner]; omega)⟩
            rw [hj0]; exact h0
        by_cases hyb : y wM = b
        · rw [ite_eq_left hyb]
          change ∑ x, _ = ((D.matrix : Matrix _ _ ℂ) *ᵥ u.ofLp) (y ∘ embInner)
          rw [Matrix.mulVec, dotProduct]
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (liftKet b)))]
          · rw [Finset.sum_image (fun v₁ _ v₂ _ hv ↦ funext fun i ↦ by
              have := congrFun hv (embInner i); simpa [liftKet, embInner] using this)]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            have hxm : liftKet b v wM = b := by simp [liftKet, wM]
            have hxc : liftKet b v ∘ embInner = v := by funext i; simp [liftKet, embInner]
            rw [if_congr (h0_iff _) rfl rfl, hxm, hyb, ite_eq_left rfl, ite_eq_left rfl, hxc]
          · intro x _ hx
            by_cases hxb : x wM = b
            · exfalso; apply hx; rw [Finset.mem_image]
              refine ⟨x ∘ embInner, Finset.mem_univ _, funext fun i ↦ ?_⟩
              by_cases hi0 : i.1 = 0
              · have hi : i = wM := Fin.ext hi0; subst hi
                simp only [liftKet, hi0, ↓reduceDIte]; exact hxb.symm
              · simp only [liftKet, hi0, ↓reduceDIte, Function.comp_apply]
                have hi' : embInner ⟨i.1 - 1, by have := i.2; omega⟩ = i :=
                  Fin.ext (by simp only [embInner, aoShiftEmb_apply]; omega)
                rw [hi']
            · rw [ite_eq_right hxb, mul_zero]
        · rw [ite_eq_right hyb]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          by_cases hxb : x wM = b
          · rw [if_congr (h0_iff _) rfl rfl, ite_eq_right (by rw [hxb]; exact hyb), zero_mul]
          · rw [ite_eq_right hxb, mul_zero]
      have hlift_placeOne (U : Gate 1) (w1 : Fin (1 + ((h + 1) + h)))
          (w2 : Fin (2 + ((h + 1) + h))) (hw : embInner w1 = w2) (b : Bool)
          (u : Qubits (1 + ((h + 1) + h))) :
          (placeOne U w2).eval (liftState b u) = liftState b ((placeOne U w1).eval u) := by
        have hd : u = ∑ x, u.ofLp x • ket x := by ext z; simp [WithLp.ofLp_sum, ket_apply]
        conv_lhs => rw [hd]
        conv_rhs => rw [hd]
        rw [hlift_sum, map_sum, map_sum, hlift_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hlift_smul, map_smul, map_smul, hlift_smul, hlift_ket, eval_placeOne_ket,
          eval_placeOne_ket, hlift_add, hlift_smul, hlift_smul, hlift_ket, hlift_ket]
        have hbit : liftKet b x w2 = x w1 := by rw [← hw]; simp [liftKet, embInner]
        have hupd (v : Bool) : Function.update (liftKet b x) w2 v =
            liftKet b (Function.update x w1 v) := by
          funext i
          by_cases hi : i = w2
          · subst hi; rw [Function.update_self, ← hw]; simp [liftKet, embInner]
          · rw [Function.update_of_ne hi]
            by_cases hi0 : i.1 = 0
            · simp only [liftKet, hi0, ↓reduceDIte]
            · simp only [liftKet, hi0, ↓reduceDIte]
              have hne1 : (⟨i.1 - 1, by have := i.2; omega⟩ : Fin (1 + ((h + 1) + h))) ≠ w1 :=
                fun heq ↦ hi (by
                  rw [← hw, ← heq]
                  exact Fin.ext (by simp only [embInner, aoShiftEmb_apply]; omega))
              rw [Function.update_of_ne hne1]
        rw [hbit, hupd false, hupd true]
      have hcWmux_branch (b : Bool) (u : Qubits (1 + ((h + 1) + h))) :
          Circuit.eval cWmux (liftState b u) =
            liftState b (Circuit.eval (rattewWCircuitGen Gate.hadamard b cCtrlS) u) := by
        have hwB_eq : embInner ⟨1 + h, by omega⟩ = wB :=
          Fin.ext (by simp [embInner, wB]; omega)
        have hctrlS_branch (v : Qubits (1 + ((h + 1) + h))) :
            Circuit.eval (ctrlOneCircuit true phaseS wM wB
              (fun heq ↦ by have := congrArg Fin.val heq; dsimp only [wM, wB] at this; omega))
              (liftState b v) =
            liftState b
              (Circuit.eval (if b then [placeOne phaseS ⟨1 + h, by omega⟩] else []) v) := by
          have hd : v = ∑ x, v.ofLp x • ket x := by ext z; simp [WithLp.ofLp_sum, ket_apply]
          conv_lhs => rw [hd]
          conv_rhs => rw [hd]
          rw [hlift_sum, map_sum, map_sum, hlift_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [hlift_smul, map_smul, map_smul, hlift_smul]
          congr 1
          rw [hlift_ket, eval_ctrlOneCircuit_ket]
          have hwM : liftKet b x wM = b := by simp [liftKet, wM]
          rw [hwM]
          cases b
          · simp [hlift_ket]
          · simp only [↓reduceIte, Circuit.eval_cons, Circuit.eval_nil, eval_placePhaseS_ket,
              hlift_smul, hlift_ket]
            have hwB : liftKet true x wB = x ⟨1 + h, by omega⟩ := by
              rw [← hwB_eq]; simp [liftKet, embInner]
            rw [hwB]
        dsimp only [cWmux]
        rw [rattewWCircuitGen_eq]
        simp only [Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
          hlift_placeOne _ _ _ hwB_eq, hlift_ctrl, hctrlS_branch]
      have hadj_cWmux_branch (b : Bool) (u : Qubits (1 + ((h + 1) + h))) :
          Circuit.eval (adjointCircuit cWmux) (liftState b u) =
            liftState b
              (Circuit.eval (adjointCircuit (rattewWCircuitGen Gate.hadamard b cCtrlS)) u) := by
        have h1 := hcWmux_branch b
          (Circuit.eval (adjointCircuit (rattewWCircuitGen Gate.hadamard b cCtrlS)) u)
        rw [eval_eval_adjointCircuit] at h1
        have h2 := congrArg (Circuit.eval (adjointCircuit cWmux)) h1
        rw [eval_adjointCircuit_eval] at h2
        exact h2.symm
      have hmid_branch (b : Bool) (u : Qubits (1 + ((h + 1) + h))) :
          Circuit.eval
            ([placeOne Gate.hadamard wL] ++ liftCircuit (ctrlReflCircuit hh2 true) ++
              cWmux ++ [placeOne Gate.pauliZ wB] ++ adjointCircuit cWmux ++
              liftCircuit (ctrlReflCircuit hh2 false) ++
              [placeOne Gate.hadamard wL, placeOne Gate.not wL, placeOne Gate.pauliZ wL,
                placeOne Gate.not wL])
            (liftState b u) =
          liftState b (unitaryEquiv (rattewBlockEnc U_S b) u) := by
        have hwL_eq : embInner ⟨0, by omega⟩ = wL := Fin.ext (by simp [embInner, wL])
        have hwB_eq : embInner ⟨1 + h, by omega⟩ = wB :=
          Fin.ext (by simp [embInner, wB]; omega)
        simp only [Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
          hlift_placeOne _ _ _ hwL_eq, hlift_placeOne _ _ _ hwB_eq,
          hlift_ctrl, hcWmux_branch, hadj_cWmux_branch]
        congr 1
        have hmat := matrix_rattewCircuitGen hh2 Gate.hadamard U_S b cCtrlS hcS_mat
        rw [rattewBlockEnc_eq, ← hmat, ← Circuit.eval, rattewCircuitGen_eq]
        simp only [Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
      rw [isPostSelectedBlockEncoding_exact_iff 2 (h + 1) h 2 (by norm_num)]
      refine ⟨((2 : ℂ)⁻¹) • A', fun φ ↦ ?_, by rw [smul_smul]; norm_num⟩
      have hC_split : C =
          [placeOne Gate.hadamard wM, placeOne phaseS wM] ++
          ([placeOne Gate.hadamard wL] ++ liftCircuit (ctrlReflCircuit hh2 true) ++
            cWmux ++ [placeOne Gate.pauliZ wB] ++ adjointCircuit cWmux ++
            liftCircuit (ctrlReflCircuit hh2 false) ++
            [placeOne Gate.hadamard wL, placeOne Gate.not wL, placeOne Gate.pauliZ wL,
              placeOne Gate.not wL]) ++
          [placeOne Gate.hadamard wM] := by
        simp [C, List.append_assoc]
      set u0 : Qubits (1 + ((h + 1) + h)) :=
        tensorState (ketZero 1) (tensorState (ketZero (h + 1)) φ)
      have ht_assoc :
          tensorState (ketZero 2) (tensorState (ketZero (h + 1)) φ) = liftState false u0 := by
        ext z
        simp only [u0, liftState, tensorState_apply, ketZero_eq, ket_apply]
        have htail_eq : (splitBits z).2 = (splitBits (z ∘ embInner)).2 := by
          funext i; simp only [splitBits_snd, Function.comp_apply, embInner, aoShiftEmb_apply]
          congr 1; exact Fin.ext (by simp; omega)
        rw [htail_eq]
        have h0_eq : Fin.castAdd ((h + 1) + h) (⟨0, by omega⟩ : Fin 2) = wM := Fin.ext rfl
        have h1_eq : Fin.castAdd ((h + 1) + h) (⟨1, by omega⟩ : Fin 2) =
            embInner (Fin.castAdd ((h + 1) + h) 0) := Fin.ext (by simp [embInner])
        by_cases hz0 : z wM = false
        · rw [ite_eq_left hz0]
          have hiff : ((splitBits z).1 = zeroBits 2) ↔
              (splitBits (z ∘ embInner)).1 = zeroBits 1 := by
            constructor
            · intro h2; funext i; rw [Fin.eq_zero i]
              have h1 := congrFun h2 ⟨1, by omega⟩
              simp only [splitBits_fst, zeroBits_apply, Function.comp_apply, h1_eq] at h1 ⊢
              exact h1
            · intro h1; funext i; fin_cases i
              · simp only [splitBits_fst, zeroBits_apply, h0_eq]; exact hz0
              · have := congrFun h1 0
                simp only [splitBits_fst, zeroBits_apply, Function.comp_apply,
                  h1_eq] at this ⊢
                exact this
          rw [if_congr hiff rfl rfl]
        · rw [ite_eq_right hz0]
          have hne : (splitBits z).1 ≠ zeroBits 2 := fun h2 ↦ hz0 (by
            have := congrFun h2 ⟨0, by omega⟩
            simp only [splitBits_fst, zeroBits_apply, h0_eq] at this
            exact this)
          rw [ite_eq_right hne, zero_mul]
      have hhM_t (b : Bool) (u : Qubits (1 + ((h + 1) + h))) :
          (placeOne Gate.hadamard wM).eval (liftState b u) =
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
              (liftState false u + (if b then (-1 : ℂ) else 1) • liftState true u) := by
        have hd : u = ∑ w, u.ofLp w • ket w := by ext v; simp [WithLp.ofLp_sum, ket_apply]
        conv_lhs => rw [hd]
        conv_rhs => rw [hd]
        rw [hlift_sum, hlift_sum, hlift_sum, map_sum, Finset.smul_sum,
          ← Finset.sum_add_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [hlift_smul, hlift_smul, hlift_smul, map_smul, hlift_ket, hlift_ket, hlift_ket,
          eval_placeHadamard_ket]
        have h0 : liftKet b w wM = b := by simp [liftKet, wM]
        have hupd (b' : Bool) : Function.update (liftKet b w) wM b' = liftKet b' w := by
          funext i
          by_cases hi0 : i.1 = 0
          · have hi : i = wM := Fin.ext hi0; subst hi; simp [liftKet, wM]
          · have hne : i ≠ wM := fun h ↦ hi0 (congrArg Fin.val h)
            rw [Function.update_of_ne hne]; simp only [liftKet, hi0, ↓reduceDIte]
        rw [h0, hupd false, hupd true]
        ext v; simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]; ring
      have hsM_t (b : Bool) (u : Qubits (1 + ((h + 1) + h))) :
          (placeOne phaseS wM).eval (liftState b u) =
            (if b then Complex.I else 1) • liftState b u := by
        have hd : u = ∑ w, u.ofLp w • ket w := by ext v; simp [WithLp.ofLp_sum, ket_apply]
        conv_lhs => rw [hd]
        conv_rhs => rw [hd]
        rw [hlift_sum, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [hlift_smul, map_smul, hlift_ket, eval_placePhaseS_ket]
        have h0 : liftKet b w wM = b := by simp [liftKet, wM]
        rw [h0, smul_comm]
      have hbe0 := isPostSelectedBlockEncoding_rattewBlockEncGen Gate.hadamard (Real.sqrt 2)⁻¹
        (Real.sqrt 2)⁻¹ 1 (by norm_num)
        (by rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num)
        (by simp [Gate.hadamard_apply]) (by simp [Gate.hadamard_apply]) U_S false
      obtain ⟨A0, hact0, hA0⟩ :=
        (isPostSelectedBlockEncoding_exact_iff 1 (h + 1) h 1 (by norm_num) _ _).mp hbe0
      have hA0_eq : A0 = Matrix.diagonal fun k ↦ ((ψS.ofLp k).re : ℂ) := by
        simpa only [ψS, unitaryEquiv_apply, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_one,
          one_smul] using hA0.symm
      have hpost0 : postSelectZero 1 ((h + 1) + h)
            (unitaryEquiv (rattewBlockEncGen Gate.hadamard U_S false) u0) =
          tensorState (ketZero (h + 1))
            (toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun k ↦ ((ψS.ofLp k).re : ℂ)) φ) := by
        simpa only [u0, hA0_eq] using hact0 φ
      have hbe1 := isPostSelectedBlockEncoding_rattewBlockEncGen Gate.hadamard (Real.sqrt 2)⁻¹
        (Real.sqrt 2)⁻¹ 1 (by norm_num)
        (by rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num)
        (by simp [Gate.hadamard_apply]) (by simp [Gate.hadamard_apply]) U_S true
      obtain ⟨A1, hact1, hA1⟩ :=
        (isPostSelectedBlockEncoding_exact_iff 1 (h + 1) h 1 (by norm_num) _ _).mp hbe1
      have hA1_eq : A1 = Matrix.diagonal fun k ↦ ((ψS.ofLp k).im : ℂ) := by
        simpa only [ψS, unitaryEquiv_apply, ↓reduceIte, Complex.ofReal_one, one_smul] using hA1.symm
      have hpost1 : postSelectZero 1 ((h + 1) + h)
            (unitaryEquiv (rattewBlockEncGen Gate.hadamard U_S true) u0) =
          tensorState (ketZero (h + 1))
            (toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun k ↦ ((ψS.ofLp k).im : ℂ)) φ) := by
        simpa only [u0, hA1_eq] using hact1 φ
      change postSelectZero 2 ((h + 1) + h) (Circuit.eval C _) = _
      rw [ht_assoc, hC_split, Circuit.eval_append, Circuit.eval_append]
      simp only [Circuit.eval_cons, Circuit.eval_nil, hhM_t false u0, map_smul, map_add,
        Bool.false_eq_true, ↓reduceIte, one_smul, hsM_t, hmid_branch, hhM_t]
      ext z
      rw [postSelectZero_apply]
      have hzm0 : joinBits (zeroBits 2) z wM = false := by
        have : wM = Fin.castAdd ((h + 1) + h) 0 := rfl
        rw [this, joinBits_castAdd]; rfl
      have hcomp_z : joinBits (zeroBits 2) z ∘ embInner = joinBits (zeroBits 1) z := by
        funext i
        refine Fin.addCases (fun i0 ↦ ?_) (fun j ↦ ?_) i
        · rw [Fin.eq_zero i0]
          have h1 : embInner (Fin.castAdd ((h + 1) + h) 0) = Fin.castAdd ((h + 1) + h) 1 :=
            Fin.ext (by simp [embInner])
          rw [Function.comp_apply, h1, joinBits_castAdd, joinBits_castAdd]; rfl
        · have h1 : embInner (Fin.natAdd 1 j) = Fin.natAdd 2 j :=
            Fin.ext (by simp [embInner]; omega)
          rw [Function.comp_apply, h1, joinBits_natAdd, joinBits_natAdd]
      simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        liftState, hzm0, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero, hcomp_z]
      have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
      have h0z : (unitaryEquiv (rattewBlockEnc U_S false) u0).ofLp (joinBits (zeroBits 1) z) =
          (postSelectZero 1 ((h + 1) + h) (unitaryEquiv (rattewBlockEnc U_S false) u0)).ofLp z :=
        (postSelectZero_apply 1 ((h + 1) + h) _ z).symm
      have h1z : (unitaryEquiv (rattewBlockEnc U_S true) u0).ofLp (joinBits (zeroBits 1) z) =
          (postSelectZero 1 ((h + 1) + h) (unitaryEquiv (rattewBlockEnc U_S true) u0)).ofLp z :=
        (postSelectZero_apply 1 ((h + 1) + h) _ z).symm
      rw [h0z, h1z, rattewBlockEnc_eq, rattewBlockEnc_eq, hpost0, hpost1]
      simp only [tensorState_apply]
      rw [smul_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ((ketZero (h + 1)).ofLp (splitBits z).1 *
              (((Matrix.diagonal fun k ↦ ((ψS.ofLp k).re : ℂ)) *ᵥ φ.ofLp) (splitBits z).2)) +
           Complex.I * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ((ketZero (h + 1)).ofLp (splitBits z).1 *
              (((Matrix.diagonal fun k ↦ ((ψS.ofLp k).im : ℂ)) *ᵥ φ.ofLp) (splitBits z).2)))) =
        (ketZero (h + 1)).ofLp (splitBits z).1 * ((2 : ℂ)⁻¹ * (A' *ᵥ φ.ofLp) (splitBits z).2)
      simp only [A', Matrix.mulVec_diagonal]
      have hreim :
          ((ψS.ofLp (splitBits z).2).re : ℂ) + Complex.I * ((ψS.ofLp (splitBits z).2).im : ℂ) =
            ψS.ofLp (splitBits z).2 := by
        rw [mul_comm Complex.I]; exact Complex.re_add_im _
      have hfin : (2 : ℂ)⁻¹ *
          ((ketZero (h + 1)).ofLp (splitBits z).1 *
            (((ψS.ofLp (splitBits z).2).re : ℂ) * φ.ofLp (splitBits z).2) +
           Complex.I * ((ketZero (h + 1)).ofLp (splitBits z).1 *
            (((ψS.ofLp (splitBits z).2).im : ℂ) * φ.ofLp (splitBits z).2))) =
          (ketZero (h + 1)).ofLp (splitBits z).1 *
            ((2 : ℂ)⁻¹ * (ψS.ofLp (splitBits z).2 * φ.ofLp (splitBits z).2)) := by
        linear_combination (2 : ℂ)⁻¹ * (ketZero (h + 1)).ofLp (splitBits z).1 *
          φ.ofLp (splitBits z).2 * hreim
      linear_combination
        ((ketZero (h + 1)).ofLp (splitBits z).1 *
          (((ψS.ofLp (splitBits z).2).re : ℂ) * φ.ofLp (splitBits z).2) +
         Complex.I * ((ketZero (h + 1)).ofLp (splitBits z).1 *
          (((ψS.ofLp (splitBits z).2).im : ℂ) * φ.ofLp (splitBits z).2))) * hsq2 + hfin

/-! ### Part 2: Corollary 1 — Amplitude-Oracle `Ô_x` (`main.tex:583-599`) -/

/-- Corollary 1 (`Corollary: x-oracle`, `main.tex:583-599`):
for ANY `n ≥ 1` and any normalized affine coordinate grid `x_k = a + k Δx` (`∑ x_k² = 1`),
we construct BOTH:
1. A sharper Hermitian-unitary (`U⁻¹ = U`) `(1, 1, 0)` data-basis-preserving post-selected
   block-encoding of `diag(x_i)` (used cleanly in QSP / Theorems 1–2 without `√2` domain
   distortion), with `a = 0` for `n ≤ 2` and `a = n + 1 ≤ 2n - 1` for `n ≥ 3`; and
2. The literal Hermitian-unitary `(√2, 1, 0)` post-selected block-encoding of `diag(x_i)` from
   Corollary 1 (`main.tex:585-586`), both satisfying `oneQubitCount ≤ 64n² + 114 - 100n`
   (`≤ 2304n² - 1064n - 109`), `cnotCount ≤ 48n² + 80 - 80n` (`≤ 1864n² - 860n - 92`), and
   `a ≤ 2n - 1`. -/
theorem amplitudeOracle_x {n : ℕ} (hn : 1 ≤ n) (a Δx : ℝ)
    (hnorm : ∑ k : Fin n → Bool, (a + (bitsToNat k : ℝ) * Δx) ^ 2 = 1) :
    let xgrid : (Fin n → Bool) → ℝ := fun k ↦ a + (bitsToNat k : ℝ) * Δx
    let X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := Matrix.diagonal fun k ↦ (xgrid k : ℂ)
    let ancCount : ℕ := if n ≤ 2 then 0 else n + 1
    (∃ C : Circuit (1 + (ancCount + n)),
      ancCount ≤ 2 * n - 1 ∧
      C.IsOver elementaryGateSet ∧
      oneQubitCount C ≤ 64 * n ^ 2 + 114 - 100 * n ∧
      oneQubitCount C ≤ 2304 * n ^ 2 - 1064 * n - 109 ∧
      cnotCount C ≤ 48 * n ^ 2 + 80 - 80 * n ∧
      cnotCount C ≤ 1864 * n ^ 2 - 860 * n - 92 ∧
      C.matrix⁻¹ = C.matrix ∧
      IsPostSelectedBlockEncoding 1 ancCount n 1 0 X C.matrix ∧
      (∀ y x : Fin (1 + (ancCount + n)) → Bool,
        (splitBits (splitBits y).2).2 ≠ (splitBits (splitBits x).2).2 →
          (C.matrix : Matrix _ _ ℂ) y x = 0)) ∧
    (∃ C : Circuit (1 + (ancCount + n)),
      ancCount ≤ 2 * n - 1 ∧
      C.IsOver elementaryGateSet ∧
      oneQubitCount C ≤ 2304 * n ^ 2 - 1064 * n - 109 ∧
      cnotCount C ≤ 1864 * n ^ 2 - 860 * n - 92 ∧
      C.matrix⁻¹ = C.matrix ∧
      IsPostSelectedBlockEncoding 1 ancCount n (Real.sqrt 2) 0 X C.matrix) := by
  intro xgrid X
  have hx_le (k : Fin n → Bool) : |xgrid k| ≤ 1 := by
    have hsq : (xgrid k) ^ 2 ≤ 1 := by
      rw [← hnorm]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (xgrid j)) (Finset.mem_univ k)
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  suffices hgen : ∀ (m : ℕ), m = (if n ≤ 2 then 0 else n + 1) →
      (∃ C : Circuit (1 + (m + n)),
        m ≤ 2 * n - 1 ∧
        C.IsOver elementaryGateSet ∧
        oneQubitCount C ≤ 64 * n ^ 2 + 114 - 100 * n ∧
        oneQubitCount C ≤ 2304 * n ^ 2 - 1064 * n - 109 ∧
        cnotCount C ≤ 48 * n ^ 2 + 80 - 80 * n ∧
        cnotCount C ≤ 1864 * n ^ 2 - 860 * n - 92 ∧
        C.matrix⁻¹ = C.matrix ∧
        IsPostSelectedBlockEncoding 1 m n 1 0 X C.matrix ∧
        (∀ y x : Fin (1 + (m + n)) → Bool,
          (splitBits (splitBits y).2).2 ≠ (splitBits (splitBits x).2).2 →
            (C.matrix : Matrix _ _ ℂ) y x = 0)) ∧
      (∃ C : Circuit (1 + (m + n)),
        m ≤ 2 * n - 1 ∧
        C.IsOver elementaryGateSet ∧
        oneQubitCount C ≤ 2304 * n ^ 2 - 1064 * n - 109 ∧
        cnotCount C ≤ 1864 * n ^ 2 - 860 * n - 92 ∧
        C.matrix⁻¹ = C.matrix ∧
        IsPostSelectedBlockEncoding 1 m n (Real.sqrt 2) 0 X C.matrix) from
    hgen _ rfl
  intro m hm
  by_cases hn2 : n ≤ 2
  · rw [ite_eq_left hn2] at hm; subst hm
    have hbuild (α : ℝ) (hα : 1 ≤ α) :
        ∃ C : Circuit (1 + (0 + n)),
          0 ≤ 2 * n - 1 ∧
          C.IsOver elementaryGateSet ∧
          oneQubitCount C ≤ 64 * n ^ 2 + 114 - 100 * n ∧
          oneQubitCount C ≤ 2304 * n ^ 2 - 1064 * n - 109 ∧
          cnotCount C ≤ 48 * n ^ 2 + 80 - 80 * n ∧
          cnotCount C ≤ 1864 * n ^ 2 - 860 * n - 92 ∧
          C.matrix⁻¹ = C.matrix ∧
          IsPostSelectedBlockEncoding 1 0 n α 0 X C.matrix ∧
          (∀ y x : Fin (1 + (0 + n)) → Bool,
            (splitBits (splitBits y).2).2 ≠ (splitBits (splitBits x).2).2 →
              (C.matrix : Matrix _ _ ℂ) y x = 0) := by
      let d : (Fin n → Bool) → ℝ := fun k ↦ xgrid k / α
      have hd : ∀ k, |d k| ≤ 1 := fun k ↦ by
        have hαpos : 0 < α := by linarith
        rw [abs_div, abs_of_pos hαpos, div_le_one hαpos]
        exact (hx_le k).trans hα
      let C := directDiagBlockEncCircuit d
      refine ⟨C, by omega, isOver_elementary_directDiagBlockEncCircuit d, ?_, ?_, ?_, ?_,
        directDiagBlockEncCircuit_inv_eq_self d hd, ?_, ?_⟩
      · rw [oneQubitCount_directDiagBlockEncCircuit]
        interval_cases n <;> norm_num
      · rw [oneQubitCount_directDiagBlockEncCircuit]
        interval_cases n <;> norm_num
      · rw [cnotCount_directDiagBlockEncCircuit]
        interval_cases n <;> norm_num
      · rw [cnotCount_directDiagBlockEncCircuit]
        interval_cases n <;> norm_num
      · have hbe := isPostSelectedBlockEncoding_directDiagBlockEnc d hd
        obtain ⟨A_tilde, hact, hAeq⟩ :=
          (isPostSelectedBlockEncoding_exact_iff 1 0 n 1 (by norm_num) _ _).mp hbe
        rw [isPostSelectedBlockEncoding_exact_iff 1 0 n α (by linarith)]
        refine ⟨A_tilde, hact, ?_⟩
        have hAt : A_tilde = Matrix.diagonal fun k ↦ (d k : ℂ) := by simpa using hAeq.symm
        rw [hAt]
        ext i j
        simp only [X, d, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
        split_ifs
        · rw [Complex.ofReal_div, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by linarith))]
        · simp
      · intro y x hne
        rw [← unitaryEquiv_ket_apply]
        change (Circuit.eval (directDiagBlockEncCircuit d) (ket x)).ofLp y = 0
        rw [eval_directDiagBlockEncCircuit_ket d hd x]
        have hupd (b : Bool) : y ≠ Function.update x (0 : Fin (1 + (0 + n))) b := fun hy ↦ hne (by
          rw [hy]; funext i; simp only [splitBits_snd, Fin.natAdd]
          rw [Function.update_of_ne (fun h0 ↦ by
            have hv := congrArg Fin.val h0; simp only [Fin.val_zero] at hv; omega)])
        cases x ⟨0, by omega⟩ <;> simp [ket_apply, hupd false, hupd true]
    refine ⟨hbuild 1 le_rfl, ?_⟩
    obtain ⟨C, h1, h2, _, h4, _, h6, h7, h8, _⟩ := hbuild (Real.sqrt 2)
      (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
    exact ⟨C, h1, h2, h4, h6, h7, h8⟩
  · have hn3 : 3 ≤ n := by omega
    have hn2' : 2 ≤ n := by omega
    rw [ite_eq_right hn2] at hm; subst hm
    set v : Qubits n := WithLp.toLp 2 fun k ↦ (xgrid k : ℂ)
    have hv_norm : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simpa only [v, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hnorm
      nlinarith [norm_nonneg v]
    have hv_ne : v ≠ 0 := by intro h; rw [h, norm_zero] at hv_norm; norm_num at hv_norm
    let ctrlB : Fin (1 + ((n + 1) + n)) := ⟨1 + n, by omega⟩
    let regA : Fin n ↪ Fin (1 + ((n + 1) + n)) := aoShiftEmb 1 (by omega)
    let dirtyC : Fin (n - 2) ↪ Fin (1 + ((n + 1) + n)) := aoShiftEmb (1 + (n + 1)) (by omega)
    have hc : ∀ i, regA i ≠ ctrlB := fun i h ↦ by
      have hv := congrArg Fin.val h; dsimp only [regA, ctrlB] at hv; rw [aoShiftEmb_apply] at hv
      have := i.2; dsimp only at hv; omega
    have hd : ∀ i j, regA i ≠ dirtyC j := fun i j h ↦ by
      have hv := congrArg Fin.val h; dsimp only [regA, dirtyC] at hv
      rw [aoShiftEmb_apply, aoShiftEmb_apply] at hv; have := i.2; dsimp only at hv; omega
    have hcd : ∀ j, dirtyC j ≠ ctrlB := fun j h ↦ by
      have hv := congrArg Fin.val h; dsimp only [dirtyC, ctrlB] at hv; rw [aoShiftEmb_apply] at hv
      dsimp only at hv; omega
    let cCtrlS := ctrlCoordSuperpositionCircuit hn2' a Δx ctrlB regA dirtyC hc hd hcd
    have hcS_over := isOver_elementary_ctrlCoordSuperpositionCircuit hn2' a Δx ctrlB regA dirtyC
      hc hd hcd
    set U_CS : Gate ((n + 1) + n) := uCtrlS (coordSuperpositionGate a Δx)
    have hcS_mat : cCtrlS.matrix = ctrlLGate U_CS U_CS := by
      apply Subtype.ext; ext y x
      have hv1 := congrArg (fun φ : Qubits (1 + ((n + 1) + n)) ↦ φ.ofLp y)
        (eval_ctrlCoordSuperpositionCircuit_eq_place hn2' a Δx ctrlB regA dirtyC hc hd hcd x)
      rw [show (cCtrlS.eval (ket x)).ofLp y = (cCtrlS.matrix : Matrix _ _ ℂ) y x from
        unitaryEquiv_ket_apply cCtrlS.matrix x y] at hv1
      rw [hv1, ctrlLGate_apply]
      by_cases hxc : x ctrlB = false
      · rw [ite_eq_left hxc, unitaryEquiv_ket_apply, place_apply]
        by_cases hyx0 : y 0 = x 0
        · rw [ite_eq_left hyx0, ite_self]
          dsimp only [U_CS]
          rw [uCtrlS_eq, place_apply]
          have hcx : (splitBits ((splitBits x).2 ∘ uCtrlSEmb n)).1 = fun _ : Fin 1 ↦ false := by
            funext i; rw [Fin.eq_zero i]
            have : (Fin.natAdd 1 (uCtrlSEmb n (Fin.castAdd n 0)) : Fin (1 + ((n + 1) + n))) =
                ctrlB := Fin.ext (by simp [uCtrlSEmb_apply, ctrlB])
            simpa [this] using hxc
          have hcomp2 (z : Fin (1 + ((n + 1) + n)) → Bool) :
              (splitBits ((splitBits z).2 ∘ uCtrlSEmb n)).2 = z ∘ regA := by
            funext i
            have : Fin.natAdd 1 (uCtrlSEmb n (Fin.natAdd 1 i)) = regA i :=
              Fin.ext (by simp [uCtrlSEmb_apply, regA])
            simp only [splitBits_snd, Function.comp_apply, this]
          have hoff_iff :
              (∀ j, (¬∃ i : Fin n, regA i = j) → y j = x j) ↔
                (∀ j, (¬∃ i : Fin (1 + n), uCtrlSEmb n i = j) →
                    (splitBits y).2 j = (splitBits x).2 j) ∧
                  (splitBits ((splitBits y).2 ∘ uCtrlSEmb n)).1 = fun _ : Fin 1 ↦ false := by
            constructor
            · intro hoff; refine ⟨fun j hj ↦ ?_, funext fun i ↦ ?_⟩
              · refine hoff (Fin.natAdd 1 j) ?_
                rintro ⟨i, hi⟩
                exact hj ⟨Fin.natAdd 1 i, Fin.ext (by
                  have h1 : Fin.natAdd 1 (uCtrlSEmb n (Fin.natAdd 1 i)) = regA i :=
                    Fin.ext (by simp [uCtrlSEmb_apply, regA])
                  have hv := congrArg Fin.val (h1.trans hi)
                  simp only [Fin.val_natAdd, Nat.add_left_cancel_iff] at hv
                  exact hv)⟩
              · rw [Fin.eq_zero i]
                have hidx : Fin.natAdd 1 (uCtrlSEmb n (Fin.castAdd n 0)) = ctrlB :=
                  Fin.ext (by simp [uCtrlSEmb_apply, ctrlB])
                have hno : ¬∃ j : Fin n, regA j = ctrlB := fun ⟨j, hj⟩ ↦ hc j hj
                simpa [hidx, hxc] using hoff ctrlB hno
            · rintro ⟨hoff2, hyB⟩ j
              refine Fin.addCases (fun i0 _ ↦ ?_) (fun u hj ↦ ?_) j
              · rw [Fin.eq_zero i0]; exact hyx0
              · by_cases hu : u.1 = n
                · have hu_eq : u = uCtrlSEmb n (Fin.castAdd n 0) :=
                    Fin.ext (by simp [uCtrlSEmb_apply, hu])
                  rw [hu_eq]
                  have h1 := congrFun hyB 0
                  have h2 := congrFun hcx 0
                  simpa using h1.trans h2.symm
                · refine hoff2 u ?_
                  rintro ⟨i, hi⟩
                  by_cases hi0 : i.1 = 0
                  · have hv := congrArg Fin.val hi; simp [uCtrlSEmb_apply, hi0] at hv
                    exact hu hv.symm
                  · exact hj ⟨⟨i.1 - 1, by have := i.2; omega⟩,
                      Fin.ext (by
                        have hv := congrArg Fin.val hi
                        rw [uCtrlSEmb_apply] at hv
                        simp only [hi0, ↓reduceIte] at hv
                        simp [regA]; omega)⟩
          by_cases hoff : ∀ j, (¬∃ i : Fin n, regA i = j) → y j = x j
          · obtain ⟨h1, h2⟩ := hoff_iff.mp hoff
            rw [ite_eq_left hoff, ite_eq_left h1, multiControlOp_apply, ite_eq_left hcx,
              hcx, ite_eq_left h2, hcomp2 y, hcomp2 x]
          · rw [ite_eq_right hoff]
            by_cases h1 : ∀ j, (¬∃ i : Fin (1 + n), uCtrlSEmb n i = j) →
                (splitBits y).2 j = (splitBits x).2 j
            · have h2 : (splitBits ((splitBits y).2 ∘ uCtrlSEmb n)).1 ≠ fun _ : Fin 1 ↦ false :=
                fun h2 ↦ hoff (hoff_iff.mpr ⟨h1, h2⟩)
              rw [ite_eq_left h1, multiControlOp_apply, ite_eq_left hcx, hcx, ite_eq_right h2]
            · rw [ite_eq_right h1]
        · rw [ite_eq_right hyx0]
          have hnot_off : ¬∀ j, (¬∃ i : Fin n, regA i = j) → y j = x j := fun hoff ↦
            hyx0 (hoff 0 (fun ⟨i, hi⟩ ↦ aoShift_ne_zero 1 (by omega) (by omega) i hi))
          rw [ite_eq_right hnot_off]
      · rw [ite_eq_right hxc, ket_apply]
        by_cases hyx : y = x
        · subst hyx
          have hval : (U_CS : Matrix _ _ ℂ) (splitBits y).2 (splitBits y).2 = 1 := by
            dsimp only [U_CS]
            rw [uCtrlS_eq, place_apply, ite_eq_left (fun _ _ ↦ rfl), multiControlOp_apply]
            have hnc : (splitBits ((splitBits y).2 ∘ uCtrlSEmb n)).1 ≠
                fun _ : Fin 1 ↦ false := by
              intro h; have h0 := congrFun h 0
              have hidx : (Fin.natAdd 1 (uCtrlSEmb n (Fin.castAdd n 0)) :
                  Fin (1 + ((n + 1) + n))) = ctrlB :=
                Fin.ext (by simp [uCtrlSEmb_apply, ctrlB])
              exact hxc (by simpa [hidx] using h0)
            simp [hnc]
          rw [ite_eq_left rfl, ite_eq_left rfl, ite_self, hval]
        · rw [ite_eq_right hyx]
          by_cases h0 : y 0 = x 0
          · rw [ite_eq_left h0, ite_self]
            have h2 : (splitBits y).2 ≠ (splitBits x).2 := fun h ↦ hyx (by
              rw [← joinBits_splitBits y, ← joinBits_splitBits x, h]
              congr 1; funext i; rw [Fin.eq_zero i]; exact h0)
            have hzero : (U_CS : Matrix _ _ ℂ) (splitBits y).2 (splitBits x).2 = 0 := by
              dsimp only [U_CS]
              rw [uCtrlS_eq, place_apply]
              by_cases hoff : ∀ j, (¬∃ i : Fin (1 + n), uCtrlSEmb n i = j) →
                  (splitBits y).2 j = (splitBits x).2 j
              · rw [ite_eq_left hoff, multiControlOp_apply]
                have hnc : (splitBits ((splitBits x).2 ∘ uCtrlSEmb n)).1 ≠
                    fun _ : Fin 1 ↦ false := by
                  intro h; apply hxc
                  have h0' := congrFun h 0
                  have hidx : Fin.natAdd 1 (uCtrlSEmb n (Fin.castAdd n 0)) = ctrlB :=
                    Fin.ext (by simp [uCtrlSEmb_apply, ctrlB])
                  simpa [hidx] using h0'
                rw [ite_eq_right hnc]
                split_ifs with ha hb
                · exfalso; apply h2; funext u
                  by_cases hex : ∃ i : Fin (1 + n), uCtrlSEmb n i = u
                  · rcases hex with ⟨i, rfl⟩
                    have hcomp : (splitBits y).2 ∘ uCtrlSEmb n = (splitBits x).2 ∘ uCtrlSEmb n := by
                      rw [← joinBits_splitBits ((splitBits y).2 ∘ uCtrlSEmb n),
                        ← joinBits_splitBits ((splitBits x).2 ∘ uCtrlSEmb n), ha, hb]
                    exact congrFun hcomp i
                  · exact hoff u hex
                · rfl
                · rfl
              · rw [ite_eq_right hoff]
            exact hzero.symm
          · rw [ite_eq_right h0]
    have hbuild (initB : Gate 1) (c₀ c₁ α : ℝ) (hα : 0 < α) (hscale : 2 * c₀ * c₁ = α⁻¹)
        (hc0 : (initB : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false) =
          (c₀ : ℂ))
        (hc1 : (initB : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ true) (fun _ ↦ false) =
          (c₁ : ℂ)) :
        ∃ C : Circuit (1 + ((n + 1) + n)),
          n + 1 ≤ 2 * n - 1 ∧
          C.IsOver elementaryGateSet ∧
          oneQubitCount C ≤ 64 * n ^ 2 + 114 - 100 * n ∧
          oneQubitCount C ≤ 2304 * n ^ 2 - 1064 * n - 109 ∧
          cnotCount C ≤ 48 * n ^ 2 + 80 - 80 * n ∧
          cnotCount C ≤ 1864 * n ^ 2 - 860 * n - 92 ∧
          C.matrix⁻¹ = C.matrix ∧
          IsPostSelectedBlockEncoding 1 (n + 1) n α 0 X C.matrix ∧
          (∀ y x : Fin (1 + ((n + 1) + n)) → Bool,
            (splitBits (splitBits y).2).2 ≠ (splitBits (splitBits x).2).2 →
              (C.matrix : Matrix _ _ ℂ) y x = 0) := by
      let C := rattewCircuitGen hn2' initB false cCtrlS
      have hmat := matrix_rattewCircuitGen hn2' initB (coordSuperpositionGate a Δx) false
        cCtrlS hcS_mat
      have h1q : oneQubitCount C = 64 * n ^ 2 + 114 - 100 * n := by
        dsimp only [C]
        rw [oneQubitCount_rattewCircuitGen, oneQubitCount_ctrlCoordSuperpositionCircuit]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        have h90 : 90 * n ≤ 32 * n ^ 2 + 80 := by nlinarith
        have h100 : 100 * n ≤ 64 * n ^ 2 + 114 := by nlinarith
        omega
      refine ⟨C, by omega, isOver_elementary_rattewCircuitGen hn2' initB false cCtrlS hcS_over,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact le_of_eq h1q
      · rw [h1q]
        have h100 : 100 * n ≤ 64 * n ^ 2 + 114 := by nlinarith
        have hmargin : 64 * n ^ 2 + 114 + 1064 * n + 109 ≤ 2304 * n ^ 2 + 100 * n := by nlinarith
        omega
      · dsimp only [C]
        rw [cnotCount_rattewCircuitGen, cnotCount_ctrlCoordSuperpositionCircuit]
        have h70 : 70 * n ≤ 24 * n ^ 2 + 62 := by nlinarith
        have h80 : 80 * n ≤ 48 * n ^ 2 + 80 := by nlinarith
        omega
      · dsimp only [C]
        rw [cnotCount_rattewCircuitGen, cnotCount_ctrlCoordSuperpositionCircuit]
        have h70 : 70 * n ≤ 24 * n ^ 2 + 62 := by nlinarith
        have hmargin : 48 * n ^ 2 + 80 + 860 * n + 92 ≤ 1864 * n ^ 2 + 80 * n := by nlinarith
        omega
      · rw [hmat]; exact rattewBlockEncGen_inv_eq_self initB _ false
      · rw [hmat]
        have hbe := isPostSelectedBlockEncoding_rattewBlockEncGen (h := n) initB c₀ c₁ α hα hscale
          hc0 hc1 (coordSuperpositionGate a Δx) false
        have hU0 := unitaryEquiv_coordSuperpositionGate_zero hn2' a Δx hv_ne
        dsimp only at hbe hU0
        have hdiag :
            (Matrix.diagonal fun k ↦
              ((if false then ((unitaryEquiv (coordSuperpositionGate a Δx) (ketZero n)).ofLp k).im
                else ((unitaryEquiv (coordSuperpositionGate a Δx) (ketZero n)).ofLp k).re : ℝ) :
                ℂ)) = X := by
          ext i j
          simp only [Matrix.diagonal_apply, X, Bool.false_eq_true, ↓reduceIte]
          by_cases hij : i = j
          · subst hij
            rw [ite_eq_left rfl, ite_eq_left rfl, hU0]
            have hv_eq : (WithLp.toLp 2 fun k : Fin n → Bool ↦
                ((a + (bitsToNat k : ℝ) * Δx : ℝ) : ℂ)) = v := rfl
            rw [hv_eq, hv_norm]
            simp [v]
          · simp [hij]
        rwa [hdiag] at hbe
      · intro y x hne
        rw [hmat]
        exact rattewBlockEncGen_preserves_data initB (coordSuperpositionGate a Δx) false y x hne
    refine ⟨hbuild Gate.hadamard (Real.sqrt 2)⁻¹ (Real.sqrt 2)⁻¹ 1 (by norm_num)
        (by rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num)
        (by simp [Gate.hadamard_apply]) (by simp [Gate.hadamard_apply]), ?_⟩
    obtain ⟨C, h1, h2, _, h4, _, h6, h7, h8, _⟩ :=
      hbuild (rotY (Real.pi / 4)) (Real.cos (Real.pi / 8)) (Real.sin (Real.pi / 8))
        (Real.sqrt 2) (Real.sqrt_pos.mpr (by norm_num))
        (by
          have hsin := Real.sin_two_mul (Real.pi / 8)
          rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.sin_pi_div_four] at hsin
          have h2 : 2 * Real.cos (Real.pi / 8) * Real.sin (Real.pi / 8) =
              Real.sqrt 2 / 2 := by linarith
          rw [h2]
          have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
          field_simp [hsq2]
          exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
        (by simp [rotY_apply, show Real.pi / 4 / 2 = Real.pi / 8 by ring])
        (by simp [rotY_apply, show Real.pi / 4 / 2 = Real.pi / 8 by ring])
    exact ⟨C, h1, h2, h4, h6, h7, h8⟩

end Papers.arxiv_2411_01131
