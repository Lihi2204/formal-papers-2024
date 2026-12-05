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

public import Papers.arxiv_2411_01131.PolyPrep
public import Papers.arxiv_2411_01131.QSP
public import Papers.arxiv_2411_01131.WalshAnsatz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Combination of Polynomials — Theorems 1 & 3

Unconditional formalization (under standard Lean axioms) of the polynomial state-preparation
pipeline of `arXiv:2411.01131` (Section 3 & Appendix B, `main.tex:231-245`, `424-463`):

- `exists_polyCombOracleCircuit`: shared-oracle `(Λ, 4, 0)` post-selected block-encoding of
  `diag(∑_s c_s P_s(d_k))` using `Q - 1` uncontrolled calls + `1` controlled call to `Ô_x`
  (`main.tex:452`) and `Q` 3-control `R_z` multiplexers, preserving the trailing `n`-qubit data
  register basis (reused in Theorem 2).
- `linear_combination_of_polynomials`: Theorem 1 (`main.tex:231-245`) & Theorem 3
  (`main.tex:426-463`), with exact post-selected state `discreteFunctionState n a b f`, exact
  success probability `‖unnormFunctionState n a b f‖² / (2^n Λ²)`, `≤ 2n - 1` ancillas, and the
  exact Theorem 3 gate-count bounds.
-/

public section

namespace Papers.arxiv_2411_01131

open Cslib.Quantum Polynomial Complex Finset Matrix

/-! ### Part 1: Shared-Oracle Four-Polynomial LCU Circuit (`exists_polyCombOracleCircuit`) -/

private def lcpShift3Emb (m : ℕ) : Fin (1 + m) ↪ Fin (4 + m) where
  toFun i := ⟨i.1 + 3, by omega⟩
  inj' _ _ h := Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega)

@[simp]
private theorem lcpShift3Emb_apply (m : ℕ) (i : Fin (1 + m)) :
    lcpShift3Emb m i = ⟨i.1 + 3, by omega⟩ := rfl

private def lcpCtrl012Emb (m : ℕ) : Fin 3 ↪ Fin (4 + m) where
  toFun i := ⟨i.1, by have := i.2; omega⟩
  inj' _ _ h := Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; exact hv)

@[simp]
private theorem lcpCtrl012Emb_apply (m : ℕ) (i : Fin 3) :
    lcpCtrl012Emb m i = ⟨i.1, by have := i.2; omega⟩ := rfl

private theorem lcpCtrl012_ne_three (m : ℕ) (i : Fin 3) :
    lcpCtrl012Emb m i ≠ ⟨3, by omega⟩ := fun h ↦ by
  have hv := congrArg Fin.val h; have := i.2; simp at hv; omega

private noncomputable def lcpLiftState {m : ℕ} (p : Fin 3 → Bool) (φ : Qubits (1 + m)) :
    Qubits (4 + m) :=
  WithLp.toLp 2 fun z ↦
    if (fun i : Fin 3 ↦ z (lcpCtrl012Emb m i)) = p then φ.ofLp (z ∘ lcpShift3Emb m) else 0

private def lcpSplitEquiv (m : ℕ) :
    (Fin 3 → Bool) × (Fin (1 + m) → Bool) ≃ (Fin (4 + m) → Bool) where
  toFun p i := if h : i.1 < 3 then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - 3, by have := i.2; omega⟩
  invFun z := (fun i ↦ z (lcpCtrl012Emb m i), z ∘ lcpShift3Emb m)
  left_inv := fun ⟨_, _⟩ ↦ by
    ext i
    · dsimp only; simp only [lcpCtrl012Emb_apply, i.2, ↓reduceDIte]
    · dsimp only
      have hlt : ¬(i.1 + 3 < 3) := by omega
      simp only [Function.comp_apply, lcpShift3Emb_apply, hlt, ↓reduceDIte, Nat.add_sub_cancel]
  right_inv := fun z ↦ by
    funext i
    by_cases h : i.1 < 3
    · dsimp only; rw [dite_eq_left h]; rfl
    · dsimp only; rw [dite_eq_right h]
      exact congrArg z (Fin.ext (by simp only [lcpShift3Emb_apply]; omega))

private theorem lcpLiftState_ket {m : ℕ} (p : Fin 3 → Bool) (x : Fin (1 + m) → Bool) :
    lcpLiftState p (ket x) = ket (lcpSplitEquiv m (p, x)) := by
  ext z
  simp only [lcpLiftState, ket_apply]
  have hiff : ((fun i : Fin 3 ↦ z (lcpCtrl012Emb m i)) = p ∧ z ∘ lcpShift3Emb m = x) ↔
      z = lcpSplitEquiv m (p, x) := by
    rw [← (lcpSplitEquiv m).symm.injective.eq_iff, Equiv.symm_apply_apply, Prod.ext_iff]
    rfl
  by_cases hp : (fun i : Fin 3 ↦ z (lcpCtrl012Emb m i)) = p
  · rw [ite_eq_left hp]
    refine if_congr ⟨fun hx ↦ hiff.mp ⟨hp, hx⟩, fun hz ↦ (hiff.mpr hz).2⟩ rfl rfl
  · rw [ite_eq_right hp, ite_eq_right (fun hz ↦ hp (hiff.mpr hz).1)]

private theorem lcpLiftState_smul {m : ℕ} (p : Fin 3 → Bool) (c : ℂ) (φ : Qubits (1 + m)) :
    lcpLiftState p (c • φ) = c • lcpLiftState p φ := by
  ext z; simp only [lcpLiftState, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

private theorem lcpLiftState_sum {m : ℕ} {ι : Type*} (s : Finset ι) (p : Fin 3 → Bool)
    (f : ι → Qubits (1 + m)) :
    lcpLiftState p (∑ i ∈ s, f i) = ∑ i ∈ s, lcpLiftState p (f i) := by
  ext z; simp only [lcpLiftState, WithLp.ofLp_sum, Finset.sum_apply]; split_ifs <;> simp

private theorem mapWires_lcpShift3_matrix_eq {m : ℕ} (C : Circuit (1 + m)) :
    (Circuit.mapWires (lcpShift3Emb m) C).matrix = place (lcpShift3Emb m) C.matrix := by
  induction C with
  | nil => simp [Circuit.mapWires, Circuit.matrix, map_one]
  | cons g rest ih =>
    rw [Circuit.mapWires_cons, Circuit.matrix_cons, Circuit.matrix_cons, ih, map_mul]
    congr 1
    apply Subtype.ext
    ext y x
    simp only [PlacedGate.mapWires, PlacedGate.matrix_apply, place_apply]
    by_cases h0 : ∀ i : Fin 3, y (lcpCtrl012Emb m i) = x (lcpCtrl012Emb m i)
    · have houter :
          ∀ j : Fin (4 + m), (¬∃ i : Fin (1 + m), lcpShift3Emb m i = j) → y j = x j := by
        intro j hj
        have hj3 : j.1 < 3 := by
          by_contra hge
          exact hj ⟨⟨j.1 - 3, by have := j.2; omega⟩, Fin.ext (by simp; omega)⟩
        have hj_eq : j = lcpCtrl012Emb m ⟨j.1, hj3⟩ := Fin.ext rfl
        rw [hj_eq]; exact h0 ⟨j.1, hj3⟩
      have hiff :
          (∀ j : Fin (4 + m),
            (¬∃ i : Fin g.arity, (g.wires.trans (lcpShift3Emb m)) i = j) → y j = x j) ↔
          (∀ j : Fin (1 + m), (¬∃ i : Fin g.arity, g.wires i = j) →
            (y ∘ lcpShift3Emb m) j = (x ∘ lcpShift3Emb m) j) := by
        constructor
        · intro hall j hj
          exact hall (lcpShift3Emb m j) fun ⟨i, hi⟩ ↦ hj ⟨i, (lcpShift3Emb m).injective hi⟩
        · intro hall j hj
          by_cases hj3 : j.1 < 3
          · have hj_eq : j = lcpCtrl012Emb m ⟨j.1, hj3⟩ := Fin.ext rfl
            rw [hj_eq]; exact h0 ⟨j.1, hj3⟩
          · have hj_eq : j = lcpShift3Emb m ⟨j.1 - 3, by have := j.2; omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hj_eq]
            exact hall ⟨j.1 - 3, by have := j.2; omega⟩ fun ⟨i, hi⟩ ↦
              hj ⟨i, by simp only [Function.Embedding.trans_apply]; rw [hj_eq, hi]⟩
      rw [ite_eq_left houter, if_congr hiff rfl rfl]
      rfl
    · push Not at h0
      obtain ⟨i₀, hi₀⟩ := h0
      have h1 : ¬∀ j : Fin (4 + m),
          (¬∃ i : Fin g.arity, (g.wires.trans (lcpShift3Emb m)) i = j) → y j = x j := by
        intro hall; apply hi₀
        refine hall (lcpCtrl012Emb m i₀) fun ⟨i, hi⟩ ↦ ?_
        have hv := congrArg Fin.val hi; have := i₀.2; simp at hv; omega
      have h2 : ¬∀ j : Fin (4 + m),
          (¬∃ i : Fin (1 + m), lcpShift3Emb m i = j) → y j = x j := by
        intro hall; apply hi₀
        refine hall (lcpCtrl012Emb m i₀) fun ⟨i, hi⟩ ↦ ?_
        have hv := congrArg Fin.val hi; have := i₀.2; simp at hv; omega
      rw [ite_eq_right h1, ite_eq_right h2]

private theorem eval_mapWires_lcpShift3 {m : ℕ} (C : Circuit (1 + m)) (p : Fin 3 → Bool)
    (φ : Qubits (1 + m)) :
    Circuit.eval (Circuit.mapWires (lcpShift3Emb m) C) (lcpLiftState p φ) =
      lcpLiftState p (Circuit.eval C φ) := by
  rw [Circuit.eval, Circuit.eval, mapWires_lcpShift3_matrix_eq]
  ext z
  simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, place_apply, lcpLiftState]
  rw [← (lcpSplitEquiv m).sum_comp, Fintype.sum_prod_type]
  have houter (a : Fin 3 → Bool) (x : Fin (1 + m) → Bool) :
      (∀ j : Fin (4 + m), (¬∃ i : Fin (1 + m), lcpShift3Emb m i = j) →
        z j = lcpSplitEquiv m (a, x) j) ↔ (fun i : Fin 3 ↦ z (lcpCtrl012Emb m i)) = a := by
    constructor
    · intro h; funext i
      have hi := h (lcpCtrl012Emb m i) fun ⟨j, hj⟩ ↦ by
        have hv := congrArg Fin.val hj; have := i.2; simp at hv; omega
      simpa [lcpSplitEquiv, i.2] using hi
    · intro h j hj
      have hj3 : j.1 < 3 := by
        by_contra hge
        exact hj ⟨⟨j.1 - 3, by have := j.2; omega⟩, Fin.ext (by simp; omega)⟩
      have hj_eq : j = lcpCtrl012Emb m ⟨j.1, hj3⟩ := Fin.ext rfl
      rw [hj_eq, ← h]; simp [lcpSplitEquiv, hj3]
  rw [Finset.sum_eq_single p]
  · by_cases hzp : (fun i : Fin 3 ↦ z (lcpCtrl012Emb m i)) = p
    · rw [ite_eq_left hzp]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have h1 : (fun i : Fin 3 ↦ lcpSplitEquiv m (p, x) (lcpCtrl012Emb m i)) = p := by
        funext i; simp [lcpSplitEquiv, i.2]
      have h2 : lcpSplitEquiv m (p, x) ∘ lcpShift3Emb m = x := by
        funext i
        have hlt : ¬(i.1 + 3 < 3) := by omega
        simp only [Function.comp_apply, lcpSplitEquiv, Equiv.coe_fn_mk, lcpShift3Emb_apply,
          hlt, ↓reduceDIte, Nat.add_sub_cancel]
      rw [ite_eq_left ((houter p x).mpr hzp), h1, ite_eq_left rfl, h2]
    · rw [ite_eq_right hzp]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [ite_eq_right (fun h ↦ hzp ((houter p x).mp h)), zero_mul]
  · intro a _ ha
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have h1 : (fun i : Fin 3 ↦ lcpSplitEquiv m (a, x) (lcpCtrl012Emb m i)) = a := by
      funext i; simp [lcpSplitEquiv, i.2]
    rw [h1, ite_eq_right ha, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem eval_lcpMultiplexedRz {m : ℕ} (θ : (Fin 2 → Bool) → ℝ) (p : Fin 3 → Bool)
    (φ : Qubits (1 + m)) :
    let s : Fin 2 → Bool := fun j ↦ p ⟨j.1, by omega⟩
    let angle : (Fin 3 → Bool) → ℝ := fun u ↦
      let φ0 := θ (fun j ↦ u ⟨j.1, by omega⟩)
      if u 2 then 2 * φ0 else -(2 * φ0)
    Circuit.eval
      (multiplexedRzCircuit (lcpCtrl012Emb m) ⟨3, by omega⟩ (lcpCtrl012_ne_three m) angle)
      (lcpLiftState p φ) =
    lcpLiftState p (unitaryEquiv (phaseReflection 1 m (if p 2 then -(θ s) else θ s)) φ) := by
  intro s angle
  rw [← sum_smul_ket φ, lcpLiftState_sum, map_sum, map_sum, lcpLiftState_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [lcpLiftState_smul, map_smul, map_smul, lcpLiftState_smul, lcpLiftState_ket,
    eval_multiplexedRz_ket]
  have hcomp : lcpSplitEquiv m (p, x) ∘ lcpCtrl012Emb m = p := by
    funext i; simp [lcpSplitEquiv, i.2]
  rw [hcomp]
  have hang : angle p = -2 * (if p 2 then -(θ s) else θ s) := by
    dsimp only [angle, s]; cases p 2 <;> simp
  rw [hang, eval_placeRotZ_ket, ← matrix_placeOne_rotZ_eq_phaseReflection, ← PlacedGate.eval,
    eval_placeRotZ_ket, lcpLiftState_smul, lcpLiftState_ket]
  have hbit : lcpSplitEquiv m (p, x) ⟨3, by omega⟩ = x ⟨0, by omega⟩ := by simp [lcpSplitEquiv]
  rw [hbit]

/-- Shared-oracle `k`-layer alternating phase sequence on `4 + m` wires:
`k` uncontrolled calls to `C_x` interleaved with `k` 3-control `R_z` multiplexers. -/
private noncomputable def polyCombLayers {m : ℕ} (C_x : Circuit (1 + m)) :
    ∀ {k : ℕ}, (Fin k → (Fin 2 → Bool) → ℝ) → Circuit (4 + m)
  | 0, _ => []
  | _ + 1, θ =>
      polyCombLayers C_x (fun i ↦ θ i.succ) ++
        Circuit.mapWires (lcpShift3Emb m) C_x ++
        multiplexedRzCircuit (lcpCtrl012Emb m) ⟨3, by omega⟩ (lcpCtrl012_ne_three m)
          (fun u ↦
            let φ0 := θ 0 (fun j ↦ u ⟨j.1, by omega⟩)
            if u 2 then 2 * φ0 else -(2 * φ0))

private theorem isOver_elementary_polyCombLayers {m k : ℕ} {C_x : Circuit (1 + m)}
    (hC : C_x.IsOver elementaryGateSet) (θ : Fin k → (Fin 2 → Bool) → ℝ) :
    (polyCombLayers C_x θ).IsOver elementaryGateSet := by
  induction k with
  | zero => intro g hg; cases hg
  | succ k ih =>
    unfold polyCombLayers
    exact isOver_append (isOver_append (ih _) (isOver_mapWires _ hC))
      (isOver_elementary_multiplexedRz _ _ _ _)

private theorem oneQubitCount_polyCombLayers {m k : ℕ} (C_x : Circuit (1 + m))
    (θ : Fin k → (Fin 2 → Bool) → ℝ) :
    oneQubitCount (polyCombLayers C_x θ) = k * (oneQubitCount C_x + 8) := by
  induction k with
  | zero => simp [polyCombLayers]
  | succ k ih =>
    unfold polyCombLayers
    rw [oneQubitCount_append, oneQubitCount_append, ih, oneQubitCount_mapWires,
      oneQubitCount_multiplexedRz]
    ring

private theorem cnotCount_polyCombLayers {m k : ℕ} (C_x : Circuit (1 + m))
    (θ : Fin k → (Fin 2 → Bool) → ℝ) :
    cnotCount (polyCombLayers C_x θ) = k * (cnotCount C_x + 14) := by
  induction k with
  | zero => simp [polyCombLayers]
  | succ k ih =>
    unfold polyCombLayers
    rw [cnotCount_append, cnotCount_append, ih, cnotCount_mapWires, cnotCount_multiplexedRz]
    ring

private theorem eval_polyCombLayers {m k : ℕ} {C_x : Circuit (1 + m)}
    (hU_inv : C_x.matrix⁻¹ = C_x.matrix) (θ : Fin k → (Fin 2 → Bool) → ℝ)
    (p : Fin 3 → Bool) (φ : Qubits (1 + m)) :
    let s : Fin 2 → Bool := fun j ↦ p ⟨j.1, by omega⟩
    let Φ_s : Fin k → ℝ := fun i ↦ θ i s
    Circuit.eval (polyCombLayers C_x θ) (lcpLiftState p φ) =
      lcpLiftState p
        (unitaryEquiv (alternatingPhaseSeq C_x.matrix (if p 2 then -Φ_s else Φ_s)) φ) := by
  intro s Φ_s
  induction k generalizing φ with
  | zero =>
    simp [polyCombLayers, alternatingPhaseSeq_zero, unitaryEquiv_one]
  | succ k ih =>
    unfold polyCombLayers
    rw [Circuit.eval_append, Circuit.eval_append, ih (fun i ↦ θ i.succ) φ,
      eval_mapWires_lcpShift3, eval_lcpMultiplexedRz, Circuit.eval,
      alternatingPhaseSeq_succ_of_selfInv hU_inv, unitaryEquiv_mul, unitaryEquiv_mul]
    have h0 : (if p 2 then -Φ_s else Φ_s) 0 = if p 2 then -(θ 0 s) else θ 0 s := by
      cases p 2 <;> rfl
    have htail : (fun i : Fin k ↦ (if p 2 then -Φ_s else Φ_s) i.succ) =
        if p 2 then -(fun i : Fin k ↦ θ i.succ s) else (fun i : Fin k ↦ θ i.succ s) := by
      cases p 2 <;> rfl
    rw [h0, htail]

/-- Shared-oracle four-polynomial LCU block-encoding (`main.tex:426-463`):
given ANY self-inverse `(1, 1, 0)` block-encoding `C_x` of `diag(d_k)` (`d_k ∈ ℝ`),
degree `Q ≥ 1`, four valid parity-definite polynomials `P : (Fin 2 → Bool) → Polynomial ℝ`
(`s 1 = false` odd, `s 1 = true` even), complex weights `c : (Fin 2 → Bool) → ℂ`, and
scaling factor `Λ > 0` with `∑ s, ‖c s‖ ≤ Λ`, constructs an explicit elementary
`(Λ, 4, 0)` post-selected block-encoding of `diag(∑ s, c s * P s (d_k))` using
ONLY `Q - 1` uncontrolled calls + `1` controlled call to `C_x`, and preserving the trailing
`n`-qubit data register basis whenever `C_x` does. -/
theorem exists_polyCombOracleCircuit {a n Q : ℕ} (hQ : 1 ≤ Q)
    (C_x : Circuit (1 + (a + n))) (hCx_over : C_x.IsOver elementaryGateSet)
    (hCx_inv : C_x.matrix⁻¹ = C_x.matrix)
    {d : (Fin n → Bool) → ℝ}
    (hCx_be : IsPostSelectedBlockEncoding 1 a n 1 0 (Matrix.diagonal fun k ↦ (d k : ℂ)) C_x.matrix)
    (P : (Fin 2 → Bool) → Polynomial ℝ)
    (hP : ∀ s : Fin 2 → Bool, IsValidPolyComponent Q (if s 1 then 0 else 1) (P s))
    (c : (Fin 2 → Bool) → ℂ) (Λ : ℝ) (hΛ_pos : 0 < Λ)
    (hΛ_ge : ∑ s : Fin 2 → Bool, ‖c s‖ ≤ Λ) :
    ∃ C : Circuit (4 + (a + n)),
      C.IsOver elementaryGateSet ∧
      oneQubitCount C =
        (Q - 1) * oneQubitCount C_x + (4 * oneQubitCount C_x + 8 * cnotCount C_x) +
          8 * Q + 14 ∧
      cnotCount C =
        (Q - 1) * cnotCount C_x + (2 * oneQubitCount C_x + 6 * cnotCount C_x) +
          14 * Q + 4 ∧
      IsPostSelectedBlockEncoding 4 a n Λ 0
        (Matrix.diagonal fun k ↦ ∑ s : Fin 2 → Bool, c s * (((P s).eval (d k) : ℝ) : ℂ))
        C.matrix ∧
      ((∀ y x : Fin (1 + (a + n)) → Bool,
          (splitBits (splitBits y).2).2 ≠ (splitBits (splitBits x).2).2 →
            (C_x.matrix : Matrix _ _ ℂ) y x = 0) →
        ∀ y x : Fin (4 + (a + n)) → Bool,
          (splitBits (splitBits y).2).2 ≠ (splitBits (splitBits x).2).2 →
            (C.matrix : Matrix _ _ ℂ) y x = 0) := by
  let L : ℝ := ∑ s : Fin 2 → Bool, ‖c s‖
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let r : ℝ := L / Λ
  have hr_nn : 0 ≤ r := div_nonneg hL_nn hΛ_pos.le
  have hr_le : r ≤ 1 := (div_le_one hΛ_pos).mpr hΛ_ge
  let P_scaled : (Fin 2 → Bool) → Polynomial ℝ := fun s ↦ C r * P s
  have hP_scaled (s : Fin 2 → Bool) :
      IsValidPolyComponent Q (if s 1 then 0 else 1) (P_scaled s) := by
    have hs := hP s
    rw [isValidPolyComponent_iff] at hs ⊢
    obtain ⟨hdeg, hpar, hbnd⟩ := hs
    refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans hdeg, fun k hk ↦ ?_, fun x hx ↦ ?_⟩
    · rw [Polynomial.coeff_C_mul, hpar k hk, mul_zero]
    · rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_of_nonneg hr_nn]
      have hlt := hbnd x hx
      nlinarith [abs_nonneg ((P s).eval x)]
  -- Choose `w_prep`, `w_unprep` with `∑ ‖w s‖² = 1` and `conj(w_unprep s) * w_prep s * r = c s/Λ`.
  let phase (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)
  have hphase_norm (z : ℂ) : ‖phase z‖ = 1 := by
    dsimp only [phase]
    split_ifs with hz
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
        div_self (norm_ne_zero_iff.mpr hz)]
  let w_prep : (Fin 2 → Bool) → ℂ := fun s ↦
    if L = 0 then (if s = ![false, false] then 1 else 0)
    else ((Real.sqrt (‖c s‖ / L) : ℝ) : ℂ) * phase (c s)
  let w_unprep : (Fin 2 → Bool) → ℂ := fun s ↦
    if L = 0 then (if s = ![false, false] then 1 else 0)
    else ((Real.sqrt (‖c s‖ / L) : ℝ) : ℂ)
  have hw_unprep_sq : ∑ s : Fin 2 → Bool, ‖w_unprep s‖ ^ 2 = 1 := by
    by_cases hL0 : L = 0
    · simp only [w_unprep, hL0, ↓reduceIte]
      rw [Finset.sum_eq_single (![false, false])]
      · simp
      · intro s _ hs; simp [hs]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hLpos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL0)
      simp only [w_unprep, hL0, ↓reduceIte, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (div_nonneg (norm_nonneg _) hLpos.le)]
      rw [← Finset.sum_div, div_self hL0]
  have hw_prep_sq : ∑ s : Fin 2 → Bool, ‖w_prep s‖ ^ 2 = 1 := by
    have heq : ∀ s, ‖w_prep s‖ ^ 2 = ‖w_unprep s‖ ^ 2 := fun s ↦ by
      by_cases hL0 : L = 0
      · simp [w_prep, w_unprep, hL0]
      · simp only [w_prep, w_unprep, hL0, ↓reduceIte, norm_mul, hphase_norm, mul_one]
    simp_rw [heq]; exact hw_unprep_sq
  have hw_prod (s : Fin 2 → Bool) (x : ℝ) :
      (starRingEnd ℂ) (w_unprep s) * w_prep s * (((P_scaled s).eval x : ℝ) : ℂ) =
        (Λ⁻¹ : ℂ) * (c s * (((P s).eval x : ℝ) : ℂ)) := by
    by_cases hL0 : L = 0
    · have hcs0 : c s = 0 := by
        have hle : ‖c s‖ ≤ L :=
          Finset.single_le_sum (fun j _ ↦ norm_nonneg (c j)) (Finset.mem_univ s)
        exact norm_eq_zero.mp (by linarith [norm_nonneg (c s)])
      simp [P_scaled, r, hL0, hcs0]
    · have hLpos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL0)
      simp only [w_unprep, w_prep, hL0, ↓reduceIte, Complex.conj_ofReal, P_scaled,
        Polynomial.eval_mul, Polynomial.eval_C, Complex.ofReal_mul]
      have hsq : ((Real.sqrt (‖c s‖ / L) : ℝ) : ℂ) * ((Real.sqrt (‖c s‖ / L) : ℝ) : ℂ) =
          ((‖c s‖ / L : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (norm_nonneg _) hLpos.le)]
      have hcp : ((‖c s‖ : ℝ) : ℂ) * phase (c s) = c s := by
        dsimp only [phase]
        split_ifs with hcs
        · simp [hcs]
        · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hcs))
      have h1 : ((Real.sqrt (‖c s‖ / L) : ℝ) : ℂ) *
          (((Real.sqrt (‖c s‖ / L) : ℝ) : ℂ) * phase (c s)) * ((r : ℝ) : ℂ) =
          (Λ⁻¹ : ℂ) * c s := by
        rw [← mul_assoc, hsq]
        dsimp only [r]
        rw [Complex.ofReal_div, Complex.ofReal_div]
        have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL0
        calc ((‖c s‖ : ℂ) / (L : ℂ)) * phase (c s) * ((L : ℂ) / (Λ : ℂ))
            = (Λ : ℂ)⁻¹ * (((‖c s‖ : ℂ) * phase (c s)) * ((L : ℂ) / (L : ℂ))) := by ring
          _ = (Λ⁻¹ : ℂ) * c s := by rw [div_self hLC, mul_one, hcp]
      linear_combination (((P s).eval x : ℝ) : ℂ) * h1
  -- Extract QSP phases for each branch `s : Fin 2 → Bool`.
  let b_same : Bool := decide (Q % 2 = 0)
  have hsame_iff (s : Fin 2 → Bool) : (s 1 = b_same) ↔ (if s 1 then 0 else 1) = Q % 2 := by
    dsimp only [b_same]; cases s 1 <;> simp <;> omega
  have hphases : ∀ s : Fin 2 → Bool,
      ∃ (θ_in : Fin (Q - 1) → ℝ) (θ_top : ℝ),
        (s 1 = b_same →
          ∀ x : ℝ,
            ((qspA (Fin.cons θ_top θ_in)).eval (x : ℂ) +
              (qspA (-(Fin.cons θ_top θ_in))).eval (x : ℂ)) / 2 =
            (((P_scaled s).eval x : ℝ) : ℂ)) ∧
        (s 1 ≠ b_same →
          (2 ≤ Q →
            θ_top = 0 ∧
            ∀ x : ℝ,
              ((qspA θ_in).eval (x : ℂ) + (qspA (-θ_in)).eval (x : ℂ)) / 2 =
                (((P_scaled s).eval x : ℝ) : ℂ)) ∧
          (Q = 1 →
            ∀ x : ℝ,
              (Complex.exp (Complex.I * (θ_top : ℂ)) +
                Complex.exp (Complex.I * ((-θ_top : ℝ) : ℂ))) / 2 =
              (((P_scaled s).eval x : ℝ) : ℂ))) := by
    intro s
    by_cases hs : s 1 = b_same
    · have hpar : (if s 1 then 0 else 1) = Q % 2 := (hsame_iff s).mp hs
      have hvalidQ : IsValidPolyComponent Q Q (P_scaled s) := by
        have h1 := hP_scaled s
        rw [isValidPolyComponent_iff] at h1 ⊢
        refine ⟨h1.1, fun k hk ↦ h1.2.1 k (by omega), h1.2.2⟩
      obtain ⟨Φ, hΦ⟩ := qsp_real_poly_phases hQ (P_scaled s) hvalidQ
      let eQ : Fin (Q - 1 + 1) ≃ Fin Q := finCongr (by omega)
      let Φ' : Fin (Q - 1 + 1) → ℝ := Φ ∘ eQ
      have hqA_finCongr : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (ψ : Fin m₂ → ℝ),
          qspA (ψ ∘ finCongr h) = qspA ψ := by rintro _ _ rfl _; rfl
      have hqA_cast : qspA Φ' = qspA Φ := hqA_finCongr (by omega) Φ
      have hqA_neg_cast : qspA (-Φ') = qspA (-Φ) := hqA_finCongr (by omega) (-Φ)
      refine ⟨fun i ↦ Φ' i.succ, Φ' 0, fun _ x ↦ ?_, fun hne ↦ absurd hs hne⟩
      have hcons : Fin.cons (Φ' 0) (fun i : Fin (Q - 1) ↦ Φ' i.succ) = Φ' := by
        funext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
      rw [hcons, hqA_cast, hqA_neg_cast]
      exact hΦ x
    · have hpar : (if s 1 then 0 else 1) ≠ Q % 2 := fun h ↦ hs ((hsame_iff s).mpr h)
      have hpar0 : (if s 1 then 0 else 1) % 2 ≠ Q % 2 := by
        cases h1s : s 1 <;> simp [h1s] at hpar ⊢ <;> omega
      have h1 := hP_scaled s
      rw [isValidPolyComponent_iff] at h1
      have hdeg_lt : (P_scaled s).natDegree ≤ Q - 1 := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
        by_cases hkQ : k = Q
        · rw [hkQ]; exact h1.2.1 Q hpar0.symm
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      by_cases hQ2 : 2 ≤ Q
      · have hpar' : (if s 1 then 0 else 1) % 2 = (Q - 1) % 2 := by
          cases h1s : s 1 <;> simp [h1s] at hpar ⊢ <;> omega
        have hvalid1 : IsValidPolyComponent (Q - 1) (Q - 1) (P_scaled s) := by
          rw [isValidPolyComponent_iff]
          refine ⟨hdeg_lt, fun k hk ↦ h1.2.1 k (by omega), h1.2.2⟩
        obtain ⟨Φ, hΦ⟩ := qsp_real_poly_phases (by omega : 1 ≤ Q - 1) (P_scaled s) hvalid1
        exact ⟨Φ, 0, fun h ↦ absurd h hs, fun _ ↦ ⟨fun _ ↦ ⟨rfl, hΦ⟩, fun h1 ↦ by omega⟩⟩
      · have hQ1 : Q = 1 := by omega
        have hvalid0 : IsValidPolyComponent 0 0 (P_scaled s) := by
          rw [isValidPolyComponent_iff]
          refine ⟨by omega, fun k hk ↦ ?_, h1.2.2⟩
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        obtain ⟨φ0, hφ0⟩ := qsp_const_phase (P_scaled s) hvalid0
        exact ⟨fun _ ↦ 0, φ0, fun h ↦ absurd h hs, fun _ ↦ ⟨fun h2 ↦ by omega, fun _ ↦ hφ0⟩⟩
  choose θ_in θ_top hθ_same hθ_diff using hphases
  -- Assemble the explicit circuit `C : Circuit (4 + (a + n))`.
  let w0 : Fin (4 + (a + n)) := ⟨0, by omega⟩
  let w1 : Fin (4 + (a + n)) := ⟨1, by omega⟩
  let w2 : Fin (4 + (a + n)) := ⟨2, by omega⟩
  let w3 : Fin (4 + (a + n)) := ⟨3, by omega⟩
  have h01 : w0 ≠ w1 := fun h ↦ by have hv := congrArg Fin.val h; simp [w0, w1] at hv
  have h20 : w2 ≠ w0 := fun h ↦ by have hv := congrArg Fin.val h; simp [w2, w0] at hv
  have h21 : w2 ≠ w1 := fun h ↦ by have hv := congrArg Fin.val h; simp [w2, w1] at hv
  let cPrep := twoQubitPrepCircuit w0 w1 h01 w_prep hw_prep_sq
  let cUnprep := adjointCircuit (twoQubitPrepCircuit w0 w1 h01 w_unprep hw_unprep_sq)
  let cShift := Circuit.mapWires (lcpShift3Emb (a + n)) C_x
  have hcShift_over : cShift.IsOver elementaryGateSet := isOver_mapWires _ hCx_over
  have hcShift_ne_w1 : ∀ g ∈ cShift, ∀ i, g.wires i ≠ w1 := by
    intro g hg i
    obtain ⟨g', _, rfl⟩ := List.mem_map.mp hg
    intro heq
    have hv : (g'.wires i).1 + 3 = 1 := congrArg Fin.val heq
    omega
  let cCtrlX := controlCircuit b_same w1 cShift hcShift_over hcShift_ne_w1
  let cTopRz := multiplexedRzCircuit (lcpCtrl012Emb (a + n)) w3 (lcpCtrl012_ne_three (a + n))
    (fun u ↦ let φ0 := θ_top (fun j ↦ u ⟨j.1, by omega⟩); if u 2 then 2 * φ0 else -(2 * φ0))
  let cBody : Circuit (4 + (a + n)) :=
    polyCombLayers C_x (fun i s ↦ θ_in s i) ++ cCtrlX ++ cTopRz
  let C : Circuit (4 + (a + n)) :=
    cPrep ++ [placeOne Gate.hadamard w2] ++ cBody ++ [placeOne Gate.hadamard w2] ++ cUnprep
  have h1q : oneQubitCount C =
      (Q - 1) * oneQubitCount C_x + (4 * oneQubitCount C_x + 8 * cnotCount C_x) +
        8 * Q + 14 := by
    simp only [C, cBody, cPrep, cUnprep, cCtrlX, cTopRz, cShift, oneQubitCount_append,
      oneQubitCount_adjointCircuit, oneQubitCount_twoQubitPrepCircuit, oneQubitCount_placeOne,
      oneQubitCount_polyCombLayers, oneQubitCount_controlCircuit, oneQubitCount_mapWires,
      cnotCount_mapWires, oneQubitCount_multiplexedRz]
    have : (Q - 1) * (oneQubitCount C_x + 8) + 2 ^ 3 = (Q - 1) * oneQubitCount C_x + 8 * Q := by
      have hQ1 : Q - 1 + 1 = Q := by omega
      calc (Q - 1) * (oneQubitCount C_x + 8) + 2 ^ 3
          = (Q - 1) * oneQubitCount C_x + 8 * (Q - 1 + 1) := by ring
        _ = (Q - 1) * oneQubitCount C_x + 8 * Q := by rw [hQ1]
    omega
  have hcn : cnotCount C =
      (Q - 1) * cnotCount C_x + (2 * oneQubitCount C_x + 6 * cnotCount C_x) +
        14 * Q + 4 := by
    simp only [C, cBody, cPrep, cUnprep, cCtrlX, cTopRz, cShift, cnotCount_append,
      cnotCount_adjointCircuit, cnotCount_twoQubitPrepCircuit, cnotCount_placeOne,
      cnotCount_polyCombLayers, cnotCount_controlCircuit, oneQubitCount_mapWires,
      cnotCount_mapWires, cnotCount_multiplexedRz]
    have : (Q - 1) * (cnotCount C_x + 14) + (2 ^ (3 + 1) - 2) =
        (Q - 1) * cnotCount C_x + 14 * Q := by
      have hQ1 : Q - 1 + 1 = Q := by omega
      calc (Q - 1) * (cnotCount C_x + 14) + (2 ^ (3 + 1) - 2)
          = (Q - 1) * cnotCount C_x + 14 * (Q - 1 + 1) := by norm_num; ring
        _ = (Q - 1) * cnotCount C_x + 14 * Q := by rw [hQ1]
    omega
  refine ⟨C, ?_, h1q, hcn, ?_, ?_⟩
  · have hH : Circuit.IsOver elementaryGateSet [placeOne Gate.hadamard w2] := by
      intro g hg
      simp only [List.mem_singleton] at hg; subst hg; exact placeOne_mem_elementary _ _
    exact isOver_append (isOver_append (isOver_append (isOver_append
      (isOver_elementary_twoQubitPrepCircuit _ _ _ _ _) hH)
      (isOver_append (isOver_append (isOver_elementary_polyCombLayers hCx_over _)
        (isOver_elementary_controlCircuit _ _ _ _ _))
        (isOver_elementary_multiplexedRz _ _ _ _))) hH)
      (isOver_elementary_adjointCircuit (isOver_elementary_twoQubitPrepCircuit _ _ _ _ _))
  · -- Prove exact `(Λ, 4, 0)` post-selected block-encoding.
    rw [isPostSelectedBlockEncoding_exact_iff 4 a n Λ hΛ_pos.le]
    let A_tilde : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      Matrix.diagonal fun k ↦
        (Λ⁻¹ : ℂ) * ∑ s : Fin 2 → Bool, c s * (((P s).eval (d k) : ℝ) : ℂ)
    refine ⟨A_tilde, fun ψ ↦ ?_, ?_⟩
    · have hcCtrlX_lift (p : Fin 3 → Bool) (φ : Qubits (1 + (a + n))) :
          Circuit.eval cCtrlX (lcpLiftState p φ) =
            lcpLiftState p (if p 1 = b_same then Circuit.eval C_x φ else φ) := by
        rw [← sum_smul_ket φ, lcpLiftState_sum, map_sum]
        by_cases hb : p 1 = b_same
        · rw [ite_eq_left hb, map_sum, lcpLiftState_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [lcpLiftState_smul, map_smul, map_smul, lcpLiftState_smul, lcpLiftState_ket,
            eval_controlCircuit_ket]
          have hw1 : lcpSplitEquiv (a + n) (p, x) w1 = p 1 := by simp [lcpSplitEquiv, w1]
          rw [hw1, ite_eq_left hb, ← lcpLiftState_ket, eval_mapWires_lcpShift3]
        · rw [ite_eq_right hb, lcpLiftState_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [lcpLiftState_smul, map_smul, lcpLiftState_ket, eval_controlCircuit_ket]
          have hw1 : lcpSplitEquiv (a + n) (p, x) w1 = p 1 := by simp [lcpSplitEquiv, w1]
          rw [hw1, ite_eq_right hb, ← lcpLiftState_ket]
      have hcBody_post (s : Fin 2 → Bool) (b2 : Bool) (k : Fin n → Bool) :
          let e₀ : Qubits (1 + (a + n)) :=
            tensorState (ketZero 1) (tensorState (ketZero a) (ket k))
          let p : Fin 3 → Bool := ![s 0, s 1, b2]
          ∃ out : Qubits (1 + (a + n)),
            Circuit.eval cBody (lcpLiftState p e₀) = lcpLiftState p out ∧
            postSelectZero 1 (a + n) out =
              (if s 1 = b_same then
                (qspA (if b2 then -(Fin.cons (θ_top s) (θ_in s))
                  else Fin.cons (θ_top s) (θ_in s))).eval (d k : ℂ)
              else if 2 ≤ Q then
                (qspA (if b2 then -(θ_in s) else θ_in s)).eval (d k : ℂ)
              else
                Complex.exp (Complex.I * ((if b2 then -(θ_top s) else θ_top s : ℝ) : ℂ))) •
              tensorState (ketZero a) (ket k) := by
        intro e₀ p
        have hs_eq : (fun j : Fin 2 ↦ p ⟨j.1, by omega⟩) = s := by
          funext j; fin_cases j <;> rfl
        have hp1 : p 1 = s 1 := rfl
        have hp2 : p 2 = b2 := rfl
        dsimp only [cBody]
        rw [Circuit.eval_append, Circuit.eval_append, eval_polyCombLayers hCx_inv, hcCtrlX_lift,
          eval_lcpMultiplexedRz, hs_eq, hp1, hp2]
        refine ⟨_, rfl, ?_⟩
        by_cases hsb : s 1 = b_same
        · rw [ite_eq_left hsb, ite_eq_left hsb, Circuit.eval, ← unitaryEquiv_mul,
            ← unitaryEquiv_mul]
          have hseq :
              phaseReflection 1 (a + n) (if b2 then -(θ_top s) else θ_top s) * C_x.matrix *
                alternatingPhaseSeq C_x.matrix (if b2 then -(θ_in s) else θ_in s) =
              alternatingPhaseSeq C_x.matrix
                (if b2 then -(Fin.cons (θ_top s) (θ_in s)) else Fin.cons (θ_top s) (θ_in s)) := by
            rw [alternatingPhaseSeq_succ_of_selfInv hCx_inv]
            cases b2 <;> simp [Fin.cons_zero, Fin.cons_succ]; rfl
          rw [hseq]
          exact postSelectZero_alternatingPhaseSeq_diag hCx_inv hCx_be _ k
        · rw [ite_eq_right hsb, ite_eq_right hsb]
          by_cases hQ2 : 2 ≤ Q
          · rw [ite_eq_left hQ2]
            have htop0 : θ_top s = 0 := ((hθ_diff s hsb).1 hQ2).1
            have hpr0 : phaseReflection 1 (a + n) (if b2 then -(θ_top s) else θ_top s) = 1 := by
              rw [htop0]; cases b2 <;> (
                apply Subtype.ext; ext y x
                rw [phaseReflection_apply, OneMemClass.coe_one, Matrix.one_apply]
                by_cases hyx : y = x
                · subst hyx; simp
                · simp [hyx])
            rw [hpr0, unitaryEquiv_one]
            exact postSelectZero_alternatingPhaseSeq_diag hCx_inv hCx_be _ k
          · rw [ite_eq_right hQ2]
            have hseq0 : ∀ {m : ℕ}, m = 0 → ∀ Φ : Fin m → ℝ,
                alternatingPhaseSeq C_x.matrix Φ = 1 := by
              rintro _ rfl _; exact alternatingPhaseSeq_zero _ _
            rw [hseq0 (by omega : Q - 1 = 0), unitaryEquiv_one]
            dsimp only [e₀]
            rw [unitaryEquiv_phaseReflection_of_zero, postSelectZero_smul,
              postSelectZero_ketZero_tensor]
      -- Combine with `H` on wire 2 and `cPrep` / `cUnprep` on wires `(0, 1)` on basis states.
      have hket (k : Fin n → Bool) :
          postSelectZero 4 (a + n)
            (Circuit.eval C (tensorState (ketZero 4) (tensorState (ketZero a) (ket k)))) =
          ((Λ⁻¹ : ℂ) * ∑ s : Fin 2 → Bool, c s * (((P s).eval (d k) : ℝ) : ℂ)) •
            tensorState (ketZero a) (ket k) := by
        set e₀ : Qubits (1 + (a + n)) :=
          tensorState (ketZero 1) (tensorState (ketZero a) (ket k))
        choose out hout_eq hout_post using fun s b2 ↦ hcBody_post s b2 k
        have hinit : tensorState (ketZero 4) (tensorState (ketZero a) (ket k)) =
            lcpLiftState ![false, false, false] e₀ := by
          ext z
          simp only [lcpLiftState, e₀, tensorState_apply, ketZero_eq, ket_apply]
          have hz_split :
              ((splitBits z).1 = zeroBits 4) ↔
                ((fun i : Fin 3 ↦ z (lcpCtrl012Emb (a + n) i)) = ![false, false, false] ∧
                  (splitBits (z ∘ lcpShift3Emb (a + n))).1 = zeroBits 1) := by
            constructor
            · intro h
              refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
              · have hci : lcpCtrl012Emb (a + n) i =
                    Fin.castAdd (a + n) ⟨i.1, by have := i.2; omega⟩ := rfl
                rw [hci]
                have := congrFun h ⟨i.1, by have := i.2; omega⟩
                fin_cases i <;> simpa [zeroBits_apply] using this
              · rw [Fin.eq_zero i]
                have h3 := congrFun h (3 : Fin 4)
                have hc3 : lcpShift3Emb (a + n) (Fin.castAdd (a + n) 0) =
                    Fin.castAdd (a + n) (3 : Fin 4) := Fin.ext (by simp)
                simp only [splitBits_fst, zeroBits_apply,
                  Function.comp_apply] at h3 ⊢
                rw [hc3]; exact h3
            · rintro ⟨h3, h1⟩
              funext i
              fin_cases i
              · have hc : Fin.castAdd (a + n) (0 : Fin 4) = lcpCtrl012Emb (a + n) 0 := rfl
                simpa [zeroBits_apply, hc] using congrFun h3 0
              · have hc : Fin.castAdd (a + n) (1 : Fin 4) = lcpCtrl012Emb (a + n) 1 := rfl
                simpa [zeroBits_apply, hc] using congrFun h3 1
              · have hc : Fin.castAdd (a + n) (2 : Fin 4) = lcpCtrl012Emb (a + n) 2 := rfl
                simpa [zeroBits_apply, hc] using congrFun h3 2
              · have hc : Fin.castAdd (a + n) (3 : Fin 4) =
                    lcpShift3Emb (a + n) (Fin.castAdd (a + n) 0) := Fin.ext (by simp)
                simpa [zeroBits_apply, hc] using congrFun h1 0
          have htail_eq : (splitBits z).2 = (splitBits (z ∘ lcpShift3Emb (a + n))).2 := by
            funext i; simp only [splitBits_snd, Function.comp_apply]
            congr 1; exact Fin.ext (by simp; omega)
          rw [htail_eq]
          by_cases h3 : (fun i : Fin 3 ↦ z (lcpCtrl012Emb (a + n) i)) = ![false, false, false]
          · by_cases h1 : (splitBits (z ∘ lcpShift3Emb (a + n))).1 = zeroBits 1
            · rw [ite_eq_left (hz_split.mpr ⟨h3, h1⟩), ite_eq_left h3, ite_eq_left h1]
            · rw [ite_eq_right (fun h ↦ h1 (hz_split.mp h).2), ite_eq_left h3, ite_eq_right h1]
          · rw [ite_eq_right (fun h ↦ h3 (hz_split.mp h).1), ite_eq_right h3]; simp
        have hcPrep_lift :
            Circuit.eval cPrep (lcpLiftState ![false, false, false] e₀) =
              ∑ s : Fin 2 → Bool, w_prep s • lcpLiftState ![s 0, s 1, false] e₀ := by
          rw [← sum_smul_ket e₀, lcpLiftState_sum, map_sum]
          simp_rw [lcpLiftState_sum, Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp_rw [lcpLiftState_smul, map_smul, lcpLiftState_ket]
          rw [eval_twoQubitPrepCircuit_ket w0 w1 h01 w_prep hw_prep_sq _
            (by simp [lcpSplitEquiv, w0]) (by simp [lcpSplitEquiv, w1]), Finset.smul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [smul_comm]
          congr 2; congr 1
          funext i
          by_cases hi1 : i = w1
          · rw [hi1]; simp [lcpSplitEquiv, w1]
          · rw [Function.update_of_ne hi1]
            by_cases hi0 : i = w0
            · rw [hi0]; simp [lcpSplitEquiv, w0]
            · rw [Function.update_of_ne hi0]
              by_cases h3 : i.1 < 3
              · have hi2 : i.1 = 2 := by
                  have hne0 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
                  have hne1 : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
                  omega
                simp [lcpSplitEquiv, hi2]
              · simp [lcpSplitEquiv, h3]
        have hH_lift (s : Fin 2 → Bool) (b2 : Bool) (φ : Qubits (1 + (a + n))) :
            (placeOne Gate.hadamard w2).eval (lcpLiftState ![s 0, s 1, b2] φ) =
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • lcpLiftState ![s 0, s 1, false] φ +
                ((if b2 then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
                  lcpLiftState ![s 0, s 1, true] φ := by
          rw [← sum_smul_ket φ, lcpLiftState_sum, map_sum, lcpLiftState_sum, lcpLiftState_sum,
            Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [lcpLiftState_smul, lcpLiftState_smul, lcpLiftState_smul, map_smul, lcpLiftState_ket,
            eval_placeHadamard_ket]
          have h2 : lcpSplitEquiv (a + n) (![s 0, s 1, b2], x) w2 = b2 := by
            simp [lcpSplitEquiv, w2]
          have hupd (b' : Bool) :
              Function.update (lcpSplitEquiv (a + n) (![s 0, s 1, b2], x)) w2 b' =
                lcpSplitEquiv (a + n) (![s 0, s 1, b'], x) := by
            funext i
            by_cases hi2 : i = w2
            · rw [hi2]; simp [lcpSplitEquiv, w2]
            · rw [Function.update_of_ne hi2]
              by_cases h3 : i.1 < 3
              · have hne2 : i.1 ≠ 2 := fun h ↦ hi2 (Fin.ext h)
                have hcases : i.1 = 0 ∨ i.1 = 1 := by omega
                rcases hcases with h0 | h1
                · simp [lcpSplitEquiv, h0]
                · simp [lcpSplitEquiv, h1]
              · simp [lcpSplitEquiv, h3]
          rw [h2, hupd false, hupd true, ← lcpLiftState_ket, ← lcpLiftState_ket]
          ext z
          simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, lcpLiftState_ket, ket_apply]
          cases b2 <;>
            simp only [Bool.false_eq_true, ↓reduceIte, mul_ite, mul_zero] <;> split_ifs <;> ring
        have hcUnprep_post (s : Fin 2 → Bool) (b2 : Bool) (φ : Qubits (1 + (a + n))) :
            postSelectZero 4 (a + n) (Circuit.eval cUnprep (lcpLiftState ![s 0, s 1, b2] φ)) =
              if b2 then 0 else (starRingEnd ℂ) (w_unprep s) • postSelectZero 1 (a + n) φ := by
          ext z
          rw [postSelectZero_apply]
          rw [← sum_smul_ket φ, lcpLiftState_sum, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
          have hy0 : joinBits (zeroBits 4) z w0 = false := by
            have : w0 = Fin.castAdd (a + n) 0 := rfl; rw [this]; simp [zeroBits_apply]
          have hy1 : joinBits (zeroBits 4) z w1 = false := by
            have : w1 = Fin.castAdd (a + n) 1 := rfl; rw [this]; simp [zeroBits_apply]
          have hterm (x : Fin (1 + (a + n)) → Bool) :
              (Circuit.eval cUnprep (lcpLiftState ![s 0, s 1, b2] (φ.ofLp x • ket x))).ofLp
                (joinBits (zeroBits 4) z) =
              if b2 = false ∧ x = joinBits (zeroBits 1) z then
                φ.ofLp x * (starRingEnd ℂ) (w_unprep s)
              else 0 := by
            rw [lcpLiftState_smul, map_smul, lcpLiftState_ket, WithLp.ofLp_smul, Pi.smul_apply,
              smul_eq_mul,
              eval_adjoint_twoQubitPrep_ofLp w0 w1 h01 w_unprep hw_unprep_sq _ _ hy0 hy1]
            have hu0 : lcpSplitEquiv (a + n) (![s 0, s 1, b2], x) w0 = s 0 := by
              simp [lcpSplitEquiv, w0]
            have hu1 : lcpSplitEquiv (a + n) (![s 0, s 1, b2], x) w1 = s 1 := by
              simp [lcpSplitEquiv, w1]
            have hs_vec : ![s 0, s 1] = s := by funext i; fin_cases i <;> rfl
            rw [hu0, hu1, hs_vec]
            have hcond :
                (∀ j : Fin (4 + (a + n)), j ≠ w0 → j ≠ w1 →
                  lcpSplitEquiv (a + n) (![s 0, s 1, b2], x) j = joinBits (zeroBits 4) z j) ↔
                (b2 = false ∧ x = joinBits (zeroBits 1) z) := by
              constructor
              · intro hall
                refine ⟨?_, funext fun i ↦ ?_⟩
                · have h2 := hall w2 h20 h21
                  have hw2' : w2 = Fin.castAdd (a + n) 2 := rfl
                  rw [hw2'] at h2; simpa [lcpSplitEquiv, w2, zeroBits_apply] using h2
                · have hi := hall (lcpShift3Emb (a + n) i)
                    (fun h ↦ by have hv := congrArg Fin.val h; simp [w0] at hv)
                    (fun h ↦ by have hv := congrArg Fin.val h; simp [w1] at hv)
                  have hl : lcpSplitEquiv (a + n) (![s 0, s 1, b2], x)
                      (lcpShift3Emb (a + n) i) = x i := by
                    have hlt : ¬(i.1 + 3 < 3) := by omega
                    simp only [lcpSplitEquiv, Equiv.coe_fn_mk, lcpShift3Emb_apply, hlt,
                      ↓reduceDIte, Nat.add_sub_cancel]
                  rw [hl] at hi
                  by_cases hi0 : i.1 = 0
                  · have hi' : i = Fin.castAdd (a + n) 0 := Fin.ext hi0
                    have h3 : lcpShift3Emb (a + n) i = Fin.castAdd (a + n) 3 :=
                      Fin.ext (by simp [hi0])
                    rw [h3] at hi; rw [hi'] at hi ⊢; simpa [zeroBits_apply] using hi
                  · have hi' : i = Fin.natAdd 1 ⟨i.1 - 1, by have := i.2; omega⟩ :=
                      Fin.ext (by simp; omega)
                    have h3 : lcpShift3Emb (a + n) i =
                        Fin.natAdd 4 ⟨i.1 - 1, by have := i.2; omega⟩ :=
                      Fin.ext (by simp; omega)
                    rw [h3] at hi
                    calc x i
                        = joinBits (zeroBits 4) z
                            (Fin.natAdd 4 ⟨i.1 - 1, by have := i.2; omega⟩) := hi
                      _ = z ⟨i.1 - 1, by have := i.2; omega⟩ := by rw [joinBits_natAdd]
                      _ = joinBits (zeroBits 1) z
                            (Fin.natAdd 1 ⟨i.1 - 1, by have := i.2; omega⟩) := by
                        rw [joinBits_natAdd]
                      _ = joinBits (zeroBits 1) z i := by rw [← hi']
              · rintro ⟨hb2, hx⟩ j hj0 hj1
                by_cases hj2 : j = w2
                · rw [hj2]
                  have hw2' : w2 = Fin.castAdd (a + n) 2 := rfl
                  rw [hw2']; simpa [lcpSplitEquiv, w2, zeroBits_apply] using hb2
                · have hj3 : 3 ≤ j.1 := by
                    have hne0 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
                    have hne1 : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext h)
                    have hne2 : j.1 ≠ 2 := fun h ↦ hj2 (Fin.ext h)
                    omega
                  have hj_eq : j = lcpShift3Emb (a + n) ⟨j.1 - 3, by have := j.2; omega⟩ :=
                    Fin.ext (by simp; omega)
                  rw [hj_eq]
                  have hl : lcpSplitEquiv (a + n) (![s 0, s 1, b2], x)
                      (lcpShift3Emb (a + n) ⟨j.1 - 3, by have := j.2; omega⟩) =
                      x ⟨j.1 - 3, by have := j.2; omega⟩ := by
                    have hlt : ¬(j.1 - 3 + 3 < 3) := by omega
                    simp only [lcpSplitEquiv, Equiv.coe_fn_mk, lcpShift3Emb_apply, hlt,
                      ↓reduceDIte, Nat.add_sub_cancel]
                  rw [hl, hx]
                  by_cases h3 : j.1 = 3
                  · have hA : lcpShift3Emb (a + n) ⟨j.1 - 3, by have := j.2; omega⟩ =
                        Fin.castAdd (a + n) 3 := Fin.ext (by simp [h3])
                    have hB : (⟨j.1 - 3, by have := j.2; omega⟩ : Fin (1 + (a + n))) =
                        Fin.castAdd (a + n) 0 := Fin.ext (by simp [h3])
                    rw [hA, hB]; simp [zeroBits_apply]
                  · have hA : lcpShift3Emb (a + n) ⟨j.1 - 3, by have := j.2; omega⟩ =
                        Fin.natAdd 4 ⟨j.1 - 4, by have := j.2; omega⟩ :=
                      Fin.ext (by simp; omega)
                    have hB : (⟨j.1 - 3, by have := j.2; omega⟩ : Fin (1 + (a + n))) =
                        Fin.natAdd 1 ⟨j.1 - 4, by have := j.2; omega⟩ :=
                      Fin.ext (by simp; omega)
                    rw [hA, hB]; simp only [joinBits_natAdd]
            rw [if_congr hcond rfl rfl]
            split_ifs <;> simp
          simp_rw [hterm]
          cases b2
          · simp only [true_and, Bool.false_eq_true, ↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply,
              smul_eq_mul, postSelectZero_apply]
            rw [Finset.sum_eq_single (joinBits (zeroBits 1) z)]
            · simp [mul_comm]
            · intro x _ hx; simp [hx]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp
        have hps_sum : ∀ f : (Fin 2 → Bool) → Qubits (4 + (a + n)),
            postSelectZero 4 (a + n) (∑ s, f s) = ∑ s, postSelectZero 4 (a + n) (f s) := by
          intro f; ext w; simp [postSelectZero_apply, WithLp.ofLp_sum]
        have hC_eval (φ : Qubits (4 + (a + n))) :
            Circuit.eval C φ =
              Circuit.eval cUnprep
                ((placeOne Gate.hadamard w2).eval
                  (Circuit.eval cBody
                    ((placeOne Gate.hadamard w2).eval (Circuit.eval cPrep φ)))) := by
          dsimp only [C]
          rw [Circuit.eval_append, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
          congr 2
          rw [Circuit.eval_append]
          congr 1
          rw [Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
        rw [hinit, hC_eval, hcPrep_lift, map_sum, map_sum, map_sum, map_sum, hps_sum]
        have hbranch_sum :
            (∑ s : Fin 2 → Bool,
              postSelectZero 4 (a + n)
                (Circuit.eval cUnprep
                  ((placeOne Gate.hadamard w2).eval
                    (Circuit.eval cBody
                      ((placeOne Gate.hadamard w2).eval
                        (w_prep s • lcpLiftState ![s 0, s 1, false] e₀)))))) =
            ∑ s : Fin 2 → Bool,
              ((Λ⁻¹ : ℂ) * (c s * (((P s).eval (d k) : ℝ) : ℂ))) •
                tensorState (ketZero a) (ket k) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [map_smul, map_smul, map_smul, map_smul, postSelectZero_smul, hH_lift s false e₀]
          simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
          rw [map_add, map_smul, map_smul, hout_eq s false, hout_eq s true, map_add, map_smul,
            map_smul, hH_lift s false, hH_lift s true, map_add, map_smul, map_smul, map_add,
            map_add, map_smul, map_smul, map_smul, map_smul, postSelectZero_add,
            postSelectZero_smul, postSelectZero_smul, postSelectZero_add, postSelectZero_add,
            postSelectZero_smul, postSelectZero_smul, postSelectZero_smul, postSelectZero_smul,
            hcUnprep_post s false, hcUnprep_post s true, hcUnprep_post s false,
            hcUnprep_post s true]
          simp only [Bool.false_eq_true, ↓reduceIte, smul_zero, add_zero, hout_post]
          set vPos : ℂ :=
            if s 1 = b_same then (qspA (Fin.cons (θ_top s) (θ_in s))).eval (d k : ℂ)
            else if 2 ≤ Q then (qspA (θ_in s)).eval (d k : ℂ)
            else Complex.exp (Complex.I * (θ_top s : ℂ))
          set vNeg : ℂ :=
            if s 1 = b_same then (qspA (-(Fin.cons (θ_top s) (θ_in s)))).eval (d k : ℂ)
            else if 2 ≤ Q then (qspA (-(θ_in s))).eval (d k : ℂ)
            else Complex.exp (Complex.I * ((-(θ_top s) : ℝ) : ℂ))
          have havg : (vPos + vNeg) / 2 = (((P_scaled s).eval (d k) : ℝ) : ℂ) := by
            dsimp only [vPos, vNeg]
            by_cases hsb : s 1 = b_same
            · simp only [hsb, ↓reduceIte]; exact hθ_same s hsb (d k)
            · simp only [hsb, ↓reduceIte]
              by_cases hQ2 : 2 ≤ Q
              · simp only [hQ2, ↓reduceIte]; exact ((hθ_diff s hsb).1 hQ2).2 (d k)
              · simp only [hQ2, ↓reduceIte]; exact (hθ_diff s hsb).2 (by omega) (d k)
          have hsq2 :
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
            rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
          ext z
          simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
          have h1 := hw_prod s (d k)
          rw [div_eq_mul_inv] at havg
          linear_combination
            (tensorState (ketZero a) (ket k)).ofLp z *
              (w_prep s * (starRingEnd ℂ) (w_unprep s) * ((vPos + vNeg) * hsq2 + havg) + h1)
        rw [hbranch_sum, ← Finset.sum_smul, ← Finset.mul_sum]
      have hket' (k : Fin n → Bool) :
          postSelectZero 4 (a + n)
            (unitaryEquiv C.matrix
              (tensorState (ketZero 4) (tensorState (ketZero a) (ket k)))) =
          ((Λ⁻¹ : ℂ) * ∑ s : Fin 2 → Bool, c s * (((P s).eval (d k) : ℝ) : ℂ)) •
            tensorState (ketZero a) (ket k) := hket k
      have hps_sum : ∀ f : (Fin n → Bool) → Qubits (4 + (a + n)),
          postSelectZero 4 (a + n) (∑ k, f k) = ∑ k, postSelectZero 4 (a + n) (f k) := by
        intro f; ext w; simp [postSelectZero_apply, WithLp.ofLp_sum]
      conv_lhs => rw [← sum_smul_ket ψ]
      rw [tensorState_sum_right, tensorState_sum_right, map_sum, hps_sum]
      ext w
      simp only [tensorState_smul_right, map_smul, postSelectZero_smul, hket',
        smul_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        tensorState_apply, ket_apply]
      change (∑ k : Fin n → Bool,
          ψ.ofLp k * ((Λ⁻¹ : ℂ) * ∑ s : Fin 2 → Bool, c s * (((P s).eval (d k) : ℝ) : ℂ)) *
            ((ketZero a).ofLp (splitBits w).1 * if (splitBits w).2 = k then 1 else 0)) =
        (ketZero a).ofLp (splitBits w).1 * (A_tilde *ᵥ ψ.ofLp) (splitBits w).2
      rw [Finset.sum_eq_single (splitBits w).2]
      · simp only [↓reduceIte, mul_one, A_tilde, Matrix.mulVec_diagonal]; ring
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · ext i j
      simp only [A_tilde, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs
      · rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hΛ_pos.ne'), one_mul]
      · simp
  · intro hCx_pres
    let pD : (Fin (4 + (a + n)) → Bool) → (Fin n → Bool) := fun z ↦ (splitBits (splitBits z).2).2
    have hmul (U V : Gate (4 + (a + n)))
        (hU : ∀ y x, pD y ≠ pD x → (U : Matrix _ _ ℂ) y x = 0)
        (hV : ∀ y x, pD y ≠ pD x → (V : Matrix _ _ ℂ) y x = 0) :
        ∀ y x, pD y ≠ pD x → ((U * V : Gate (4 + (a + n))) : Matrix _ _ ℂ) y x = 0 := by
      intro y x hne
      let MU : Matrix (Fin (4 + (a + n)) → Bool) (Fin (4 + (a + n)) → Bool) ℂ := U
      let MV : Matrix (Fin (4 + (a + n)) → Bool) (Fin (4 + (a + n)) → Bool) ℂ := V
      change (MU * MV) y x = 0
      rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases hwx : pD w = pD x
      · rw [show MU y w = 0 from hU y w (by rw [hwx]; exact hne), zero_mul]
      · rw [show MV w x = 0 from hV w x hwx, mul_zero]
    have hinv (U : Gate (4 + (a + n)))
        (hU : ∀ y x, pD y ≠ pD x → (U : Matrix _ _ ℂ) y x = 0) :
        ∀ y x, pD y ≠ pD x → ((U⁻¹ : Gate (4 + (a + n))) : Matrix _ _ ℂ) y x = 0 := by
      intro y x hne
      let M : Matrix (Fin (4 + (a + n)) → Bool) (Fin (4 + (a + n)) → Bool) ℂ := U
      let Minv : Matrix (Fin (4 + (a + n)) → Bool) (Fin (4 + (a + n)) → Bool) ℂ :=
        (U⁻¹ : Gate (4 + (a + n)))
      have hstar : Minv = star M := by
        have h1 : M * star M = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
        have h2 : Minv * M = 1 := by simp [M, Minv]
        calc Minv = Minv * (M * star M) := by rw [h1, mul_one]
          _ = (Minv * M) * star M := by rw [mul_assoc]
          _ = star M := by rw [h2, one_mul]
      change Minv y x = 0
      rw [hstar, Matrix.star_apply, show M x y = 0 from hU x y hne.symm, star_zero]
    have hplace1 (U : Gate 1) (w : Fin (4 + (a + n))) (hw : w.1 < 4) :
        ∀ y x, pD y ≠ pD x → ((placeOne U w).matrix : Matrix _ _ ℂ) y x = 0 := by
      intro y x hne; rw [← unitaryEquiv_ket_apply]
      change ((placeOne U w).eval (ket x)).ofLp y = 0
      rw [eval_placeOne_ket]
      have hupd (b : Bool) : y ≠ Function.update x w b := fun hy ↦ hne (by
        rw [hy]; funext i; simp only [pD, splitBits_snd, Fin.natAdd]
        rw [Function.update_of_ne (fun h0 ↦ by
          have hv := congrArg Fin.val h0; simp only at hv; omega)])
      simp [ket_apply, hupd false, hupd true]
    have hprep (w : (Fin 2 → Bool) → ℂ) (hw : ∑ s : Fin 2 → Bool, ‖w s‖ ^ 2 = 1) :
        ∀ y x, pD y ≠ pD x →
          ((twoQubitPrepCircuit w0 w1 h01 w hw).matrix : Matrix _ _ ℂ) y x = 0 := by
      intro y x hne
      have hex : ∃ i : Fin n, pD y i ≠ pD x i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨i, hi⟩ := hex
      refine matrix_twoQubitPrepCircuit_eq_zero_of_ne_outside w0 w1 h01 w hw y x
        ⟨Fin.natAdd 4 (Fin.natAdd a i), ?_, ?_, hi⟩
      · intro h0; have hv := congrArg Fin.val h0; simp [w0] at hv
      · intro h1; have hv := congrArg Fin.val h1; simp [w1] at hv; omega
    have hmrz (f : (Fin 3 → Bool) → ℝ) :
        ∀ y x, pD y ≠ pD x →
          ((multiplexedRzCircuit (lcpCtrl012Emb (a + n)) w3
            (lcpCtrl012_ne_three (a + n)) f).matrix : Matrix _ _ ℂ) y x = 0 := by
      intro y x hne; rw [← unitaryEquiv_ket_apply]
      change (Circuit.eval (multiplexedRzCircuit _ _ _ f) (ket x)).ofLp y = 0
      rw [eval_multiplexedRz_ket, eval_placeRotZ_ket, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, ket_apply, ite_eq_right (fun hy ↦ hne (congrArg pD hy)), mul_zero]
    have hshift : ∀ y x, pD y ≠ pD x → (cShift.matrix : Matrix _ _ ℂ) y x = 0 := by
      intro y x hne; dsimp only [cShift]; rw [mapWires_lcpShift3_matrix_eq, place_apply]
      split_ifs
      · refine hCx_pres _ _ fun heq ↦ hne ?_
        funext i; have hi := congrFun heq i
        simp only [pD, splitBits_snd, Function.comp_apply, lcpShift3Emb_apply,
          Fin.natAdd] at hi ⊢
        have hidx : (⟨1 + (a + i.1) + 3, by omega⟩ : Fin (4 + (a + n))) =
            ⟨4 + (a + i.1), by omega⟩ := Fin.ext (by simp; omega)
        rwa [hidx] at hi
      · rfl
    have hctrl : ∀ y x, pD y ≠ pD x → (cCtrlX.matrix : Matrix _ _ ℂ) y x = 0 := by
      intro y x hne; rw [← unitaryEquiv_ket_apply]; change (cCtrlX.eval (ket x)).ofLp y = 0
      dsimp only [cCtrlX]; rw [eval_controlCircuit_ket]
      split_ifs
      · rw [Circuit.eval, unitaryEquiv_ket_apply]; exact hshift y x hne
      · rw [ket_apply, ite_eq_right (fun hy ↦ hne (congrArg pD hy))]
    have hlayers : ∀ {m : ℕ} (θ : Fin m → (Fin 2 → Bool) → ℝ),
        ∀ y x, pD y ≠ pD x → ((polyCombLayers C_x θ).matrix : Matrix _ _ ℂ) y x = 0 := by
      intro m θ; induction m with
      | zero =>
        intro y x hne
        simp [polyCombLayers, show y ≠ x from fun h ↦ hne (congrArg pD h)]
      | succ m ih =>
        unfold polyCombLayers; simp only [Circuit.matrix_append]
        exact hmul _ _ (hmrz _) (hmul _ _ hshift (ih _))
    dsimp only [C, cBody, cPrep, cUnprep]
    simp only [Circuit.matrix_append, matrix_adjointCircuit, Circuit.matrix_cons,
      Circuit.matrix_nil, one_mul]
    exact hmul _ _ (hinv _ (hprep _ _))
      (hmul _ _ (hplace1 _ w2 (by simp [w2]))
        (hmul _ _ (hmul _ _ (hmrz _) (hmul _ _ hctrl (hlayers _)))
          (hmul _ _ (hplace1 _ w2 (by simp [w2])) (hprep _ _))))

/-! ### Part 2: Theorems 1 & 3 — Linear Combination of Polynomials (`main.tex:231-245, 426-463`) -/

private theorem lcp_gate_bound_1q {n Q c1 c2 : ℕ} (hn : 1 ≤ n) (hQ : 1 ≤ Q)
    (hc1 : c1 ≤ 64 * n ^ 2 + 114 - 100 * n) (hc2 : c2 ≤ 48 * n ^ 2 + 80 - 80 * n) :
    n + ((Q - 1) * c1 + (4 * c1 + 8 * c2) + 8 * Q + 14) ≤
      2304 * Q * n ^ 2 + 17216 * n ^ 2 - 1064 * Q * n - 1064 * n - 37 * Q - 7700 := by
  have hc1' : c1 ≤ 64 * n ^ 2 + 114 := by omega
  have hc2' : c2 ≤ 48 * n ^ 2 + 80 := by omega
  have hsub1 : (Q - 1) * c1 + 4 * c1 = (Q + 3) * c1 := by
    rw [← add_mul, show Q - 1 + 4 = Q + 3 by omega]
  have h1 := Nat.mul_le_mul_left (Q + 3) hc1'
  have h2 := Nat.mul_le_mul_left 8 hc2'
  have hbaseQ : 64 * n ^ 2 + 114 + 8 + 1064 * n + 37 ≤ 2304 * n ^ 2 := by nlinarith
  have hQmul : Q * (64 * n ^ 2 + 114) + 8 * Q + 1064 * Q * n + 37 * Q ≤ 2304 * Q * n ^ 2 := by
    have h := Nat.mul_le_mul_left Q hbaseQ
    convert h using 1 <;> ring
  have hbaseC :
      3 * (64 * n ^ 2 + 114) + 8 * (48 * n ^ 2 + 80) + 14 + n + 1064 * n + 7700 ≤
        17216 * n ^ 2 := by
    nlinarith
  have hsplit : (Q + 3) * (64 * n ^ 2 + 114) = Q * (64 * n ^ 2 + 114) + 3 * (64 * n ^ 2 + 114) := by
    ring
  omega

private theorem lcp_gate_bound_cn {n Q c1 c2 : ℕ} (hn : 1 ≤ n) (hQ : 1 ≤ Q)
    (hc1 : c1 ≤ 64 * n ^ 2 + 114 - 100 * n) (hc2 : c2 ≤ 48 * n ^ 2 + 80 - 80 * n) :
    (Q - 1) * c2 + (2 * c1 + 6 * c2) + 14 * Q + 4 ≤
      1864 * Q * n ^ 2 + 17656 * n ^ 2 - 2128 * n - 894 * Q - 6865 := by
  have hc1' : c1 ≤ 64 * n ^ 2 + 114 := by omega
  have hc2' : c2 ≤ 48 * n ^ 2 + 80 := by omega
  have hsub1 : (Q - 1) * c2 + 6 * c2 = (Q + 5) * c2 := by
    rw [← add_mul, show Q - 1 + 6 = Q + 5 by omega]
  have h1 := Nat.mul_le_mul_left (Q + 5) hc2'
  have h2 := Nat.mul_le_mul_left 2 hc1'
  have hbaseQ : 48 * n ^ 2 + 80 + 14 + 894 ≤ 1864 * n ^ 2 := by nlinarith
  have hQmul : Q * (48 * n ^ 2 + 80) + 14 * Q + 894 * Q ≤ 1864 * Q * n ^ 2 := by
    have h := Nat.mul_le_mul_left Q hbaseQ
    convert h using 1 <;> ring
  have hbaseC :
      5 * (48 * n ^ 2 + 80) + 2 * (64 * n ^ 2 + 114) + 4 + 2128 * n + 6865 ≤
        17656 * n ^ 2 := by
    nlinarith
  have hsplit : (Q + 5) * (48 * n ^ 2 + 80) = Q * (48 * n ^ 2 + 80) + 5 * (48 * n ^ 2 + 80) := by
    ring
  omega

/-- Theorem 1 (`main.tex:231-245`) & Theorem 3 (`theorem: Linear combination of polynomials`,
`main.tex:426-463`):
for any `n ≥ 1`, `Q ≥ 1`, normalized coordinate grid `coordGrid n a b` (`∑ x_k² = 1`),
complex polynomial decomposition `f(x) = α 0 P_0(x) + α 1 P_1(x) + i α 2 P_2(x) + i α 3 P_3(x)`
with `P_0, P_2` odd and `P_1, P_3` even satisfying `IsValidPolyComponent` and
`Λ = ∑_s ‖α s‖ > 0`, there is an explicit elementary circuit `C : Circuit (4 + (ancCount + n))`
using `ancCount ≤ 2n - 1` ancillas that prepares the exact `2^n`-discrete state
`discreteFunctionState n a b f` upon post-selecting the leading `4` signal qubits in `|0⟩^4`:
1. Exact unnormalized post-selected state:
   `(((Real.sqrt 2)⁻¹ ^ n : ℝ) * Λ⁻¹) • (|0⟩^ancCount ⊗ unnormFunctionState n a b f)`,
2. Exact success probability `P = ‖unnormFunctionState n a b f‖² / (2^n * Λ²)`, with
   `0 < P ≤ 1` whenever `unnormFunctionState n a b f ≠ 0` and normalized post-selected state
   `(|0⟩^ancCount ⊗ discreteFunctionState n a b f)`,
3. Exact Theorem 3 gate bounds:
   - `oneQubitCount C ≤ 2304 * Q * n ^ 2 + 17216 * n ^ 2 - 1064 * Q * n - 1064 * n - 37 * Q - 7700`,
   - `cnotCount C ≤ 1864 * Q * n ^ 2 + 17656 * n ^ 2 - 2128 * n - 894 * Q - 6865`,
   - `ancCount ≤ 2 * n - 1`. -/
theorem linear_combination_of_polynomials {n Q : ℕ} (hn : 1 ≤ n) (hQ : 1 ≤ Q)
    (a b : ℝ) (hnorm : ∑ k : Fin n → Bool, (coordGrid n a b k) ^ 2 = 1)
    (α : Fin 4 → ℂ) (P : Fin 4 → Polynomial ℝ)
    (hP0 : IsValidPolyComponent Q 1 (P 0))
    (hP1 : IsValidPolyComponent Q 0 (P 1))
    (hP2 : IsValidPolyComponent Q 1 (P 2))
    (hP3 : IsValidPolyComponent Q 0 (P 3))
    (hΛ_pos : 0 < ∑ s : Fin 4, ‖α s‖) :
    let f : ℝ → ℂ := fun x ↦
      α 0 * (((P 0).eval x : ℝ) : ℂ) + α 1 * (((P 1).eval x : ℝ) : ℂ) +
      Complex.I * α 2 * (((P 2).eval x : ℝ) : ℂ) + Complex.I * α 3 * (((P 3).eval x : ℝ) : ℂ)
    let Λ : ℝ := ∑ s : Fin 4, ‖α s‖
    let ancCount : ℕ := if n ≤ 2 then 0 else n + 1
    ∃ C : Circuit (4 + (ancCount + n)),
      ancCount ≤ 2 * n - 1 ∧
      C.IsOver elementaryGateSet ∧
      oneQubitCount C ≤
        2304 * Q * n ^ 2 + 17216 * n ^ 2 - 1064 * Q * n - 1064 * n - 37 * Q - 7700 ∧
      cnotCount C ≤
        1864 * Q * n ^ 2 + 17656 * n ^ 2 - 2128 * n - 894 * Q - 6865 ∧
      postSelectZero 4 (ancCount + n) (Circuit.eval C (ketZero (4 + (ancCount + n)))) =
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (Λ⁻¹ : ℂ)) •
          tensorState (ketZero ancCount) (unnormFunctionState n a b f) ∧
      postSelectZeroProb 4 (ancCount + n) (Circuit.eval C (ketZero (4 + (ancCount + n)))) =
        ‖unnormFunctionState n a b f‖ ^ 2 / ((2 : ℝ) ^ n * Λ ^ 2) ∧
      (unnormFunctionState n a b f ≠ 0 →
        let prob := postSelectZeroProb 4 (ancCount + n)
          (Circuit.eval C (ketZero (4 + (ancCount + n))))
        0 < prob ∧ prob ≤ 1 ∧
        (((Real.sqrt prob)⁻¹ : ℝ) : ℂ) •
            postSelectZero 4 (ancCount + n) (Circuit.eval C (ketZero (4 + (ancCount + n)))) =
          tensorState (ketZero ancCount) (discreteFunctionState n a b f)) := by
  intro f Λ ancCount
  let Δx : ℝ := (b - a) / ((2 ^ n - 1 : ℕ) : ℝ)
  have hnorm' : ∑ k : Fin n → Bool, (a + (bitsToNat k : ℝ) * Δx) ^ 2 = 1 := by
    simpa only [coordGrid_eq, Δx] using hnorm
  obtain ⟨⟨C_x, hanc, hCx_over, hCx_1q, _, hCx_cn, _, hCx_inv, hCx_be, _⟩, _⟩ :=
    amplitudeOracle_x hn a Δx hnorm'
  let P2 : (Fin 2 → Bool) → Polynomial ℝ := fun s ↦
    if s 0 then (if s 1 then P 3 else P 2) else (if s 1 then P 1 else P 0)
  let c2 : (Fin 2 → Bool) → ℂ := fun s ↦
    if s 0 then (if s 1 then Complex.I * α 3 else Complex.I * α 2)
    else (if s 1 then α 1 else α 0)
  have hP2_valid : ∀ s : Fin 2 → Bool, IsValidPolyComponent Q (if s 1 then 0 else 1) (P2 s) := by
    intro s; cases h0 : s 0 <;> cases h1 : s 1 <;> simp [P2, h0, h1, hP0, hP1, hP2, hP3]
  have hc2_norm : ∑ s : Fin 2 → Bool, ‖c2 s‖ = Λ := by
    rw [← Fintype.sum_equiv boolPairEquiv (fun p ↦ ‖c2 (boolPairEquiv p)‖)
      (fun s ↦ ‖c2 s‖) (fun _ ↦ rfl), Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, boolPairEquiv_apply, c2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Bool.false_eq_true, ↓reduceIte, norm_mul,
      Complex.norm_I, one_mul, Λ, Fin.sum_univ_four]
    ring
  have hf_sum (x : ℝ) : ∑ s : Fin 2 → Bool, c2 s * (((P2 s).eval x : ℝ) : ℂ) = f x := by
    rw [← Fintype.sum_equiv boolPairEquiv
      (fun p ↦ c2 (boolPairEquiv p) * (((P2 (boolPairEquiv p)).eval x : ℝ) : ℂ)) _ (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, boolPairEquiv_apply, c2, P2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Bool.false_eq_true, ↓reduceIte, f]
    ring
  obtain ⟨C_ora, hCora_over, hCora_1q, hCora_cn, hCora_be, _⟩ :=
    exists_polyCombOracleCircuit hQ C_x hCx_over hCx_inv hCx_be P2 hP2_valid c2 Λ hΛ_pos
      hc2_norm.le
  let dataReg : Fin n ↪ Fin (4 + (ancCount + n)) :=
    ⟨fun i ↦ ⟨4 + ancCount + i.1, by omega⟩, fun _ _ h ↦
      Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega)⟩
  let C : Circuit (4 + (ancCount + n)) := hadamardLayerCircuit dataReg ++ C_ora
  have hH_zero :
      Circuit.eval (hadamardLayerCircuit dataReg) (ketZero (4 + (ancCount + n))) =
        tensorState (ketZero 4) (tensorState (ketZero ancCount)
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n • ∑ k : Fin n → Bool, ket k)) := by
    rw [ketZero_eq, eval_hadamardLayerCircuit_ket, tensorState_smul_right, tensorState_smul_right,
      tensorState_sum_right, tensorState_sum_right]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp0 :
        (∑ i : Fin n, if zeroBits (4 + (ancCount + n)) (dataReg i) && k i then (1 : ℕ) else 0) =
          0 := by
      simp [zeroBits_apply]
    rw [hexp0, pow_zero, one_smul, ketZero_eq, ketZero_eq, tensorState_ket, tensorState_ket]
    congr 1; funext w
    by_cases hw : ∃ i : Fin n, dataReg i = w
    · rw [dite_eq_left hw]
      set idx : Fin n := hw.choose
      have hidx : dataReg idx = w := hw.choose_spec
      have hi : w = Fin.natAdd 4 (Fin.natAdd ancCount idx) :=
        hidx.symm.trans (Fin.ext (by
          change 4 + ancCount + idx.1 = (Fin.natAdd 4 (Fin.natAdd ancCount idx)).1
          simp only [Fin.val_natAdd]; omega))
      conv_rhs => rw [hi]
      rw [joinBits_natAdd, joinBits_natAdd]
    · rw [dite_eq_right hw]
      have hwlt : w.1 < 4 + ancCount := by
        by_contra hge
        exact hw ⟨⟨w.1 - (4 + ancCount), by have := w.2; omega⟩,
          Fin.ext (by change 4 + ancCount + (w.1 - (4 + ancCount)) = w.1; omega)⟩
      by_cases hw4 : w.1 < 4
      · have h1 : w = Fin.castAdd (ancCount + n) ⟨w.1, hw4⟩ := Fin.ext rfl
        conv_rhs => rw [h1]
        rw [joinBits_castAdd]; rfl
      · have h1 : w = Fin.natAdd 4 (Fin.castAdd n ⟨w.1 - 4, by omega⟩) :=
          Fin.ext (by simp; omega)
        conv_rhs => rw [h1]
        rw [joinBits_natAdd, joinBits_castAdd]; rfl
  have hpost :
      postSelectZero 4 (ancCount + n) (Circuit.eval C (ketZero (4 + (ancCount + n)))) =
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (Λ⁻¹ : ℂ)) •
          tensorState (ketZero ancCount) (unnormFunctionState n a b f) := by
    obtain ⟨A_tilde, hact, hAeq⟩ :=
      (isPostSelectedBlockEncoding_exact_iff 4 ancCount n Λ hΛ_pos.le _ _).mp hCora_be
    dsimp only [C]
    rw [Circuit.eval_append, hH_zero, Circuit.eval, hact, map_smul, tensorState_smul_right]
    have hAt : A_tilde = (Λ⁻¹ : ℂ) • Matrix.diagonal fun k ↦ f (coordGrid n a b k) := by
      ext i j
      have hij := congrFun (congrFun hAeq i) j
      simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
      have hΛC : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΛ_pos.ne'
      split_ifs with h
      · subst h
        have hf' := hf_sum (coordGrid n a b i)
        have hgrid : a + (bitsToNat i : ℝ) * Δx = coordGrid n a b i := (coordGrid_eq n a b i).symm
        simp only [↓reduceIte, hgrid, hf'] at hij
        exact mul_left_cancel₀ hΛC (by rw [← hij, ← mul_assoc, mul_inv_cancel₀ hΛC, one_mul])
      · simp only [h, ↓reduceIte] at hij
        rw [mul_zero]
        exact (mul_eq_zero.mp hij.symm).resolve_left hΛC
    rw [hAt, map_smul, smul_apply, tensorState_smul_right, smul_smul]
    congr 2
    ext k
    rw [unnormFunctionState_apply]
    change ((Matrix.diagonal fun j ↦ f (coordGrid n a b j)) *ᵥ
      (∑ j : Fin n → Bool, ket j).ofLp) k = f (coordGrid n a b k)
    simp [Matrix.mulVec_diagonal, WithLp.ofLp_sum, ket_apply]
  have hprob :
      postSelectZeroProb 4 (ancCount + n) (Circuit.eval C (ketZero (4 + (ancCount + n)))) =
        ‖unnormFunctionState n a b f‖ ^ 2 / ((2 : ℝ) ^ n * Λ ^ 2) := by
    rw [postSelectZeroProb_eq_norm_sq, hpost, norm_smul, mul_pow, norm_sq_tensorState,
      ketZero_eq, norm_ket, one_pow, one_mul]
    have hcoeff : ‖((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (Λ⁻¹ : ℂ))‖ ^ 2 =
        ((2 : ℝ) ^ n * Λ ^ 2)⁻¹ := by
      rw [norm_mul, norm_pow, norm_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
        Real.norm_of_nonneg hΛ_pos.le, mul_pow, inv_pow, inv_pow, inv_pow,
        ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← mul_inv]
    rw [hcoeff, div_eq_inv_mul]
  refine ⟨C, hanc, isOver_append (isOver_elementary_hadamardLayerCircuit _) hCora_over, ?_, ?_,
    hpost, hprob, ?_⟩
  · rw [oneQubitCount_append, oneQubitCount_hadamardLayerCircuit, hCora_1q]
    exact lcp_gate_bound_1q hn hQ hCx_1q hCx_cn
  · rw [cnotCount_append, cnotCount_hadamardLayerCircuit, zero_add, hCora_cn]
    exact lcp_gate_bound_cn hn hQ hCx_1q hCx_cn
  · intro hne prob
    have hnorm_pos : 0 < ‖unnormFunctionState n a b f‖ := norm_pos_iff.mpr hne
    have hprob_eq : prob = ‖unnormFunctionState n a b f‖ ^ 2 / ((2 : ℝ) ^ n * Λ ^ 2) := hprob
    have hprob_pos : 0 < prob := by rw [hprob_eq]; positivity
    have hprob_le : prob ≤ 1 := by
      have hle : ‖postSelectZero 4 (ancCount + n)
          (Circuit.eval C (ketZero (4 + (ancCount + n))))‖ ^ 2 ≤
          ‖Circuit.eval C (ketZero (4 + (ancCount + n)))‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        have hsum_sub :
            (∑ z : Fin (ancCount + n) → Bool,
              ‖(postSelectZero 4 (ancCount + n)
                (Circuit.eval C (ketZero (4 + (ancCount + n))))).ofLp z‖ ^ 2) =
            ∑ w ∈ Finset.univ.filter (fun w : Fin (4 + (ancCount + n)) → Bool ↦
                (splitBits w).1 = zeroBits 4),
              ‖(Circuit.eval C (ketZero (4 + (ancCount + n)))).ofLp w‖ ^ 2 := by
          refine Finset.sum_nbij' (fun z ↦ joinBits (zeroBits 4) z) (fun w ↦ (splitBits w).2)
            (fun z _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun z _ ↦ by simp)
            (fun w hw ↦ by rw [← (Finset.mem_filter.mp hw).2, joinBits_splitBits])
            (fun z _ ↦ by simp [postSelectZero_apply])
        rw [hsum_sub]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      have hunit : ‖Circuit.eval C (ketZero (4 + (ancCount + n)))‖ ^ 2 = 1 := by
        rw [Circuit.eval, LinearIsometryEquiv.norm_map, ketZero_eq, norm_ket, one_pow]
      rw [← postSelectZeroProb_eq_norm_sq] at hle
      linarith
    refine ⟨hprob_pos, hprob_le, ?_⟩
    rw [hpost, smul_smul, discreteFunctionState_eq, tensorState_smul_right]
    congr 1
    have hsqrt2n : Real.sqrt ((2 : ℝ) ^ n) = Real.sqrt 2 ^ n := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.sqrt 2 ^ n), ← pow_mul, mul_comm n 2,
        pow_mul, Real.sq_sqrt (by norm_num)]
    have hsqrt : Real.sqrt prob = ‖unnormFunctionState n a b f‖ / (Real.sqrt 2 ^ n * Λ) := by
      rw [hprob_eq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hnorm_pos.le,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hΛ_pos.le, hsqrt2n]
    rw [hsqrt]
    have hne_s2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    have hne_s2n : ((Real.sqrt 2 : ℝ) : ℂ) ^ n ≠ 0 := pow_ne_zero n hne_s2
    have hne_Λ : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΛ_pos.ne'
    have hne_u : (‖unnormFunctionState n a b f‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
    push_cast
    field_simp [hne_s2n, hne_Λ, hne_u]
    rw [← mul_pow, mul_one_div_cancel hne_s2, one_pow]

end Papers.arxiv_2411_01131
