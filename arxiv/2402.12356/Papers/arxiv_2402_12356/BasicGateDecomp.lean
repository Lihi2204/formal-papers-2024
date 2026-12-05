module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Zindorf, Sougato Bose, "All You Need is
   pi: Quantum Computing with Hermitian Gates", arXiv:2402.12356,
   https://arxiv.org/abs/2402.12356, DOI: https://doi.org/10.22331/q-2025-12-02-1925. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12356.BasicGateSkeleton
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Controlled-`U(4)` Basic-Gate Cost Theorems & Witnesses (Section 3.2, Theorems 2–4)

This module formalizes Theorems 2–4 and Table 2 (`main.tex:956-1030`) of Ben Zindorf and
Sougato Bose, *All You Need is pi: Quantum Computing with Hermitian Gates* (`arXiv:2402.12356`),
together with concrete non-degenerate intended-domain joint non-vacuity witnesses:

## Main definitions

* `Papers.arxiv_2402_12356.RzRyCnotOp`: elementary instruction in `{CNOT, R_y, R_z}` on 3 qubits,
  distinguishing `R_y(θ)` from `R_z(θ)` syntactically even at `θ = 0`, together with its semantic
  compilation `RzRyCnotOp.toPlacedGate` to `Cslib.Quantum.PlacedGate 3`.

## Main results

* `Papers.arxiv_2402_12356.thm_csu4_rzry`: Theorem 2 (`thm:csu4_rzry`) — `10 R_y + 15 R_z` and
  `10` (all-to-all) or `13` (LNN) CNOT gates for any controlled `V ∈ U(4)`.
* `Papers.arxiv_2402_12356.thm_csu4_rv`: Theorem 3 (`thm:csu4_rv`) — `15 R_v` and `10` or `13`
  CNOT gates for any controlled `V ∈ U(4)`.
* `Papers.arxiv_2402_12356.thm_csu4_rpi`: Theorem 4 (`thm:csu4_rpi`) — `20 Π` and `10` or `13`
  CNOT gates for any controlled `V ∈ U(4)`.
* Concrete non-degenerate intended-domain witnesses (`witness_thm_1CNOT_iff_nonaxis`,
  `witness_lem_Cpi_dec_yz_nonaxis`, `witness_lem_Cpi_zz_yy`, `witness_controlled_cnot_decomp`).

## References

* B. Zindorf and S. Bose, *All You Need is pi: Quantum Computing with Hermitian Gates*,
  arXiv:2402.12356 (Quantum **9** (2025), 1925, DOI: 10.22331/q-2025-12-02-1925).
-/

public section

open Matrix Complex Real
open scoped Matrix

namespace Papers.arxiv_2402_12356

/-! ### Theorem 2 (`thm:csu4_rzry`, `main.tex:957-985`) -/

/-- Elementary instruction in the universal gate set `{CNOT, R_y, R_z}` on three qubits,
distinguishing `R_y(θ)` and `R_z(θ)` syntactically even at `θ = 0` (where `R_y(0) = R_z(0) = I`). -/
inductive RzRyCnotOp : Type where
  | ry (t : Fin 3) (θ : ℝ)
  | rz (t : Fin 3) (θ : ℝ)
  | cx (c t : Fin 3) (h : c ≠ t)

/-- Semantic compilation of an `RzRyCnotOp` instruction into a `Cslib.Quantum.PlacedGate 3`. -/
@[expose] noncomputable def RzRyCnotOp.toPlacedGate : RzRyCnotOp → Cslib.Quantum.PlacedGate 3
  | .ry t θ => mkGate1 t (rotYGate θ)
  | .rz t θ => mkGate1 t (rotZGate θ)
  | .cx c t h => mkCNOT c t h

/-- Decidable predicate selecting `R_y` instructions. -/
@[expose] def RzRyCnotOp.isRy : RzRyCnotOp → Bool
  | .ry _ _ => true
  | _ => false

/-- Decidable predicate selecting `R_z` instructions. -/
@[expose] def RzRyCnotOp.isRz : RzRyCnotOp → Bool
  | .rz _ _ => true
  | _ => false

/-- Decidable predicate selecting `CNOT` instructions. -/
@[expose] def RzRyCnotOp.isCx : RzRyCnotOp → Bool
  | .cx _ _ _ => true
  | _ => false

private lemma isAdj_symm {a b : Fin 3} (h : Int.natAbs ((a : ℤ) - (b : ℤ)) = 1) :
    Int.natAbs ((b : ℤ) - (a : ℤ)) = 1 := by
  rw [show (b : ℤ) - (a : ℤ) = -((a : ℤ) - (b : ℤ)) by ring, Int.natAbs_neg]; exact h

private lemma cnotCount_map_cnotEdge (L : List CnotEdge) :
    cnotCount (L.map CnotEdge.toPlacedGate) = L.length := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    simp only [List.map_cons, cnotCount_cons, CnotEdge.toPlacedGate_eq_mkCNOT,
      isCNOTGate_mkCNOT, ↓reduceIte, List.length_cons] at ih ⊢
    omega

/-- Shared middle segment of a `CU4Skeleton` operator (between `R₁, R₂` and `W₆⁻¹ gU₁⁻¹`). -/
private noncomputable def skeletonMidOp {c t₁ t₂ : Fin 3} {h₁ : c ≠ t₁} {h₂ : c ≠ t₂}
    {h₁₂ : t₁ ≠ t₂} {V : Cslib.Quantum.Gate 2} {wantLNN : Bool}
    (S : CU4Skeleton c t₁ t₂ h₁ h₂ h₁₂ V wantLNN) :
    Matrix.unitaryGroup (Fin 3 → Bool) ℂ :=
  cnotAt S.w1 S.w2 S.h12 *
    place1 S.w1 (rotYGate S.β₅) * cnotAt S.wCtrl S.w1 S.hCtrl1 *
    place1 S.w1 (rotYGate (-S.β₅ - Real.pi / 2)) *
    cnotAt S.w2 S.w1 S.h12.symm *
    place1 S.w1 (rotYGate (Real.pi / 2 + S.β₃)) * place1 S.w2 (rotZGate S.α₄) *
    cnotListMatrix S.p2 *
    place1 S.w1 (rotYGate (-S.β₃)) * place1 S.w2 (rotZGate (Real.pi / 2 - S.α₄)) *
    cnotAt S.w1 S.w2 S.h12

private lemma skeleton_heq_mid {c t₁ t₂ : Fin 3} {h₁ : c ≠ t₁} {h₂ : c ≠ t₂}
    {h₁₂ : t₁ ≠ t₂} {V : Cslib.Quantum.Gate 2} {wantLNN : Bool}
    (S : CU4Skeleton c t₁ t₂ h₁ h₂ h₁₂ V wantLNN)
    (W₆ W₇ : Cslib.Quantum.Gate 1)
    (h6 : ctrl1 S.wCtrl S.w1 S.hCtrl1 (piRotGate S.hv₆) =
      place1 S.w1 W₆ * cnotAt S.wCtrl S.w1 S.hCtrl1 * place1 S.w1 W₆⁻¹)
    (h7 : ctrl1 S.wCtrl S.w2 S.hCtrl2 (piRotGate S.hv₇) =
      place1 S.w2 W₇ * cnotAt S.wCtrl S.w2 S.hCtrl2 * place1 S.w2 W₇⁻¹) :
    (ctrl2 c t₁ t₂ h₁ h₂ h₁₂ V : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) =
      Complex.exp (Complex.I * (S.γ : ℂ)) •
        (place1 S.wOut1 W₆ * place1 S.wOut2 W₇ * cnotListMatrix S.p3 *
          place1 S.w1 (W₆⁻¹ * S.gU₁⁻¹) * place1 S.w2 (W₇⁻¹ * S.gU₂⁻¹) *
          skeletonMidOp S *
          place1 S.w1 S.R₁ * place1 S.w2 S.R₂ * cnotListMatrix S.p1 *
          place1 S.wInC (rotZGate S.ϕ) * place1 S.wIn1 (rotZGate (-S.α₁)) *
          place1 S.wIn2 (rotZGate (-S.α₂)) :
            Matrix.unitaryGroup (Fin 3 → Bool) ℂ).val := by
  rw [S.heq W₆ W₇ h6 h7]
  simp only [skeletonMidOp, mul_assoc]

private lemma thm_csu4_rzry_aux {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂) (h₁₂ : t₁ ≠ t₂)
    (V : Cslib.Quantum.Gate 2) (wantLNN : Bool) :
    ∃ ops : List RzRyCnotOp,
      let C : Cslib.Quantum.Circuit 3 := ops.map RzRyCnotOp.toPlacedGate
      ops.countP RzRyCnotOp.isRy = 10 ∧
      ops.countP RzRyCnotOp.isRz = 15 ∧
      ops.countP RzRyCnotOp.isCx = (if wantLNN then 13 else 10) ∧
      (∀ g ∈ C, IsRotYGate g ∨ IsRotZGate g ∨ IsCNOTGate g) ∧
      gateCount IsSingleQubitGate C = 25 ∧
      cnotCount C = (if wantLNN then 13 else 10) ∧
      (wantLNN = true → IsLNN C) ∧
      ImplementedUpToPhase C (ctrl2 c t₁ t₂ h₁ h₂ h₁₂ V) := by
  obtain ⟨S⟩ := exists_cu4Skeleton h₁ h₂ h₁₂ V wantLNN
  obtain ⟨φ₆, ψ₆, h6⟩ := lem_Cpi_dec_yz ({S.wCtrl} : Finset (Fin 3)) S.w1
    (by simp [S.hCtrl1.symm]) S.hv₆
  obtain ⟨φ₇, ψ₇, h7⟩ := lem_Cpi_dec_yz ({S.wCtrl} : Finset (Fin 3)) S.w2
    (by simp [S.hCtrl2.symm]) S.hv₇
  let W₆ : Cslib.Quantum.Gate 1 := rotZGate φ₆ * rotYGate ψ₆
  let W₇ : Cslib.Quantum.Gate 1 := rotZGate φ₇ * rotYGate ψ₇
  have h6' : ctrl1 S.wCtrl S.w1 S.hCtrl1 (piRotGate S.hv₆) =
      place1 S.w1 W₆ * cnotAt S.wCtrl S.w1 S.hCtrl1 * place1 S.w1 W₆⁻¹ := by
    rw [ctrl1_eq_multiCtrl, h6, ← ctrl1_not_eq_cnotAt, ctrl1_eq_multiCtrl]
    simp only [W₆, _root_.mul_inv_rev, rotYGate_inv, rotZGate_inv, map_mul, mul_assoc]
  have h7' : ctrl1 S.wCtrl S.w2 S.hCtrl2 (piRotGate S.hv₇) =
      place1 S.w2 W₇ * cnotAt S.wCtrl S.w2 S.hCtrl2 * place1 S.w2 W₇⁻¹ := by
    rw [ctrl1_eq_multiCtrl, h7, ← ctrl1_not_eq_cnotAt, ctrl1_eq_multiCtrl]
    simp only [W₇, _root_.mul_inv_rev, rotYGate_inv, rotZGate_inv, map_mul, mul_assoc]
  obtain ⟨δ₁, z12, y1, z11, hR1⟩ := exists_zyz_gate1 S.R₁
  obtain ⟨δ₂, z22, y2, z21, hR2⟩ := exists_zyz_gate1 S.R₂
  obtain ⟨δ₃, z32, y3, z31, hR3⟩ := exists_zyz_gate1 (W₆⁻¹ * S.gU₁⁻¹)
  obtain ⟨δ₄, z42, y4, z41, hR4⟩ := exists_zyz_gate1 (W₇⁻¹ * S.gU₂⁻¹)
  let mkCxList (L : List CnotEdge) : List RzRyCnotOp := L.map fun e => .cx e.ctrl e.tgt e.ne
  let ops : List RzRyCnotOp :=
    [.rz S.wIn2 (-S.α₂), .rz S.wIn1 (-S.α₁), .rz S.wInC S.ϕ] ++
    mkCxList S.p1 ++
    [.rz S.w2 z21, .ry S.w2 y2, .rz S.w2 z22, .rz S.w1 z11, .ry S.w1 y1, .rz S.w1 z12,
     .cx S.w1 S.w2 S.h12,
     .rz S.w2 (Real.pi / 2 - S.α₄), .ry S.w1 (-S.β₃)] ++
    mkCxList S.p2 ++
    [.rz S.w2 S.α₄, .ry S.w1 (Real.pi / 2 + S.β₃),
     .cx S.w2 S.w1 S.h12.symm,
     .ry S.w1 (-S.β₅ - Real.pi / 2), .cx S.wCtrl S.w1 S.hCtrl1, .ry S.w1 S.β₅,
     .cx S.w1 S.w2 S.h12,
     .rz S.w2 z41, .ry S.w2 y4, .rz S.w2 z42, .rz S.w1 z31, .ry S.w1 y3, .rz S.w1 z32] ++
    mkCxList S.p3 ++
    [.ry S.wOut2 ψ₇, .rz S.wOut2 φ₇, .ry S.wOut1 ψ₆, .rz S.wOut1 φ₆]
  have hmap_cx (L : List CnotEdge) :
      (mkCxList L).map RzRyCnotOp.toPlacedGate = L.map CnotEdge.toPlacedGate := by
    simp [mkCxList, List.map_map, Function.comp_def, RzRyCnotOp.toPlacedGate,
      CnotEdge.toPlacedGate_eq_mkCNOT]
  have hcnt_ry (L : List CnotEdge) : (mkCxList L).countP RzRyCnotOp.isRy = 0 := by
    induction L with
    | nil => rfl
    | cons _ _ ih => simp [mkCxList, RzRyCnotOp.isRy, ih]
  have hcnt_rz (L : List CnotEdge) : (mkCxList L).countP RzRyCnotOp.isRz = 0 := by
    induction L with
    | nil => rfl
    | cons _ _ ih => simp [mkCxList, RzRyCnotOp.isRz, ih]
  have hcnt_cx (L : List CnotEdge) : (mkCxList L).countP RzRyCnotOp.isCx = L.length := by
    induction L with
    | nil => rfl
    | cons _ _ ih =>
      simp only [mkCxList, List.map_cons, List.countP_cons, RzRyCnotOp.isCx, ↓reduceIte,
        List.length_cons] at ih ⊢
      omega
  have hgc_sq_cx (L : List CnotEdge) :
      gateCount IsSingleQubitGate (L.map CnotEdge.toPlacedGate) = 0 := by
    induction L with
    | nil => rfl
    | cons e L ih =>
      simp only [List.map_cons, gateCount_cons, CnotEdge.toPlacedGate_eq_mkCNOT,
        not_isSingleQubitGate_mkCNOT, ↓reduceIte, ih, add_zero]
  refine ⟨ops, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ops, List.countP_append, hcnt_ry, List.countP_cons, List.countP_nil,
      RzRyCnotOp.isRy, Bool.false_eq_true, ↓reduceIte]
  · simp only [ops, List.countP_append, hcnt_rz, List.countP_cons, List.countP_nil,
      RzRyCnotOp.isRz, Bool.false_eq_true, ↓reduceIte]
  · simp only [ops, List.countP_append, hcnt_cx, List.countP_cons, List.countP_nil,
      RzRyCnotOp.isCx, Bool.false_eq_true, ↓reduceIte]
    linarith [S.hlen]
  · intro g hg
    obtain ⟨op, _, rfl⟩ := List.mem_map.mp hg
    cases op with
    | ry t θ => exact Or.inl ⟨rfl, θ, rfl⟩
    | rz t θ => exact Or.inr (Or.inl ⟨rfl, θ, rfl⟩)
    | cx a b hab => exact Or.inr (Or.inr (isCNOTGate_mkCNOT a b hab))
  · simp only [ops, List.map_append, gateCount_append, hmap_cx, hgc_sq_cx, List.map_cons,
      List.map_nil, gateCount_cons, gateCount_nil, RzRyCnotOp.toPlacedGate,
      isSingleQubitGate_mkGate1, not_isSingleQubitGate_mkCNOT, ↓reduceIte]
  · simp only [ops, List.map_append, cnotCount_append, hmap_cx, cnotCount_map_cnotEdge]
    simp only [List.map_cons, List.map_nil, cnotCount_cons, cnotCount_nil,
      RzRyCnotOp.toPlacedGate, isCNOTGate_mkCNOT, not_isCNOTGate_mkGate1, ↓reduceIte]
    linarith [S.hlen]
  · intro hlnn g hg
    obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hg
    cases op with
    | ry _ _ => exact Or.inl rfl
    | rz _ _ => exact Or.inl rfl
    | cx a b hab =>
      right; refine ⟨rfl, ?_⟩
      simp only [ops, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hop
      rcases hop with ((((((h | h) | h) | h) | h) | h) | h)
      · rcases h with h | h | h <;> cases h
      · obtain ⟨e, he, hmk⟩ := List.mem_map.mp h
        injection hmk with ha hb; subst ha hb; exact S.hlnn_p1 hlnn e he
      · rcases h with h | h | h | h | h | h | h | h | h
        all_goals cases h
        exact S.hlnn_12 hlnn
      · obtain ⟨e, he, hmk⟩ := List.mem_map.mp h
        injection hmk with ha hb; subst ha hb; exact S.hlnn_p2 hlnn e he
      · rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h
        all_goals cases h
        · exact isAdj_symm (S.hlnn_12 hlnn)
        · exact S.hlnn_ctrl1 hlnn
        · exact S.hlnn_12 hlnn
      · obtain ⟨e, he, hmk⟩ := List.mem_map.mp h
        injection hmk with ha hb; subst ha hb; exact S.hlnn_p3 hlnn e he
      · rcases h with h | h | h | h <;> cases h
  · -- Prove `ImplementedUpToPhase`!
    refine ⟨-(S.γ + δ₁ + δ₂ + δ₃ + δ₄), ?_⟩
    have hV := skeleton_heq_mid S W₆ W₇ h6' h7'
    rw [hR1, hR2, hR3, hR4] at hV
    simp only [Submonoid.coe_mul, place1_phaseMul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      ← Complex.exp_add] at hV
    have hph :
        Complex.I * (-(S.γ + δ₁ + δ₂ + δ₃ + δ₄) : ℝ) +
          (Complex.I * (S.γ : ℂ) +
            (Complex.I * (δ₂ : ℂ) + (Complex.I * (δ₁ : ℂ) +
              (Complex.I * (δ₄ : ℂ) + Complex.I * (δ₃ : ℂ))))) = 0 := by
      push_cast; ring
    have hmat_eq :
        Cslib.Quantum.Circuit.matrix (ops.map RzRyCnotOp.toPlacedGate) =
          place1 S.wOut1 W₆ * place1 S.wOut2 W₇ * cnotListMatrix S.p3 *
            place1 S.w1 (rotZGate z32 * rotYGate y3 * rotZGate z31) *
            place1 S.w2 (rotZGate z42 * rotYGate y4 * rotZGate z41) *
            skeletonMidOp S *
            place1 S.w1 (rotZGate z12 * rotYGate y1 * rotZGate z11) *
            place1 S.w2 (rotZGate z22 * rotYGate y2 * rotZGate z21) *
            cnotListMatrix S.p1 *
            place1 S.wInC (rotZGate S.ϕ) * place1 S.wIn1 (rotZGate (-S.α₁)) *
            place1 S.wIn2 (rotZGate (-S.α₂)) := by
      simp only [ops, skeletonMidOp, List.map_append, circuit_matrix_append, hmap_cx,
        cnotListMatrix_eq_circuit_matrix, List.map_cons, List.map_nil,
        Cslib.Quantum.Circuit.matrix_cons, Cslib.Quantum.Circuit.matrix_nil, one_mul,
        RzRyCnotOp.toPlacedGate, mkGate1_matrix, mkCNOT_matrix, W₆, W₇, map_mul, mul_assoc]
    rw [hV, smul_smul, ← Complex.exp_add, hph, Complex.exp_zero, one_smul]
    simpa only [Submonoid.coe_mul] using congrArg Subtype.val hmat_eq

/-- **Theorem 2 (`thm:csu4_rzry`, `main.tex:957-985`)**: Any controlled two-qubit unitary
`[V]^c_{t₁, t₂}` (`V ∈ U(4)`) over three qubits can be implemented up to global phase using
`10` `R_y` gates and `15` `R_z` gates, together with `10` CNOT gates in all-to-all connectivity
or `13` CNOT gates in LNN connectivity. -/
theorem thm_csu4_rzry {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂) (h₁₂ : t₁ ≠ t₂)
    (V : Cslib.Quantum.Gate 2) :
    (∃ ops : List RzRyCnotOp,
      let C : Cslib.Quantum.Circuit 3 := ops.map RzRyCnotOp.toPlacedGate
      ops.countP RzRyCnotOp.isRy = 10 ∧ ops.countP RzRyCnotOp.isRz = 15 ∧
      ops.countP RzRyCnotOp.isCx = 10 ∧
      (∀ g ∈ C, IsRotYGate g ∨ IsRotZGate g ∨ IsCNOTGate g) ∧
      gateCount IsSingleQubitGate C = 25 ∧ cnotCount C = 10 ∧
      ImplementedUpToPhase C (ctrl2 c t₁ t₂ h₁ h₂ h₁₂ V)) ∧
    (∃ ops : List RzRyCnotOp,
      let C : Cslib.Quantum.Circuit 3 := ops.map RzRyCnotOp.toPlacedGate
      ops.countP RzRyCnotOp.isRy = 10 ∧ ops.countP RzRyCnotOp.isRz = 15 ∧
      ops.countP RzRyCnotOp.isCx = 13 ∧
      (∀ g ∈ C, IsRotYGate g ∨ IsRotZGate g ∨ IsCNOTGate g) ∧
      IsLNN C ∧ gateCount IsSingleQubitGate C = 25 ∧ cnotCount C = 13 ∧
      ImplementedUpToPhase C (ctrl2 c t₁ t₂ h₁ h₂ h₁₂ V)) := by
  constructor
  · obtain ⟨ops, hry, hrz, hcx, hmem, hsq, hcnot, _, himp⟩ :=
      thm_csu4_rzry_aux h₁ h₂ h₁₂ V false
    exact ⟨ops, hry, hrz, hcx, hmem, hsq, hcnot, himp⟩
  · obtain ⟨ops, hry, hrz, hcx, hmem, hsq, hcnot, hlnn, himp⟩ :=
      thm_csu4_rzry_aux h₁ h₂ h₁₂ V true
    exact ⟨ops, hry, hrz, hcx, hmem, hlnn rfl, hsq, hcnot, himp⟩

/-! ### Theorem 3 (`thm:csu4_rv`, `main.tex:987-991`) -/

private lemma isBlochRotGate_mkGate1 {n : ℕ} (t : Fin n) {v : Fin 3 → ℝ} (hv : IsUnitVec v)
    (lam : ℝ) : IsBlochRotGate (mkGate1 t (blochRotGate hv lam)) :=
  ⟨rfl, v, hv, lam, rfl⟩

private lemma not_isBlochRotGate_mkCNOT {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    ¬ IsBlochRotGate (mkCNOT a b hab) := by
  rintro ⟨h, _⟩; exact Nat.one_ne_zero (Nat.succ.inj h)

private lemma thm_csu4_rv_aux {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂) (h₁₂ : t₁ ≠ t₂)
    (V : Cslib.Quantum.Gate 2) (wantLNN : Bool) :
    ∃ C : Cslib.Quantum.Circuit 3,
      (∀ g ∈ C, IsBlochRotGate g ∨ IsCNOTGate g) ∧
      (wantLNN = true → IsLNN C) ∧
      gateCount IsBlochRotGate C = 15 ∧
      cnotCount C = (if wantLNN then 13 else 10) ∧
      ImplementedUpToPhase C (ctrl2 c t₁ t₂ h₁ h₂ h₁₂ V) := by
  obtain ⟨S⟩ := exists_cu4Skeleton h₁ h₂ h₁₂ V wantLNN
  obtain ⟨φ₆, ψ₆, h6⟩ := lem_Cpi_dec_yz ({S.wCtrl} : Finset (Fin 3)) S.w1
    (by simp [S.hCtrl1.symm]) S.hv₆
  obtain ⟨φ₇, ψ₇, h7⟩ := lem_Cpi_dec_yz ({S.wCtrl} : Finset (Fin 3)) S.w2
    (by simp [S.hCtrl2.symm]) S.hv₇
  let W₆ : Cslib.Quantum.Gate 1 := rotZGate φ₆ * rotYGate ψ₆
  let W₇ : Cslib.Quantum.Gate 1 := rotZGate φ₇ * rotYGate ψ₇
  have h6' : ctrl1 S.wCtrl S.w1 S.hCtrl1 (piRotGate S.hv₆) =
      place1 S.w1 W₆ * cnotAt S.wCtrl S.w1 S.hCtrl1 * place1 S.w1 W₆⁻¹ := by
    rw [ctrl1_eq_multiCtrl, h6, ← ctrl1_not_eq_cnotAt, ctrl1_eq_multiCtrl]
    simp only [W₆, _root_.mul_inv_rev, rotYGate_inv, rotZGate_inv, map_mul, mul_assoc]
  have h7' : ctrl1 S.wCtrl S.w2 S.hCtrl2 (piRotGate S.hv₇) =
      place1 S.w2 W₇ * cnotAt S.wCtrl S.w2 S.hCtrl2 * place1 S.w2 W₇⁻¹ := by
    rw [ctrl1_eq_multiCtrl, h7, ← ctrl1_not_eq_cnotAt, ctrl1_eq_multiCtrl]
    simp only [W₇, _root_.mul_inv_rev, rotYGate_inv, rotZGate_inv, map_mul, mul_assoc]
  obtain ⟨δ₁, lam₁, u₁, hu₁, hR1⟩ := exists_blochRot_gate1 S.R₁
  obtain ⟨δ₂, lam₂, u₂, hu₂, hR2⟩ := exists_blochRot_gate1 S.R₂
  obtain ⟨δ₃, lam₃, u₃, hu₃, hR3⟩ := exists_blochRot_gate1 (W₆⁻¹ * S.gU₁⁻¹)
  obtain ⟨δ₄, lam₄, u₄, hu₄, hR4⟩ := exists_blochRot_gate1 (W₇⁻¹ * S.gU₂⁻¹)
  obtain ⟨δ₆, lam₆, u₆, hu₆, hW6⟩ := exists_blochRot_gate1 W₆
  obtain ⟨δ₇, lam₇, u₇, hu₇, hW7⟩ := exists_blochRot_gate1 W₇
  let C : Cslib.Quantum.Circuit 3 :=
    [mkGate1 S.wIn2 (rotZGate (-S.α₂)), mkGate1 S.wIn1 (rotZGate (-S.α₁)),
     mkGate1 S.wInC (rotZGate S.ϕ)] ++
    S.p1.map CnotEdge.toPlacedGate ++
    [mkGate1 S.w2 (blochRotGate hu₂ lam₂), mkGate1 S.w1 (blochRotGate hu₁ lam₁),
     mkCNOT S.w1 S.w2 S.h12,
     mkGate1 S.w2 (rotZGate (Real.pi / 2 - S.α₄)), mkGate1 S.w1 (rotYGate (-S.β₃))] ++
    S.p2.map CnotEdge.toPlacedGate ++
    [mkGate1 S.w2 (rotZGate S.α₄), mkGate1 S.w1 (rotYGate (Real.pi / 2 + S.β₃)),
     mkCNOT S.w2 S.w1 S.h12.symm,
     mkGate1 S.w1 (rotYGate (-S.β₅ - Real.pi / 2)), mkCNOT S.wCtrl S.w1 S.hCtrl1,
     mkGate1 S.w1 (rotYGate S.β₅),
     mkCNOT S.w1 S.w2 S.h12,
     mkGate1 S.w2 (blochRotGate hu₄ lam₄), mkGate1 S.w1 (blochRotGate hu₃ lam₃)] ++
    S.p3.map CnotEdge.toPlacedGate ++
    [mkGate1 S.wOut2 (blochRotGate hu₇ lam₇), mkGate1 S.wOut1 (blochRotGate hu₆ lam₆)]
  have hgc_rv_cx (L : List CnotEdge) :
      gateCount IsBlochRotGate (L.map CnotEdge.toPlacedGate) = 0 := by
    induction L with
    | nil => rfl
    | cons e L ih =>
      simp [List.map_cons, gateCount_cons, CnotEdge.toPlacedGate_eq_mkCNOT,
        not_isBlochRotGate_mkCNOT, ih]
  refine ⟨C, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with ((((((h | h) | h) | h) | h) | h) | h)
    · rcases h with rfl | rfl | rfl <;> exact Or.inl (isBlochRotGate_mkGate1 _ isUnitVec_eZ _)
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp h
      exact Or.inr (isCNOTGate_mkCNOT e.ctrl e.tgt e.ne)
    · rcases h with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (isBlochRotGate_mkGate1 _ hu₂ _)
      · exact Or.inl (isBlochRotGate_mkGate1 _ hu₁ _)
      · exact Or.inr (isCNOTGate_mkCNOT _ _ _)
      · exact Or.inl (isBlochRotGate_mkGate1 _ isUnitVec_eZ _)
      · exact Or.inl (isBlochRotGate_mkGate1 _ isUnitVec_eY _)
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp h
      exact Or.inr (isCNOTGate_mkCNOT e.ctrl e.tgt e.ne)
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (isBlochRotGate_mkGate1 _ isUnitVec_eZ _)
      · exact Or.inl (isBlochRotGate_mkGate1 _ isUnitVec_eY _)
      · exact Or.inr (isCNOTGate_mkCNOT _ _ _)
      · exact Or.inl (isBlochRotGate_mkGate1 _ isUnitVec_eY _)
      · exact Or.inr (isCNOTGate_mkCNOT _ _ _)
      · exact Or.inl (isBlochRotGate_mkGate1 _ isUnitVec_eY _)
      · exact Or.inr (isCNOTGate_mkCNOT _ _ _)
      · exact Or.inl (isBlochRotGate_mkGate1 _ hu₄ _)
      · exact Or.inl (isBlochRotGate_mkGate1 _ hu₃ _)
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp h
      exact Or.inr (isCNOTGate_mkCNOT e.ctrl e.tgt e.ne)
    · rcases h with rfl | rfl
      · exact Or.inl (isBlochRotGate_mkGate1 _ hu₇ _)
      · exact Or.inl (isBlochRotGate_mkGate1 _ hu₆ _)
  · intro hlnn g hg
    simp only [C, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with ((((((h | h) | h) | h) | h) | h) | h)
    · rcases h with rfl | rfl | rfl <;> exact Or.inl rfl
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact Or.inr ⟨rfl, S.hlnn_p1 hlnn e he⟩
    · rcases h with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, S.hlnn_12 hlnn⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact Or.inr ⟨rfl, S.hlnn_p2 hlnn e he⟩
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, isAdj_symm (S.hlnn_12 hlnn)⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, S.hlnn_ctrl1 hlnn⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, S.hlnn_12 hlnn⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact Or.inr ⟨rfl, S.hlnn_p3 hlnn e he⟩
    · rcases h with rfl | rfl <;> exact Or.inl rfl
  · simp only [C, gateCount_append, hgc_rv_cx, gateCount_cons, gateCount_nil,
      rotZGate_eq_blochRotGate, rotYGate_eq_blochRotGate, isBlochRotGate_mkGate1,
      not_isBlochRotGate_mkCNOT, ↓reduceIte]
  · simp only [C, cnotCount_append, cnotCount_map_cnotEdge]
    simp only [cnotCount_cons, cnotCount_nil, isCNOTGate_mkCNOT,
      not_isCNOTGate_mkGate1, ↓reduceIte]
    linarith [S.hlen]
  · refine ⟨-(S.γ + δ₁ + δ₂ + δ₃ + δ₄ + δ₆ + δ₇), ?_⟩
    have hV := skeleton_heq_mid S W₆ W₇ h6' h7'
    rw [hR1, hR2, hR3, hR4, hW6, hW7] at hV
    simp only [Submonoid.coe_mul, place1_phaseMul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      ← Complex.exp_add] at hV
    have hph :
        Complex.I * (-(S.γ + δ₁ + δ₂ + δ₃ + δ₄ + δ₆ + δ₇) : ℝ) +
          (Complex.I * (S.γ : ℂ) +
            (Complex.I * (δ₂ : ℂ) + (Complex.I * (δ₁ : ℂ) +
              (Complex.I * (δ₄ : ℂ) + (Complex.I * (δ₃ : ℂ) +
                (Complex.I * (δ₇ : ℂ) + Complex.I * (δ₆ : ℂ))))))) = 0 := by
      push_cast; ring
    have hmat_eq :
        C.matrix =
          place1 S.wOut1 (blochRotGate hu₆ lam₆) * place1 S.wOut2 (blochRotGate hu₇ lam₇) *
            cnotListMatrix S.p3 *
            place1 S.w1 (blochRotGate hu₃ lam₃) * place1 S.w2 (blochRotGate hu₄ lam₄) *
            skeletonMidOp S *
            place1 S.w1 (blochRotGate hu₁ lam₁) * place1 S.w2 (blochRotGate hu₂ lam₂) *
            cnotListMatrix S.p1 *
            place1 S.wInC (rotZGate S.ϕ) * place1 S.wIn1 (rotZGate (-S.α₁)) *
            place1 S.wIn2 (rotZGate (-S.α₂)) := by
      simp only [C, skeletonMidOp, circuit_matrix_append, cnotListMatrix_eq_circuit_matrix,
        Cslib.Quantum.Circuit.matrix_cons, Cslib.Quantum.Circuit.matrix_nil, one_mul,
        mkGate1_matrix, mkCNOT_matrix, mul_assoc]
    rw [hV, smul_smul, ← Complex.exp_add, hph, Complex.exp_zero, one_smul]
    simpa only [Submonoid.coe_mul] using congrArg Subtype.val hmat_eq

/-- **Theorem 3 (`thm:csu4_rv`, `main.tex:989-991`)**: Any controlled two-qubit unitary
`[V]^c_{t₁, t₂}` (`V ∈ U(4)`) over three qubits can be implemented up to global phase using
`15` arbitrary Bloch-sphere rotation gates `R_v`, together with `10` CNOT gates in all-to-all
connectivity or `13` CNOT gates in LNN connectivity. -/
theorem thm_csu4_rv {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂) (h₁₂ : t₁ ≠ t₂)
    (V : Cslib.Quantum.Gate 2) :
    (∃ C : Cslib.Quantum.Circuit 3,
      (∀ g ∈ C, IsBlochRotGate g ∨ IsCNOTGate g) ∧
      gateCount IsBlochRotGate C = 15 ∧ cnotCount C = 10 ∧
      ImplementedUpToPhase C (ctrl2 c t₁ t₂ h₁ h₂ h₁₂ V)) ∧
    (∃ C : Cslib.Quantum.Circuit 3,
      (∀ g ∈ C, IsBlochRotGate g ∨ IsCNOTGate g) ∧
      IsLNN C ∧ gateCount IsBlochRotGate C = 15 ∧ cnotCount C = 13 ∧
      ImplementedUpToPhase C (ctrl2 c t₁ t₂ h₁ h₂ h₁₂ V)) := by
  constructor
  · obtain ⟨C, hmem, _, hrv, hcnot, himp⟩ := thm_csu4_rv_aux h₁ h₂ h₁₂ V false
    exact ⟨C, hmem, hrv, hcnot, himp⟩
  · obtain ⟨C, hmem, hlnn, hrv, hcnot, himp⟩ := thm_csu4_rv_aux h₁ h₂ h₁₂ V true
    exact ⟨C, hmem, hlnn rfl, hrv, hcnot, himp⟩

/-! ### Theorem 4 (`thm:csu4_rpi`, `main.tex:992-1015`) -/

private lemma isPiRotGate_mkGate1 {n : ℕ} (t : Fin n) {v : Fin 3 → ℝ} (hv : IsUnitVec v) :
    IsPiRotGate (mkGate1 t (piRotGate hv)) :=
  ⟨rfl, v, hv, rfl⟩

private lemma isPiRotGate_mkGate1_not {n : ℕ} (t : Fin n) :
    IsPiRotGate (mkGate1 t Cslib.Quantum.Gate.not) :=
  ⟨rfl, eX, isUnitVec_eX, piRotGate_eX_eq_not.symm⟩

private lemma not_isPiRotGate_mkCNOT {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    ¬ IsPiRotGate (mkCNOT a b hab) := by
  rintro ⟨h, _⟩; exact Nat.one_ne_zero (Nat.succ.inj h)

private lemma thm_csu4_rpi_aux {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂) (h₁₂ : t₁ ≠ t₂)
    (V : Cslib.Quantum.Gate 2) (wantLNN : Bool) :
    ∃ C : Cslib.Quantum.Circuit 3,
      (∀ g ∈ C, IsPiRotGate g ∨ IsCNOTGate g) ∧
      (wantLNN = true → IsLNN C) ∧
      gateCount IsPiRotGate C = 20 ∧
      cnotCount C = (if wantLNN then 13 else 10) ∧
      ImplementedUpToPhase C (ctrl2 c t₁ t₂ h₁ h₂ h₁₂ V) := by
  obtain ⟨S⟩ := exists_cu4Skeleton h₁ h₂ h₁₂ V wantLNN
  let hM6 := (midpointAxes_nonempty S.hv₆ isUnitVec_eX).choose_spec
  let hM7 := (midpointAxes_nonempty S.hv₇ isUnitVec_eX).choose_spec
  let W₆ : Cslib.Quantum.Gate 1 := piRotGate hM6.1
  let W₇ : Cslib.Quantum.Gate 1 := piRotGate hM7.1
  have h6' : ctrl1 S.wCtrl S.w1 S.hCtrl1 (piRotGate S.hv₆) =
      place1 S.w1 W₆ * cnotAt S.wCtrl S.w1 S.hCtrl1 * place1 S.w1 W₆⁻¹ := by
    have hinv : W₆⁻¹ = W₆ := inv_eq_of_mul_eq_one_left (piRotGate_mul_self hM6.1)
    rw [hinv]
    exact ctrl1_piRot_eq_midpoint_conj S.wCtrl S.w1 S.hCtrl1 S.hv₆
  have h7' : ctrl1 S.wCtrl S.w2 S.hCtrl2 (piRotGate S.hv₇) =
      place1 S.w2 W₇ * cnotAt S.wCtrl S.w2 S.hCtrl2 * place1 S.w2 W₇⁻¹ := by
    have hinv : W₇⁻¹ = W₇ := inv_eq_of_mul_eq_one_left (piRotGate_mul_self hM7.1)
    rw [hinv]
    exact ctrl1_piRot_eq_midpoint_conj S.wCtrl S.w2 S.hCtrl2 S.hv₇
  -- Absorb `X` into adjacent `R_z` and `R_y` rotations, and split `R_z(ϕ)` and the four `R` gates!
  obtain ⟨uϕ, huϕ, hϕ_eq⟩ := rotZGate_eq_not_mul_piRot S.ϕ
  obtain ⟨uIn1, huIn1, hIn1_eq⟩ := not_mul_rotZGate (-S.α₁)
  obtain ⟨uIn2, huIn2, hIn2_eq⟩ := not_mul_rotZGate (-S.α₂)
  obtain ⟨uB3, huB3, hB3_eq⟩ := not_mul_rotYGate (-S.β₃)
  obtain ⟨uB4, huB4, hB4_eq⟩ := not_mul_rotZGate (Real.pi / 2 - S.α₄)
  obtain ⟨uA3, huA3, hA3_eq⟩ := rotYGate_mul_not (Real.pi / 2 + S.β₃)
  obtain ⟨uA4, huA4, hA4_eq⟩ := rotZGate_mul_not S.α₄
  obtain ⟨uB5, huB5, hB5_eq⟩ := not_mul_rotYGate (-S.β₅ - Real.pi / 2)
  obtain ⟨uA5, huA5, hA5_eq⟩ := rotYGate_mul_not S.β₅
  obtain ⟨δ₁, u11, u12, hu11, hu12, hR1⟩ := exists_two_piRot_gate1 (S.R₁ * Cslib.Quantum.Gate.not)
  obtain ⟨δ₂, u21, u22, hu21, hu22, hR2⟩ := exists_two_piRot_gate1 (S.R₂ * Cslib.Quantum.Gate.not)
  obtain ⟨δ₃, u31, u32, hu31, hu32, hR3⟩ := exists_two_piRot_gate1 (W₆⁻¹ * S.gU₁⁻¹)
  obtain ⟨δ₄, u41, u42, hu41, hu42, hR4⟩ := exists_two_piRot_gate1 (W₇⁻¹ * S.gU₂⁻¹)
  let C : Cslib.Quantum.Circuit 3 :=
    [mkGate1 S.wIn2 (piRotGate huIn2), mkGate1 S.wIn1 (piRotGate huIn1),
     mkGate1 S.wInC (piRotGate huϕ), mkGate1 S.wInC Cslib.Quantum.Gate.not] ++
    S.p1.map CnotEdge.toPlacedGate ++
    [mkGate1 S.w2 (piRotGate hu21), mkGate1 S.w2 (piRotGate hu22),
     mkGate1 S.w1 (piRotGate hu11), mkGate1 S.w1 (piRotGate hu12),
     mkCNOT S.w1 S.w2 S.h12,
     mkGate1 S.w2 (piRotGate huB4), mkGate1 S.w1 (piRotGate huB3)] ++
    S.p2.map CnotEdge.toPlacedGate ++
    [mkGate1 S.w2 (piRotGate huA4), mkGate1 S.w1 (piRotGate huA3),
     mkCNOT S.w2 S.w1 S.h12.symm,
     mkGate1 S.w1 (piRotGate huB5), mkCNOT S.wCtrl S.w1 S.hCtrl1, mkGate1 S.w1 (piRotGate huA5),
     mkCNOT S.w1 S.w2 S.h12,
     mkGate1 S.w2 (piRotGate hu41), mkGate1 S.w2 (piRotGate hu42),
     mkGate1 S.w1 (piRotGate hu31), mkGate1 S.w1 (piRotGate hu32)] ++
    S.p3.map CnotEdge.toPlacedGate ++
    [mkGate1 S.wOut2 W₇, mkGate1 S.wOut1 W₆]
  have hgc_pi_cx (L : List CnotEdge) :
      gateCount IsPiRotGate (L.map CnotEdge.toPlacedGate) = 0 := by
    induction L with
    | nil => rfl
    | cons e L ih =>
      simp [List.map_cons, gateCount_cons, CnotEdge.toPlacedGate_eq_mkCNOT,
        not_isPiRotGate_mkCNOT, ih]
  refine ⟨C, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with ((((((h | h) | h) | h) | h) | h) | h)
    · rcases h with rfl | rfl | rfl | rfl
      · exact Or.inl (isPiRotGate_mkGate1 _ huIn2)
      · exact Or.inl (isPiRotGate_mkGate1 _ huIn1)
      · exact Or.inl (isPiRotGate_mkGate1 _ huϕ)
      · exact Or.inl (isPiRotGate_mkGate1_not _)
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp h
      exact Or.inr (isCNOTGate_mkCNOT e.ctrl e.tgt e.ne)
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (isPiRotGate_mkGate1 _ hu21)
      · exact Or.inl (isPiRotGate_mkGate1 _ hu22)
      · exact Or.inl (isPiRotGate_mkGate1 _ hu11)
      · exact Or.inl (isPiRotGate_mkGate1 _ hu12)
      · exact Or.inr (isCNOTGate_mkCNOT _ _ _)
      · exact Or.inl (isPiRotGate_mkGate1 _ huB4)
      · exact Or.inl (isPiRotGate_mkGate1 _ huB3)
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp h
      exact Or.inr (isCNOTGate_mkCNOT e.ctrl e.tgt e.ne)
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (isPiRotGate_mkGate1 _ huA4)
      · exact Or.inl (isPiRotGate_mkGate1 _ huA3)
      · exact Or.inr (isCNOTGate_mkCNOT _ _ _)
      · exact Or.inl (isPiRotGate_mkGate1 _ huB5)
      · exact Or.inr (isCNOTGate_mkCNOT _ _ _)
      · exact Or.inl (isPiRotGate_mkGate1 _ huA5)
      · exact Or.inr (isCNOTGate_mkCNOT _ _ _)
      · exact Or.inl (isPiRotGate_mkGate1 _ hu41)
      · exact Or.inl (isPiRotGate_mkGate1 _ hu42)
      · exact Or.inl (isPiRotGate_mkGate1 _ hu31)
      · exact Or.inl (isPiRotGate_mkGate1 _ hu32)
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp h
      exact Or.inr (isCNOTGate_mkCNOT e.ctrl e.tgt e.ne)
    · rcases h with rfl | rfl
      · exact Or.inl (isPiRotGate_mkGate1 _ hM7.1)
      · exact Or.inl (isPiRotGate_mkGate1 _ hM6.1)
  · intro hlnn g hg
    simp only [C, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with ((((((h | h) | h) | h) | h) | h) | h)
    · rcases h with rfl | rfl | rfl | rfl <;> exact Or.inl rfl
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact Or.inr ⟨rfl, S.hlnn_p1 hlnn e he⟩
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, S.hlnn_12 hlnn⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact Or.inr ⟨rfl, S.hlnn_p2 hlnn e he⟩
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, isAdj_symm (S.hlnn_12 hlnn)⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, S.hlnn_ctrl1 hlnn⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, S.hlnn_12 hlnn⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact Or.inr ⟨rfl, S.hlnn_p3 hlnn e he⟩
    · rcases h with rfl | rfl <;> exact Or.inl rfl
  · simp only [C, gateCount_append, hgc_pi_cx, gateCount_cons, gateCount_nil, W₆, W₇,
      isPiRotGate_mkGate1, isPiRotGate_mkGate1_not, not_isPiRotGate_mkCNOT, ↓reduceIte]
  · simp only [C, cnotCount_append, cnotCount_map_cnotEdge]
    simp only [cnotCount_cons, cnotCount_nil, isCNOTGate_mkCNOT,
      not_isCNOTGate_mkGate1, ↓reduceIte]
    linarith [S.hlen]
  · refine ⟨-(S.γ + δ₁ + δ₂ + δ₃ + δ₄), ?_⟩
    have hV := S.heq W₆ W₇ h6' h7'
    -- Rewrite the three `X`-conjugated blocks inside `S.heq`!
    have hXblock1 :
        place1 S.w1 S.R₁ * place1 S.w2 S.R₂ * cnotListMatrix S.p1 *
          place1 S.wInC (rotZGate S.ϕ) * place1 S.wIn1 (rotZGate (-S.α₁)) *
          place1 S.wIn2 (rotZGate (-S.α₂)) =
        place1 S.w1 (S.R₁ * Cslib.Quantum.Gate.not) *
          place1 S.w2 (S.R₂ * Cslib.Quantum.Gate.not) * cnotListMatrix S.p1 *
          place1 S.wInC (Cslib.Quantum.Gate.not * piRotGate huϕ) *
          place1 S.wIn1 (piRotGate huIn1) * place1 S.wIn2 (piRotGate huIn2) := by
      rw [hϕ_eq, ← hIn1_eq, ← hIn2_eq]
      have hcomm1 :
          place1 S.w2 S.R₂ * place1 S.w1 Cslib.Quantum.Gate.not =
            place1 S.w1 Cslib.Quantum.Gate.not * place1 S.w2 S.R₂ :=
        place1_comm S.h12.symm _ _
      have hcommInC1 :
          place1 S.wIn1 Cslib.Quantum.Gate.not *
              place1 S.wInC (Cslib.Quantum.Gate.not * piRotGate huϕ) =
            place1 S.wInC (Cslib.Quantum.Gate.not * piRotGate huϕ) *
              place1 S.wIn1 Cslib.Quantum.Gate.not :=
        place1_comm S.hInC1.symm _ _
      have hcommInC2 :
          place1 S.wIn2 Cslib.Quantum.Gate.not *
              place1 S.wInC (Cslib.Quantum.Gate.not * piRotGate huϕ) =
            place1 S.wInC (Cslib.Quantum.Gate.not * piRotGate huϕ) *
              place1 S.wIn2 Cslib.Quantum.Gate.not :=
        place1_comm S.hInC2.symm _ _
      calc place1 S.w1 S.R₁ * place1 S.w2 S.R₂ * cnotListMatrix S.p1 *
            place1 S.wInC (Cslib.Quantum.Gate.not * piRotGate huϕ) *
            place1 S.wIn1 (rotZGate (-S.α₁)) * place1 S.wIn2 (rotZGate (-S.α₂))
        _ = place1 S.w1 S.R₁ * place1 S.w2 S.R₂ *
              (place1 S.w1 Cslib.Quantum.Gate.not * place1 S.w2 Cslib.Quantum.Gate.not *
                cnotListMatrix S.p1 * place1 S.wIn1 Cslib.Quantum.Gate.not *
                place1 S.wIn2 Cslib.Quantum.Gate.not) *
              place1 S.wInC (Cslib.Quantum.Gate.not * piRotGate huϕ) *
              place1 S.wIn1 (rotZGate (-S.α₁)) * place1 S.wIn2 (rotZGate (-S.α₂)) := by
              rw [S.hx_p1]
        _ = (place1 S.w1 S.R₁ * (place1 S.w2 S.R₂ * place1 S.w1 Cslib.Quantum.Gate.not) *
              place1 S.w2 Cslib.Quantum.Gate.not) * cnotListMatrix S.p1 *
              (place1 S.wIn1 Cslib.Quantum.Gate.not *
                (place1 S.wIn2 Cslib.Quantum.Gate.not *
                  place1 S.wInC (Cslib.Quantum.Gate.not * piRotGate huϕ))) *
              place1 S.wIn1 (rotZGate (-S.α₁)) * place1 S.wIn2 (rotZGate (-S.α₂)) := by
              simp only [mul_assoc]
        _ = place1 S.w1 (S.R₁ * Cslib.Quantum.Gate.not) *
              place1 S.w2 (S.R₂ * Cslib.Quantum.Gate.not) * cnotListMatrix S.p1 *
              place1 S.wInC (Cslib.Quantum.Gate.not * piRotGate huϕ) *
              (place1 S.wIn1 Cslib.Quantum.Gate.not *
                (place1 S.wIn2 Cslib.Quantum.Gate.not * place1 S.wIn1 (rotZGate (-S.α₁)))) *
              place1 S.wIn2 (rotZGate (-S.α₂)) := by
              rw [hcomm1, hcommInC2]
              simp only [map_mul, mul_assoc]
              rw [← mul_assoc (place1 S.wIn1 Cslib.Quantum.Gate.not)
                (place1 S.wInC Cslib.Quantum.Gate.not),
                ← mul_assoc (place1 S.wIn1 Cslib.Quantum.Gate.not *
                  place1 S.wInC Cslib.Quantum.Gate.not),
                show place1 S.wIn1 Cslib.Quantum.Gate.not * place1 S.wInC Cslib.Quantum.Gate.not *
                  place1 S.wInC (piRotGate huϕ) =
                  place1 S.wInC Cslib.Quantum.Gate.not * place1 S.wInC (piRotGate huϕ) *
                    place1 S.wIn1 Cslib.Quantum.Gate.not by
                  simpa only [map_mul, mul_assoc] using hcommInC1]
              simp only [mul_assoc]
        _ = _ := by
              rw [place1_comm S.hIn12.symm Cslib.Quantum.Gate.not (rotZGate (-S.α₁))]
              simp only [map_mul, mul_assoc]
    have hXblock2 :
        place1 S.w1 (rotYGate (Real.pi / 2 + S.β₃)) * place1 S.w2 (rotZGate S.α₄) *
          cnotListMatrix S.p2 *
          place1 S.w1 (rotYGate (-S.β₃)) * place1 S.w2 (rotZGate (Real.pi / 2 - S.α₄)) =
        place1 S.w1 (piRotGate huA3) * place1 S.w2 (piRotGate huA4) *
          cnotListMatrix S.p2 *
          place1 S.w1 (piRotGate huB3) * place1 S.w2 (piRotGate huB4) := by
      rw [← hA3_eq, ← hA4_eq, ← hB3_eq, ← hB4_eq]
      calc place1 S.w1 (rotYGate (Real.pi / 2 + S.β₃)) * place1 S.w2 (rotZGate S.α₄) *
            cnotListMatrix S.p2 *
            place1 S.w1 (rotYGate (-S.β₃)) * place1 S.w2 (rotZGate (Real.pi / 2 - S.α₄))
        _ = place1 S.w1 (rotYGate (Real.pi / 2 + S.β₃)) * place1 S.w2 (rotZGate S.α₄) *
              (place1 S.w1 Cslib.Quantum.Gate.not * place1 S.w2 Cslib.Quantum.Gate.not *
                cnotListMatrix S.p2 *
                place1 S.w1 Cslib.Quantum.Gate.not * place1 S.w2 Cslib.Quantum.Gate.not) *
              place1 S.w1 (rotYGate (-S.β₃)) * place1 S.w2 (rotZGate (Real.pi / 2 - S.α₄)) := by
              rw [S.hx_p2]
        _ = place1 S.w1 (rotYGate (Real.pi / 2 + S.β₃)) *
              (place1 S.w2 (rotZGate S.α₄) * place1 S.w1 Cslib.Quantum.Gate.not) *
              place1 S.w2 Cslib.Quantum.Gate.not * cnotListMatrix S.p2 *
              place1 S.w1 Cslib.Quantum.Gate.not *
              (place1 S.w2 Cslib.Quantum.Gate.not * place1 S.w1 (rotYGate (-S.β₃))) *
              place1 S.w2 (rotZGate (Real.pi / 2 - S.α₄)) := by simp only [mul_assoc]
        _ = _ := by
              rw [place1_comm S.h12.symm (rotZGate S.α₄) Cslib.Quantum.Gate.not,
                place1_comm S.h12.symm Cslib.Quantum.Gate.not (rotYGate (-S.β₃))]
              simp only [map_mul, mul_assoc]
    have hXblock3 :
        place1 S.w1 (rotYGate S.β₅) * cnotAt S.wCtrl S.w1 S.hCtrl1 *
          place1 S.w1 (rotYGate (-S.β₅ - Real.pi / 2)) =
        place1 S.w1 (piRotGate huA5) * cnotAt S.wCtrl S.w1 S.hCtrl1 *
          place1 S.w1 (piRotGate huB5) := by
      rw [← hA5_eq, ← hB5_eq]
      calc place1 S.w1 (rotYGate S.β₅) * cnotAt S.wCtrl S.w1 S.hCtrl1 *
            place1 S.w1 (rotYGate (-S.β₅ - Real.pi / 2))
        _ = place1 S.w1 (rotYGate S.β₅) *
              (place1 S.w1 Cslib.Quantum.Gate.not * cnotAt S.wCtrl S.w1 S.hCtrl1 *
                place1 S.w1 Cslib.Quantum.Gate.not) *
              place1 S.w1 (rotYGate (-S.β₅ - Real.pi / 2)) := by
              rw [place1_not_conj_cnot S.hCtrl1]
        _ = _ := by simp only [map_mul, mul_assoc]
    have hrearr :
        place1 S.wOut1 W₆ * place1 S.wOut2 W₇ * cnotListMatrix S.p3 *
          place1 S.w1 (W₆⁻¹ * S.gU₁⁻¹) * place1 S.w2 (W₇⁻¹ * S.gU₂⁻¹) *
          cnotAt S.w1 S.w2 S.h12 *
          place1 S.w1 (rotYGate S.β₅) * cnotAt S.wCtrl S.w1 S.hCtrl1 *
          place1 S.w1 (rotYGate (-S.β₅ - Real.pi / 2)) *
          cnotAt S.w2 S.w1 S.h12.symm *
          place1 S.w1 (rotYGate (Real.pi / 2 + S.β₃)) * place1 S.w2 (rotZGate S.α₄) *
          cnotListMatrix S.p2 *
          place1 S.w1 (rotYGate (-S.β₃)) * place1 S.w2 (rotZGate (Real.pi / 2 - S.α₄)) *
          cnotAt S.w1 S.w2 S.h12 *
          place1 S.w1 S.R₁ * place1 S.w2 S.R₂ *
          cnotListMatrix S.p1 *
          place1 S.wInC (rotZGate S.ϕ) * place1 S.wIn1 (rotZGate (-S.α₁)) *
          place1 S.wIn2 (rotZGate (-S.α₂)) =
        place1 S.wOut1 W₆ * place1 S.wOut2 W₇ * cnotListMatrix S.p3 *
          place1 S.w1 (W₆⁻¹ * S.gU₁⁻¹) * place1 S.w2 (W₇⁻¹ * S.gU₂⁻¹) *
          cnotAt S.w1 S.w2 S.h12 *
          place1 S.w1 (piRotGate huA5) * cnotAt S.wCtrl S.w1 S.hCtrl1 *
          place1 S.w1 (piRotGate huB5) *
          cnotAt S.w2 S.w1 S.h12.symm *
          place1 S.w1 (piRotGate huA3) * place1 S.w2 (piRotGate huA4) *
          cnotListMatrix S.p2 *
          place1 S.w1 (piRotGate huB3) * place1 S.w2 (piRotGate huB4) *
          cnotAt S.w1 S.w2 S.h12 *
          place1 S.w1 (S.R₁ * Cslib.Quantum.Gate.not) *
          place1 S.w2 (S.R₂ * Cslib.Quantum.Gate.not) *
          cnotListMatrix S.p1 *
          place1 S.wInC (Cslib.Quantum.Gate.not * piRotGate huϕ) *
          place1 S.wIn1 (piRotGate huIn1) * place1 S.wIn2 (piRotGate huIn2) := by
      calc _ = place1 S.wOut1 W₆ * place1 S.wOut2 W₇ * cnotListMatrix S.p3 *
            place1 S.w1 (W₆⁻¹ * S.gU₁⁻¹) * place1 S.w2 (W₇⁻¹ * S.gU₂⁻¹) *
            cnotAt S.w1 S.w2 S.h12 *
            (place1 S.w1 (rotYGate S.β₅) * cnotAt S.wCtrl S.w1 S.hCtrl1 *
              place1 S.w1 (rotYGate (-S.β₅ - Real.pi / 2))) *
            cnotAt S.w2 S.w1 S.h12.symm *
            (place1 S.w1 (rotYGate (Real.pi / 2 + S.β₃)) * place1 S.w2 (rotZGate S.α₄) *
              cnotListMatrix S.p2 *
              place1 S.w1 (rotYGate (-S.β₃)) * place1 S.w2 (rotZGate (Real.pi / 2 - S.α₄))) *
            cnotAt S.w1 S.w2 S.h12 *
            (place1 S.w1 S.R₁ * place1 S.w2 S.R₂ * cnotListMatrix S.p1 *
              place1 S.wInC (rotZGate S.ϕ) * place1 S.wIn1 (rotZGate (-S.α₁)) *
              place1 S.wIn2 (rotZGate (-S.α₂))) := by simp only [mul_assoc]
        _ = _ := by rw [hXblock1, hXblock2, hXblock3]; simp only [mul_assoc]
    rw [hrearr, hR1, hR2, hR3, hR4] at hV
    simp only [Submonoid.coe_mul, place1_phaseMul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      ← Complex.exp_add] at hV
    have hph :
        Complex.I * (-(S.γ + δ₁ + δ₂ + δ₃ + δ₄) : ℝ) +
          (Complex.I * (S.γ : ℂ) +
            (Complex.I * (δ₂ : ℂ) + (Complex.I * (δ₁ : ℂ) +
              (Complex.I * (δ₄ : ℂ) + Complex.I * (δ₃ : ℂ))))) = 0 := by
      push_cast; ring
    have hmat_eq :
        C.matrix =
          place1 S.wOut1 W₆ * place1 S.wOut2 W₇ * cnotListMatrix S.p3 *
            place1 S.w1 (piRotGate hu32 * piRotGate hu31) *
            place1 S.w2 (piRotGate hu42 * piRotGate hu41) *
            cnotAt S.w1 S.w2 S.h12 *
            place1 S.w1 (piRotGate huA5) * cnotAt S.wCtrl S.w1 S.hCtrl1 *
            place1 S.w1 (piRotGate huB5) *
            cnotAt S.w2 S.w1 S.h12.symm *
            place1 S.w1 (piRotGate huA3) * place1 S.w2 (piRotGate huA4) *
            cnotListMatrix S.p2 *
            place1 S.w1 (piRotGate huB3) * place1 S.w2 (piRotGate huB4) *
            cnotAt S.w1 S.w2 S.h12 *
            place1 S.w1 (piRotGate hu12 * piRotGate hu11) *
            place1 S.w2 (piRotGate hu22 * piRotGate hu21) *
            cnotListMatrix S.p1 *
            place1 S.wInC (Cslib.Quantum.Gate.not * piRotGate huϕ) *
            place1 S.wIn1 (piRotGate huIn1) * place1 S.wIn2 (piRotGate huIn2) := by
      simp only [C, circuit_matrix_append, cnotListMatrix_eq_circuit_matrix,
        Cslib.Quantum.Circuit.matrix_cons, Cslib.Quantum.Circuit.matrix_nil, one_mul,
        mkGate1_matrix, mkCNOT_matrix, map_mul, mul_assoc]
    rw [hV, smul_smul, ← Complex.exp_add, hph, Complex.exp_zero, one_smul]
    simpa only [Submonoid.coe_mul] using congrArg Subtype.val hmat_eq

/-- **Theorem 4 (`thm:csu4_rpi`, `main.tex:1012-1014`)**: Any controlled two-qubit unitary
`[V]^c_{t₁, t₂}` (`V ∈ U(4)`) over three qubits can be implemented up to global phase using
`20` `π`-rotation gates `Π(v)`, together with `10` CNOT gates in all-to-all connectivity or
`13` CNOT gates in LNN connectivity. -/
theorem thm_csu4_rpi {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂) (h₁₂ : t₁ ≠ t₂)
    (V : Cslib.Quantum.Gate 2) :
    (∃ C : Cslib.Quantum.Circuit 3,
      (∀ g ∈ C, IsPiRotGate g ∨ IsCNOTGate g) ∧
      gateCount IsPiRotGate C = 20 ∧ cnotCount C = 10 ∧
      ImplementedUpToPhase C (ctrl2 c t₁ t₂ h₁ h₂ h₁₂ V)) ∧
    (∃ C : Cslib.Quantum.Circuit 3,
      (∀ g ∈ C, IsPiRotGate g ∨ IsCNOTGate g) ∧
      IsLNN C ∧ gateCount IsPiRotGate C = 20 ∧ cnotCount C = 13 ∧
      ImplementedUpToPhase C (ctrl2 c t₁ t₂ h₁ h₂ h₁₂ V)) := by
  constructor
  · obtain ⟨C, hmem, _, hpi, hcnot, himp⟩ := thm_csu4_rpi_aux h₁ h₂ h₁₂ V false
    exact ⟨C, hmem, hpi, hcnot, himp⟩
  · obtain ⟨C, hmem, hlnn, hpi, hcnot, himp⟩ := thm_csu4_rpi_aux h₁ h₂ h₁₂ V true
    exact ⟨C, hmem, hlnn rfl, hpi, hcnot, himp⟩

/-! ### Non-degenerate intended-domain joint non-vacuity witnesses -/

/-- The non-axis diagonal Bloch unit vector `(1/√3, 1/√3, 1/√3)`. -/
@[expose] noncomputable def diagUnitVec : Fin 3 → ℝ :=
  ![(Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹]

lemma isUnitVec_diagUnitVec : IsUnitVec diagUnitVec := by
  rw [isUnitVec_iff_sq]
  simp only [diagUnitVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hsq : ((Real.sqrt 3)⁻¹) ^ 2 = 1 / 3 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  linarith

/-- Concrete non-axis witness for Theorem 1 (`thm_1CNOT_iff`): `e^{iπ/3} Π(1/√3, 1/√3, 1/√3)`
is strictly non-identity and its controlled gate is implementable with one CNOT. -/
theorem witness_thm_1CNOT_iff_nonaxis :
    let U : Cslib.Quantum.Gate 1 :=
      phaseMulGate (Real.pi / 3) (piRotGate isUnitVec_diagUnitVec)
    U ≠ 1 ∧ ImplementedWithOneCNOT (ctrl1 (0 : Fin 2) 1 (by decide) U) := by
  refine ⟨?_,
    (thm_1CNOT_iff (by decide) _).mpr ⟨diagUnitVec, isUnitVec_diagUnitVec, Real.pi / 3, rfl⟩⟩
  intro h1
  have h01 := congrFun (congrFun (congrArg Subtype.val h1) (fun _ => false)) (fun _ => true)
  change Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) *
      (piRotGate isUnitVec_diagUnitVec).val (fun _ => false) (fun _ => true) =
    (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => false) (fun _ => true) at h01
  rw [piRotGate_val_apply, Matrix.one_apply_ne (by decide)] at h01
  have hne_exp : Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hentry : piRot diagUnitVec (fin1BoolEquivFin2 (fun _ => false))
      (fin1BoolEquivFin2 (fun _ => true)) = 0 := (mul_eq_zero.mp h01).resolve_left hne_exp
  have hre := congrArg Complex.re hentry
  simp [fin1BoolEquivFin2_false, fin1BoolEquivFin2_true, piRot_apply, diagUnitVec] at hre

/-- Concrete non-axis witness for Lemma 12 (`lem_Cpi_dec_yz`) on a 3-qubit doubly-controlled
`π`-rotation about `(1/√3, 1/√3, 1/√3)`. -/
theorem witness_lem_Cpi_dec_yz_nonaxis :
    ∃ φ ψ : ℝ,
      multiCtrl ({(0 : Fin 3), 1} : Finset (Fin 3)) 2 (by decide)
          (piRotGate isUnitVec_diagUnitVec) =
        place1 (2 : Fin 3) (rotZGate φ) * place1 (2 : Fin 3) (rotYGate ψ) *
          multiCtrl ({(0 : Fin 3), 1} : Finset (Fin 3)) 2 (by decide) Cslib.Quantum.Gate.not *
          place1 (2 : Fin 3) (rotYGate (-ψ)) * place1 (2 : Fin 3) (rotZGate (-φ)) :=
  lem_Cpi_dec_yz ({(0 : Fin 3), 1} : Finset (Fin 3)) 2 (by decide) isUnitVec_diagUnitVec

/-- Concrete witness for Lemma 13 (`lem_Cpi_zz_yy`) rotating `x̂` to `ŷ` about `ẑ` by `π/2`. -/
theorem witness_lem_Cpi_zz_yy :
    multiCtrl ({(0 : Fin 3), 1} : Finset (Fin 3)) 2 (by decide) (piRotGate isUnitVec_eY) =
      place1 (2 : Fin 3) (blochRotGate isUnitVec_eZ (Real.pi / 2)) *
        multiCtrl ({(0 : Fin 3), 1} : Finset (Fin 3)) 2 (by decide) (piRotGate isUnitVec_eX) *
        place1 (2 : Fin 3) (blochRotGate isUnitVec_eZ (-(Real.pi / 2))) := by
  have hrot : eY = Matrix.rodrigues eZ (Real.pi / 2) *ᵥ eX := by
    rw [Matrix.rodrigues_mulVec_of_unit isUnitVec_eZ]
    ext i; fin_cases i <;>
      simp [eX_zero, eX_one, eX_two, eY_zero, eY_one, eY_two, eZ_zero, eZ_one, eZ_two,
        crossProduct, dotProduct, Fin.sum_univ_three]
  exact lem_Cpi_zz_yy ({(0 : Fin 3), 1} : Finset (Fin 3)) 2 (by decide)
    isUnitVec_eZ isUnitVec_eX isUnitVec_eY
    (by simp [eX_zero, eX_one, eX_two, eZ_zero, eZ_one, eZ_two, dotProduct, Fin.sum_univ_three])
    (Real.pi / 2) hrot

/-- Concrete non-degenerate entangling witness (`V = CNOT ≠ 1`) instantiating Lemmas 9–11 and
Theorems 2–4 across both boundary (`c = 0`) and central (`c = 1`) control-qubit positions. -/
theorem witness_controlled_cnot_decomp :
    Cslib.Quantum.Gate.cnot ≠ (1 : Cslib.Quantum.Gate 2) ∧
    (∃ C : Cslib.Quantum.Circuit 3, UsesOnlySingleQubitAndCNOT C ∧ cnotCount C = 10 ∧
      C.matrix = ctrl2 (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)
        Cslib.Quantum.Gate.cnot) ∧
    (∃ C : Cslib.Quantum.Circuit 3, UsesOnlySingleQubitAndCNOT C ∧ IsLNN C ∧ cnotCount C = 13 ∧
      C.matrix = ctrl2 (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)
        Cslib.Quantum.Gate.cnot) ∧
    (∃ C : Cslib.Quantum.Circuit 3, UsesOnlySingleQubitAndCNOT C ∧ IsLNN C ∧ cnotCount C = 13 ∧
      C.matrix = ctrl2 (1 : Fin 3) 0 2 (by decide) (by decide) (by decide)
        Cslib.Quantum.Gate.cnot) ∧
    (∃ C : Cslib.Quantum.Circuit 3, (∀ g ∈ C, IsPiRotGate g ∨ IsCNOTGate g) ∧ IsLNN C ∧
      gateCount IsPiRotGate C = 20 ∧ cnotCount C = 13 ∧
      ImplementedUpToPhase C
        (ctrl2 (1 : Fin 3) 0 2 (by decide) (by decide) (by decide) Cslib.Quantum.Gate.cnot)) := by
  have hcnot_ne : Cslib.Quantum.Gate.cnot ≠ (1 : Cslib.Quantum.Gate 2) := by
    intro h
    have h10 := congrFun (congrFun (congrArg Subtype.val h) ![true, false]) ![true, true]
    rw [Cslib.Quantum.Gate.cnot_apply] at h10
    change (if ![true, false] = Function.update ![true, true] 1
        (![true, true] 1 ^^ ![true, true] 0) then (1 : ℂ) else 0) =
      (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) ![true, false] ![true, true] at h10
    have hneq : (![true, false] : Fin 2 → Bool) ≠ ![true, true] := by
      intro heq; have := congrFun heq 1; simp at this
    rw [Matrix.one_apply_ne hneq] at h10
    have heq : (![true, false] : Fin 2 → Bool) =
        Function.update ![true, true] 1 (![true, true] 1 ^^ ![true, true] 0) := by
      funext i; fin_cases i <;> rfl
    rw [ite_eq_left_iff.mpr fun h => (h heq).elim] at h10
    exact one_ne_zero h10
  exact ⟨hcnot_ne,
    lem_CU4_a2a_lem (by decide) (by decide) (by decide) Cslib.Quantum.Gate.cnot,
    lem_CU4_LNN_top (by decide) (by decide) (by decide) (Or.inl rfl) Cslib.Quantum.Gate.cnot,
    lem_CU4_LNN_mid (by decide) (by decide) (by decide) rfl Cslib.Quantum.Gate.cnot,
    (thm_csu4_rpi (by decide) (by decide) (by decide) Cslib.Quantum.Gate.cnot).2⟩

end Papers.arxiv_2402_12356
