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

public import Papers.arxiv_2402_12356.OneCNOT
public import Papers.arxiv_2402_12356.CartanSU4
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Controlled-`U(4)` Circuits via Controlled `π`-Rotations (Section 3.1)

This module formalizes Section 3.1 (`sec:Controlled_U4` / `ssec:implementations`,
`main.tex:731-923`) of Ben Zindorf and Sougato Bose, *All You Need is pi: Quantum Computing with
Hermitian Gates* (`arXiv:2402.12356`):

## Main definitions

* `Papers.arxiv_2402_12356.su4OursGate`: the controlled-`Π`-structured `SU(4)` circuit
  `qc:su4_ours` (`main.tex:737-741`).
* `Papers.arxiv_2402_12356.cu4A2AOperator`: the 3-qubit controlled-`U(4)` operator
  `qc:CU4_a2a` (`main.tex:808-813`).

## Main results

* `Papers.arxiv_2402_12356.lem_SU4_pi_rot`: Lemma 7 (`lem:SU4_pi_rot`) — every `V ∈ U(4)` is
  implemented up to global phase by `su4OursGate` with `v₁, v₂, v₄` in the `xy`-plane and
  `v₃, v₅` in the `xz`-plane.
* `Papers.arxiv_2402_12356.lem_is_SU4`: Lemma 8 (`lem:is_SU4`) — `su4OursGate` lies in `SU(4)`.
* `Papers.arxiv_2402_12356.lem_CU4_a2a_lem`: Lemma 9 (`lem:CU4_a2a_lem`) — any controlled
  `V ∈ U(4)` is implemented exactly using `10` CNOTs in all-to-all connectivity.

The LNN extensions (Lemmas 10–11, `lem_CU4_LNN_top` and `lem_CU4_LNN_mid`) live in
`Papers.arxiv_2402_12356.ControlledU4LNN`.

## References

* B. Zindorf and S. Bose, *All You Need is pi: Quantum Computing with Hermitian Gates*,
  arXiv:2402.12356 (Quantum **9** (2025), 1925, DOI: 10.22331/q-2025-12-02-1925).
-/

public section

open Matrix Complex Real
open scoped Matrix

namespace Papers.arxiv_2402_12356

/-! ### Circuit `qc:su4_ours` and Lemmas 7–8 (`main.tex:737-797`) -/

/-- The controlled-`Π`-structured two-qubit circuit `qc:su4_ours` (`main.tex:737-741`):
`[Π(v₆)]_0 [Π(v₇)]_1 [U₁†]_0 [U₂†]_1 [X]^0_1 [Π(v₅)]_0 [Z]^1_0 [Π(v₃)]_0 [Π(v₄)]_1 [iY]^0_1
  [U₁]_0 [U₂]_1 [Π(v₁)]_0 [Π(v₂)]_1`. -/
@[expose] noncomputable def su4OursGate
    (U₁ U₂ : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    {v₁ v₂ v₃ v₄ v₅ v₆ v₇ : Fin 3 → ℝ}
    (hv₁ : IsUnitVec v₁) (hv₂ : IsUnitVec v₂) (hv₃ : IsUnitVec v₃) (hv₄ : IsUnitVec v₄)
    (hv₅ : IsUnitVec v₅) (hv₆ : IsUnitVec v₆) (hv₇ : IsUnitVec v₇) :
    Cslib.Quantum.Gate 2 :=
  let gU₁ : Cslib.Quantum.Gate 1 := gate1OfUnitary ⟨U₁.1, U₁.2.1⟩
  let gU₂ : Cslib.Quantum.Gate 1 := gate1OfUnitary ⟨U₂.1, U₂.2.1⟩
  let gIY : Cslib.Quantum.Gate 1 := phaseMulGate (Real.pi / 2) (piRotGate isUnitVec_eY)
  place1 (0 : Fin 2) (piRotGate hv₆) * place1 (1 : Fin 2) (piRotGate hv₇) *
    place1 (0 : Fin 2) gU₁⁻¹ * place1 (1 : Fin 2) gU₂⁻¹ *
    cnotAt (0 : Fin 2) 1 (by decide) *
    place1 (0 : Fin 2) (piRotGate hv₅) *
    ctrl1 (1 : Fin 2) 0 (by decide) (piRotGate isUnitVec_eZ) *
    place1 (0 : Fin 2) (piRotGate hv₃) * place1 (1 : Fin 2) (piRotGate hv₄) *
    ctrl1 (0 : Fin 2) 1 (by decide) gIY *
    place1 (0 : Fin 2) gU₁ * place1 (1 : Fin 2) gU₂ *
    place1 (0 : Fin 2) (piRotGate hv₁) * place1 (1 : Fin 2) (piRotGate hv₂)

/-- `Π_S := Π(v(π/2, π/4))` (midpoint of `x̂` and `ŷ`). -/
private noncomputable def gPiS : Cslib.Quantum.Gate 1 :=
  piRotGate (isUnitVec_sphVec (Real.pi / 2) (Real.pi / 4))

private lemma inv_sqrt2_eq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ) / 2 := by
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  apply mul_left_cancel₀ hne
  rw [mul_inv_cancel₀ hne]
  calc (1 : ℂ) = (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) / 2 := by
        rw [hsq]; norm_num
    _ = ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) / 2) := by ring

/-- Controlled `iY` identity (`main.tex:761-776`):
`[X]^0_1 = [Π_S]_1 · [iY]^0_1 · [Π_S]_1 · [S†]_0`. -/
private lemma cnot01_eq_ctrl_iY :
    cnotAt (0 : Fin 2) 1 (by decide) =
      place1 (1 : Fin 2) gPiS *
        ctrl1 (0 : Fin 2) 1 (by decide) (phaseMulGate (Real.pi / 2) (piRotGate isUnitVec_eY)) *
        place1 (1 : Fin 2) gPiS *
        place1 (0 : Fin 2) (phaseGateU (-(Real.pi / 2))) := by
  have h1 : gPiS * phaseMulGate (Real.pi / 2) (piRotGate isUnitVec_eY) * gPiS =
      phaseMulGate (Real.pi / 2) Cslib.Quantum.Gate.not := by
    rw [gPiS, ← piRotGate_eX_eq_not]
    have hL : (gate1OfUnitary.symm
        (piRotGate (isUnitVec_sphVec (Real.pi / 2) (Real.pi / 4)) *
          phaseMulGate (Real.pi / 2) (piRotGate isUnitVec_eY) *
          piRotGate (isUnitVec_sphVec (Real.pi / 2) (Real.pi / 4))) :
          Matrix (Fin 2) (Fin 2) ℂ) =
        Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • piRot eX := by
      have hphase :
          phaseMulGate (Real.pi / 2) (piRotGate isUnitVec_eY) =
            gate1OfUnitary ⟨Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • piRot eY,
              exp_I_smul_mem_unitaryGroup (Real.pi / 2) (piRot_mem_unitaryGroup isUnitVec_eY)⟩ := by
        apply Subtype.ext; ext y x
        rw [phaseMulGate_val_apply, piRotGate_val_apply, gate1OfUnitary_apply]
        rfl
      rw [hphase, piRotGate_eq_gate1, ← map_mul, ← map_mul, gate1OfUnitary.symm_apply_apply]
      have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
        rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
          ring, Complex.exp_mul_I]
        simp
      have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [Submonoid.coe_mul, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
          Fin.sum_univ_two, piRot_apply, sphVec_zero_coord, sphVec_one_coord, sphVec_two_coord,
          eX_zero, eX_one, eX_two, eY_zero, eY_one, eY_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta,
          Fin.mk_one, hexp, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_pi_div_four,
          Real.cos_pi_div_four];
         push_cast; ring_nf) <;> simp [Complex.I_sq, hsq2] <;> ring
    apply Subtype.ext; ext y x
    have hL' := congrFun (congrFun hL (fin1BoolEquivFin2 y)) (fin1BoolEquivFin2 x)
    have hsub (G : Cslib.Quantum.Gate 1) :
        G.val y x = (gate1OfUnitary.symm G : Matrix (Fin 2) (Fin 2) ℂ)
          (fin1BoolEquivFin2 y) (fin1BoolEquivFin2 x) := by
      have h := congrFun (congrFun (congrArg Subtype.val (gate1OfUnitary.apply_symm_apply G)) y) x
      simpa only [gate1OfUnitary_apply] using h.symm
    rw [hsub _, hL', phaseMulGate_val_apply, piRotGate_val_apply]
    rfl
  have hconj := place1_conj_multiCtrl ({(0 : Fin 2)} : Finset (Fin 2)) (1 : Fin 2)
    (by decide) gPiS (phaseMulGate (Real.pi / 2) (piRotGate isUnitVec_eY))
  have hinv : gPiS⁻¹ = gPiS := by
    apply inv_eq_of_mul_eq_one_left
    rw [gPiS, piRotGate_mul_self]
  rw [hinv, h1] at hconj
  have hstep :
      place1 (1 : Fin 2) gPiS *
        ctrl1 (0 : Fin 2) 1 (by decide) (phaseMulGate (Real.pi / 2) (piRotGate isUnitVec_eY)) *
        place1 (1 : Fin 2) gPiS =
      ctrl1 (0 : Fin 2) 1 (by decide) (phaseMulGate (Real.pi / 2) Cslib.Quantum.Gate.not) := hconj
  rw [hstep, ← ctrl1_not_eq_cnotAt]
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single x]
  · simp only [ctrl1_eq_multiCtrl, multiCtrl_apply, place1_apply, Finset.mem_singleton, forall_eq,
      phaseMulGate_val_apply]
    have hP (b : Bool) : (phaseGateU (-(Real.pi / 2))).val (fun _ => b) (fun _ => b) =
        if b then Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) else 1 := by
      rw [phaseGateU_val_apply]
      cases b <;> simp [fin1BoolEquivFin2_false, fin1BoolEquivFin2_true, phaseGate_apply]
    have hphase_cancel :
        Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have h0 : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) +
          Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero]
    have htriv : (∀ j : Fin 2, j ≠ 0 → True) := fun _ _ => trivial
    rw [hP, ite_eq_left_iff.mpr fun h => (h htriv).elim]
    cases hx0 : x 0
    · simp
    · simp only [↓reduceIte]
      by_cases h1' : ∀ j : Fin 2, j ≠ 1 → y j = x j
      · simp only [eq_true h1', ↓reduceIte]
        have hmul (a b c : ℂ) (hab : a * c = 1) : b = a * b * c := by
          calc b = b * (a * c) := by rw [hab, mul_one]
            _ = a * b * c := by ring
        exact hmul _ _ _ hphase_cancel
      · simp [eq_false h1']
  · intro z _ hne
    rw [place1_apply]
    by_cases h0 : ∀ j : Fin 2, j ≠ 0 → z j = x j
    · have hzx : z 0 ≠ x 0 := fun hc =>
        hne (funext fun j => if hj : j = 0 then hj ▸ hc else h0 j hj)
      have hdiag : (phaseGateU (-(Real.pi / 2))).val (fun _ => z 0) (fun _ => x 0) = 0 := by
        rw [phaseGateU_val_apply]
        cases hz : z 0 <;> cases hx : x 0 <;>
          simp_all [fin1BoolEquivFin2_false, fin1BoolEquivFin2_true, phaseGate_apply]
      simp [eq_true h0, hdiag]
    · simp [eq_false h0]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Middle CNOT-to-CZ identity (`main.tex:761-771`):
`[X]^1_0 = [H]_0 · [Z]^1_0 · [H]_0`. -/
private lemma cnot10_eq_hadamard_cz :
    cnotAt (1 : Fin 2) 0 (by decide) =
      place1 (0 : Fin 2) Cslib.Quantum.Gate.hadamard *
        ctrl1 (1 : Fin 2) 0 (by decide) (piRotGate isUnitVec_eZ) *
        place1 (0 : Fin 2) Cslib.Quantum.Gate.hadamard := by
  have hH_inv : Cslib.Quantum.Gate.hadamard⁻¹ = Cslib.Quantum.Gate.hadamard := by
    apply inv_eq_of_mul_eq_one_left
    rw [← piRotGate_eH_eq_hadamard, piRotGate_mul_self]
  have hHZH :
      Cslib.Quantum.Gate.hadamard * piRotGate isUnitVec_eZ * Cslib.Quantum.Gate.hadamard =
        Cslib.Quantum.Gate.not := by
    rw [← piRotGate_eH_eq_hadamard, ← piRotGate_eX_eq_not, piRotGate_eq_gate1,
      piRotGate_eq_gate1, piRotGate_eq_gate1, ← map_mul, ← map_mul]
    congr 1; apply Subtype.ext
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [piRot_apply, eH_zero, eH_one, eH_two, eZ_zero, eZ_one, eZ_two,
        eX_zero, eX_one, eX_two, inv_sqrt2_eq] <;> ring_nf <;> simp [hsq2]
  have hconj := place1_conj_multiCtrl ({(1 : Fin 2)} : Finset (Fin 2)) (0 : Fin 2)
    (by decide) Cslib.Quantum.Gate.hadamard (piRotGate isUnitVec_eZ)
  rw [hH_inv, hHZH] at hconj
  rw [← ctrl1_not_eq_cnotAt]
  exact hconj.symm

/-- `R_z(θ₃) · Π_S = Π(v(π/2, π/4 + θ₃/2))` (`main.tex:786-787`). -/
private lemma rotZ_mul_gPiS (θ₃ : ℝ) :
    rotZGate θ₃ * gPiS =
      piRotGate (isUnitVec_sphVec (Real.pi / 2) (Real.pi / 4 + θ₃ / 2)) := by
  rw [rotZGate_eq_blochRotGate, blochRotGate_eq_gate1, gPiS, piRotGate_eq_gate1,
    piRotGate_eq_gate1, ← map_mul]
  congr 1; apply Subtype.ext
  ext i j
  have hcos_add := Real.cos_add (Real.pi / 4) (θ₃ / 2)
  have hsin_add := Real.sin_add (Real.pi / 4) (θ₃ / 2)
  fin_cases i <;> fin_cases j <;>
    (simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, blochRot_apply, piRot_apply,
      sphVec_zero_coord, sphVec_one_coord, sphVec_two_coord, eZ_zero, eZ_one, eZ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Real.sin_pi_div_two, Real.cos_pi_div_two,
      hcos_add, hsin_add];
     push_cast; ring_nf) <;> simp [Complex.I_sq, sub_eq_add_neg]

/-- `H · R_y(θ₁) = Π(sin(π/4 - θ₁/2), 0, cos(π/4 - θ₁/2))` (`main.tex:788`). -/
private lemma hadamard_mul_rotY (θ₁ : ℝ) :
    ∃ (hv₃ : IsUnitVec ![Real.sin (Real.pi / 4 - θ₁ / 2), 0, Real.cos (Real.pi / 4 - θ₁ / 2)]),
      Cslib.Quantum.Gate.hadamard * rotYGate θ₁ = piRotGate hv₃ := by
  have hv₃ : IsUnitVec ![Real.sin (Real.pi / 4 - θ₁ / 2), 0, Real.cos (Real.pi / 4 - θ₁ / 2)] := by
    rw [isUnitVec_iff_sq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linarith [Real.sin_sq_add_cos_sq (Real.pi / 4 - θ₁ / 2)]
  refine ⟨hv₃, ?_⟩
  rw [← piRotGate_eH_eq_hadamard, rotYGate_eq_blochRotGate, blochRotGate_eq_gate1,
    piRotGate_eq_gate1, piRotGate_eq_gate1, ← map_mul]
  congr 1; apply Subtype.ext
  have hcos_sub := Real.cos_sub (Real.pi / 4) (θ₁ / 2)
  have hsin_sub := Real.sin_sub (Real.pi / 4) (θ₁ / 2)
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four] at hcos_sub hsin_sub
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [blochRot_apply, piRot_apply, eH_zero, eH_one, eH_two, eY_zero, eY_one, eY_two,
      hcos_sub, hsin_sub, inv_sqrt2_eq] <;> ring

/-- `R_y(θ₂) · H = Π(sin(π/4 + θ₂/2), 0, cos(π/4 + θ₂/2))` (`main.tex:788`). -/
private lemma rotY_mul_hadamard (θ₂ : ℝ) :
    ∃ (hv₅ : IsUnitVec ![Real.sin (Real.pi / 4 + θ₂ / 2), 0, Real.cos (Real.pi / 4 + θ₂ / 2)]),
      rotYGate θ₂ * Cslib.Quantum.Gate.hadamard = piRotGate hv₅ := by
  have hv₅ : IsUnitVec ![Real.sin (Real.pi / 4 + θ₂ / 2), 0, Real.cos (Real.pi / 4 + θ₂ / 2)] := by
    rw [isUnitVec_iff_sq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linarith [Real.sin_sq_add_cos_sq (Real.pi / 4 + θ₂ / 2)]
  refine ⟨hv₅, ?_⟩
  rw [← piRotGate_eH_eq_hadamard, rotYGate_eq_blochRotGate, blochRotGate_eq_gate1,
    piRotGate_eq_gate1, piRotGate_eq_gate1, ← map_mul]
  congr 1; apply Subtype.ext
  have hcos_add := Real.cos_add (Real.pi / 4) (θ₂ / 2)
  have hsin_add := Real.sin_add (Real.pi / 4) (θ₂ / 2)
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four] at hcos_add hsin_add
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [blochRot_apply, piRot_apply, eH_zero, eH_one, eH_two, eY_zero, eY_one, eY_two,
      hcos_add, hsin_add, inv_sqrt2_eq] <;> ring

/-- Factor any pair `(L, R)` of `U(2)` gates as `R = e^{iψ} U Π(v₁)` and
`L = e^{i(φ - ψ)} Π(v₂) U†` with `U ∈ SU(2)` and `v₁` in the `xy`-plane (`main.tex:789`). -/
private lemma factor_pair_su2 (L R : Cslib.Quantum.Gate 1) :
    ∃ (φ ψ : ℝ) (U : Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (v₁ v₂ : Fin 3 → ℝ) (hv₁ : IsUnitVec v₁) (hv₂ : IsUnitVec v₂),
      v₁ 2 = 0 ∧
      R = phaseMulGate ψ (gate1OfUnitary ⟨U.1, U.2.1⟩ * piRotGate hv₁) ∧
      L = phaseMulGate (φ - ψ) (piRotGate hv₂ * (gate1OfUnitary ⟨U.1, U.2.1⟩)⁻¹) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := (gate1OfUnitary.symm (L * R)).1
  have hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ := (gate1OfUnitary.symm (L * R)).2
  obtain ⟨φ, θB, vB, hvB, hLR_mat⟩ := exists_phase_blochRot_of_mem_U2 hM
  obtain ⟨v₁, hv₁, hv₁z, hv₁B⟩ := exists_unit_perp_xy vB
  let v₂ : Fin 3 → ℝ := Matrix.rodrigues vB (θB / 2) *ᵥ v₁
  have hv₂ : IsUnitVec v₂ := rodrigues_mulVec_isUnitVec hvB hv₁ (θB / 2)
  have h2rpi : piRot v₂ * piRot v₁ = blochRot vB θB :=
    (lem_2_rpi hvB hv₁ (by simpa [dotProduct_comm] using hv₁B) θB).symm
  have hLR : L * R = phaseMulGate φ (piRotGate hv₂ * piRotGate hv₁) := by
    apply Subtype.ext; ext y x
    have hsub (G : Cslib.Quantum.Gate 1) :
        G.val y x = (gate1OfUnitary.symm G : Matrix (Fin 2) (Fin 2) ℂ)
          (fin1BoolEquivFin2 y) (fin1BoolEquivFin2 x) := by
      have h := congrFun (congrFun (congrArg Subtype.val (gate1OfUnitary.apply_symm_apply G)) y) x
      simpa only [gate1OfUnitary_apply] using h.symm
    rw [hsub (L * R)]
    have hij := congrFun (congrFun (hLR_mat.trans (by rw [← h2rpi])) (fin1BoolEquivFin2 y))
      (fin1BoolEquivFin2 x)
    have hR : (phaseMulGate φ (piRotGate hv₂ * piRotGate hv₁)).val y x =
        Complex.exp (Complex.I * (φ : ℂ)) * (piRot v₂ * piRot v₁)
          (fin1BoolEquivFin2 y) (fin1BoolEquivFin2 x) := by
      rw [phaseMulGate_val_apply, piRotGate_eq_gate1, piRotGate_eq_gate1, ← map_mul,
        gate1OfUnitary_apply]
      rfl
    simpa [M, hR] using hij
  let V : Cslib.Quantum.Gate 1 := R * piRotGate hv₁
  let V₂ : Matrix (Fin 2) (Fin 2) ℂ := (gate1OfUnitary.symm V).1
  have hV₂_unit : V₂ ∈ Matrix.unitaryGroup (Fin 2) ℂ := (gate1OfUnitary.symm V).2
  have hdet_norm : ‖V₂.det‖ = 1 := by
    have h1 := Matrix.mem_unitaryGroup_iff.mp hV₂_unit
    have hd := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_one, star_eq_conjTranspose, Matrix.det_conjTranspose] at hd
    have hre := congrArg Complex.re hd
    simp only [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.one_re,
      Complex.ofReal_re] at hre
    nlinarith [norm_nonneg V₂.det]
  set ψ : ℝ := Complex.arg V₂.det / 2
  have hdet_eq : V₂.det = Complex.exp (Complex.I * (2 * ψ : ℝ)) := by
    have h := Complex.norm_mul_exp_arg_mul_I V₂.det
    rw [hdet_norm, Complex.ofReal_one, one_mul] at h
    rw [← h]; congr 1; push_cast [ψ]; ring
  let Umat : Matrix (Fin 2) (Fin 2) ℂ := Complex.exp (Complex.I * (-ψ : ℝ)) • V₂
  have hU_SU2 : Umat ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    refine ⟨exp_I_smul_mem_unitaryGroup (-ψ) hV₂_unit, ?_⟩
    change Umat.det = 1
    rw [Matrix.det_smul, Fintype.card_fin, hdet_eq, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have h0 : (2 : ℕ) * (Complex.I * ((-ψ : ℝ) : ℂ)) + Complex.I * ((2 * ψ : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero]
  let U : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨Umat, hU_SU2⟩
  have hV_eq : V = phaseMulGate ψ (gate1OfUnitary ⟨U.1, U.2.1⟩) := by
    apply Subtype.ext; ext y x
    have hsub : V.val y x = V₂ (fin1BoolEquivFin2 y) (fin1BoolEquivFin2 x) := by
      have h := congrFun (congrFun (congrArg Subtype.val (gate1OfUnitary.apply_symm_apply V)) y) x
      simpa only [gate1OfUnitary_apply] using h.symm
    rw [hsub, phaseMulGate_val_apply, gate1OfUnitary_apply]
    change V₂ (fin1BoolEquivFin2 y) (fin1BoolEquivFin2 x) =
      Complex.exp (Complex.I * (ψ : ℂ)) *
        (Complex.exp (Complex.I * ((-ψ : ℝ) : ℂ)) * V₂ (fin1BoolEquivFin2 y) (fin1BoolEquivFin2 x))
    rw [← mul_assoc, ← Complex.exp_add]
    have h0 : Complex.I * (ψ : ℂ) + Complex.I * ((-ψ : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]
  have hR_eq : R = phaseMulGate ψ (gate1OfUnitary ⟨U.1, U.2.1⟩ * piRotGate hv₁) := by
    have h1 : R = V * piRotGate hv₁ := by
      simp only [V, mul_assoc, piRotGate_mul_self, mul_one]
    rw [h1, hV_eq]
    apply Subtype.ext
    simp [phaseMulGate_val, Submonoid.coe_mul]
  have hL_eq : L = phaseMulGate (φ - ψ) (piRotGate hv₂ * (gate1OfUnitary ⟨U.1, U.2.1⟩)⁻¹) := by
    have h1 : L = (L * R) * R⁻¹ := by simp [mul_assoc]
    rw [h1, hLR, hR_eq]
    have hRinv : (phaseMulGate ψ (gate1OfUnitary ⟨U.1, U.2.1⟩ * piRotGate hv₁))⁻¹ =
        phaseMulGate (-ψ) (piRotGate hv₁ * (gate1OfUnitary ⟨U.1, U.2.1⟩)⁻¹) := by
      apply inv_eq_of_mul_eq_one_left
      apply Subtype.ext
      simp only [phaseMulGate_val, Submonoid.coe_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        ← Complex.exp_add]
      have h0 : Complex.I * (ψ : ℂ) + Complex.I * ((-ψ : ℝ) : ℂ) = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero, one_smul]
      have hprod : piRotGate hv₁ * (gate1OfUnitary ⟨U.1, U.2.1⟩)⁻¹ *
          (gate1OfUnitary ⟨U.1, U.2.1⟩ * piRotGate hv₁) = 1 := by
        calc piRotGate hv₁ * (gate1OfUnitary ⟨U.1, U.2.1⟩)⁻¹ *
              (gate1OfUnitary ⟨U.1, U.2.1⟩ * piRotGate hv₁)
          _ = piRotGate hv₁ * ((gate1OfUnitary ⟨U.1, U.2.1⟩)⁻¹ *
                gate1OfUnitary ⟨U.1, U.2.1⟩) * piRotGate hv₁ := by simp [mul_assoc]
          _ = 1 := by rw [inv_mul_cancel, mul_one, piRotGate_mul_self]
      simpa only [Submonoid.coe_mul] using congrArg Subtype.val hprod
    rw [hRinv]
    apply Subtype.ext
    simp only [phaseMulGate_val, Submonoid.coe_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      ← Complex.exp_add]
    have hph : Complex.I * ((-ψ : ℝ) : ℂ) + Complex.I * (φ : ℂ) =
        Complex.I * ((φ - ψ : ℝ) : ℂ) := by push_cast; ring
    rw [hph]
    congr 1
    have hprod : piRotGate hv₂ * piRotGate hv₁ *
        (piRotGate hv₁ * (gate1OfUnitary ⟨U.1, U.2.1⟩)⁻¹) =
        piRotGate hv₂ * (gate1OfUnitary ⟨U.1, U.2.1⟩)⁻¹ := by
      calc piRotGate hv₂ * piRotGate hv₁ * (piRotGate hv₁ * (gate1OfUnitary ⟨U.1, U.2.1⟩)⁻¹)
        _ = piRotGate hv₂ * (piRotGate hv₁ * piRotGate hv₁) *
              (gate1OfUnitary ⟨U.1, U.2.1⟩)⁻¹ := by simp [mul_assoc]
        _ = piRotGate hv₂ * (gate1OfUnitary ⟨U.1, U.2.1⟩)⁻¹ := by rw [piRotGate_mul_self, mul_one]
    simpa only [Submonoid.coe_mul] using congrArg Subtype.val hprod
  exact ⟨φ, ψ, U, v₁, v₂, hv₁, hv₂, hv₁z, hR_eq, hL_eq⟩

/-- **Lemma 7 (`lem:SU4_pi_rot`, `main.tex:745-747`)**: Any `V ∈ U(4)` can be implemented up to
a global phase using the structure `qc:su4_ours` (`su4OursGate`), such that `v₃, v₅` lie on the
`xz`-plane (`v₃ 1 = 0`, `v₅ 1 = 0`) and `v₁, v₂, v₄` lie on the `xy`-plane
(`v₁ 2 = 0`, `v₂ 2 = 0`, `v₄ 2 = 0`). -/
theorem lem_SU4_pi_rot (V : Cslib.Quantum.Gate 2) :
    ∃ (γ : ℝ) (U₁ U₂ : Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (v₁ v₂ v₃ v₄ v₅ v₆ v₇ : Fin 3 → ℝ)
      (hv₁ : IsUnitVec v₁) (hv₂ : IsUnitVec v₂) (hv₃ : IsUnitVec v₃) (hv₄ : IsUnitVec v₄)
      (hv₅ : IsUnitVec v₅) (hv₆ : IsUnitVec v₆) (hv₇ : IsUnitVec v₇),
      v₁ 2 = 0 ∧ v₂ 2 = 0 ∧ v₄ 2 = 0 ∧ v₃ 1 = 0 ∧ v₅ 1 = 0 ∧
      (V : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
        Complex.exp (Complex.I * (γ : ℂ)) •
          (su4OursGate U₁ U₂ hv₁ hv₂ hv₃ hv₄ hv₅ hv₆ hv₇ :
            Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) := by
  obtain ⟨γ₀, θ₁, θ₂, θ₃, A, B, C, D, hV⟩ := exists_su4_gen_decomp V
  let gA : Cslib.Quantum.Gate 1 := gate1OfUnitary ⟨A.1, A.2.1⟩
  let gB : Cslib.Quantum.Gate 1 := gate1OfUnitary ⟨B.1, B.2.1⟩
  let gC : Cslib.Quantum.Gate 1 := gate1OfUnitary ⟨C.1, C.2.1⟩
  let gD : Cslib.Quantum.Gate 1 := gate1OfUnitary ⟨D.1, D.2.1⟩
  let D' : Cslib.Quantum.Gate 1 := phaseGateU (-(Real.pi / 2)) * gD
  let C' : Cslib.Quantum.Gate 1 := gPiS * gC
  obtain ⟨hv₃, hHRy1⟩ := hadamard_mul_rotY θ₁
  obtain ⟨hv₅, hRy2H⟩ := rotY_mul_hadamard θ₂
  let v₃ : Fin 3 → ℝ := ![Real.sin (Real.pi / 4 - θ₁ / 2), 0, Real.cos (Real.pi / 4 - θ₁ / 2)]
  let v₅ : Fin 3 → ℝ := ![Real.sin (Real.pi / 4 + θ₂ / 2), 0, Real.cos (Real.pi / 4 + θ₂ / 2)]
  let v₄ : Fin 3 → ℝ := sphVec (Real.pi / 2) (Real.pi / 4 + θ₃ / 2)
  have hv₄ : IsUnitVec v₄ := isUnitVec_sphVec _ _
  have hRzPiS : rotZGate θ₃ * gPiS = piRotGate hv₄ := rotZ_mul_gPiS θ₃
  obtain ⟨φB, ψB, U₁, v₁, v₆, hv₁, hv₆, hv₁z, hD'_eq, hB_eq⟩ := factor_pair_su2 gB D'
  obtain ⟨φA, ψA, U₂, v₂, v₇, hv₂, hv₇, hv₂z, hC'_eq, hA_eq⟩ := factor_pair_su2 gA C'
  have hplace_phase (q : Fin 2) (φ : ℝ) (G : Cslib.Quantum.Gate 1) :
      (place1 q (phaseMulGate φ G)).val =
        Complex.exp (Complex.I * (φ : ℂ)) • (place1 q G).val := by
    ext y x; simp only [place1_apply, phaseMulGate_val_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  -- Step 1: Rewrite `su4GenGate gA gB gC gD θ₁ θ₂ θ₃` into `qc:su4_gen2`.
  have hgen2 :
      su4GenGate gA gB gC gD θ₁ θ₂ θ₃ =
        place1 (0 : Fin 2) gB * place1 (1 : Fin 2) gA *
          cnotAt (0 : Fin 2) 1 (by decide) *
          place1 (0 : Fin 2) (piRotGate hv₅) *
          ctrl1 (1 : Fin 2) 0 (by decide) (piRotGate isUnitVec_eZ) *
          place1 (0 : Fin 2) (piRotGate hv₃) * place1 (1 : Fin 2) (piRotGate hv₄) *
          ctrl1 (0 : Fin 2) 1 (by decide) (phaseMulGate (Real.pi / 2) (piRotGate isUnitVec_eY)) *
          place1 (0 : Fin 2) D' * place1 (1 : Fin 2) C' := by
    rw [su4GenGate_eq_prod]
    -- Replace middle CNOT with `H · CZ · H` and rightmost CNOT with `Π_S · C(iY) · Π_S · S†`.
    conv_lhs =>
      rw [cnot10_eq_hadamard_cz]
    -- Replace only the rightmost `cnotAt 0 1` by rewriting inside the product!
    have hright :
        place1 (0 : Fin 2) (rotYGate θ₁) * place1 (1 : Fin 2) (rotZGate θ₃) *
          cnotAt (0 : Fin 2) 1 (by decide) * place1 (0 : Fin 2) gD * place1 (1 : Fin 2) gC =
        place1 (0 : Fin 2) (rotYGate θ₁) * place1 (1 : Fin 2) (piRotGate hv₄) *
          ctrl1 (0 : Fin 2) 1 (by decide) (phaseMulGate (Real.pi / 2) (piRotGate isUnitVec_eY)) *
          place1 (0 : Fin 2) D' * place1 (1 : Fin 2) C' := by
      rw [cnot01_eq_ctrl_iY]
      have hcomm1 :
          place1 (1 : Fin 2) (rotZGate θ₃) * place1 (1 : Fin 2) gPiS =
            place1 (1 : Fin 2) (piRotGate hv₄) := by
        rw [← map_mul, hRzPiS]
      have hcomm2 :
          place1 (1 : Fin 2) gPiS * place1 (0 : Fin 2) (phaseGateU (-(Real.pi / 2))) *
            place1 (0 : Fin 2) gD * place1 (1 : Fin 2) gC =
          place1 (0 : Fin 2) D' * place1 (1 : Fin 2) C' := by
        calc place1 (1 : Fin 2) gPiS * place1 (0 : Fin 2) (phaseGateU (-(Real.pi / 2))) *
              place1 (0 : Fin 2) gD * place1 (1 : Fin 2) gC
          _ = place1 (0 : Fin 2) (phaseGateU (-(Real.pi / 2))) * place1 (1 : Fin 2) gPiS *
                place1 (0 : Fin 2) gD * place1 (1 : Fin 2) gC := by
                rw [place1_comm (by decide : (1 : Fin 2) ≠ 0)]
          _ = place1 (0 : Fin 2) (phaseGateU (-(Real.pi / 2))) *
                (place1 (0 : Fin 2) gD * place1 (1 : Fin 2) gPiS) * place1 (1 : Fin 2) gC := by
                rw [mul_assoc (place1 (0 : Fin 2) (phaseGateU (-(Real.pi / 2)))),
                  place1_comm (by decide : (1 : Fin 2) ≠ 0)]
          _ = place1 (0 : Fin 2) D' * place1 (1 : Fin 2) C' := by
                simp only [D', C', map_mul, mul_assoc]
      calc place1 (0 : Fin 2) (rotYGate θ₁) * place1 (1 : Fin 2) (rotZGate θ₃) *
            (place1 (1 : Fin 2) gPiS *
              ctrl1 (0 : Fin 2) 1 (by decide)
                (phaseMulGate (Real.pi / 2) (piRotGate isUnitVec_eY)) *
              place1 (1 : Fin 2) gPiS * place1 (0 : Fin 2) (phaseGateU (-(Real.pi / 2)))) *
            place1 (0 : Fin 2) gD * place1 (1 : Fin 2) gC
        _ = place1 (0 : Fin 2) (rotYGate θ₁) *
              (place1 (1 : Fin 2) (rotZGate θ₃) * place1 (1 : Fin 2) gPiS) *
              ctrl1 (0 : Fin 2) 1 (by decide)
                (phaseMulGate (Real.pi / 2) (piRotGate isUnitVec_eY)) *
              (place1 (1 : Fin 2) gPiS * place1 (0 : Fin 2) (phaseGateU (-(Real.pi / 2))) *
                place1 (0 : Fin 2) gD * place1 (1 : Fin 2) gC) := by
              simp [mul_assoc]
        _ = place1 (0 : Fin 2) (rotYGate θ₁) * place1 (1 : Fin 2) (piRotGate hv₄) *
              ctrl1 (0 : Fin 2) 1 (by decide)
                (phaseMulGate (Real.pi / 2) (piRotGate isUnitVec_eY)) *
              place1 (0 : Fin 2) D' * place1 (1 : Fin 2) C' := by
              rw [hcomm1, hcomm2]; simp [mul_assoc]
    have hmerge1 :
        place1 (0 : Fin 2) Cslib.Quantum.Gate.hadamard * place1 (0 : Fin 2) (rotYGate θ₁) =
          place1 (0 : Fin 2) (piRotGate hv₃) := by
      rw [← map_mul, hHRy1]
    have hmerge2 :
        place1 (0 : Fin 2) (rotYGate θ₂) * place1 (0 : Fin 2) Cslib.Quantum.Gate.hadamard =
          place1 (0 : Fin 2) (piRotGate hv₅) := by
      rw [← map_mul, hRy2H]
    calc place1 (0 : Fin 2) gB * place1 (1 : Fin 2) gA * cnotAt (0 : Fin 2) 1 (by decide) *
          place1 (0 : Fin 2) (rotYGate θ₂) *
          (place1 (0 : Fin 2) Cslib.Quantum.Gate.hadamard *
            ctrl1 (1 : Fin 2) 0 (by decide) (piRotGate isUnitVec_eZ) *
            place1 (0 : Fin 2) Cslib.Quantum.Gate.hadamard) *
          place1 (0 : Fin 2) (rotYGate θ₁) * place1 (1 : Fin 2) (rotZGate θ₃) *
          cnotAt (0 : Fin 2) 1 (by decide) * place1 (0 : Fin 2) gD * place1 (1 : Fin 2) gC
      _ = place1 (0 : Fin 2) gB * place1 (1 : Fin 2) gA * cnotAt (0 : Fin 2) 1 (by decide) *
            (place1 (0 : Fin 2) (rotYGate θ₂) * place1 (0 : Fin 2) Cslib.Quantum.Gate.hadamard) *
            ctrl1 (1 : Fin 2) 0 (by decide) (piRotGate isUnitVec_eZ) *
            place1 (0 : Fin 2) Cslib.Quantum.Gate.hadamard *
            (place1 (0 : Fin 2) (rotYGate θ₁) * place1 (1 : Fin 2) (rotZGate θ₃) *
              cnotAt (0 : Fin 2) 1 (by decide) * place1 (0 : Fin 2) gD *
              place1 (1 : Fin 2) gC) := by
            simp [mul_assoc]
      _ = place1 (0 : Fin 2) gB * place1 (1 : Fin 2) gA * cnotAt (0 : Fin 2) 1 (by decide) *
            place1 (0 : Fin 2) (piRotGate hv₅) *
            ctrl1 (1 : Fin 2) 0 (by decide) (piRotGate isUnitVec_eZ) *
            (place1 (0 : Fin 2) Cslib.Quantum.Gate.hadamard * place1 (0 : Fin 2) (rotYGate θ₁)) *
            place1 (1 : Fin 2) (piRotGate hv₄) *
            ctrl1 (0 : Fin 2) 1 (by decide) (phaseMulGate (Real.pi / 2) (piRotGate isUnitVec_eY)) *
            place1 (0 : Fin 2) D' * place1 (1 : Fin 2) C' := by
            rw [hright, hmerge2]; simp [mul_assoc]
      _ = _ := by rw [hmerge1]
  -- Step 2: Substitute the factored `gB, gA, D', C'` and pull out the total phase!
  refine ⟨γ₀ + φB + φA, U₁, U₂, v₁, v₂, v₃, v₄, v₅, v₆, v₇,
    hv₁, hv₂, hv₃, hv₄, hv₅, hv₆, hv₇, hv₁z, hv₂z, by simp [v₄, sphVec_two_coord], rfl, rfl, ?_⟩
  have hprod :
      place1 (0 : Fin 2) (piRotGate hv₆ * (gate1OfUnitary ⟨U₁.1, U₁.2.1⟩)⁻¹) *
        place1 (1 : Fin 2) (piRotGate hv₇ * (gate1OfUnitary ⟨U₂.1, U₂.2.1⟩)⁻¹) *
        cnotAt (0 : Fin 2) 1 (by decide) *
        place1 (0 : Fin 2) (piRotGate hv₅) *
        ctrl1 (1 : Fin 2) 0 (by decide) (piRotGate isUnitVec_eZ) *
        place1 (0 : Fin 2) (piRotGate hv₃) * place1 (1 : Fin 2) (piRotGate hv₄) *
        ctrl1 (0 : Fin 2) 1 (by decide) (phaseMulGate (Real.pi / 2) (piRotGate isUnitVec_eY)) *
        place1 (0 : Fin 2) (gate1OfUnitary ⟨U₁.1, U₁.2.1⟩ * piRotGate hv₁) *
        place1 (1 : Fin 2) (gate1OfUnitary ⟨U₂.1, U₂.2.1⟩ * piRotGate hv₂) =
      su4OursGate U₁ U₂ hv₁ hv₂ hv₃ hv₄ hv₅ hv₆ hv₇ := by
    rw [su4OursGate]
    have hL :
        place1 (0 : Fin 2) (piRotGate hv₆ * (gate1OfUnitary ⟨U₁.1, U₁.2.1⟩)⁻¹) *
          place1 (1 : Fin 2) (piRotGate hv₇ * (gate1OfUnitary ⟨U₂.1, U₂.2.1⟩)⁻¹) =
        place1 (0 : Fin 2) (piRotGate hv₆) * place1 (1 : Fin 2) (piRotGate hv₇) *
          place1 (0 : Fin 2) (gate1OfUnitary ⟨U₁.1, U₁.2.1⟩)⁻¹ *
          place1 (1 : Fin 2) (gate1OfUnitary ⟨U₂.1, U₂.2.1⟩)⁻¹ := by
      simp only [map_mul, mul_assoc]
      rw [← mul_assoc (place1 (0 : Fin 2) (gate1OfUnitary ⟨U₁.1, U₁.2.1⟩)⁻¹),
        place1_comm (by decide : (0 : Fin 2) ≠ 1), mul_assoc]
    have hR :
        place1 (0 : Fin 2) (gate1OfUnitary ⟨U₁.1, U₁.2.1⟩ * piRotGate hv₁) *
          place1 (1 : Fin 2) (gate1OfUnitary ⟨U₂.1, U₂.2.1⟩ * piRotGate hv₂) =
        place1 (0 : Fin 2) (gate1OfUnitary ⟨U₁.1, U₁.2.1⟩) *
          place1 (1 : Fin 2) (gate1OfUnitary ⟨U₂.1, U₂.2.1⟩) *
          place1 (0 : Fin 2) (piRotGate hv₁) * place1 (1 : Fin 2) (piRotGate hv₂) := by
      simp only [map_mul, mul_assoc]
      rw [← mul_assoc (place1 (0 : Fin 2) (piRotGate hv₁)),
        place1_comm (by decide : (0 : Fin 2) ≠ 1), mul_assoc]
    calc _ = (place1 (0 : Fin 2) (piRotGate hv₆ * (gate1OfUnitary ⟨U₁.1, U₁.2.1⟩)⁻¹) *
            place1 (1 : Fin 2) (piRotGate hv₇ * (gate1OfUnitary ⟨U₂.1, U₂.2.1⟩)⁻¹)) *
          (cnotAt (0 : Fin 2) 1 (by decide) *
            place1 (0 : Fin 2) (piRotGate hv₅) *
            ctrl1 (1 : Fin 2) 0 (by decide) (piRotGate isUnitVec_eZ) *
            place1 (0 : Fin 2) (piRotGate hv₃) * place1 (1 : Fin 2) (piRotGate hv₄) *
            ctrl1 (0 : Fin 2) 1 (by decide)
              (phaseMulGate (Real.pi / 2) (piRotGate isUnitVec_eY))) *
          (place1 (0 : Fin 2) (gate1OfUnitary ⟨U₁.1, U₁.2.1⟩ * piRotGate hv₁) *
            place1 (1 : Fin 2) (gate1OfUnitary ⟨U₂.1, U₂.2.1⟩ * piRotGate hv₂)) := by
            simp only [mul_assoc]
      _ = _ := by rw [hL, hR]; simp only [mul_assoc]
  have hph :
      Complex.I * (γ₀ : ℂ) +
        (Complex.I * (ψA : ℂ) +
          (Complex.I * (ψB : ℂ) +
            (Complex.I * ((φA - ψA : ℝ) : ℂ) + Complex.I * ((φB - ψB : ℝ) : ℂ)))) =
      Complex.I * ((γ₀ + φB + φA : ℝ) : ℂ) := by push_cast; ring
  have hval : (su4GenGate gA gB gC gD θ₁ θ₂ θ₃).val =
      Complex.exp (Complex.I * (ψA : ℂ) +
        (Complex.I * (ψB : ℂ) +
          (Complex.I * ((φA - ψA : ℝ) : ℂ) + Complex.I * ((φB - ψB : ℝ) : ℂ)))) •
        (su4OursGate U₁ U₂ hv₁ hv₂ hv₃ hv₄ hv₅ hv₆ hv₇).val := by
    rw [hgen2, hB_eq, hA_eq, hD'_eq, hC'_eq]
    simp only [Submonoid.coe_mul, hplace_phase, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      ← Complex.exp_add]
    rw [← hprod]
    simp only [Submonoid.coe_mul]
  rw [hV, hval, smul_smul, ← Complex.exp_add, hph]

/-- Determinant of a 2-qubit gate equals the determinant of its `Fin 4` representation. -/
private lemma det_eq_det_gate2OfUnitary_symm (G : Cslib.Quantum.Gate 2) :
    (G : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ).det =
      (gate2OfUnitary.symm G : Matrix (Fin 4) (Fin 4) ℂ).det := by
  have h : (G : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      (gate2OfUnitary.symm G : Matrix (Fin 4) (Fin 4) ℂ).submatrix
        fin2BoolEquivFin4 fin2BoolEquivFin4 := by
    ext y x
    rw [Matrix.submatrix_apply, ← gate2OfUnitary_apply, gate2OfUnitary.apply_symm_apply]
  rw [h, Matrix.det_submatrix_equiv_self]

/-- **Lemma 8 (`lem:is_SU4`, `main.tex:791-797`)**: Any operator implemented exactly using
`qc:su4_ours` (`su4OursGate`) lies in `SU(4)`. -/
theorem lem_is_SU4
    (U₁ U₂ : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    {v₁ v₂ v₃ v₄ v₅ v₆ v₇ : Fin 3 → ℝ}
    (hv₁ : IsUnitVec v₁) (hv₂ : IsUnitVec v₂) (hv₃ : IsUnitVec v₃) (hv₄ : IsUnitVec v₄)
    (hv₅ : IsUnitVec v₅) (hv₆ : IsUnitVec v₆) (hv₇ : IsUnitVec v₇) :
    (su4OursGate U₁ U₂ hv₁ hv₂ hv₃ hv₄ hv₅ hv₆ hv₇ :
      Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) ∈
      Matrix.specialUnitaryGroup (Fin 2 → Bool) ℂ := by
  refine ⟨(su4OursGate U₁ U₂ hv₁ hv₂ hv₃ hv₄ hv₅ hv₆ hv₇).2, ?_⟩
  change (su4OursGate U₁ U₂ hv₁ hv₂ hv₃ hv₄ hv₅ hv₆ hv₇ :
    Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ).det = 1
  have hdet_place0 (G : Cslib.Quantum.Gate 1) :
      (place1 (0 : Fin 2) G : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ).det =
        (gate1OfUnitary.symm G : Matrix (Fin 2) (Fin 2) ℂ).det ^ 2 := by
    rw [det_eq_det_gate2OfUnitary_symm]
    have h := gate2OfUnitary_kron4 (gate1OfUnitary.symm G) 1
    simp only [gate1OfUnitary.apply_symm_apply, map_one, mul_one] at h
    have h' : (gate2OfUnitary.symm (place1 (0 : Fin 2) G) : Matrix (Fin 4) (Fin 4) ℂ) =
        kron4 (gate1OfUnitary.symm G) 1 := by
      rw [← h, gate2OfUnitary.symm_apply_apply]; rfl
    rw [h', det_kron4, Matrix.det_one, one_pow, mul_one]
  have hdet_place1 (G : Cslib.Quantum.Gate 1) :
      (place1 (1 : Fin 2) G : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ).det =
        (gate1OfUnitary.symm G : Matrix (Fin 2) (Fin 2) ℂ).det ^ 2 := by
    rw [det_eq_det_gate2OfUnitary_symm]
    have h := gate2OfUnitary_kron4 1 (gate1OfUnitary.symm G)
    simp only [gate1OfUnitary.apply_symm_apply, map_one, one_mul] at h
    have h' : (gate2OfUnitary.symm (place1 (1 : Fin 2) G) : Matrix (Fin 4) (Fin 4) ℂ) =
        kron4 1 (gate1OfUnitary.symm G) := by
      rw [← h, gate2OfUnitary.symm_apply_apply]; rfl
    rw [h', det_kron4, Matrix.det_one, one_pow, one_mul]
  have hdet_pi (v : Fin 3 → ℝ) (hv : IsUnitVec v) :
      (gate1OfUnitary.symm (piRotGate hv) : Matrix (Fin 2) (Fin 2) ℂ).det = -1 := by
    rw [gate1OfUnitary_symm_piRotGate]
    rw [Matrix.det_fin_two, piRot_apply]
    have hunit : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := isUnitVec_iff_sq.mp hv
    have hunitC : (v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2 + (v 2 : ℂ) ^ 2 = 1 := by
      exact_mod_cast hunit
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    calc (v 2 : ℂ) * -(v 2 : ℂ) -
          ((v 0 : ℂ) - (v 1 : ℂ) * Complex.I) * ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I)
      _ = -((v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2 + (v 2 : ℂ) ^ 2) := by
            ring_nf; simp [Complex.I_sq]; ring
      _ = -1 := by rw [hunitC]
  have hdet_su2 (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
      (gate1OfUnitary.symm (gate1OfUnitary ⟨U.1, U.2.1⟩) : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    rw [gate1OfUnitary.symm_apply_apply]; exact U.2.2
  have hdet_su2_inv (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
      (gate1OfUnitary.symm (gate1OfUnitary ⟨U.1, U.2.1⟩)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    rw [map_inv, gate1OfUnitary.symm_apply_apply]
    change (star U.1).det = 1
    have hd : U.1.det = 1 := U.2.2
    rw [star_eq_conjTranspose, Matrix.det_conjTranspose, hd, star_one]
  have hsymm_apply (G : Cslib.Quantum.Gate 2) (i j : Fin 4) :
      (gate2OfUnitary.symm G : Matrix (Fin 4) (Fin 4) ℂ) i j =
        G.val (fin2BoolEquivFin4.symm i) (fin2BoolEquivFin4.symm j) := by
    have h := congrFun (congrFun (congrArg Subtype.val (gate2OfUnitary.apply_symm_apply G))
      (fin2BoolEquivFin4.symm i)) (fin2BoolEquivFin4.symm j)
    rw [gate2OfUnitary_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h
  have hdet_cnot :
      (cnotAt (0 : Fin 2) 1 (by decide) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ).det = -1 := by
    rw [det_eq_det_gate2OfUnitary_symm]
    have hM : (gate2OfUnitary.symm (cnotAt (0 : Fin 2) 1 (by decide)) : Matrix (Fin 4) (Fin 4) ℂ) =
        !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] := by
      ext i j
      rw [hsymm_apply, cnotAt_eq_place2, place2_apply, Cslib.Quantum.Gate.cnot_apply]
      have hvac : ∀ p q : Fin 2 → Bool, ∀ k : Fin 2, k ≠ 0 → k ≠ 1 → p k = q k := fun _ _ k h0 h1 =>
        by fin_cases k <;> simp_all
      simp only [eq_true (hvac _ _), ↓reduceIte]
      fin_cases i <;> fin_cases j <;>
        simp [fin2BoolEquivFin4_symm_apply, funext_iff, Fin.forall_fin_two, Function.update]
    rw [hM, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
  have hdet_cz :
      (ctrl1 (1 : Fin 2) 0 (by decide) (piRotGate isUnitVec_eZ) :
        Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ).det = -1 := by
    rw [det_eq_det_gate2OfUnitary_symm]
    have hM :
        (gate2OfUnitary.symm (ctrl1 (1 : Fin 2) 0 (by decide) (piRotGate isUnitVec_eZ)) :
          Matrix (Fin 4) (Fin 4) ℂ) =
        Matrix.diagonal ![1, 1, 1, -1] := by
      ext i j
      rw [hsymm_apply, ctrl1_eq_multiCtrl, multiCtrl_apply]
      have hZ (a b : Bool) : (piRotGate isUnitVec_eZ).val (fun _ => a) (fun _ => b) =
          if a = b then if a then -1 else 1 else 0 := by
        rw [piRotGate_val_apply]
        cases a <;> cases b <;>
          simp [fin1BoolEquivFin2_false, fin1BoolEquivFin2_true, piRot_apply, eZ_zero, eZ_one,
            eZ_two]
      fin_cases i <;> fin_cases j <;>
        simp [fin2BoolEquivFin4_symm_apply, hZ, Fin.forall_fin_two]
    rw [hM, Matrix.det_diagonal, Fin.prod_univ_four]; norm_num
  have hdet_ciY :
      (ctrl1 (0 : Fin 2) 1 (by decide)
        (phaseMulGate (Real.pi / 2) (piRotGate isUnitVec_eY)) :
        Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ).det = 1 := by
    rw [det_eq_det_gate2OfUnitary_symm]
    have hM :
        (gate2OfUnitary.symm (ctrl1 (0 : Fin 2) 1 (by decide)
          (phaseMulGate (Real.pi / 2) (piRotGate isUnitVec_eY))) :
          Matrix (Fin 4) (Fin 4) ℂ) =
        !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0] := by
      have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
        rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by ring,
          Complex.exp_mul_I]; simp
      have hiY (a b : Bool) :
          (phaseMulGate (Real.pi / 2) (piRotGate isUnitVec_eY)).val (fun _ => a) (fun _ => b) =
            if a = b then 0 else if a then -1 else 1 := by
        rw [phaseMulGate_val_apply, piRotGate_val_apply, hexp]
        cases a <;> cases b <;>
          simp [fin1BoolEquivFin2_false, fin1BoolEquivFin2_true, piRot_apply, eY_zero, eY_one,
            eY_two]
      ext i j
      rw [hsymm_apply, ctrl1_eq_multiCtrl, multiCtrl_apply]
      fin_cases i <;> fin_cases j <;>
        simp [fin2BoolEquivFin4_symm_apply, hiY, Fin.forall_fin_two]
    rw [hM, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
  rw [su4OursGate]
  simp only [Submonoid.coe_mul, Matrix.det_mul, hdet_place0, hdet_place1, hdet_pi, hdet_su2,
    hdet_su2_inv, hdet_cnot, hdet_cz, hdet_ciY]
  norm_num

/-! ### 3-Qubit Block-Diagonal Machinery & Lemma 9 (`lem:CU4_a2a_lem`, `main.tex:800-837`) -/

/-- The 3-qubit operator `qc:CU4_a2a` (`main.tex:808-813`) on distinct wires `(c, t₁, t₂)`. -/
@[expose] noncomputable def cu4A2AOperator {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂)
    (h₁₂ : t₁ ≠ t₂) (ϕ : ℝ) (U₁ U₂ : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    {v₁ v₂ v₃ v₄ v₅ v₆ v₇ : Fin 3 → ℝ}
    (hv₁ : IsUnitVec v₁) (hv₂ : IsUnitVec v₂) (hv₃ : IsUnitVec v₃) (hv₄ : IsUnitVec v₄)
    (hv₅ : IsUnitVec v₅) (hv₆ : IsUnitVec v₆) (hv₇ : IsUnitVec v₇) :
    Matrix.unitaryGroup (Fin 3 → Bool) ℂ :=
  let gU₁ : Cslib.Quantum.Gate 1 := gate1OfUnitary ⟨U₁.1, U₁.2.1⟩
  let gU₂ : Cslib.Quantum.Gate 1 := gate1OfUnitary ⟨U₂.1, U₂.2.1⟩
  let gIY : Cslib.Quantum.Gate 1 := phaseMulGate (Real.pi / 2) (piRotGate isUnitVec_eY)
  ctrl1 c t₁ h₁ (piRotGate hv₆) * ctrl1 c t₂ h₂ (piRotGate hv₇) *
    place1 t₁ gU₁⁻¹ * place1 t₂ gU₂⁻¹ *
    cnotAt t₁ t₂ h₁₂ *
    ctrl1 c t₁ h₁ (piRotGate hv₅) *
    ctrl1 t₂ t₁ h₁₂.symm (piRotGate isUnitVec_eZ) *
    ctrl1 c t₁ h₁ (piRotGate hv₃) * ctrl1 c t₂ h₂ (piRotGate hv₄) *
    ctrl1 t₁ t₂ h₁₂ gIY *
    place1 c (phaseGateU ϕ) * place1 t₁ gU₁ * place1 t₂ gU₂ *
    ctrl1 c t₁ h₁ (piRotGate hv₁) * ctrl1 c t₂ h₂ (piRotGate hv₂)

lemma cu4A2AOperator_eq_prod {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂) (h₁₂ : t₁ ≠ t₂)
    (ϕ : ℝ) (U₁ U₂ : Matrix.specialUnitaryGroup (Fin 2) ℂ) {v₁ v₂ v₃ v₄ v₅ v₆ v₇ : Fin 3 → ℝ}
    (hv₁ : IsUnitVec v₁) (hv₂ : IsUnitVec v₂) (hv₃ : IsUnitVec v₃) (hv₄ : IsUnitVec v₄)
    (hv₅ : IsUnitVec v₅) (hv₆ : IsUnitVec v₆) (hv₇ : IsUnitVec v₇) :
    cu4A2AOperator h₁ h₂ h₁₂ ϕ U₁ U₂ hv₁ hv₂ hv₃ hv₄ hv₅ hv₆ hv₇ =
      ctrl1 c t₁ h₁ (piRotGate hv₆) * ctrl1 c t₂ h₂ (piRotGate hv₇) *
        place1 t₁ (gate1OfUnitary ⟨U₁.1, U₁.2.1⟩)⁻¹ *
        place1 t₂ (gate1OfUnitary ⟨U₂.1, U₂.2.1⟩)⁻¹ * cnotAt t₁ t₂ h₁₂ *
        ctrl1 c t₁ h₁ (piRotGate hv₅) * ctrl1 t₂ t₁ h₁₂.symm (piRotGate isUnitVec_eZ) *
        ctrl1 c t₁ h₁ (piRotGate hv₃) * ctrl1 c t₂ h₂ (piRotGate hv₄) *
        ctrl1 t₁ t₂ h₁₂ (phaseMulGate (Real.pi / 2) (piRotGate isUnitVec_eY)) *
        place1 c (phaseGateU ϕ) * place1 t₁ (gate1OfUnitary ⟨U₁.1, U₁.2.1⟩) *
        place1 t₂ (gate1OfUnitary ⟨U₂.1, U₂.2.1⟩) *
        ctrl1 c t₁ h₁ (piRotGate hv₁) * ctrl1 c t₂ h₂ (piRotGate hv₂) := rfl

/-- Predicate stating that a 3-qubit matrix `M` is block-diagonal with respect to control wire `c`,
acting as `B₀` on `(t₁, t₂)` when `x c = false` and as `B₁` on `(t₁, t₂)` when `x c = true`. -/
private def IsBlockDiag (c t₁ t₂ : Fin 3) (M : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)
    (B₀ B₁ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) : Prop :=
  ∀ y x : Fin 3 → Bool,
    M y x =
      if y c = x c then
        if x c then B₁ ![y t₁, y t₂] ![x t₁, x t₂] else B₀ ![y t₁, y t₂] ![x t₁, x t₂]
      else 0

private lemma fin3_cases {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂) (h₁₂ : t₁ ≠ t₂)
    (j : Fin 3) : j = c ∨ j = t₁ ∨ j = t₂ := by
  fin_cases c <;> fin_cases t₁ <;> fin_cases t₂ <;> fin_cases j <;> simp_all

private lemma isBlockDiag_mul {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂) (h₁₂ : t₁ ≠ t₂)
    {M N : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ}
    {A₀ A₁ B₀ B₁ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ}
    (hM : IsBlockDiag c t₁ t₂ M A₀ A₁) (hN : IsBlockDiag c t₁ t₂ N B₀ B₁) :
    IsBlockDiag c t₁ t₂ (M * N) (A₀ * B₀) (A₁ * B₁) := by
  intro y x
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun z _ => by rw [hM y z, hN z x]]
  let eqv : (Fin 3 → Bool) ≃ Bool × (Fin 2 → Bool) :=
    { toFun := fun z => (z c, ![z t₁, z t₂])
      invFun := fun p j => if j = c then p.1 else if j = t₁ then p.2 0 else p.2 1
      left_inv := fun z => by
        ext j
        rcases fin3_cases h₁ h₂ h₁₂ j with rfl | rfl | rfl
        · simp
        · simp [h₁.symm]
        · simp [h₂.symm, h₁₂.symm]
      right_inv := fun p => by
        ext
        · simp
        · rename_i i; fin_cases i <;> simp [h₁.symm, h₂.symm, h₁₂.symm] }
  have hsum :
      (∑ z : Fin 3 → Bool,
        (if y c = z c then
          if z c then A₁ ![y t₁, y t₂] ![z t₁, z t₂] else A₀ ![y t₁, y t₂] ![z t₁, z t₂]
        else 0) *
        (if z c = x c then
          if x c then B₁ ![z t₁, z t₂] ![x t₁, x t₂] else B₀ ![z t₁, z t₂] ![x t₁, x t₂]
        else 0)) =
      ∑ b : Bool, ∑ u : Fin 2 → Bool,
        (if y c = b then if b then A₁ ![y t₁, y t₂] u else A₀ ![y t₁, y t₂] u else 0) *
        (if b = x c then if x c then B₁ u ![x t₁, x t₂] else B₀ u ![x t₁, x t₂] else 0) :=
    (Fintype.sum_equiv eqv _ (fun p =>
      (if y c = p.1 then if p.1 then A₁ ![y t₁, y t₂] p.2 else A₀ ![y t₁, y t₂] p.2 else 0) *
      (if p.1 = x c then if x c then B₁ p.2 ![x t₁, x t₂] else B₀ p.2 ![x t₁, x t₂] else 0))
      (fun _ => rfl)).trans (Fintype.sum_prod_type _)
  rw [hsum, Fintype.sum_bool]
  cases hyc : y c <;> cases hxc : x c <;> simp [Matrix.mul_apply]

private lemma isBlockDiag_ctrl2 {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂) (h₁₂ : t₁ ≠ t₂)
    (V : Cslib.Quantum.Gate 2) :
    IsBlockDiag c t₁ t₂ (ctrl2 c t₁ t₂ h₁ h₂ h₁₂ V).val 1 V.val := by
  intro y x
  have hw0 : wire3 c t₁ t₂ h₁ h₂ h₁₂ 0 = c := rfl
  have hw1 : wire3 c t₁ t₂ h₁ h₂ h₁₂ 1 = t₁ := rfl
  have hw2 : wire3 c t₁ t₂ h₁ h₂ h₁₂ 2 = t₂ := rfl
  have hvac : ∀ j : Fin 3, (¬∃ m : Fin 3, wire3 c t₁ t₂ h₁ h₂ h₁₂ m = j) → y j = x j := by
    intro j hj
    exfalso; rcases fin3_cases h₁ h₂ h₁₂ j with rfl | rfl | rfl
    · exact hj ⟨0, hw0⟩
    · exact hj ⟨1, hw1⟩
    · exact hj ⟨2, hw2⟩
  rw [ctrl2_eq_place, Cslib.Quantum.place_apply, ite_eq_left_iff.mpr fun h => (h hvac).elim,
    controlled2_apply]
  simp only [Function.comp_apply, hw0, hw1, hw2]
  by_cases hyx : y c = x c
  · simp only [eq_true hyx, ↓reduceIte]
    cases hx : x c
    · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.one_apply]
      have hiff : (![y t₁, y t₂] = ![x t₁, x t₂]) ↔ (y t₁ = x t₁ ∧ y t₂ = x t₂) := by
        simp [funext_iff, Fin.forall_fin_two]
      exact if_congr hiff.symm rfl rfl
    · simp
  · simp [hyx]

private lemma isBlockDiag_place1_t1 {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂) (h₁₂ : t₁ ≠ t₂)
    (U : Cslib.Quantum.Gate 1) :
    IsBlockDiag c t₁ t₂ (place1 t₁ U).val
      (place1 (0 : Fin 2) U).val (place1 (0 : Fin 2) U).val := by
  intro y x
  simp only [place1_apply]
  have hiff1 : (∀ j : Fin 3, j ≠ t₁ → y j = x j) ↔ (y c = x c ∧ y t₂ = x t₂) := by
    constructor
    · intro h; exact ⟨h c h₁, h t₂ h₁₂.symm⟩
    · rintro ⟨hc, ht2⟩ j hj
      rcases fin3_cases h₁ h₂ h₁₂ j with rfl | rfl | rfl
      · exact hc
      · exact (hj rfl).elim
      · exact ht2
  have hiff2 : (∀ j : Fin 2, j ≠ 0 → ![y t₁, y t₂] j = ![x t₁, x t₂] j) ↔ y t₂ = x t₂ := by
    constructor
    · intro h; exact h 1 (by decide)
    · intro h j hj; fin_cases j
      · exact (hj rfl).elim
      · exact h
  simp only [hiff1, hiff2]
  by_cases hc : y c = x c <;> by_cases ht2 : y t₂ = x t₂ <;> cases x c <;> simp [hc, ht2]

private lemma isBlockDiag_place1_t2 {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂) (h₁₂ : t₁ ≠ t₂)
    (U : Cslib.Quantum.Gate 1) :
    IsBlockDiag c t₁ t₂ (place1 t₂ U).val
      (place1 (1 : Fin 2) U).val (place1 (1 : Fin 2) U).val := by
  intro y x
  simp only [place1_apply]
  have hiff1 : (∀ j : Fin 3, j ≠ t₂ → y j = x j) ↔ (y c = x c ∧ y t₁ = x t₁) := by
    constructor
    · intro h; exact ⟨h c h₂, h t₁ h₁₂⟩
    · rintro ⟨hc, ht1⟩ j hj
      rcases fin3_cases h₁ h₂ h₁₂ j with rfl | rfl | rfl
      · exact hc
      · exact ht1
      · exact (hj rfl).elim
  have hiff2 : (∀ j : Fin 2, j ≠ 1 → ![y t₁, y t₂] j = ![x t₁, x t₂] j) ↔ y t₁ = x t₁ := by
    constructor
    · intro h; exact h 0 (by decide)
    · intro h j hj; fin_cases j
      · exact h
      · exact (hj rfl).elim
  simp only [hiff1, hiff2]
  by_cases hc : y c = x c <;> by_cases ht1 : y t₁ = x t₁ <;> cases x c <;> simp [hc, ht1]

private lemma isBlockDiag_place1_c_phase {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂)
    (h₁₂ : t₁ ≠ t₂) (ϕ : ℝ) :
    IsBlockDiag c t₁ t₂ (place1 c (phaseGateU ϕ)).val 1
      (Complex.exp (Complex.I * (ϕ : ℂ)) • (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)) := by
  intro y x
  simp only [place1_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hiff1 : (∀ j : Fin 3, j ≠ c → y j = x j) ↔ (y t₁ = x t₁ ∧ y t₂ = x t₂) := by
    constructor
    · intro h; exact ⟨h t₁ h₁.symm, h t₂ h₂.symm⟩
    · rintro ⟨ht1, ht2⟩ j hj
      rcases fin3_cases h₁ h₂ h₁₂ j with rfl | rfl | rfl
      · exact (hj rfl).elim
      · exact ht1
      · exact ht2
  have hpair : (![y t₁, y t₂] = ![x t₁, x t₂]) ↔ (y t₁ = x t₁ ∧ y t₂ = x t₂) := by
    simp [funext_iff, Fin.forall_fin_two]
  have hP (a b : Bool) : (phaseGateU ϕ).val (fun _ => a) (fun _ => b) =
      if a = b then if a then Complex.exp (Complex.I * (ϕ : ℂ)) else 1 else 0 := by
    rw [phaseGateU_val_apply]
    cases a <;> cases b <;>
      simp [fin1BoolEquivFin2_false, fin1BoolEquivFin2_true, phaseGate_apply]
  simp only [hiff1, hpair, hP]
  by_cases hc : y c = x c
  · rw [hc]
    by_cases hp : y t₁ = x t₁ ∧ y t₂ = x t₂ <;> cases x c <;> simp [hp]
  · by_cases hp : y t₁ = x t₁ ∧ y t₂ = x t₂ <;> simp [hc, hp]

private lemma isBlockDiag_ctrl1_c_t1 {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂)
    (h₁₂ : t₁ ≠ t₂) (U : Cslib.Quantum.Gate 1) :
    IsBlockDiag c t₁ t₂ (ctrl1 c t₁ h₁ U).val 1 (place1 (0 : Fin 2) U).val := by
  intro y x
  simp only [ctrl1_eq_multiCtrl, multiCtrl_apply, place1_apply, Finset.mem_singleton, forall_eq,
    Matrix.one_apply]
  have hiff1 : (∀ j : Fin 3, j ≠ t₁ → y j = x j) ↔ (y c = x c ∧ y t₂ = x t₂) := by
    constructor
    · intro h; exact ⟨h c h₁, h t₂ h₁₂.symm⟩
    · rintro ⟨hc, ht2⟩ j hj
      rcases fin3_cases h₁ h₂ h₁₂ j with rfl | rfl | rfl
      · exact hc
      · exact (hj rfl).elim
      · exact ht2
  have hiff2 : (∀ j : Fin 2, j ≠ 0 → ![y t₁, y t₂] j = ![x t₁, x t₂] j) ↔ y t₂ = x t₂ := by
    constructor
    · intro h; exact h 1 (by decide)
    · intro h j hj; fin_cases j
      · exact (hj rfl).elim
      · exact h
  have hpair : (![y t₁, y t₂] = ![x t₁, x t₂]) ↔ (y t₁ = x t₁ ∧ y t₂ = x t₂) := by
    simp [funext_iff, Fin.forall_fin_two]
  simp only [hiff1, hiff2, hpair]
  by_cases hc : y c = x c <;> by_cases ht2 : y t₂ = x t₂ <;> by_cases ht1 : y t₁ = x t₁ <;>
    cases x c <;> simp [hc, ht1, ht2]

private lemma isBlockDiag_ctrl1_c_t2 {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂)
    (h₁₂ : t₁ ≠ t₂) (U : Cslib.Quantum.Gate 1) :
    IsBlockDiag c t₁ t₂ (ctrl1 c t₂ h₂ U).val 1 (place1 (1 : Fin 2) U).val := by
  intro y x
  simp only [ctrl1_eq_multiCtrl, multiCtrl_apply, place1_apply, Finset.mem_singleton, forall_eq,
    Matrix.one_apply]
  have hiff1 : (∀ j : Fin 3, j ≠ t₂ → y j = x j) ↔ (y c = x c ∧ y t₁ = x t₁) := by
    constructor
    · intro h; exact ⟨h c h₂, h t₁ h₁₂⟩
    · rintro ⟨hc, ht1⟩ j hj
      rcases fin3_cases h₁ h₂ h₁₂ j with rfl | rfl | rfl
      · exact hc
      · exact ht1
      · exact (hj rfl).elim
  have hiff2 : (∀ j : Fin 2, j ≠ 1 → ![y t₁, y t₂] j = ![x t₁, x t₂] j) ↔ y t₁ = x t₁ := by
    constructor
    · intro h; exact h 0 (by decide)
    · intro h j hj; fin_cases j
      · exact h
      · exact (hj rfl).elim
  have hpair : (![y t₁, y t₂] = ![x t₁, x t₂]) ↔ (y t₁ = x t₁ ∧ y t₂ = x t₂) := by
    simp [funext_iff, Fin.forall_fin_two]
  simp only [hiff1, hiff2, hpair]
  by_cases hc : y c = x c <;> by_cases ht2 : y t₂ = x t₂ <;> by_cases ht1 : y t₁ = x t₁ <;>
    cases x c <;> simp [hc, ht1, ht2]

private lemma isBlockDiag_ctrl1_t1_t2 {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂)
    (h₁₂ : t₁ ≠ t₂) (U : Cslib.Quantum.Gate 1) :
    IsBlockDiag c t₁ t₂ (ctrl1 t₁ t₂ h₁₂ U).val
      (ctrl1 (0 : Fin 2) 1 (by decide) U).val (ctrl1 (0 : Fin 2) 1 (by decide) U).val := by
  intro y x
  simp only [ctrl1_eq_multiCtrl, multiCtrl_apply, Finset.mem_singleton, forall_eq]
  have hiff1 : (∀ j : Fin 3, j ≠ t₂ → y j = x j) ↔ (y c = x c ∧ y t₁ = x t₁) := by
    constructor
    · intro h; exact ⟨h c h₂, h t₁ h₁₂⟩
    · rintro ⟨hc, ht1⟩ j hj
      rcases fin3_cases h₁ h₂ h₁₂ j with rfl | rfl | rfl
      · exact hc
      · exact ht1
      · exact (hj rfl).elim
  have hiff2 : (∀ j : Fin 2, j ≠ 1 → ![y t₁, y t₂] j = ![x t₁, x t₂] j) ↔ y t₁ = x t₁ := by
    constructor
    · intro h; exact h 0 (by decide)
    · intro h j hj; fin_cases j
      · exact h
      · exact (hj rfl).elim
  simp only [hiff1, hiff2]
  by_cases hc : y c = x c <;> by_cases ht1 : y t₁ = x t₁ <;> cases x c <;> simp [hc, ht1]

private lemma isBlockDiag_ctrl1_t2_t1 {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂)
    (h₁₂ : t₁ ≠ t₂) (U : Cslib.Quantum.Gate 1) :
    IsBlockDiag c t₁ t₂ (ctrl1 t₂ t₁ h₁₂.symm U).val
      (ctrl1 (1 : Fin 2) 0 (by decide) U).val (ctrl1 (1 : Fin 2) 0 (by decide) U).val := by
  intro y x
  simp only [ctrl1_eq_multiCtrl, multiCtrl_apply, Finset.mem_singleton, forall_eq]
  have hiff1 : (∀ j : Fin 3, j ≠ t₁ → y j = x j) ↔ (y c = x c ∧ y t₂ = x t₂) := by
    constructor
    · intro h; exact ⟨h c h₁, h t₂ h₁₂.symm⟩
    · rintro ⟨hc, ht2⟩ j hj
      rcases fin3_cases h₁ h₂ h₁₂ j with rfl | rfl | rfl
      · exact hc
      · exact (hj rfl).elim
      · exact ht2
  have hiff2 : (∀ j : Fin 2, j ≠ 0 → ![y t₁, y t₂] j = ![x t₁, x t₂] j) ↔ y t₂ = x t₂ := by
    constructor
    · intro h; exact h 1 (by decide)
    · intro h j hj; fin_cases j
      · exact (hj rfl).elim
      · exact h
  simp only [hiff1, hiff2]
  by_cases hc : y c = x c <;> by_cases ht2 : y t₂ = x t₂ <;> cases x c <;> simp [hc, ht2]

/-- Core `|0⟩_c` cancellation identity (`main.tex:825-835`):
`[X]^0_1 · [Z]^1_0 · [iY]^0_1 = I₄`. -/
private lemma cnot_cz_ciY_eq_one :
    cnotAt (0 : Fin 2) 1 (by decide) *
      ctrl1 (1 : Fin 2) 0 (by decide) (piRotGate isUnitVec_eZ) *
      ctrl1 (0 : Fin 2) 1 (by decide)
        (phaseMulGate (Real.pi / 2) (piRotGate isUnitVec_eY)) = 1 := by
  have hcz_symm :
      ctrl1 (1 : Fin 2) 0 (by decide) (piRotGate isUnitVec_eZ) =
        ctrl1 (0 : Fin 2) 1 (by decide) (piRotGate isUnitVec_eZ) := by
    apply Subtype.ext; ext y x
    rw [ctrl1_eq_multiCtrl, ctrl1_eq_multiCtrl, multiCtrl_apply, multiCtrl_apply]
    have hZ (a b : Bool) : (piRotGate isUnitVec_eZ).val (fun _ => a) (fun _ => b) =
        if a = b then if a then -1 else 1 else 0 := by
      rw [piRotGate_val_apply]
      cases a <;> cases b <;>
        simp [fin1BoolEquivFin2_false, fin1BoolEquivFin2_true, piRot_apply, eZ_zero, eZ_one,
          eZ_two]
    cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;>
      simp [Fin.forall_fin_two, hZ, hy0, hy1, hx0, hx1]
  have hXZY : Cslib.Quantum.Gate.not * piRotGate isUnitVec_eZ *
      phaseMulGate (Real.pi / 2) (piRotGate isUnitVec_eY) = 1 := by
    have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
      rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by ring,
        Complex.exp_mul_I]; simp
    apply Subtype.ext; ext y x
    rw [← piRotGate_eX_eq_not, Submonoid.coe_mul, Submonoid.coe_mul, phaseMulGate_val,
      piRotGate_eq_gate1, piRotGate_eq_gate1, piRotGate_eq_gate1, Matrix.mul_smul,
      Matrix.smul_apply, smul_eq_mul, hexp]
    simp only [Matrix.mul_apply, gate1OfUnitary_apply]
    have hsum : ∀ f : (Fin 1 → Bool) → ℂ, ∑ z, f z = f (fun _ => true) + f (fun _ => false) := by
      intro f
      let eqv1 : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
      rw [← Fintype.sum_equiv eqv1 _ f (fun _ => rfl), Fintype.sum_bool]
      rfl
    simp_rw [hsum]
    have hy : y = (fun _ => y 0) := funext fun i => by fin_cases i; rfl
    have hx : x = (fun _ => x 0) := funext fun i => by fin_cases i; rfl
    rw [hy, hx, Submonoid.coe_one, Matrix.one_apply]
    cases hy0 : y 0 <;> cases hx0 : x 0 <;>
      simp [fin1BoolEquivFin2_false, fin1BoolEquivFin2_true, piRot_apply, eX_zero, eX_one, eX_two,
        eY_zero, eY_one, eY_two, eZ_zero, eZ_one, eZ_two, funext_iff]
  have hmul_ctrl (A B : Cslib.Quantum.Gate 1) :
      ctrl1 (0 : Fin 2) 1 (by decide) A * ctrl1 (0 : Fin 2) 1 (by decide) B =
        ctrl1 (0 : Fin 2) 1 (by decide) (A * B) := by
    have hctrl (G : Cslib.Quantum.Gate 1) (p q : Fin 2 → Bool) :
        (ctrl1 (0 : Fin 2) 1 (by decide) G).val p q =
          if p 0 = q 0 then
            if q 0 then G.val (fun _ => p 1) (fun _ => q 1)
            else if p 1 = q 1 then 1 else 0
          else 0 := by
      rw [ctrl1_eq_multiCtrl, multiCtrl_apply]
      have hiff : (∀ j : Fin 2, j ≠ 1 → p j = q j) ↔ p 0 = q 0 := by
        simp [Fin.forall_fin_two]
      simp only [Finset.mem_singleton, forall_eq, hiff]
    apply Subtype.ext; ext y x
    rw [Submonoid.coe_mul, Matrix.mul_apply, hctrl (A * B),
      Finset.sum_congr rfl fun z _ => by rw [hctrl A y z, hctrl B z x]]
    let eqv : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun z => (z 0, z 1)
        invFun := fun p => ![p.1, p.2]
        left_inv := fun z => by ext i; fin_cases i <;> rfl
        right_inv := fun p => rfl }
    have hsum :
        (∑ z : Fin 2 → Bool,
          (if y 0 = z 0 then
            if z 0 then A.val (fun _ => y 1) (fun _ => z 1)
            else if y 1 = z 1 then 1 else 0
          else 0) *
          (if z 0 = x 0 then
            if x 0 then B.val (fun _ => z 1) (fun _ => x 1)
            else if z 1 = x 1 then 1 else 0
          else 0)) =
        ∑ b₀ : Bool, ∑ b₁ : Bool,
          (if y 0 = b₀ then
            if b₀ then A.val (fun _ => y 1) (fun _ => b₁)
            else if y 1 = b₁ then 1 else 0
          else 0) *
          (if b₀ = x 0 then
            if x 0 then B.val (fun _ => b₁) (fun _ => x 1)
            else if b₁ = x 1 then 1 else 0
          else 0) :=
      (Fintype.sum_equiv eqv _ (fun p =>
        (if y 0 = p.1 then
          if p.1 then A.val (fun _ => y 1) (fun _ => p.2)
          else if y 1 = p.2 then 1 else 0
        else 0) *
        (if p.1 = x 0 then
          if x 0 then B.val (fun _ => p.2) (fun _ => x 1)
          else if p.2 = x 1 then 1 else 0
        else 0)) (fun _ => rfl)).trans (Fintype.sum_prod_type _)
    rw [hsum, Fintype.sum_bool]
    cases hy0 : y 0 <;> cases hx0 : x 0
    · simp only [↓reduceIte, Bool.false_eq_true, zero_mul, Finset.sum_const_zero,
        zero_add, Fintype.sum_bool]
      cases y 1 <;> cases x 1 <;> simp
    · simp
    · simp
    · simp only [↓reduceIte, Bool.true_eq_false, zero_mul, Finset.sum_const_zero,
        add_zero, Fintype.sum_bool]
      have hAB : (A * B).val (fun _ => y 1) (fun _ => x 1) =
          A.val (fun _ => y 1) (fun _ => true) * B.val (fun _ => true) (fun _ => x 1) +
          A.val (fun _ => y 1) (fun _ => false) * B.val (fun _ => false) (fun _ => x 1) := by
        rw [Submonoid.coe_mul, Matrix.mul_apply]
        let eqv1 : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
        rw [← Fintype.sum_equiv eqv1 _
          (fun z => A.val (fun _ => y 1) z * B.val z (fun _ => x 1)) (fun _ => rfl),
          Fintype.sum_bool]
        rfl
      exact hAB.symm
  rw [← ctrl1_not_eq_cnotAt, hcz_symm, hmul_ctrl, hmul_ctrl, hXZY]
  apply Subtype.ext; ext y x
  rw [ctrl1_eq_multiCtrl, multiCtrl_apply]
  have h1 (a b : Bool) : (1 : Cslib.Quantum.Gate 1).val (fun _ => a) (fun _ => b) =
      if a = b then 1 else 0 := by
    change (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => a) (fun _ => b) = _
    rw [Matrix.one_apply]
    exact if_congr ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩ rfl rfl
  have h12 : (1 : Cslib.Quantum.Gate 2).val y x = if y = x then 1 else 0 := by
    change (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x = _
    rw [Matrix.one_apply]
  rw [h12]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;>
    simp [Fin.forall_fin_two, funext_iff, hy0, hy1, hx0, hx1, h1]

/-- Exact operator equality `qc:CU4_a2a = [V]^c_{t₁, t₂}` whenever `V = e^{iϕ} • su4OursGate`. -/
theorem cu4A2AOperator_eq_ctrl2 {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂) (h₁₂ : t₁ ≠ t₂)
    (V : Cslib.Quantum.Gate 2) (ϕ : ℝ) (U₁ U₂ : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    {v₁ v₂ v₃ v₄ v₅ v₆ v₇ : Fin 3 → ℝ}
    (hv₁ : IsUnitVec v₁) (hv₂ : IsUnitVec v₂) (hv₃ : IsUnitVec v₃) (hv₄ : IsUnitVec v₄)
    (hv₅ : IsUnitVec v₅) (hv₆ : IsUnitVec v₆) (hv₇ : IsUnitVec v₇)
    (hV : (V : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      Complex.exp (Complex.I * (ϕ : ℂ)) •
        (su4OursGate U₁ U₂ hv₁ hv₂ hv₃ hv₄ hv₅ hv₆ hv₇ :
          Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)) :
    cu4A2AOperator h₁ h₂ h₁₂ ϕ U₁ U₂ hv₁ hv₂ hv₃ hv₄ hv₅ hv₆ hv₇ =
      ctrl2 c t₁ t₂ h₁ h₂ h₁₂ V := by
  let gU₁ : Cslib.Quantum.Gate 1 := gate1OfUnitary ⟨U₁.1, U₁.2.1⟩
  let gU₂ : Cslib.Quantum.Gate 1 := gate1OfUnitary ⟨U₂.1, U₂.2.1⟩
  let gIY : Cslib.Quantum.Gate 1 := phaseMulGate (Real.pi / 2) (piRotGate isUnitVec_eY)
  have hBD : IsBlockDiag c t₁ t₂
      (cu4A2AOperator h₁ h₂ h₁₂ ϕ U₁ U₂ hv₁ hv₂ hv₃ hv₄ hv₅ hv₆ hv₇).val
      (1 * 1 * (place1 (0 : Fin 2) gU₁⁻¹).val * (place1 (1 : Fin 2) gU₂⁻¹).val *
        (ctrl1 (0 : Fin 2) 1 (by decide) Cslib.Quantum.Gate.not).val * 1 *
        (ctrl1 (1 : Fin 2) 0 (by decide) (piRotGate isUnitVec_eZ)).val * 1 * 1 *
        (ctrl1 (0 : Fin 2) 1 (by decide) gIY).val * 1 *
        (place1 (0 : Fin 2) gU₁).val * (place1 (1 : Fin 2) gU₂).val * 1 * 1)
      ((place1 (0 : Fin 2) (piRotGate hv₆)).val * (place1 (1 : Fin 2) (piRotGate hv₇)).val *
        (place1 (0 : Fin 2) gU₁⁻¹).val * (place1 (1 : Fin 2) gU₂⁻¹).val *
        (ctrl1 (0 : Fin 2) 1 (by decide) Cslib.Quantum.Gate.not).val *
        (place1 (0 : Fin 2) (piRotGate hv₅)).val *
        (ctrl1 (1 : Fin 2) 0 (by decide) (piRotGate isUnitVec_eZ)).val *
        (place1 (0 : Fin 2) (piRotGate hv₃)).val * (place1 (1 : Fin 2) (piRotGate hv₄)).val *
        (ctrl1 (0 : Fin 2) 1 (by decide) gIY).val *
        (Complex.exp (Complex.I * (ϕ : ℂ)) • (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)) *
        (place1 (0 : Fin 2) gU₁).val * (place1 (1 : Fin 2) gU₂).val *
        (place1 (0 : Fin 2) (piRotGate hv₁)).val * (place1 (1 : Fin 2) (piRotGate hv₂)).val) := by
    rw [cu4A2AOperator, ← ctrl1_not_eq_cnotAt]
    simp only [Submonoid.coe_mul]
    let bm := @isBlockDiag_mul c t₁ t₂ h₁ h₂ h₁₂
    exact bm (bm (bm (bm (bm (bm (bm (bm (bm (bm (bm (bm (bm (bm
      (isBlockDiag_ctrl1_c_t1 h₁ h₂ h₁₂ (piRotGate hv₆))
      (isBlockDiag_ctrl1_c_t2 h₁ h₂ h₁₂ (piRotGate hv₇)))
      (isBlockDiag_place1_t1 h₁ h₂ h₁₂ gU₁⁻¹))
      (isBlockDiag_place1_t2 h₁ h₂ h₁₂ gU₂⁻¹))
      (isBlockDiag_ctrl1_t1_t2 h₁ h₂ h₁₂ Cslib.Quantum.Gate.not))
      (isBlockDiag_ctrl1_c_t1 h₁ h₂ h₁₂ (piRotGate hv₅)))
      (isBlockDiag_ctrl1_t2_t1 h₁ h₂ h₁₂ (piRotGate isUnitVec_eZ)))
      (isBlockDiag_ctrl1_c_t1 h₁ h₂ h₁₂ (piRotGate hv₃)))
      (isBlockDiag_ctrl1_c_t2 h₁ h₂ h₁₂ (piRotGate hv₄)))
      (isBlockDiag_ctrl1_t1_t2 h₁ h₂ h₁₂ gIY))
      (isBlockDiag_place1_c_phase h₁ h₂ h₁₂ ϕ))
      (isBlockDiag_place1_t1 h₁ h₂ h₁₂ gU₁))
      (isBlockDiag_place1_t2 h₁ h₂ h₁₂ gU₂))
      (isBlockDiag_ctrl1_c_t1 h₁ h₂ h₁₂ (piRotGate hv₁)))
      (isBlockDiag_ctrl1_c_t2 h₁ h₂ h₁₂ (piRotGate hv₂))
  have hB0 :
      (1 * 1 * (place1 (0 : Fin 2) gU₁⁻¹).val * (place1 (1 : Fin 2) gU₂⁻¹).val *
        (ctrl1 (0 : Fin 2) 1 (by decide) Cslib.Quantum.Gate.not).val * 1 *
        (ctrl1 (1 : Fin 2) 0 (by decide) (piRotGate isUnitVec_eZ)).val * 1 * 1 *
        (ctrl1 (0 : Fin 2) 1 (by decide) gIY).val * 1 *
        (place1 (0 : Fin 2) gU₁).val * (place1 (1 : Fin 2) gU₂).val * 1 * 1) = 1 := by
    simp only [one_mul, mul_one, ctrl1_not_eq_cnotAt]
    have hprod :
        place1 (0 : Fin 2) gU₁⁻¹ * place1 (1 : Fin 2) gU₂⁻¹ *
          cnotAt (0 : Fin 2) 1 (by decide) *
          ctrl1 (1 : Fin 2) 0 (by decide) (piRotGate isUnitVec_eZ) *
          ctrl1 (0 : Fin 2) 1 (by decide) gIY *
          place1 (0 : Fin 2) gU₁ * place1 (1 : Fin 2) gU₂ = 1 := by
      calc place1 (0 : Fin 2) gU₁⁻¹ * place1 (1 : Fin 2) gU₂⁻¹ *
            cnotAt (0 : Fin 2) 1 (by decide) *
            ctrl1 (1 : Fin 2) 0 (by decide) (piRotGate isUnitVec_eZ) *
            ctrl1 (0 : Fin 2) 1 (by decide) gIY *
            place1 (0 : Fin 2) gU₁ * place1 (1 : Fin 2) gU₂
        _ = place1 (0 : Fin 2) gU₁⁻¹ * place1 (1 : Fin 2) gU₂⁻¹ *
              (cnotAt (0 : Fin 2) 1 (by decide) *
                ctrl1 (1 : Fin 2) 0 (by decide) (piRotGate isUnitVec_eZ) *
                ctrl1 (0 : Fin 2) 1 (by decide) gIY) *
              place1 (0 : Fin 2) gU₁ * place1 (1 : Fin 2) gU₂ := by simp [mul_assoc]
        _ = place1 (0 : Fin 2) gU₁⁻¹ *
              (place1 (1 : Fin 2) gU₂⁻¹ * place1 (0 : Fin 2) gU₁) *
              place1 (1 : Fin 2) gU₂ := by
              rw [cnot_cz_ciY_eq_one, mul_one]; simp [mul_assoc]
        _ = (place1 (0 : Fin 2) gU₁⁻¹ * place1 (0 : Fin 2) gU₁) *
              (place1 (1 : Fin 2) gU₂⁻¹ * place1 (1 : Fin 2) gU₂) := by
              rw [place1_comm (by decide : (1 : Fin 2) ≠ 0)]; simp
        _ = 1 := by simp
    simpa only [Submonoid.coe_mul, Submonoid.coe_one] using congrArg Subtype.val hprod
  have hB1 :
      ((place1 (0 : Fin 2) (piRotGate hv₆)).val * (place1 (1 : Fin 2) (piRotGate hv₇)).val *
        (place1 (0 : Fin 2) gU₁⁻¹).val * (place1 (1 : Fin 2) gU₂⁻¹).val *
        (ctrl1 (0 : Fin 2) 1 (by decide) Cslib.Quantum.Gate.not).val *
        (place1 (0 : Fin 2) (piRotGate hv₅)).val *
        (ctrl1 (1 : Fin 2) 0 (by decide) (piRotGate isUnitVec_eZ)).val *
        (place1 (0 : Fin 2) (piRotGate hv₃)).val * (place1 (1 : Fin 2) (piRotGate hv₄)).val *
        (ctrl1 (0 : Fin 2) 1 (by decide) gIY).val *
        (Complex.exp (Complex.I * (ϕ : ℂ)) • (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)) *
        (place1 (0 : Fin 2) gU₁).val * (place1 (1 : Fin 2) gU₂).val *
        (place1 (0 : Fin 2) (piRotGate hv₁)).val * (place1 (1 : Fin 2) (piRotGate hv₂)).val) =
      V.val := by
    rw [hV, su4OursGate, ctrl1_not_eq_cnotAt]
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, Submonoid.coe_mul]
    rfl
  rw [hB0, hB1] at hBD
  have hBD2 := isBlockDiag_ctrl2 h₁ h₂ h₁₂ V
  apply Subtype.ext; ext y x
  rw [hBD y x, hBD2 y x]

/-- Entrywise action of `ctrl2 c t₁ t₂ h₁ h₂ h₁₂ V` on `Fin 3 → Bool`. -/
theorem ctrl2_apply {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂) (h₁₂ : t₁ ≠ t₂)
    (V : Cslib.Quantum.Gate 2) (y x : Fin 3 → Bool) :
    (ctrl2 c t₁ t₂ h₁ h₂ h₁₂ V).val y x =
      if y c = x c then
        if x c then V.val ![y t₁, y t₂] ![x t₁, x t₂]
        else if y t₁ = x t₁ ∧ y t₂ = x t₂ then 1 else 0
      else 0 := by
  rw [isBlockDiag_ctrl2 h₁ h₂ h₁₂ V y x]
  by_cases hc : y c = x c
  · simp only [eq_true hc, ↓reduceIte]
    cases x c
    · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.one_apply]
      have hiff : (![y t₁, y t₂] = ![x t₁, x t₂]) ↔ (y t₁ = x t₁ ∧ y t₂ = x t₂) := by
        simp [funext_iff, Fin.forall_fin_two]
      exact if_congr hiff rfl rfl
    · simp
  · simp [hc]

/-- A controlled gate on `(c, t₁)` commutes with a single-qubit gate on a third wire `t₂`. -/
theorem ctrl1_place1_comm {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂) (h₁₂ : t₁ ≠ t₂)
    (U G : Cslib.Quantum.Gate 1) :
    ctrl1 c t₁ h₁ U * place1 t₂ G = place1 t₂ G * ctrl1 c t₁ h₁ U := by
  have hL := isBlockDiag_mul h₁ h₂ h₁₂
    (isBlockDiag_ctrl1_c_t1 h₁ h₂ h₁₂ U) (isBlockDiag_place1_t2 h₁ h₂ h₁₂ G)
  have hR := isBlockDiag_mul h₁ h₂ h₁₂
    (isBlockDiag_place1_t2 h₁ h₂ h₁₂ G) (isBlockDiag_ctrl1_c_t1 h₁ h₂ h₁₂ U)
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, hL y x, hR y x]
  have hpc := congrArg Subtype.val (place1_comm (by decide : (0 : Fin 2) ≠ 1) U G)
  simp only [Submonoid.coe_mul] at hpc
  simp only [one_mul, mul_one, hpc]

/-- Two controlled gates sharing control wire `c` with distinct targets `t₁ ≠ t₂` commute. -/
theorem ctrl1_ctrl1_same_ctrl_comm {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂) (h₁₂ : t₁ ≠ t₂)
    (U V : Cslib.Quantum.Gate 1) :
    ctrl1 c t₁ h₁ U * ctrl1 c t₂ h₂ V = ctrl1 c t₂ h₂ V * ctrl1 c t₁ h₁ U := by
  have hL := isBlockDiag_mul h₁ h₂ h₁₂
    (isBlockDiag_ctrl1_c_t1 h₁ h₂ h₁₂ U) (isBlockDiag_ctrl1_c_t2 h₁ h₂ h₁₂ V)
  have hR := isBlockDiag_mul h₁ h₂ h₁₂
    (isBlockDiag_ctrl1_c_t2 h₁ h₂ h₁₂ V) (isBlockDiag_ctrl1_c_t1 h₁ h₂ h₁₂ U)
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, hL y x, hR y x]
  have hpc := congrArg Subtype.val (place1_comm (by decide : (0 : Fin 2) ≠ 1) U V)
  simp only [Submonoid.coe_mul] at hpc
  simp only [one_mul, hpc]

/-- Any diagonal single-qubit gate placed on the control wire `c` commutes with `ctrl1 c t h U`. -/
theorem place1_diag_comm_ctrl1 {n : ℕ} {c t : Fin n} (h : c ≠ t)
    (D U : Cslib.Quantum.Gate 1)
    (hD : ∀ a b : Bool, a ≠ b → D.val (fun _ => a) (fun _ => b) = 0) :
    place1 c D * ctrl1 c t h U = ctrl1 c t h U * place1 c D := by
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single y, Finset.sum_eq_single x]
  · simp only [place1_apply, ctrl1_eq_multiCtrl, multiCtrl_apply, Finset.mem_singleton, forall_eq]
    by_cases hoff : ∀ j : Fin n, j ≠ t → y j = x j
    · have hyc : y c = x c := hoff c h
      simp only [eq_true hoff, ↓reduceIte, hyc, mul_comm]
    · simp [eq_false hoff]
  · intro z _ hne
    rw [place1_apply]
    by_cases h1 : ∀ j : Fin n, j ≠ c → z j = x j
    · have hzc : z c ≠ x c := fun heq =>
        hne (funext fun j => if hj : j = c then hj ▸ heq else h1 j hj)
      simp [eq_true h1, hD _ _ hzc]
    · simp [eq_false h1]
  · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro z _ hne
    rw [place1_apply]
    by_cases h1 : ∀ j : Fin n, j ≠ c → y j = z j
    · have hzc : y c ≠ z c := fun heq =>
        hne (funext fun j => if hj : j = c then (hj ▸ heq).symm else (h1 j hj).symm)
      simp [eq_true h1, hD _ _ hzc]
    · simp [eq_false h1]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- `Circuit.matrix` reverses list append: `(C ++ D).matrix = D.matrix * C.matrix`. -/
theorem circuit_matrix_append {n : ℕ} (C D : Cslib.Quantum.Circuit n) :
    (C ++ D).matrix = D.matrix * C.matrix := by
  induction C with
  | nil => simp [Cslib.Quantum.Circuit.matrix_nil]
  | cons g C ih =>
    simp only [List.cons_append, Cslib.Quantum.Circuit.matrix_cons, ih, mul_assoc]

/-- Exact 1-CNOT circuit snippet implementing `[e^{iψ} Π(v)]^c_t` on an `n`-qubit register
via Circuit 1 (`circuit_crpi`). -/
@[expose] noncomputable def crpiSnippet {n : ℕ} (c t : Fin n) (h : c ≠ t) (ψ : ℝ)
    {v : Fin 3 → ℝ} (hv : IsUnitVec v) : Cslib.Quantum.Circuit n :=
  let hM := (midpointAxes_nonempty hv isUnitVec_eX).choose_spec
  [mkGate1 t (piRotGate hM.1), mkCNOT c t h, mkGate1 c (phaseGateU ψ),
    mkGate1 t (piRotGate hM.1)]

/-- Matrix semantics of `crpiSnippet`. -/
theorem crpiSnippet_matrix {n : ℕ} (c t : Fin n) (h : c ≠ t) (ψ : ℝ)
    {v : Fin 3 → ℝ} (hv : IsUnitVec v) :
    (crpiSnippet c t h ψ hv).matrix = ctrl1 c t h (phaseMulGate ψ (piRotGate hv)) := by
  simp only [crpiSnippet, Cslib.Quantum.Circuit.matrix_cons, Cslib.Quantum.Circuit.matrix_nil,
    one_mul, mkGate1_matrix, mkCNOT_matrix]
  rw [circuit_crpi c t h ψ hv (midpointAxes_nonempty hv isUnitVec_eX).choose_spec]

/-- `crpiSnippet` uses only single-qubit and CNOT gates. -/
theorem crpiSnippet_uses {n : ℕ} (c t : Fin n) (h : c ≠ t) (ψ : ℝ)
    {v : Fin 3 → ℝ} (hv : IsUnitVec v) :
    UsesOnlySingleQubitAndCNOT (crpiSnippet c t h ψ hv) := by
  intro g hg
  simp only [crpiSnippet, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (isCNOTGate_mkCNOT c t h)
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- `crpiSnippet` uses exactly `1` CNOT gate. -/
theorem crpiSnippet_cnotCount {n : ℕ} (c t : Fin n) (h : c ≠ t) (ψ : ℝ)
    {v : Fin 3 → ℝ} (hv : IsUnitVec v) :
    cnotCount (crpiSnippet c t h ψ hv) = 1 := by
  simp only [crpiSnippet, cnotCount_cons, cnotCount_nil, isCNOTGate_mkCNOT,
    not_isCNOTGate_mkGate1, ↓reduceIte]

/-- `crpiSnippet` is LNN whenever `|c - t| = 1`. -/
theorem crpiSnippet_isLNN {n : ℕ} (c t : Fin n) (h : c ≠ t)
    (hadj : Int.natAbs ((c : ℤ) - (t : ℤ)) = 1) (ψ : ℝ)
    {v : Fin 3 → ℝ} (hv : IsUnitVec v) :
    IsLNN (crpiSnippet c t h ψ hv) := by
  intro g hg
  simp only [crpiSnippet, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, hadj⟩
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- Exact 1-CNOT circuit snippet implementing `[Π(v)]^c_t` (with `ψ = 0`). -/
@[expose] noncomputable def crpi0Snippet {n : ℕ} (c t : Fin n) (h : c ≠ t)
    {v : Fin 3 → ℝ} (hv : IsUnitVec v) : Cslib.Quantum.Circuit n :=
  let hM := (midpointAxes_nonempty hv isUnitVec_eX).choose_spec
  [mkGate1 t (piRotGate hM.1), mkCNOT c t h, mkGate1 t (piRotGate hM.1)]

/-- Matrix semantics of `crpi0Snippet`. -/
theorem crpi0Snippet_matrix {n : ℕ} (c t : Fin n) (h : c ≠ t)
    {v : Fin 3 → ℝ} (hv : IsUnitVec v) :
    (crpi0Snippet c t h hv).matrix = ctrl1 c t h (piRotGate hv) := by
  have h1 := circuit_crpi c t h 0 hv (midpointAxes_nonempty hv isUnitVec_eX).choose_spec
  have hP0 : phaseGateU 0 = 1 := by
    apply Subtype.ext; ext y x
    rw [phaseGateU_val_apply, Submonoid.coe_one, Matrix.one_apply]
    have hy : y = (fun _ => y 0) := funext fun i => by fin_cases i; rfl
    have hx : x = (fun _ => x 0) := funext fun i => by fin_cases i; rfl
    rw [hy, hx]
    cases hy0 : y 0 <;> cases hx0 : x 0 <;>
      simp [fin1BoolEquivFin2_false, fin1BoolEquivFin2_true, phaseGate_apply, funext_iff]
  have hph0 : phaseMulGate 0 (piRotGate hv) = piRotGate hv := by
    apply Subtype.ext; simp [phaseMulGate_val]
  rw [hP0, map_one, mul_one, hph0] at h1
  simp only [crpi0Snippet, Cslib.Quantum.Circuit.matrix_cons, Cslib.Quantum.Circuit.matrix_nil,
    one_mul, mkGate1_matrix, mkCNOT_matrix]
  rw [h1]

/-- Conjugation expansion of `[Π(v)]^c_t` via the chosen midpoint axis. -/
lemma ctrl1_piRot_eq_midpoint_conj {n : ℕ} (c t : Fin n) (h : c ≠ t)
    {v : Fin 3 → ℝ} (hv : IsUnitVec v) :
    let hM := (midpointAxes_nonempty hv isUnitVec_eX).choose_spec
    ctrl1 c t h (piRotGate hv) =
      place1 t (piRotGate hM.1) * cnotAt c t h * place1 t (piRotGate hM.1) := by
  have h1 := (crpi0Snippet_matrix c t h hv).symm
  simp only [crpi0Snippet, Cslib.Quantum.Circuit.matrix_cons, Cslib.Quantum.Circuit.matrix_nil,
    one_mul, mkGate1_matrix, mkCNOT_matrix] at h1
  simpa only [mul_assoc] using h1

/-- `crpi0Snippet` uses only single-qubit and CNOT gates. -/
theorem crpi0Snippet_uses {n : ℕ} (c t : Fin n) (h : c ≠ t)
    {v : Fin 3 → ℝ} (hv : IsUnitVec v) :
    UsesOnlySingleQubitAndCNOT (crpi0Snippet c t h hv) := by
  intro g hg
  simp only [crpi0Snippet, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (isCNOTGate_mkCNOT c t h)
  · exact Or.inl rfl

/-- `crpi0Snippet` uses exactly `1` CNOT gate. -/
theorem crpi0Snippet_cnotCount {n : ℕ} (c t : Fin n) (h : c ≠ t)
    {v : Fin 3 → ℝ} (hv : IsUnitVec v) :
    cnotCount (crpi0Snippet c t h hv) = 1 := by
  simp only [crpi0Snippet, cnotCount_cons, cnotCount_nil, isCNOTGate_mkCNOT,
    not_isCNOTGate_mkGate1, ↓reduceIte]

/-- `crpi0Snippet` is LNN whenever `|c - t| = 1`. -/
theorem crpi0Snippet_isLNN {n : ℕ} (c t : Fin n) (h : c ≠ t)
    (hadj : Int.natAbs ((c : ℤ) - (t : ℤ)) = 1)
    {v : Fin 3 → ℝ} (hv : IsUnitVec v) :
    IsLNN (crpi0Snippet c t h hv) := by
  intro g hg
  simp only [crpi0Snippet, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, hadj⟩
  · exact Or.inl rfl

/-- **Lemma 9 (`lem:CU4_a2a_lem`, `main.tex:815-837`)**: Any controlled two-qubit gate
`[V]^c_{t₁, t₂}` (`V ∈ U(4)`) on three distinct qubits `c, t₁, t₂ : Fin 3` can be implemented
exactly with `10` CNOT gates using the structure `qc:CU4_a2a` (with `v₁, v₂, v₄` on the `xy`-plane
and `v₃, v₅` on the `xz`-plane). -/
theorem lem_CU4_a2a_lem {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂) (h₁₂ : t₁ ≠ t₂)
    (V : Cslib.Quantum.Gate 2) :
    ∃ C : Cslib.Quantum.Circuit 3,
      UsesOnlySingleQubitAndCNOT C ∧ cnotCount C = 10 ∧
      C.matrix = ctrl2 c t₁ t₂ h₁ h₂ h₁₂ V := by
  obtain ⟨ϕ, U₁, U₂, v₁, v₂, v₃, v₄, v₅, v₆, v₇,
    hv₁, hv₂, hv₃, hv₄, hv₅, hv₆, hv₇, _, _, _, _, _, hV⟩ := lem_SU4_pi_rot V
  let gU₁ : Cslib.Quantum.Gate 1 := gate1OfUnitary ⟨U₁.1, U₁.2.1⟩
  let gU₂ : Cslib.Quantum.Gate 1 := gate1OfUnitary ⟨U₂.1, U₂.2.1⟩
  let C : Cslib.Quantum.Circuit 3 :=
    crpi0Snippet c t₂ h₂ hv₂ ++
    crpi0Snippet c t₁ h₁ hv₁ ++
    [mkGate1 t₂ gU₂, mkGate1 t₁ gU₁, mkGate1 c (phaseGateU ϕ)] ++
    crpiSnippet t₁ t₂ h₁₂ (Real.pi / 2) isUnitVec_eY ++
    crpi0Snippet c t₂ h₂ hv₄ ++
    crpi0Snippet c t₁ h₁ hv₃ ++
    crpi0Snippet t₂ t₁ h₁₂.symm isUnitVec_eZ ++
    crpi0Snippet c t₁ h₁ hv₅ ++
    [mkCNOT t₁ t₂ h₁₂, mkGate1 t₂ gU₂⁻¹, mkGate1 t₁ gU₁⁻¹] ++
    crpi0Snippet c t₂ h₂ hv₇ ++
    crpi0Snippet c t₁ h₁ hv₆
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
    · exact crpi0Snippet_uses c t₂ h₂ hv₂ g h
    · exact crpi0Snippet_uses c t₁ h₁ hv₁ g h
    · rcases h with rfl | rfl | rfl <;> exact Or.inl rfl
    · exact crpiSnippet_uses t₁ t₂ h₁₂ (Real.pi / 2) isUnitVec_eY g h
    · exact crpi0Snippet_uses c t₂ h₂ hv₄ g h
    · exact crpi0Snippet_uses c t₁ h₁ hv₃ g h
    · exact crpi0Snippet_uses t₂ t₁ h₁₂.symm isUnitVec_eZ g h
    · exact crpi0Snippet_uses c t₁ h₁ hv₅ g h
    · rcases h with rfl | rfl | rfl
      · exact Or.inr (isCNOTGate_mkCNOT t₁ t₂ h₁₂)
      · exact Or.inl rfl
      · exact Or.inl rfl
    · exact crpi0Snippet_uses c t₂ h₂ hv₇ g h
    · exact crpi0Snippet_uses c t₁ h₁ hv₆ g h
  · simp only [C, cnotCount_append, crpi0Snippet_cnotCount, crpiSnippet_cnotCount]
    simp only [cnotCount_cons, cnotCount_nil, isCNOTGate_mkCNOT,
      not_isCNOTGate_mkGate1, ↓reduceIte]
  · simp only [C, circuit_matrix_append, Cslib.Quantum.Circuit.matrix_cons,
      Cslib.Quantum.Circuit.matrix_nil, one_mul, mkGate1_matrix, mkCNOT_matrix,
      crpi0Snippet_matrix, crpiSnippet_matrix]
    rw [← cu4A2AOperator_eq_ctrl2 h₁ h₂ h₁₂ V ϕ U₁ U₂ hv₁ hv₂ hv₃ hv₄ hv₅ hv₆ hv₇ hV]
    simp only [cu4A2AOperator, mul_assoc]
    rfl

end Papers.arxiv_2402_12356
