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

public import Papers.arxiv_2402_12356.ControlledU4LNN
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Basic-Gate Conversion Lemmas & Unified Controlled-`U(4)` Skeleton (Section 3.2)

This module formalizes Lemmas 12–13 and the unified three-topology CNOT skeleton of Section 3.2
(`ssec:alt_imp`, `main.tex:924-1015`) of Ben Zindorf and Sougato Bose, *All You Need is pi:
Quantum Computing with Hermitian Gates* (`arXiv:2402.12356`):

## Main results

* `Papers.arxiv_2402_12356.lem_Cpi_dec_yz`: Lemma 12 (`lem:Cpi_dec_yz`) — decomposing any
  multi-controlled `π`-rotation into `[X]^C_t` conjugated by `R_z(φ) R_y(ψ)`.
* `Papers.arxiv_2402_12356.lem_Cpi_zz_yy`: Lemma 13 (`lem:Cpi_zz_yy`) — decomposing
  `[Π(R_σ(φ) τ)]^C_t` into `[Π(τ)]^C_t` conjugated by `R_σ(φ)` when `τ ⊥ σ`.
* `Papers.arxiv_2402_12356.exists_cu4Skeleton`: unified all-to-all (`10`-CNOT) and LNN
  (`13`-CNOT) controlled-`U(4)` skeleton used by Theorems 2–4 in `BasicGateDecomp`.

## References

* B. Zindorf and S. Bose, *All You Need is pi: Quantum Computing with Hermitian Gates*,
  arXiv:2402.12356 (Quantum **9** (2025), 1925, DOI: 10.22331/q-2025-12-02-1925).
-/

public section

open Matrix Complex Real
open scoped Matrix

namespace Papers.arxiv_2402_12356

/-! ### Basic single-qubit rotation & gate identities -/

private lemma blochRotGate_add {v : Fin 3 → ℝ} (hv : IsUnitVec v) (a b : ℝ) :
    blochRotGate hv a * blochRotGate hv b = blochRotGate hv (a + b) := by
  rw [blochRotGate_eq_gate1, blochRotGate_eq_gate1, blochRotGate_eq_gate1, ← map_mul]
  congr 1; apply Subtype.ext
  exact blochRot_add hv a b

private lemma blochRotGate_zero {v : Fin 3 → ℝ} (hv : IsUnitVec v) :
    blochRotGate hv 0 = 1 := by
  rw [blochRotGate_eq_gate1, ← map_one gate1OfUnitary]
  congr 1; apply Subtype.ext
  exact blochRot_zero v

private lemma blochRotGate_inv {v : Fin 3 → ℝ} (hv : IsUnitVec v) (a : ℝ) :
    (blochRotGate hv a)⁻¹ = blochRotGate hv (-a) := by
  apply inv_eq_of_mul_eq_one_left
  rw [blochRotGate_add, neg_add_cancel, blochRotGate_zero]

private lemma rotZGate_add (a b : ℝ) : rotZGate a * rotZGate b = rotZGate (a + b) :=
  blochRotGate_add isUnitVec_eZ a b

private lemma rotYGate_add (a b : ℝ) : rotYGate a * rotYGate b = rotYGate (a + b) :=
  blochRotGate_add isUnitVec_eY a b

lemma rotZGate_inv (a : ℝ) : (rotZGate a)⁻¹ = rotZGate (-a) :=
  blochRotGate_inv isUnitVec_eZ a

lemma rotYGate_inv (a : ℝ) : (rotYGate a)⁻¹ = rotYGate (-a) :=
  blochRotGate_inv isUnitVec_eY a

private lemma phaseGateU_eq_phaseMul_rotZ (ϕ : ℝ) :
    phaseGateU ϕ = phaseMulGate (ϕ / 2) (rotZGate ϕ) := by
  apply Subtype.ext; ext y x
  rw [phaseGateU_val_apply]
  change phaseGate ϕ (fin1BoolEquivFin2 y) (fin1BoolEquivFin2 x) =
    Complex.exp (Complex.I * ((ϕ / 2 : ℝ) : ℂ)) * (rotZGate ϕ).val y x
  rw [rotZGate_eq_blochRotGate, blochRotGate_val_apply]
  have hy : y = (fun _ => y 0) := funext fun i => by fin_cases i; rfl
  have hx : x = (fun _ => x 0) := funext fun i => by fin_cases i; rfl
  rw [hy, hx]
  have he0 : Complex.exp (Complex.I * ((ϕ : ℂ) / 2)) *
      (Complex.cos ((ϕ : ℂ) / 2) - Complex.I * Complex.sin ((ϕ : ℂ) / 2)) = 1 := by
    have h1 : Complex.cos ((ϕ : ℂ) / 2) - Complex.I * Complex.sin ((ϕ : ℂ) / 2) =
        Complex.exp (-(Complex.I * ((ϕ : ℂ) / 2))) := by
      rw [show -(Complex.I * ((ϕ : ℂ) / 2)) = (-((ϕ : ℂ) / 2)) * Complex.I by ring,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
    rw [h1, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have he1 : Complex.exp (Complex.I * ((ϕ : ℂ) / 2)) *
      (Complex.cos ((ϕ : ℂ) / 2) + Complex.I * Complex.sin ((ϕ : ℂ) / 2)) =
      Complex.exp (Complex.I * (ϕ : ℂ)) := by
    have h1 : Complex.cos ((ϕ : ℂ) / 2) + Complex.I * Complex.sin ((ϕ : ℂ) / 2) =
        Complex.exp (Complex.I * ((ϕ : ℂ) / 2)) := by
      rw [show Complex.I * ((ϕ : ℂ) / 2) = ((ϕ : ℂ) / 2) * Complex.I by ring,
        Complex.exp_mul_I]; ring
    rw [h1, ← Complex.exp_add]; congr 1; ring
  cases y 0 <;> cases x 0 <;>
    simp [fin1BoolEquivFin2_false, fin1BoolEquivFin2_true, phaseGate_apply, blochRot_apply,
      eZ_zero, eZ_one, eZ_two, he0, he1]

private lemma rotZGate_diag (ϕ : ℝ) (a b : Bool) (h : a ≠ b) :
    (rotZGate ϕ).val (fun _ => a) (fun _ => b) = 0 := by
  rw [rotZGate_eq_blochRotGate, blochRotGate_val_apply]
  cases a <;> cases b <;>
    simp_all [fin1BoolEquivFin2_false, fin1BoolEquivFin2_true, blochRot_apply, eZ_zero, eZ_one,
      eZ_two]

lemma place1_phaseMul {n : ℕ} (q : Fin n) (φ : ℝ) (G : Cslib.Quantum.Gate 1) :
    (place1 q (phaseMulGate φ G)).val =
      Complex.exp (Complex.I * (φ : ℂ)) • (place1 q G).val := by
  ext y x
  simp only [place1_apply, Matrix.smul_apply, smul_eq_mul]
  change (if ∀ j, j ≠ q → y j = x j then
      Complex.exp (Complex.I * (φ : ℂ)) * G.val (fun _ => y q) (fun _ => x q) else 0) = _
  split_ifs <;> simp

private lemma gate1_eq_phaseMul_of_mat (G H : Cslib.Quantum.Gate 1) (δ : ℝ)
    (h : (gate1OfUnitary.symm G : Matrix (Fin 2) (Fin 2) ℂ) =
      Complex.exp (Complex.I * (δ : ℂ)) • (gate1OfUnitary.symm H : Matrix (Fin 2) (Fin 2) ℂ)) :
    G = phaseMulGate δ H := by
  apply Subtype.ext; ext y x
  have hsub (K : Cslib.Quantum.Gate 1) :
      K.val y x = (gate1OfUnitary.symm K : Matrix (Fin 2) (Fin 2) ℂ)
        (fin1BoolEquivFin2 y) (fin1BoolEquivFin2 x) := by
    have hk := congrFun (congrFun (congrArg Subtype.val (gate1OfUnitary.apply_symm_apply K)) y) x
    simpa only [gate1OfUnitary_apply] using hk.symm
  rw [hsub G]
  change _ = Complex.exp (Complex.I * (δ : ℂ)) * H.val y x
  rw [hsub H]
  exact congrFun (congrFun h (fin1BoolEquivFin2 y)) (fin1BoolEquivFin2 x)

lemma exists_zyz_gate1 (G : Cslib.Quantum.Gate 1) :
    ∃ δ α β γ : ℝ, G = phaseMulGate δ (rotZGate α * rotYGate β * rotZGate γ) := by
  obtain ⟨δ, α, β, γ, h⟩ := exists_zyz_of_mem_U2 (gate1OfUnitary.symm G).2
  refine ⟨δ, α, β, γ, gate1_eq_phaseMul_of_mat G _ δ ?_⟩
  simpa only [rotZGate_eq_blochRotGate, rotYGate_eq_blochRotGate, blochRotGate_eq_gate1, ← map_mul,
    gate1OfUnitary.symm_apply_apply, Submonoid.coe_mul, rotZMat_eq_blochRot,
    rotYMat_eq_blochRot] using h

lemma exists_blochRot_gate1 (G : Cslib.Quantum.Gate 1) :
    ∃ (δ lam : ℝ) (v : Fin 3 → ℝ) (hv : IsUnitVec v), G = phaseMulGate δ (blochRotGate hv lam) := by
  obtain ⟨δ, lam, v, hv, h⟩ := exists_phase_blochRot_of_mem_U2 (gate1OfUnitary.symm G).2
  refine ⟨δ, lam, v, hv, gate1_eq_phaseMul_of_mat G _ δ ?_⟩
  simpa only [gate1OfUnitary_symm_blochRotGate] using h

lemma exists_two_piRot_gate1 (G : Cslib.Quantum.Gate 1) :
    ∃ (δ : ℝ) (v₁ v₂ : Fin 3 → ℝ) (hv₁ : IsUnitVec v₁) (hv₂ : IsUnitVec v₂),
      G = phaseMulGate δ (piRotGate hv₂ * piRotGate hv₁) := by
  obtain ⟨δ, v₁, v₂, hv₁, hv₂, _, h⟩ := exists_two_piRot_of_mem_U2 (gate1OfUnitary.symm G).2
  refine ⟨δ, v₁, v₂, hv₁, hv₂, gate1_eq_phaseMul_of_mat G _ δ ?_⟩
  simpa only [piRotGate_eq_gate1, ← map_mul, gate1OfUnitary.symm_apply_apply,
    Submonoid.coe_mul] using h

lemma place1_not_conj_cnot {n : ℕ} {c t : Fin n} (h : c ≠ t) :
    place1 t Cslib.Quantum.Gate.not * cnotAt c t h * place1 t Cslib.Quantum.Gate.not =
      cnotAt c t h := by
  have hinv : Cslib.Quantum.Gate.not⁻¹ = Cslib.Quantum.Gate.not := by
    apply inv_eq_of_mul_eq_one_left
    rw [← piRotGate_eX_eq_not, piRotGate_mul_self]
  have h3 : Cslib.Quantum.Gate.not * Cslib.Quantum.Gate.not * Cslib.Quantum.Gate.not =
      Cslib.Quantum.Gate.not := by
    rw [← piRotGate_eX_eq_not, piRotGate_mul_self, one_mul]
  rw [← ctrl1_not_eq_cnotAt, ctrl1_eq_multiCtrl]
  have hc := place1_conj_multiCtrl ({c} : Finset (Fin n)) t (by simp [h.symm])
    Cslib.Quantum.Gate.not Cslib.Quantum.Gate.not
  rw [hinv, h3] at hc
  exact hc

private lemma place1_swap_comm_third {a b d : Fin 3} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (U : Cslib.Quantum.Gate 1) :
    place1 d U * swapAt a b hab = swapAt a b hab * place1 d U := by
  have hswap3 : swapAt a b hab = cnotAt a b hab * cnotAt b a hab.symm * cnotAt a b hab := by
    calc swapAt a b hab
      _ = (cnotAt a b hab * cnotAt a b hab) * swapAt a b hab := by
            rw [cnotAt_mul_self hab, one_mul]
      _ = cnotAt a b hab * (cnotAt a b hab * swapAt a b hab) := by rw [mul_assoc]
      _ = cnotAt a b hab * (cnotAt b a hab.symm * cnotAt a b hab) := by
            rw [cnot_mul_swap_eq hab]
      _ = _ := by rw [← mul_assoc]
  have hc1 : place1 d U * cnotAt a b hab = cnotAt a b hab * place1 d U := by
    rw [← ctrl1_not_eq_cnotAt]
    exact (ctrl1_place1_comm hab had hbd Cslib.Quantum.Gate.not U).symm
  have hc2 : place1 d U * cnotAt b a hab.symm = cnotAt b a hab.symm * place1 d U := by
    rw [← ctrl1_not_eq_cnotAt]
    exact (ctrl1_place1_comm hab.symm hbd had Cslib.Quantum.Gate.not U).symm
  rw [hswap3]
  calc place1 d U * (cnotAt a b hab * cnotAt b a hab.symm * cnotAt a b hab)
    _ = (place1 d U * cnotAt a b hab) * cnotAt b a hab.symm * cnotAt a b hab := by
          simp only [mul_assoc]
    _ = cnotAt a b hab * (place1 d U * cnotAt b a hab.symm) * cnotAt a b hab := by
          rw [hc1]; simp only [mul_assoc]
    _ = cnotAt a b hab * cnotAt b a hab.symm * (place1 d U * cnotAt a b hab) := by
          rw [hc2]; simp only [mul_assoc]
    _ = (cnotAt a b hab * cnotAt b a hab.symm * cnotAt a b hab) * place1 d U := by
          rw [hc1]; simp only [mul_assoc]

/-! ### Lemmas 12 & 13 (`main.tex:928-953`) -/

/-- **Lemma 12 (`lem:Cpi_dec_yz`, `main.tex:928-939`)**: Any multi-controlled `π`-rotation
`[Π(v)]^C_t` can be implemented as `[R_z(φ)]_t [R_y(ψ)]_t [X]^C_t [R_y(-ψ)]_t [R_z(-φ)]_t`
for some angles `φ, ψ : ℝ`. -/
theorem lem_Cpi_dec_yz {n : ℕ} (C : Finset (Fin n)) (t : Fin n) (ht : t ∉ C)
    {v : Fin 3 → ℝ} (hv : IsUnitVec v) :
    ∃ φ ψ : ℝ,
      multiCtrl C t ht (piRotGate hv) =
        place1 t (rotZGate φ) * place1 t (rotYGate ψ) *
          multiCtrl C t ht Cslib.Quantum.Gate.not *
          place1 t (rotYGate (-ψ)) * place1 t (rotZGate (-φ)) := by
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := isUnitVec_iff_sq.mp hv
  have hv2_le : |v 2| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  set ψ : ℝ := -Real.arcsin (v 2)
  set z : ℂ := (v 0 : ℂ) + Complex.I * (v 1 : ℂ)
  set φ : ℝ := Complex.arg z
  have hsinψ : -Real.sin ψ = v 2 := by
    simp only [ψ, Real.sin_neg, neg_neg]
    exact Real.sin_arcsin (abs_le.mp hv2_le).1 (abs_le.mp hv2_le).2
  have hcosψ : Real.cos ψ = ‖z‖ := by
    simp only [ψ, Real.cos_neg, Real.cos_arcsin]
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, one_mul, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, mul_zero, zero_add]
    linarith
  have hz_eq : ((Real.cos ψ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) = z := by
    rw [hcosψ]
    exact Complex.norm_mul_exp_arg_mul_I z
  have hcos_cos : Real.cos ψ * Real.cos φ = v 0 := by
    have hre := congrArg Complex.re hz_eq
    rw [Complex.exp_mul_I] at hre
    simpa [z, Complex.cos_ofReal_re] using hre
  have hcos_sin : Real.cos ψ * Real.sin φ = v 1 := by
    have him := congrArg Complex.im hz_eq
    rw [Complex.exp_mul_I] at him
    simpa [z, Complex.cos_ofReal_re, Complex.sin_ofReal_re] using him
  have hmat :
      rotZMat φ * rotYMat ψ * piRot eX * rotYMat (-ψ) * rotZMat (-φ) = piRot v := by
    have hry : rotYMat ψ * piRot eX * rotYMat (-ψ) =
        !![(-(Real.sin ψ : ℂ)), (Real.cos ψ : ℂ); (Real.cos ψ : ℂ), (Real.sin ψ : ℂ)] := by
      have hsin2C : 2 * Complex.sin ((ψ : ℂ) / 2) * Complex.cos ((ψ : ℂ) / 2) =
          Complex.sin (ψ : ℂ) := by
        simpa [show 2 * ((ψ : ℂ) / 2) = (ψ : ℂ) by ring] using
          (Complex.sin_two_mul ((ψ : ℂ) / 2)).symm
      have hcos2C : Complex.cos ((ψ : ℂ) / 2) ^ 2 - Complex.sin ((ψ : ℂ) / 2) ^ 2 =
          Complex.cos (ψ : ℂ) := by
        simpa [show 2 * ((ψ : ℂ) / 2) = (ψ : ℂ) by ring] using
          (Complex.cos_two_mul' ((ψ : ℂ) / 2)).symm
      ext i j; fin_cases i <;> fin_cases j
      · simp only [rotYMat_eq_blochRot, blochRot_apply, piRot_apply, eX_zero, eX_one, eX_two,
          eY_zero, eY_one, eY_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, neg_div, Real.cos_neg,
          Real.sin_neg]
        push_cast; rw [← hsin2C]; ring
      · simp only [rotYMat_eq_blochRot, blochRot_apply, piRot_apply, eX_zero, eX_one, eX_two,
          eY_zero, eY_one, eY_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, neg_div,
          Real.cos_neg, Real.sin_neg]
        push_cast; rw [← hcos2C]; ring
      · simp only [rotYMat_eq_blochRot, blochRot_apply, piRot_apply, eX_zero, eX_one, eX_two,
          eY_zero, eY_one, eY_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, neg_div,
          Real.cos_neg, Real.sin_neg]
        push_cast; rw [← hcos2C]; ring
      · simp only [rotYMat_eq_blochRot, blochRot_apply, piRot_apply, eX_zero, eX_one, eX_two,
          eY_zero, eY_one, eY_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one, neg_div, Real.cos_neg,
          Real.sin_neg]
        push_cast; rw [← hsin2C]; ring
    have hrz (t : ℝ) :
        rotZMat t = Matrix.diagonal
          ![Complex.exp (-(Complex.I * ((t / 2 : ℝ) : ℂ))),
            Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ))] := by
      have hneg : Complex.exp (-(Complex.I * ((t : ℂ) / 2))) =
          Complex.cos ((t : ℂ) / 2) - Complex.I * Complex.sin ((t : ℂ) / 2) := by
        rw [show -(Complex.I * ((t : ℂ) / 2)) = (-((t : ℂ) / 2)) * Complex.I by ring,
          Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
      have hpos : Complex.exp (Complex.I * ((t : ℂ) / 2)) =
          Complex.cos ((t : ℂ) / 2) + Complex.I * Complex.sin ((t : ℂ) / 2) := by
        rw [show Complex.I * ((t : ℂ) / 2) = ((t : ℂ) / 2) * Complex.I by ring,
          Complex.exp_mul_I]; ring
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [rotZMat_eq_blochRot, blochRot_apply, eZ_zero, eZ_one, eZ_two, hneg, hpos]
    have hassoc : rotZMat φ * rotYMat ψ * piRot eX * rotYMat (-ψ) * rotZMat (-φ) =
        rotZMat φ * (rotYMat ψ * piRot eX * rotYMat (-ψ)) * rotZMat (-φ) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hry, hrz φ, hrz (-φ)]
    have he0 : Complex.exp (-(Complex.I * ((φ / 2 : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have he1 : Complex.exp (-(Complex.I * ((φ / 2 : ℝ) : ℂ))) *
        Complex.exp (-(Complex.I * ((φ / 2 : ℝ) : ℂ))) =
        (Real.cos φ : ℂ) - Complex.I * (Real.sin φ : ℂ) := by
      rw [← Complex.exp_add,
        show -(Complex.I * ((φ / 2 : ℝ) : ℂ)) + -(Complex.I * ((φ / 2 : ℝ) : ℂ)) =
          ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
      push_cast; simp [Complex.cos_neg, Complex.sin_neg]; ring
    have he2 : Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) =
        (Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ) := by
      rw [← Complex.exp_add,
        show Complex.I * ((φ / 2 : ℝ) : ℂ) + Complex.I * ((φ / 2 : ℝ) : ℂ) =
          (φ : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
      push_cast; ring
    have hv0C : (v 0 : ℂ) = (Real.cos ψ : ℂ) * (Real.cos φ : ℂ) := by exact_mod_cast hcos_cos.symm
    have hv1C : (v 1 : ℂ) = (Real.cos ψ : ℂ) * (Real.sin φ : ℂ) := by exact_mod_cast hcos_sin.symm
    have hv2C : (v 2 : ℂ) = -(Real.sin ψ : ℂ) := by exact_mod_cast hsinψ.symm
    ext i j; fin_cases i <;> fin_cases j
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta,
        piRot_apply, ↓reduceIte, zero_ne_one, one_ne_zero, zero_mul, mul_zero, add_zero, neg_div,
        Complex.ofReal_neg, mul_neg, neg_neg, hv2C]
      calc -(Complex.exp (-(Complex.I * ((φ / 2 : ℝ) : ℂ))) * (Real.sin ψ : ℂ)) *
            Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ))
        _ = -(Real.sin ψ : ℂ) *
              (Complex.exp (-(Complex.I * ((φ / 2 : ℝ) : ℂ))) *
                Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ))) := by ring
        _ = -(Real.sin ψ : ℂ) := by rw [he0, mul_one]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta,
        Fin.mk_one, piRot_apply, ↓reduceIte, zero_ne_one, zero_mul, mul_zero,
        add_zero, zero_add, neg_div, Complex.ofReal_neg, mul_neg, hv0C, hv1C]
      calc Complex.exp (-(Complex.I * ((φ / 2 : ℝ) : ℂ))) * (Real.cos ψ : ℂ) *
            Complex.exp (-(Complex.I * ((φ / 2 : ℝ) : ℂ)))
        _ = (Real.cos ψ : ℂ) *
              (Complex.exp (-(Complex.I * ((φ / 2 : ℝ) : ℂ))) *
                Complex.exp (-(Complex.I * ((φ / 2 : ℝ) : ℂ)))) := by ring
        _ = (Real.cos ψ : ℂ) * ((Real.cos φ : ℂ) - Complex.I * (Real.sin φ : ℂ)) := by rw [he1]
        _ = _ := by ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta,
        Fin.mk_one, piRot_apply, ↓reduceIte, one_ne_zero, zero_mul, mul_zero,
        add_zero, zero_add, neg_div, Complex.ofReal_neg, mul_neg, neg_neg, hv0C, hv1C]
      calc Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) * (Real.cos ψ : ℂ) *
            Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ))
        _ = (Real.cos ψ : ℂ) *
              (Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ))) := by ring
        _ = (Real.cos ψ : ℂ) * ((Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ)) := by rw [he2]
        _ = _ := by ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.mk_one,
        piRot_apply, ↓reduceIte, zero_ne_one, one_ne_zero, zero_mul, mul_zero, zero_add, neg_div,
        Complex.ofReal_neg, mul_neg, hv2C, neg_neg]
      calc Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) * (Real.sin ψ : ℂ) *
            Complex.exp (-(Complex.I * ((φ / 2 : ℝ) : ℂ)))
        _ = (Real.sin ψ : ℂ) *
              (Complex.exp (-(Complex.I * ((φ / 2 : ℝ) : ℂ))) *
                Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ))) := by ring
        _ = (Real.sin ψ : ℂ) := by rw [he0, mul_one]
  refine ⟨φ, ψ, ?_⟩
  have hgate :
      (rotZGate φ * rotYGate ψ) * Cslib.Quantum.Gate.not * (rotZGate φ * rotYGate ψ)⁻¹ =
        piRotGate hv := by
    rw [_root_.mul_inv_rev, rotYGate_inv, rotZGate_inv, ← piRotGate_eX_eq_not]
    simp only [rotZGate_eq_blochRotGate, rotYGate_eq_blochRotGate, blochRotGate_eq_gate1,
      piRotGate_eq_gate1, ← map_mul]
    congr 1; apply Subtype.ext
    simpa only [Submonoid.coe_mul, mul_assoc, rotZMat_eq_blochRot, rotYMat_eq_blochRot] using hmat
  have hconj := place1_conj_multiCtrl C t ht (rotZGate φ * rotYGate ψ) Cslib.Quantum.Gate.not
  rw [hgate, _root_.mul_inv_rev, rotYGate_inv, rotZGate_inv, map_mul, map_mul] at hconj
  simpa only [mul_assoc] using hconj.symm

/-- **Lemma 13 (`lem:Cpi_zz_yy`, `main.tex:943-952`)**: If `v = R_σ(φ) τ` for unit vectors `σ, τ`
with `τ ⊥ σ`, then `[Π(v)]^C_t = [R_σ(φ)]_t [Π(τ)]^C_t [R_σ(-φ)]_t`. -/
theorem lem_Cpi_zz_yy {n : ℕ} (C : Finset (Fin n)) (t : Fin n) (ht : t ∉ C)
    {σ τ v : Fin 3 → ℝ} (hσ : IsUnitVec σ) (hτ : IsUnitVec τ) (hv : IsUnitVec v)
    (hperp : τ ⬝ᵥ σ = 0) (φ : ℝ) (hrot : v = Matrix.rodrigues σ φ *ᵥ τ) :
    multiCtrl C t ht (piRotGate hv) =
      place1 t (blochRotGate hσ φ) *
        multiCtrl C t ht (piRotGate hτ) *
        place1 t (blochRotGate hσ (-φ)) := by
  let vM : Fin 3 → ℝ := Matrix.rodrigues σ (φ / 2) *ᵥ τ
  have hvM : IsUnitVec vM := rodrigues_mulVec_isUnitVec hσ hτ (φ / 2)
  have h2rpi : blochRot σ φ = piRot vM * piRot τ :=
    lem_2_rpi hσ hτ hperp φ
  have h2rpi_neg : blochRot σ (-φ) = piRot τ * piRot vM := by
    have hmul : (piRot vM * piRot τ) * (piRot τ * piRot vM) = 1 := by
      calc (piRot vM * piRot τ) * (piRot τ * piRot vM)
        _ = piRot vM * (piRot τ * piRot τ) * piRot vM := by simp only [Matrix.mul_assoc]
        _ = piRot vM * piRot vM := by rw [piRot_mul_self hτ, mul_one]
        _ = 1 := piRot_mul_self hvM
    have hinv : blochRot σ φ * blochRot σ (-φ) = 1 := by
      rw [blochRot_add hσ, add_neg_cancel, blochRot_zero]
    have hL : (piRot vM * piRot τ) * blochRot σ (-φ) =
        (piRot vM * piRot τ) * (piRot τ * piRot vM) := by
      calc (piRot vM * piRot τ) * blochRot σ (-φ)
        _ = blochRot σ φ * blochRot σ (-φ) := by rw [← h2rpi]
        _ = 1 := hinv
        _ = (piRot vM * piRot τ) * (piRot τ * piRot vM) := hmul.symm
    calc blochRot σ (-φ)
      _ = ((piRot τ * piRot vM) * (piRot vM * piRot τ)) * blochRot σ (-φ) := by
            have h' : (piRot τ * piRot vM) * (piRot vM * piRot τ) = 1 := by
              calc (piRot τ * piRot vM) * (piRot vM * piRot τ)
                _ = piRot τ * (piRot vM * piRot vM) * piRot τ := by simp only [Matrix.mul_assoc]
                _ = piRot τ * piRot τ := by rw [piRot_mul_self hvM, mul_one]
                _ = 1 := piRot_mul_self hτ
            rw [h', one_mul]
      _ = (piRot τ * piRot vM) * ((piRot vM * piRot τ) * blochRot σ (-φ)) := by
            simp only [Matrix.mul_assoc]
      _ = (piRot τ * piRot vM) * ((piRot vM * piRot τ) * (piRot τ * piRot vM)) := by rw [hL]
      _ = ((piRot τ * piRot vM) * (piRot vM * piRot τ)) * (piRot τ * piRot vM) := by
            simp only [Matrix.mul_assoc]
      _ = piRot τ * piRot vM := by
            have h' : (piRot τ * piRot vM) * (piRot vM * piRot τ) = 1 := by
              calc (piRot τ * piRot vM) * (piRot vM * piRot τ)
                _ = piRot τ * (piRot vM * piRot vM) * piRot τ := by simp only [Matrix.mul_assoc]
                _ = piRot τ * piRot τ := by rw [piRot_mul_self hvM, mul_one]
                _ = 1 := piRot_mul_self hτ
            rw [h', one_mul]
  have hmid : vM ∈ midpointAxes v τ := by
    refine ⟨hvM, ?_⟩
    have hσ_dot_τ : σ ⬝ᵥ τ = 0 := by simpa [dotProduct_comm] using hperp
    have hvM_exp : vM = Real.cos (φ / 2) • τ + Real.sin (φ / 2) • crossProduct σ τ := by
      change Matrix.rodrigues σ (φ / 2) *ᵥ τ = _
      rw [Matrix.rodrigues_mulVec_of_unit hσ, hσ_dot_τ, mul_zero, zero_smul, add_zero]
    have hv_exp : v = Real.cos φ • τ + Real.sin φ • crossProduct σ τ := by
      rw [hrot, Matrix.rodrigues_mulVec_of_unit hσ, hσ_dot_τ, mul_zero, zero_smul, add_zero]
    have hcross_dot : crossProduct σ τ ⬝ᵥ τ = 0 := by
      simp [crossProduct, dotProduct, Fin.sum_univ_three]; ring
    have hcross_dot_vM : vM ⬝ᵥ τ = Real.cos (φ / 2) := by
      rw [hvM_exp, add_dotProduct, smul_dotProduct, smul_dotProduct, hτ, hcross_dot,
        smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]
    have hv_dot_vM : vM ⬝ᵥ v = Real.cos (φ / 2) := by
      have hcross_norm : crossProduct σ τ ⬝ᵥ crossProduct σ τ = 1 := by
        have h1 : σ ⬝ᵥ σ = 1 := hσ
        have h2 : τ ⬝ᵥ τ = 1 := hτ
        simp only [dotProduct, Fin.sum_univ_three] at h1 h2 hσ_dot_τ
        simp only [crossProduct, LinearMap.mk₂_apply, dotProduct, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
        have hlag :
            (σ 1 * τ 2 - σ 2 * τ 1) * (σ 1 * τ 2 - σ 2 * τ 1) +
              (σ 2 * τ 0 - σ 0 * τ 2) * (σ 2 * τ 0 - σ 0 * τ 2) +
              (σ 0 * τ 1 - σ 1 * τ 0) * (σ 0 * τ 1 - σ 1 * τ 0) =
            (σ 0 * σ 0 + σ 1 * σ 1 + σ 2 * σ 2) * (τ 0 * τ 0 + τ 1 * τ 1 + τ 2 * τ 2) -
              (σ 0 * τ 0 + σ 1 * τ 1 + σ 2 * τ 2) * (σ 0 * τ 0 + σ 1 * τ 1 + σ 2 * τ 2) := by ring
        rw [hlag, h1, h2, hσ_dot_τ]; norm_num
      rw [hvM_exp, hv_exp, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        hτ, hcross_dot, dotProduct_comm τ (crossProduct σ τ), hcross_dot, hcross_norm]
      have hcos_sub := Real.cos_sub φ (φ / 2)
      rw [show φ - φ / 2 = φ / 2 by ring] at hcos_sub
      simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
      linarith
    rw [rodrigues_pi_mulVec hvM, hv_dot_vM, hvM_exp, hv_exp]
    have hcos_double : 2 * Real.cos (φ / 2) * Real.cos (φ / 2) - Real.cos φ = 1 := by
      have h := Real.cos_two_mul (φ / 2)
      rw [show 2 * (φ / 2) = φ by ring] at h; linarith
    have hsin_double : 2 * Real.cos (φ / 2) * Real.sin (φ / 2) = Real.sin φ := by
      have h := Real.sin_two_mul (φ / 2)
      rw [show 2 * (φ / 2) = φ by ring] at h; linarith
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination τ i * hcos_double + (crossProduct σ τ i) * hsin_double
  have hgate :
      blochRotGate hσ φ * piRotGate hτ * (blochRotGate hσ φ)⁻¹ = piRotGate hv := by
    rw [blochRotGate_inv, blochRotGate_eq_gate1, blochRotGate_eq_gate1, piRotGate_eq_gate1,
      piRotGate_eq_gate1, ← map_mul, ← map_mul]
    congr 1; apply Subtype.ext
    change blochRot σ φ * piRot τ * blochRot σ (-φ) = piRot v
    rw [h2rpi, h2rpi_neg]
    calc (piRot vM * piRot τ) * piRot τ * (piRot τ * piRot vM)
      _ = piRot vM * (piRot τ * piRot τ) * piRot τ * piRot vM := by simp only [Matrix.mul_assoc]
      _ = piRot vM * piRot τ * piRot vM := by rw [piRot_mul_self hτ, mul_one]
      _ = piRot v := (lem_sq_trans hmid).symm
  have hconj := place1_conj_multiCtrl C t ht (blochRotGate hσ φ) (piRotGate hτ)
  rw [hgate, blochRotGate_inv] at hconj
  exact hconj.symm

/-! ### Plane & controlled-Clifford corollaries of Lemma 13 -/

private lemma ctrl1_piRot_xy {n : ℕ} (c t : Fin n) (h : c ≠ t) {v : Fin 3 → ℝ}
    (hv : IsUnitVec v) (hxy : v 2 = 0) :
    ∃ α : ℝ,
      ctrl1 c t h (piRotGate hv) =
        place1 t (rotZGate α) * cnotAt c t h * place1 t (rotZGate (-α)) := by
  set z : ℂ := (v 0 : ℂ) + Complex.I * (v 1 : ℂ)
  set α : ℝ := Complex.arg z
  have hnorm : ‖z‖ = 1 := by
    have hsq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
      have h1 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := isUnitVec_iff_sq.mp hv
      rw [hxy] at h1; linarith
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, one_mul, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, mul_zero, zero_add]
    rw [show v 0 * v 0 + v 1 * v 1 = 1 by linarith, Real.sqrt_one]
  have hz_eq : Complex.exp ((α : ℂ) * Complex.I) = z := by
    have h1 := Complex.norm_mul_exp_arg_mul_I z
    rwa [hnorm, Complex.ofReal_one, one_mul] at h1
  have hcos : Real.cos α = v 0 := by
    have hre := congrArg Complex.re hz_eq
    rw [Complex.exp_mul_I] at hre
    simpa [z, Complex.cos_ofReal_re] using hre
  have hsin : Real.sin α = v 1 := by
    have him := congrArg Complex.im hz_eq
    rw [Complex.exp_mul_I] at him
    simpa [z, Complex.sin_ofReal_re] using him
  have hrot : v = Matrix.rodrigues eZ α *ᵥ eX := by
    rw [Matrix.rodrigues_mulVec_of_unit isUnitVec_eZ]
    ext i; fin_cases i <;>
      (simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
        show (⟨2, by omega⟩ : Fin 3) = 2 from rfl];
       simp [eZ_zero, eZ_one, eZ_two, eX_zero, eX_one, eX_two, crossProduct, dotProduct,
        Fin.sum_univ_three, hcos, hsin, hxy])
  refine ⟨α, ?_⟩
  have h1 := lem_Cpi_zz_yy ({c} : Finset (Fin n)) t (by simp [h.symm])
    isUnitVec_eZ isUnitVec_eX hv
    (by simp [eX_zero, eX_one, eX_two, eZ_zero, eZ_one, eZ_two, dotProduct, Fin.sum_univ_three])
    α hrot
  rw [piRotGate_eX_eq_not] at h1
  rw [ctrl1_eq_multiCtrl, ← ctrl1_not_eq_cnotAt, ctrl1_eq_multiCtrl, rotZGate_eq_blochRotGate,
    rotZGate_eq_blochRotGate]
  exact h1

private lemma ctrl1_piRot_xz {n : ℕ} (c t : Fin n) (h : c ≠ t) {v : Fin 3 → ℝ}
    (hv : IsUnitVec v) (hxz : v 1 = 0) :
    ∃ β : ℝ,
      ctrl1 c t h (piRotGate hv) =
        place1 t (rotYGate β) * cnotAt c t h * place1 t (rotYGate (-β)) := by
  set z : ℂ := (v 0 : ℂ) + Complex.I * (v 2 : ℂ)
  set β : ℝ := -Complex.arg z
  have hnorm : ‖z‖ = 1 := by
    have hsq : v 0 ^ 2 + v 2 ^ 2 = 1 := by
      have h1 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := isUnitVec_iff_sq.mp hv
      rw [hxz] at h1; linarith
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, one_mul, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, mul_zero, zero_add]
    rw [show v 0 * v 0 + v 2 * v 2 = 1 by linarith, Real.sqrt_one]
  have hz_eq : Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
    have h1 := Complex.norm_mul_exp_arg_mul_I z
    rwa [hnorm, Complex.ofReal_one, one_mul] at h1
  have hcos : Real.cos β = v 0 := by
    have hre := congrArg Complex.re hz_eq
    rw [Complex.exp_mul_I] at hre
    simp only [β, Real.cos_neg]; simpa [z, Complex.cos_ofReal_re] using hre
  have hsin : -Real.sin β = v 2 := by
    have him := congrArg Complex.im hz_eq
    rw [Complex.exp_mul_I] at him
    simp only [β, Real.sin_neg, neg_neg]; simpa [z, Complex.sin_ofReal_re] using him
  have hrot : v = Matrix.rodrigues eY β *ᵥ eX := by
    rw [Matrix.rodrigues_mulVec_of_unit isUnitVec_eY]
    ext i; fin_cases i <;>
      (simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
        show (⟨2, by omega⟩ : Fin 3) = 2 from rfl];
       simp [eY_zero, eY_one, eY_two, eX_zero, eX_one, eX_two, crossProduct, dotProduct,
        Fin.sum_univ_three, hcos, hsin, hxz])
  refine ⟨β, ?_⟩
  have h1 := lem_Cpi_zz_yy ({c} : Finset (Fin n)) t (by simp [h.symm])
    isUnitVec_eY isUnitVec_eX hv
    (by simp [eX_zero, eX_one, eX_two, eY_zero, eY_one, eY_two, dotProduct, Fin.sum_univ_three])
    β hrot
  rw [piRotGate_eX_eq_not] at h1
  rw [ctrl1_eq_multiCtrl, ← ctrl1_not_eq_cnotAt, ctrl1_eq_multiCtrl, rotYGate_eq_blochRotGate,
    rotYGate_eq_blochRotGate]
  exact h1

private lemma ctrl1_iY_decomp {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    ctrl1 a b hab (phaseMulGate (Real.pi / 2) (piRotGate isUnitVec_eY)) =
      place1 b (rotZGate (Real.pi / 2)) * cnotAt a b hab *
        place1 b (rotZGate (-(Real.pi / 2))) * place1 a (phaseGateU (Real.pi / 2)) := by
  have hrot : eY = Matrix.rodrigues eZ (Real.pi / 2) *ᵥ eX := by
    rw [Matrix.rodrigues_mulVec_of_unit isUnitVec_eZ]
    ext i; fin_cases i <;>
      simp [eX_zero, eX_one, eX_two, eY_zero, eY_one, eY_two, eZ_zero, eZ_one, eZ_two,
        crossProduct, dotProduct, Fin.sum_univ_three]
  have hcy : ctrl1 a b hab (piRotGate isUnitVec_eY) =
      place1 b (rotZGate (Real.pi / 2)) * cnotAt a b hab *
        place1 b (rotZGate (-(Real.pi / 2))) := by
    have h1 := lem_Cpi_zz_yy ({a} : Finset (Fin n)) b (by simp [hab.symm])
      isUnitVec_eZ isUnitVec_eX isUnitVec_eY
      (by simp [eX_zero, eX_one, eX_two, eZ_zero, eZ_one, eZ_two, dotProduct, Fin.sum_univ_three])
      (Real.pi / 2) hrot
    rw [piRotGate_eX_eq_not] at h1
    rw [ctrl1_eq_multiCtrl, ← ctrl1_not_eq_cnotAt, ctrl1_eq_multiCtrl, rotZGate_eq_blochRotGate,
      rotZGate_eq_blochRotGate]
    exact h1
  have hph : ctrl1 a b hab (phaseMulGate (Real.pi / 2) (piRotGate isUnitVec_eY)) =
      ctrl1 a b hab (piRotGate isUnitVec_eY) * place1 a (phaseGateU (Real.pi / 2)) := by
    apply Subtype.ext; ext y x
    rw [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single x]
    · simp only [ctrl1_eq_multiCtrl, multiCtrl_apply, place1_apply]
      have hP (u : Bool) : (phaseGateU (Real.pi / 2)).val (fun _ => u) (fun _ => u) =
          if u then Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) else 1 := by
        rw [phaseGateU_val_apply]
        cases u <;> simp [fin1BoolEquivFin2_false, fin1BoolEquivFin2_true, phaseGate_apply]
      simp only [Finset.mem_singleton, forall_eq, hP]
      change (if ∀ j, j ≠ b → y j = x j then
          if x a = true then Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) *
            (piRotGate isUnitVec_eY).val (fun _ => y b) (fun _ => x b)
          else if y b = x b then 1 else 0 else 0) = _
      by_cases hoff : ∀ j, j ≠ b → y j = x j <;> cases x a <;> simp [hoff, mul_comm]
    · intro z _ hne
      rw [place1_apply]
      by_cases h1 : ∀ j : Fin n, j ≠ a → z j = x j
      · have hza : z a ≠ x a := fun hc =>
          hne (funext fun j => if hj : j = a then hj ▸ hc else h1 j hj)
        have hdiag : (phaseGateU (Real.pi / 2)).val (fun _ => z a) (fun _ => x a) = 0 := by
          rw [phaseGateU_val_apply]
          cases hz : z a <;> cases hx : x a <;>
            simp_all [fin1BoolEquivFin2_false, fin1BoolEquivFin2_true, phaseGate_apply]
        simp [eq_true h1, hdiag]
      · simp [eq_false h1]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hph, hcy]

private lemma ctrl1_Z_decomp {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    ctrl1 a b hab (piRotGate isUnitVec_eZ) =
      place1 b (rotYGate (-(Real.pi / 2))) * cnotAt a b hab *
        place1 b (rotYGate (Real.pi / 2)) := by
  have hrot : eZ = Matrix.rodrigues eY (-(Real.pi / 2)) *ᵥ eX := by
    rw [Matrix.rodrigues_mulVec_of_unit isUnitVec_eY]
    ext i; fin_cases i <;>
      simp [eX_zero, eX_one, eX_two, eY_zero, eY_one, eY_two, eZ_zero, eZ_one, eZ_two,
        crossProduct, dotProduct, Fin.sum_univ_three]
  have h1 := lem_Cpi_zz_yy ({a} : Finset (Fin n)) b (by simp [hab.symm])
    isUnitVec_eY isUnitVec_eX isUnitVec_eZ
    (by simp [eX_zero, eX_one, eX_two, eY_zero, eY_one, eY_two, dotProduct, Fin.sum_univ_three])
    (-(Real.pi / 2)) hrot
  rw [piRotGate_eX_eq_not, neg_neg] at h1
  rw [ctrl1_eq_multiCtrl, ← ctrl1_not_eq_cnotAt, ctrl1_eq_multiCtrl, rotYGate_eq_blochRotGate,
    rotYGate_eq_blochRotGate]
  exact h1

/-! ### `X`-absorption identities for `{CNOT, Π}` (Theorem 4) -/

private lemma isUnitVec_vec3 {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    IsUnitVec ![a, b, c] := by
  rw [isUnitVec_iff_sq]
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] using h

private lemma bloch_not_eq_piRot {u v : Fin 3 → ℝ} (hu : IsUnitVec u) (hv : IsUnitVec v)
    (θ : ℝ) (h : blochRot u θ * piRot eX = piRot v) :
    blochRotGate hu θ * Cslib.Quantum.Gate.not = piRotGate hv := by
  rw [← piRotGate_eX_eq_not, blochRotGate_eq_gate1, piRotGate_eq_gate1, piRotGate_eq_gate1,
    ← map_mul]
  congr 1; exact Subtype.ext h

private lemma not_bloch_eq_piRot {u v : Fin 3 → ℝ} (hu : IsUnitVec u) (hv : IsUnitVec v)
    (θ : ℝ) (h : piRot eX * blochRot u θ = piRot v) :
    Cslib.Quantum.Gate.not * blochRotGate hu θ = piRotGate hv := by
  rw [← piRotGate_eX_eq_not, blochRotGate_eq_gate1, piRotGate_eq_gate1, piRotGate_eq_gate1,
    ← map_mul]
  congr 1; exact Subtype.ext h

lemma rotZGate_mul_not (θ : ℝ) :
    ∃ (v : Fin 3 → ℝ) (hv : IsUnitVec v),
      rotZGate θ * Cslib.Quantum.Gate.not = piRotGate hv := by
  let v : Fin 3 → ℝ := ![Real.cos (θ / 2), Real.sin (θ / 2), 0]
  have hv : IsUnitVec v := isUnitVec_vec3 (by linarith [Real.sin_sq_add_cos_sq (θ / 2)])
  refine ⟨v, hv, ?_⟩
  rw [rotZGate_eq_blochRotGate]
  refine bloch_not_eq_piRot isUnitVec_eZ hv θ ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [blochRot_apply, piRot_apply, eX_zero, eX_one, eX_two, eZ_zero, eZ_one, eZ_two, v,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta,
      Fin.mk_one];
     push_cast; ring)

lemma not_mul_rotZGate (θ : ℝ) :
    ∃ (v : Fin 3 → ℝ) (hv : IsUnitVec v),
      Cslib.Quantum.Gate.not * rotZGate θ = piRotGate hv := by
  let v : Fin 3 → ℝ := ![Real.cos (θ / 2), -Real.sin (θ / 2), 0]
  have hv : IsUnitVec v := isUnitVec_vec3 (by linarith [Real.sin_sq_add_cos_sq (θ / 2)])
  refine ⟨v, hv, ?_⟩
  rw [rotZGate_eq_blochRotGate]
  refine not_bloch_eq_piRot isUnitVec_eZ hv θ ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [blochRot_apply, piRot_apply, eX_zero, eX_one, eX_two, eZ_zero, eZ_one, eZ_two, v,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta,
      Fin.mk_one];
     push_cast; ring)

lemma rotYGate_mul_not (θ : ℝ) :
    ∃ (v : Fin 3 → ℝ) (hv : IsUnitVec v),
      rotYGate θ * Cslib.Quantum.Gate.not = piRotGate hv := by
  let v : Fin 3 → ℝ := ![Real.cos (θ / 2), 0, -Real.sin (θ / 2)]
  have hv : IsUnitVec v := isUnitVec_vec3 (by linarith [Real.sin_sq_add_cos_sq (θ / 2)])
  refine ⟨v, hv, ?_⟩
  rw [rotYGate_eq_blochRotGate]
  refine bloch_not_eq_piRot isUnitVec_eY hv θ ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [blochRot_apply, piRot_apply, eX_zero, eX_one, eX_two, eY_zero, eY_one, eY_two, v,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta,
      Fin.mk_one];
     push_cast; ring)

lemma not_mul_rotYGate (θ : ℝ) :
    ∃ (v : Fin 3 → ℝ) (hv : IsUnitVec v),
      Cslib.Quantum.Gate.not * rotYGate θ = piRotGate hv := by
  let v : Fin 3 → ℝ := ![Real.cos (θ / 2), 0, Real.sin (θ / 2)]
  have hv : IsUnitVec v := isUnitVec_vec3 (by linarith [Real.sin_sq_add_cos_sq (θ / 2)])
  refine ⟨v, hv, ?_⟩
  rw [rotYGate_eq_blochRotGate]
  refine not_bloch_eq_piRot isUnitVec_eY hv θ ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [blochRot_apply, piRot_apply, eX_zero, eX_one, eX_two, eY_zero, eY_one, eY_two, v,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta,
      Fin.mk_one];
     push_cast; ring)

lemma rotZGate_eq_not_mul_piRot (ϕ : ℝ) :
    ∃ (v : Fin 3 → ℝ) (hv : IsUnitVec v),
      rotZGate ϕ = Cslib.Quantum.Gate.not * piRotGate hv := by
  obtain ⟨v, hv, h⟩ := not_mul_rotZGate ϕ
  refine ⟨v, hv, ?_⟩
  rw [← h, ← mul_assoc, ← piRotGate_eX_eq_not, piRotGate_mul_self, one_mul]

/-! ### Unified Master Skeleton (`qc:CU4_a2a_zy`) -/

/-- Master decomposition of `[V]^a_{b, d}` into `qc:CU4_a2a_zy` (with the last two controlled
`π`-rotations left symbolic so Theorems 2–3 can apply Lemma 12 and Theorem 4 can apply Lemma 4). -/
private lemma cu4_master_decomp {a b d : Fin 3} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (V : Cslib.Quantum.Gate 2) :
    ∃ (γ ϕ α₁ α₂ β₃ α₄ β₅ : ℝ) (R₁ R₂ gU₁ gU₂ : Cslib.Quantum.Gate 1)
      (v₆ v₇ : Fin 3 → ℝ) (hv₆ : IsUnitVec v₆) (hv₇ : IsUnitVec v₇),
      (ctrl2 a b d hab had hbd V : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) =
        Complex.exp (Complex.I * (γ : ℂ)) •
          (ctrl1 a b hab (piRotGate hv₆) * ctrl1 a d had (piRotGate hv₇) *
            place1 b gU₁⁻¹ * place1 d gU₂⁻¹ *
            cnotAt b d hbd *
            place1 b (rotYGate β₅) * cnotAt a b hab *
            place1 b (rotYGate (-β₅ - Real.pi / 2)) *
            cnotAt d b hbd.symm *
            place1 b (rotYGate (Real.pi / 2 + β₃)) * place1 d (rotZGate α₄) *
            (cnotAt a b hab * cnotAt a d had) *
            place1 b (rotYGate (-β₃)) * place1 d (rotZGate (Real.pi / 2 - α₄)) *
            cnotAt b d hbd *
            place1 b R₁ * place1 d R₂ *
            (cnotAt a b hab * cnotAt a d had) *
            place1 a (rotZGate ϕ) * place1 b (rotZGate (-α₁)) * place1 d (rotZGate (-α₂)) :
              Matrix.unitaryGroup (Fin 3 → Bool) ℂ).val := by
  obtain ⟨ϕ, U₁, U₂, v₁, v₂, v₃, v₄, v₅, v₆, v₇,
    hv₁, hv₂, hv₃, hv₄, hv₅, hv₆, hv₇, h1z, h2z, h4z, h3y, h5y, hV⟩ := lem_SU4_pi_rot V
  obtain ⟨α₁, hc1⟩ := ctrl1_piRot_xy a b hab hv₁ h1z
  obtain ⟨α₂, hc2⟩ := ctrl1_piRot_xy a d had hv₂ h2z
  obtain ⟨β₃, hc3⟩ := ctrl1_piRot_xz a b hab hv₃ h3y
  obtain ⟨α₄, hc4⟩ := ctrl1_piRot_xy a d had hv₄ h4z
  obtain ⟨β₅, hc5⟩ := ctrl1_piRot_xz a b hab hv₅ h5y
  let gU₁ : Cslib.Quantum.Gate 1 := gate1OfUnitary ⟨U₁.1, U₁.2.1⟩
  let gU₂ : Cslib.Quantum.Gate 1 := gate1OfUnitary ⟨U₂.1, U₂.2.1⟩
  let R₁ : Cslib.Quantum.Gate 1 := rotZGate (Real.pi / 2) * gU₁ * rotZGate α₁
  let R₂ : Cslib.Quantum.Gate 1 := rotZGate (-(Real.pi / 2)) * gU₂ * rotZGate α₂
  refine ⟨ϕ / 2 + Real.pi / 4, ϕ, α₁, α₂, β₃, α₄, β₅, R₁, R₂, gU₁, gU₂, v₆, v₇, hv₆, hv₇, ?_⟩
  -- Pure unitary group rearrangement first (avoids `congr 1` `whnf` across `Submonoid.coe_mul`).
  have hcomm_cnot_b (G : Cslib.Quantum.Gate 1) :
      cnotAt a b hab * place1 d G = place1 d G * cnotAt a b hab := by
    rw [← ctrl1_not_eq_cnotAt]; exact ctrl1_place1_comm hab had hbd Cslib.Quantum.Gate.not G
  have hcomm_cnot_d (G : Cslib.Quantum.Gate 1) :
      place1 b G * cnotAt a d had = cnotAt a d had * place1 b G := by
    rw [← ctrl1_not_eq_cnotAt]
    exact (ctrl1_place1_comm had hab hbd.symm Cslib.Quantum.Gate.not G).symm
  have hcomm_rz_a1 :
      place1 a (rotZGate ϕ) * cnotAt a b hab = cnotAt a b hab * place1 a (rotZGate ϕ) := by
    rw [← ctrl1_not_eq_cnotAt]
    exact place1_diag_comm_ctrl1 hab (rotZGate ϕ) Cslib.Quantum.Gate.not (rotZGate_diag ϕ)
  have hcomm_rz_a2 :
      place1 a (rotZGate ϕ) * cnotAt a d had = cnotAt a d had * place1 a (rotZGate ϕ) := by
    rw [← ctrl1_not_eq_cnotAt]
    exact place1_diag_comm_ctrl1 had (rotZGate ϕ) Cslib.Quantum.Gate.not (rotZGate_diag ϕ)
  have hpair_rot (G₁ G₂ H₁ H₂ : Cslib.Quantum.Gate 1) :
      (place1 b G₁ * cnotAt a b hab * place1 b H₁) *
        (place1 d G₂ * cnotAt a d had * place1 d H₂) =
      place1 b G₁ * place1 d G₂ * (cnotAt a b hab * cnotAt a d had) *
        place1 b H₁ * place1 d H₂ := by
    calc (place1 b G₁ * cnotAt a b hab * place1 b H₁) *
          (place1 d G₂ * cnotAt a d had * place1 d H₂)
      _ = place1 b G₁ * (cnotAt a b hab * place1 d G₂) *
            (place1 b H₁ * cnotAt a d had) * place1 d H₂ := by
            simp only [mul_assoc]
            rw [← mul_assoc (place1 b H₁) (place1 d G₂), place1_comm hbd,
              mul_assoc (place1 d G₂) (place1 b H₁)]
      _ = place1 b G₁ * place1 d G₂ * (cnotAt a b hab * cnotAt a d had) *
            place1 b H₁ * place1 d H₂ := by
            rw [hcomm_cnot_b, hcomm_cnot_d]; simp only [mul_assoc]
  have hseg1 :
      place1 d (rotZGate (-(Real.pi / 2))) * place1 b (rotZGate (Real.pi / 2)) *
        place1 a (rotZGate ϕ) * place1 b gU₁ * place1 d gU₂ *
        ((place1 b (rotZGate α₁) * cnotAt a b hab * place1 b (rotZGate (-α₁))) *
          (place1 d (rotZGate α₂) * cnotAt a d had * place1 d (rotZGate (-α₂)))) =
      place1 b R₁ * place1 d R₂ * (cnotAt a b hab * cnotAt a d had) *
        place1 a (rotZGate ϕ) * place1 b (rotZGate (-α₁)) * place1 d (rotZGate (-α₂)) := by
    rw [hpair_rot]
    have hmove_a :
        place1 a (rotZGate ϕ) * (place1 b gU₁ * place1 d gU₂ *
          place1 b (rotZGate α₁) * place1 d (rotZGate α₂) * (cnotAt a b hab * cnotAt a d had)) =
        (place1 b gU₁ * place1 d gU₂ * place1 b (rotZGate α₁) * place1 d (rotZGate α₂) *
          (cnotAt a b hab * cnotAt a d had)) * place1 a (rotZGate ϕ) := by
      calc place1 a (rotZGate ϕ) * (place1 b gU₁ * place1 d gU₂ *
            place1 b (rotZGate α₁) * place1 d (rotZGate α₂) * (cnotAt a b hab * cnotAt a d had))
        _ = place1 b gU₁ * (place1 a (rotZGate ϕ) * place1 d gU₂) *
              place1 b (rotZGate α₁) * place1 d (rotZGate α₂) *
              (cnotAt a b hab * cnotAt a d had) := by
              simp only [mul_assoc]
              rw [← mul_assoc (place1 a (rotZGate ϕ)) (place1 b gU₁), place1_comm hab]
              simp only [mul_assoc]
        _ = place1 b gU₁ * place1 d gU₂ * (place1 a (rotZGate ϕ) * place1 b (rotZGate α₁)) *
              place1 d (rotZGate α₂) * (cnotAt a b hab * cnotAt a d had) := by
              rw [place1_comm had]; simp only [mul_assoc]
        _ = place1 b gU₁ * place1 d gU₂ * place1 b (rotZGate α₁) *
              (place1 a (rotZGate ϕ) * place1 d (rotZGate α₂)) *
              (cnotAt a b hab * cnotAt a d had) := by
              rw [place1_comm hab]; simp only [mul_assoc]
        _ = place1 b gU₁ * place1 d gU₂ * place1 b (rotZGate α₁) * place1 d (rotZGate α₂) *
              ((place1 a (rotZGate ϕ) * cnotAt a b hab) * cnotAt a d had) := by
              rw [place1_comm had]; simp only [mul_assoc]
        _ = place1 b gU₁ * place1 d gU₂ * place1 b (rotZGate α₁) * place1 d (rotZGate α₂) *
              (cnotAt a b hab * (place1 a (rotZGate ϕ) * cnotAt a d had)) := by
              rw [hcomm_rz_a1]; simp only [mul_assoc]
        _ = _ := by rw [hcomm_rz_a2]; simp only [mul_assoc]
    have hfront :
        place1 d (rotZGate (-(Real.pi / 2))) * place1 b (rotZGate (Real.pi / 2)) *
          place1 b gU₁ * place1 d gU₂ * place1 b (rotZGate α₁) * place1 d (rotZGate α₂) =
        place1 b R₁ * place1 d R₂ := by
      calc place1 d (rotZGate (-(Real.pi / 2))) * place1 b (rotZGate (Real.pi / 2)) *
            place1 b gU₁ * place1 d gU₂ * place1 b (rotZGate α₁) * place1 d (rotZGate α₂)
        _ = (place1 b (rotZGate (Real.pi / 2)) * place1 d (rotZGate (-(Real.pi / 2)))) *
              place1 b gU₁ * place1 d gU₂ * place1 b (rotZGate α₁) * place1 d (rotZGate α₂) := by
              rw [place1_comm hbd.symm]
        _ = place1 b (rotZGate (Real.pi / 2)) *
              (place1 b gU₁ * place1 d (rotZGate (-(Real.pi / 2)))) *
              place1 d gU₂ * place1 b (rotZGate α₁) * place1 d (rotZGate α₂) := by
              simp only [mul_assoc]
              rw [← mul_assoc (place1 d (rotZGate (-(Real.pi / 2)))) (place1 b gU₁),
                place1_comm hbd.symm]; simp only [mul_assoc]
        _ = place1 b (rotZGate (Real.pi / 2) * gU₁) *
              (place1 d (rotZGate (-(Real.pi / 2)) * gU₂) * place1 b (rotZGate α₁)) *
              place1 d (rotZGate α₂) := by
              simp only [map_mul, mul_assoc]
        _ = place1 b (rotZGate (Real.pi / 2) * gU₁) * place1 b (rotZGate α₁) *
              (place1 d (rotZGate (-(Real.pi / 2)) * gU₂) * place1 d (rotZGate α₂)) := by
              rw [place1_comm hbd.symm]; simp only [mul_assoc]
        _ = place1 b R₁ * place1 d R₂ := by simp only [R₁, R₂, map_mul, mul_assoc]
    calc place1 d (rotZGate (-(Real.pi / 2))) * place1 b (rotZGate (Real.pi / 2)) *
          place1 a (rotZGate ϕ) * place1 b gU₁ * place1 d gU₂ *
          (place1 b (rotZGate α₁) * place1 d (rotZGate α₂) * (cnotAt a b hab * cnotAt a d had) *
            place1 b (rotZGate (-α₁)) * place1 d (rotZGate (-α₂)))
      _ = place1 d (rotZGate (-(Real.pi / 2))) * place1 b (rotZGate (Real.pi / 2)) *
            (place1 a (rotZGate ϕ) * (place1 b gU₁ * place1 d gU₂ *
              place1 b (rotZGate α₁) * place1 d (rotZGate α₂) *
              (cnotAt a b hab * cnotAt a d had))) *
            place1 b (rotZGate (-α₁)) * place1 d (rotZGate (-α₂)) := by simp only [mul_assoc]
      _ = (place1 d (rotZGate (-(Real.pi / 2))) * place1 b (rotZGate (Real.pi / 2)) *
            place1 b gU₁ * place1 d gU₂ * place1 b (rotZGate α₁) * place1 d (rotZGate α₂)) *
            (cnotAt a b hab * cnotAt a d had) * place1 a (rotZGate ϕ) *
            place1 b (rotZGate (-α₁)) * place1 d (rotZGate (-α₂)) := by
            rw [hmove_a]; simp only [mul_assoc]
      _ = _ := by rw [hfront]
  have hseg2 :
      place1 b (rotYGate (-β₃)) * place1 d (rotZGate (-α₄)) * place1 d (rotZGate (Real.pi / 2)) =
        place1 b (rotYGate (-β₃)) * place1 d (rotZGate (Real.pi / 2 - α₄)) := by
    rw [mul_assoc, ← map_mul, rotZGate_add, show -α₄ + Real.pi / 2 = Real.pi / 2 - α₄ by ring]
  have hseg3 :
      place1 b (rotYGate (Real.pi / 2)) * place1 b (rotYGate β₃) =
        place1 b (rotYGate (Real.pi / 2 + β₃)) := by
    rw [← map_mul, rotYGate_add]
  have hseg4 :
      place1 b (rotYGate (-β₅)) * place1 b (rotYGate (-(Real.pi / 2))) =
        place1 b (rotYGate (-β₅ - Real.pi / 2)) := by
    rw [← map_mul, rotYGate_add, show -β₅ + -(Real.pi / 2) = -β₅ - Real.pi / 2 by ring]
  have hprod :
      ctrl1 a b hab (piRotGate hv₆) * ctrl1 a d had (piRotGate hv₇) *
        place1 b gU₁⁻¹ * place1 d gU₂⁻¹ *
        cnotAt b d hbd *
        (place1 b (rotYGate β₅) * cnotAt a b hab * place1 b (rotYGate (-β₅))) *
        (place1 b (rotYGate (-(Real.pi / 2))) * cnotAt d b hbd.symm *
          place1 b (rotYGate (Real.pi / 2))) *
        (place1 b (rotYGate β₃) * cnotAt a b hab * place1 b (rotYGate (-β₃))) *
        (place1 d (rotZGate α₄) * cnotAt a d had * place1 d (rotZGate (-α₄))) *
        (place1 d (rotZGate (Real.pi / 2)) * cnotAt b d hbd *
          place1 d (rotZGate (-(Real.pi / 2))) * place1 b (rotZGate (Real.pi / 2))) *
        place1 a (rotZGate ϕ) * place1 b gU₁ * place1 d gU₂ *
        (place1 b (rotZGate α₁) * cnotAt a b hab * place1 b (rotZGate (-α₁))) *
        (place1 d (rotZGate α₂) * cnotAt a d had * place1 d (rotZGate (-α₂))) =
      ctrl1 a b hab (piRotGate hv₆) * ctrl1 a d had (piRotGate hv₇) *
        place1 b gU₁⁻¹ * place1 d gU₂⁻¹ *
        cnotAt b d hbd *
        place1 b (rotYGate β₅) * cnotAt a b hab * place1 b (rotYGate (-β₅ - Real.pi / 2)) *
        cnotAt d b hbd.symm *
        place1 b (rotYGate (Real.pi / 2 + β₃)) * place1 d (rotZGate α₄) *
        (cnotAt a b hab * cnotAt a d had) *
        place1 b (rotYGate (-β₃)) * place1 d (rotZGate (Real.pi / 2 - α₄)) *
        cnotAt b d hbd *
        place1 b R₁ * place1 d R₂ *
        (cnotAt a b hab * cnotAt a d had) *
        place1 a (rotZGate ϕ) * place1 b (rotZGate (-α₁)) * place1 d (rotZGate (-α₂)) := by
    calc _ = ctrl1 a b hab (piRotGate hv₆) * ctrl1 a d had (piRotGate hv₇) *
            place1 b gU₁⁻¹ * place1 d gU₂⁻¹ * cnotAt b d hbd *
            place1 b (rotYGate β₅) * cnotAt a b hab *
            (place1 b (rotYGate (-β₅)) * place1 b (rotYGate (-(Real.pi / 2)))) *
            cnotAt d b hbd.symm * place1 b (rotYGate (Real.pi / 2)) *
            ((place1 b (rotYGate β₃) * cnotAt a b hab * place1 b (rotYGate (-β₃))) *
              (place1 d (rotZGate α₄) * cnotAt a d had * place1 d (rotZGate (-α₄)))) *
            place1 d (rotZGate (Real.pi / 2)) * cnotAt b d hbd *
            (place1 d (rotZGate (-(Real.pi / 2))) * place1 b (rotZGate (Real.pi / 2)) *
              place1 a (rotZGate ϕ) * place1 b gU₁ * place1 d gU₂ *
              ((place1 b (rotZGate α₁) * cnotAt a b hab * place1 b (rotZGate (-α₁))) *
                (place1 d (rotZGate α₂) * cnotAt a d had * place1 d (rotZGate (-α₂))))) := by
            simp only [mul_assoc]
      _ = ctrl1 a b hab (piRotGate hv₆) * ctrl1 a d had (piRotGate hv₇) *
            place1 b gU₁⁻¹ * place1 d gU₂⁻¹ * cnotAt b d hbd *
            place1 b (rotYGate β₅) * cnotAt a b hab * place1 b (rotYGate (-β₅ - Real.pi / 2)) *
            cnotAt d b hbd.symm *
            (place1 b (rotYGate (Real.pi / 2)) * place1 b (rotYGate β₃)) *
            place1 d (rotZGate α₄) * (cnotAt a b hab * cnotAt a d had) *
            (place1 b (rotYGate (-β₃)) * place1 d (rotZGate (-α₄)) *
              place1 d (rotZGate (Real.pi / 2))) *
            cnotAt b d hbd *
            place1 b R₁ * place1 d R₂ * (cnotAt a b hab * cnotAt a d had) *
            place1 a (rotZGate ϕ) * place1 b (rotZGate (-α₁)) * place1 d (rotZGate (-α₂)) := by
            rw [hseg4, hseg1, hpair_rot]; simp only [mul_assoc]
      _ = _ := by rw [hseg3, hseg2]; simp only [mul_assoc]
  have hph : Complex.I * ((ϕ / 2 : ℝ) : ℂ) + Complex.I * ((Real.pi / 2 / 2 : ℝ) : ℂ) =
      Complex.I * ((ϕ / 2 + Real.pi / 4 : ℝ) : ℂ) := by push_cast; ring
  rw [← cu4A2AOperator_eq_ctrl2 hab had hbd V ϕ U₁ U₂ hv₁ hv₂ hv₃ hv₄ hv₅ hv₆ hv₇ hV,
    cu4A2AOperator_eq_prod, hc1, hc2, hc3, hc4, hc5, ctrl1_iY_decomp b d hbd,
    ctrl1_Z_decomp d b hbd.symm, phaseGateU_eq_phaseMul_rotZ ϕ,
    phaseGateU_eq_phaseMul_rotZ (Real.pi / 2), ← hprod]
  simp only [Submonoid.coe_mul, place1_phaseMul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    ← Complex.exp_add, hph, gU₁, gU₂]

/-! ### Unified 3-Topology CNOT Skeleton (All-to-All, LNN Top, LNN Mid) -/

/-- A concrete CNOT pair on `Fin 3`. -/
structure CnotEdge where
  /-- Control qubit wire. -/
  ctrl : Fin 3
  /-- Target qubit wire. -/
  tgt : Fin 3
  ne : ctrl ≠ tgt

/-- Nearest-neighbor (LNN) adjacency predicate for a `CnotEdge`. -/
@[expose] def CnotEdge.isAdj (e : CnotEdge) : Prop :=
  Int.natAbs ((e.ctrl : ℤ) - (e.tgt : ℤ)) = 1

/-- Convert a `CnotEdge` to a placed 3-qubit CNOT gate. -/
@[expose] noncomputable def CnotEdge.toPlacedGate (e : CnotEdge) : Cslib.Quantum.PlacedGate 3 :=
  mkCNOT e.ctrl e.tgt e.ne

lemma CnotEdge.toPlacedGate_eq_mkCNOT (e : CnotEdge) :
    e.toPlacedGate = mkCNOT e.ctrl e.tgt e.ne := rfl

/-- Unitary matrix implemented by a list of `CnotEdge` instructions. -/
@[expose] noncomputable def cnotListMatrix (L : List CnotEdge) :
    Matrix.unitaryGroup (Fin 3 → Bool) ℂ :=
  Cslib.Quantum.Circuit.matrix (L.map CnotEdge.toPlacedGate)

lemma cnotListMatrix_eq_circuit_matrix (L : List CnotEdge) :
    cnotListMatrix L = Cslib.Quantum.Circuit.matrix (L.map CnotEdge.toPlacedGate) := rfl

private lemma cnotListMatrix_nil : cnotListMatrix [] = 1 := by
  simp [cnotListMatrix, Cslib.Quantum.Circuit.matrix_nil]

private lemma cnotListMatrix_cons (e : CnotEdge) (L : List CnotEdge) :
    cnotListMatrix (e :: L) = cnotListMatrix L * cnotAt e.ctrl e.tgt e.ne := by
  simp [cnotListMatrix, CnotEdge.toPlacedGate, Cslib.Quantum.Circuit.matrix_cons, mkCNOT_matrix]

/-- Unified 3-topology skeleton abstracting all-to-all (`10` CNOTs), LNN top (`13` CNOTs),
and LNN mid (`13` CNOTs) into one common structure for Theorems 2, 3, and 4. -/
structure CU4Skeleton (c t₁ t₂ : Fin 3) (h₁ : c ≠ t₁) (h₂ : c ≠ t₂) (h₁₂ : t₁ ≠ t₂)
    (V : Cslib.Quantum.Gate 2) (wantLNN : Bool) where
  /-- Input control wire carrying the initial `R_z(ϕ)` gate. -/
  wInC : Fin 3
  /-- First input target wire carrying the initial `R_z(-α₁)` gate. -/
  wIn1 : Fin 3
  /-- Second input target wire carrying the initial `R_z(-α₂)` gate. -/
  wIn2 : Fin 3
  hInC1 : wInC ≠ wIn1
  hInC2 : wInC ≠ wIn2
  hIn12 : wIn1 ≠ wIn2
  /-- Active control wire in the interior of the circuit. -/
  wCtrl : Fin 3
  /-- First active target wire in the interior of the circuit. -/
  w1 : Fin 3
  /-- Second active target wire in the interior of the circuit. -/
  w2 : Fin 3
  hCtrl1 : wCtrl ≠ w1
  hCtrl2 : wCtrl ≠ w2
  h12 : w1 ≠ w2
  /-- First output wire carrying the final `W₆` gate. -/
  wOut1 : Fin 3
  /-- Second output wire carrying the final `W₇` gate. -/
  wOut2 : Fin 3
  hOut12 : wOut1 ≠ wOut2
  /-- First CNOT-pair block (`2` CNOTs in all-to-all, `3` in LNN). -/
  p1 : List CnotEdge
  /-- Second CNOT-pair block (`2` CNOTs in all-to-all, `3` in LNN). -/
  p2 : List CnotEdge
  /-- Third CNOT-pair block (`2` CNOTs in all-to-all, `3` in LNN). -/
  p3 : List CnotEdge
  hlen : p1.length + p2.length + p3.length + 4 = if wantLNN then 13 else 10
  hlnn_p1 : wantLNN = true → ∀ e ∈ p1, e.isAdj
  hlnn_p2 : wantLNN = true → ∀ e ∈ p2, e.isAdj
  hlnn_p3 : wantLNN = true → ∀ e ∈ p3, e.isAdj
  hlnn_ctrl1 : wantLNN = true → Int.natAbs ((wCtrl : ℤ) - (w1 : ℤ)) = 1
  hlnn_12 : wantLNN = true → Int.natAbs ((w1 : ℤ) - (w2 : ℤ)) = 1
  /-- Overall global phase angle. -/
  γ : ℝ
  /-- Control-qubit `R_z(ϕ)` phase angle from Lemma 7. -/
  ϕ : ℝ
  /-- First XY-plane rotation angle `α₁` from Lemma 13. -/
  α₁ : ℝ
  /-- Second XY-plane rotation angle `α₂` from Lemma 13. -/
  α₂ : ℝ
  /-- Third XZ-plane rotation angle `β₃` from Lemma 13. -/
  β₃ : ℝ
  /-- Fourth XY-plane rotation angle `α₄` from Lemma 13. -/
  α₄ : ℝ
  /-- Fifth XZ-plane rotation angle `β₅` from Lemma 13. -/
  β₅ : ℝ
  /-- Absorbed single-qubit unitary `R₁` on wire `w1`. -/
  R₁ : Cslib.Quantum.Gate 1
  /-- Absorbed single-qubit unitary `R₂` on wire `w2`. -/
  R₂ : Cslib.Quantum.Gate 1
  /-- First `SU(2)` local gate `U₁` from Lemma 7. -/
  gU₁ : Cslib.Quantum.Gate 1
  /-- Second `SU(2)` local gate `U₂` from Lemma 7. -/
  gU₂ : Cslib.Quantum.Gate 1
  /-- Sixth Bloch axis `v₆` from Lemma 7. -/
  v₆ : Fin 3 → ℝ
  /-- Seventh Bloch axis `v₇` from Lemma 7. -/
  v₇ : Fin 3 → ℝ
  hv₆ : IsUnitVec v₆
  hv₇ : IsUnitVec v₇
  heq : ∀ (W₆ W₇ : Cslib.Quantum.Gate 1),
    ctrl1 wCtrl w1 hCtrl1 (piRotGate hv₆) =
      place1 w1 W₆ * cnotAt wCtrl w1 hCtrl1 * place1 w1 W₆⁻¹ →
    ctrl1 wCtrl w2 hCtrl2 (piRotGate hv₇) =
      place1 w2 W₇ * cnotAt wCtrl w2 hCtrl2 * place1 w2 W₇⁻¹ →
    (ctrl2 c t₁ t₂ h₁ h₂ h₁₂ V : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) =
      Complex.exp (Complex.I * (γ : ℂ)) •
        (place1 wOut1 W₆ * place1 wOut2 W₇ * cnotListMatrix p3 *
          place1 w1 (W₆⁻¹ * gU₁⁻¹) * place1 w2 (W₇⁻¹ * gU₂⁻¹) *
          cnotAt w1 w2 h12 *
          place1 w1 (rotYGate β₅) * cnotAt wCtrl w1 hCtrl1 *
          place1 w1 (rotYGate (-β₅ - Real.pi / 2)) *
          cnotAt w2 w1 h12.symm *
          place1 w1 (rotYGate (Real.pi / 2 + β₃)) * place1 w2 (rotZGate α₄) *
          cnotListMatrix p2 *
          place1 w1 (rotYGate (-β₃)) * place1 w2 (rotZGate (Real.pi / 2 - α₄)) *
          cnotAt w1 w2 h12 *
          place1 w1 R₁ * place1 w2 R₂ *
          cnotListMatrix p1 *
          place1 wInC (rotZGate ϕ) * place1 wIn1 (rotZGate (-α₁)) *
          place1 wIn2 (rotZGate (-α₂)) : Matrix.unitaryGroup (Fin 3 → Bool) ℂ).val
  hx_p1 : place1 w1 Cslib.Quantum.Gate.not * place1 w2 Cslib.Quantum.Gate.not *
      cnotListMatrix p1 * place1 wIn1 Cslib.Quantum.Gate.not *
      place1 wIn2 Cslib.Quantum.Gate.not = cnotListMatrix p1
  hx_p2 : place1 w1 Cslib.Quantum.Gate.not * place1 w2 Cslib.Quantum.Gate.not *
      cnotListMatrix p2 * place1 w1 Cslib.Quantum.Gate.not *
      place1 w2 Cslib.Quantum.Gate.not = cnotListMatrix p2

/-- Helper: rearranging `ctrl1 a b (Π(v₆)) * ctrl1 a d (Π(v₇))` into conjugated CNOT pair. -/
private lemma pair3_conj_eq {a b d : Fin 3} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    {v₆ v₇ : Fin 3 → ℝ} (hv₆ : IsUnitVec v₆) (hv₇ : IsUnitVec v₇)
    (W₆ W₇ gU₁ gU₂ : Cslib.Quantum.Gate 1)
    (h6 : ctrl1 a b hab (piRotGate hv₆) = place1 b W₆ * cnotAt a b hab * place1 b W₆⁻¹)
    (h7 : ctrl1 a d had (piRotGate hv₇) = place1 d W₇ * cnotAt a d had * place1 d W₇⁻¹) :
    ctrl1 a b hab (piRotGate hv₆) * ctrl1 a d had (piRotGate hv₇) *
        place1 b gU₁⁻¹ * place1 d gU₂⁻¹ =
      place1 b W₆ * place1 d W₇ * (cnotAt a b hab * cnotAt a d had) *
        place1 b (W₆⁻¹ * gU₁⁻¹) * place1 d (W₇⁻¹ * gU₂⁻¹) := by
  have hcb (G : Cslib.Quantum.Gate 1) :
      cnotAt a b hab * place1 d G = place1 d G * cnotAt a b hab := by
    rw [← ctrl1_not_eq_cnotAt]; exact ctrl1_place1_comm hab had hbd Cslib.Quantum.Gate.not G
  have hcd (G : Cslib.Quantum.Gate 1) :
      place1 b G * cnotAt a d had = cnotAt a d had * place1 b G := by
    rw [← ctrl1_not_eq_cnotAt]
    exact (ctrl1_place1_comm had hab hbd.symm Cslib.Quantum.Gate.not G).symm
  rw [h6, h7]
  calc (place1 b W₆ * cnotAt a b hab * place1 b W₆⁻¹) *
        (place1 d W₇ * cnotAt a d had * place1 d W₇⁻¹) *
        place1 b gU₁⁻¹ * place1 d gU₂⁻¹
    _ = place1 b W₆ * (cnotAt a b hab * place1 d W₇) * (place1 b W₆⁻¹ * cnotAt a d had) *
          (place1 d W₇⁻¹ * place1 b gU₁⁻¹) * place1 d gU₂⁻¹ := by
          simp only [mul_assoc]
          rw [← mul_assoc (place1 b W₆⁻¹) (place1 d W₇), place1_comm hbd]
          simp only [mul_assoc]
    _ = place1 b W₆ * place1 d W₇ * (cnotAt a b hab * cnotAt a d had) *
          (place1 b W₆⁻¹ * place1 b gU₁⁻¹) * (place1 d W₇⁻¹ * place1 d gU₂⁻¹) := by
          rw [hcb, hcd, place1_comm hbd.symm]; simp only [mul_assoc]
    _ = _ := by simp only [map_mul, mul_assoc]

/-- Helper: `[X]_b [X]_d (CNOT(a→b) · CNOT(a→d)) [X]_b [X]_d = CNOT(a→b) · CNOT(a→d)`. -/
private lemma x_conj_cnot_pair {a b d : Fin 3} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    place1 b Cslib.Quantum.Gate.not * place1 d Cslib.Quantum.Gate.not *
        (cnotAt a b hab * cnotAt a d had) *
        place1 b Cslib.Quantum.Gate.not * place1 d Cslib.Quantum.Gate.not =
      cnotAt a b hab * cnotAt a d had := by
  have hcb : cnotAt a b hab * place1 d Cslib.Quantum.Gate.not =
      place1 d Cslib.Quantum.Gate.not * cnotAt a b hab := by
    rw [← ctrl1_not_eq_cnotAt]
    exact ctrl1_place1_comm hab had hbd Cslib.Quantum.Gate.not Cslib.Quantum.Gate.not
  have hcd : place1 b Cslib.Quantum.Gate.not * cnotAt a d had =
      cnotAt a d had * place1 b Cslib.Quantum.Gate.not := by
    rw [← ctrl1_not_eq_cnotAt]
    exact (ctrl1_place1_comm had hab hbd.symm Cslib.Quantum.Gate.not Cslib.Quantum.Gate.not).symm
  calc place1 b Cslib.Quantum.Gate.not * place1 d Cslib.Quantum.Gate.not *
        (cnotAt a b hab * cnotAt a d had) *
        place1 b Cslib.Quantum.Gate.not * place1 d Cslib.Quantum.Gate.not
    _ = (place1 b Cslib.Quantum.Gate.not * cnotAt a b hab * place1 b Cslib.Quantum.Gate.not) *
          (place1 d Cslib.Quantum.Gate.not * cnotAt a d had * place1 d Cslib.Quantum.Gate.not) := by
          simp only [mul_assoc]
          rw [← mul_assoc (place1 d Cslib.Quantum.Gate.not) (cnotAt a b hab), ← hcb,
            mul_assoc (cnotAt a b hab) (place1 d Cslib.Quantum.Gate.not),
            ← mul_assoc (cnotAt a d had) (place1 b Cslib.Quantum.Gate.not), ← hcd]
          simp only [mul_assoc]
          rw [← mul_assoc (place1 d Cslib.Quantum.Gate.not) (place1 b Cslib.Quantum.Gate.not),
            place1_comm hbd.symm]
          simp only [mul_assoc]
    _ = cnotAt a b hab * cnotAt a d had := by
          rw [place1_not_conj_cnot hab, place1_not_conj_cnot had]

/-- Build `CU4Skeleton` for any distinct `(c, t₁, t₂)` and any `wantLNN : Bool`. -/
lemma exists_cu4Skeleton {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂) (h₁₂ : t₁ ≠ t₂)
    (V : Cslib.Quantum.Gate 2) (wantLNN : Bool) :
    Nonempty (CU4Skeleton c t₁ t₂ h₁ h₂ h₁₂ V wantLNN) := by
  cases wantLNN
  · -- Case 1: All-to-all (`10` CNOTs).
    obtain ⟨γ, ϕ, α₁, α₂, β₃, α₄, β₅, R₁, R₂, gU₁, gU₂, v₆, v₇, hv₆, hv₇, hmaster⟩ :=
      cu4_master_decomp h₁ h₂ h₁₂ V
    let P : List CnotEdge := [⟨c, t₂, h₂⟩, ⟨c, t₁, h₁⟩]
    have hP : cnotListMatrix P = cnotAt c t₁ h₁ * cnotAt c t₂ h₂ := by
      simp [P, cnotListMatrix_cons, cnotListMatrix_nil]
    refine ⟨{
      wInC := c, wIn1 := t₁, wIn2 := t₂, hInC1 := h₁, hInC2 := h₂, hIn12 := h₁₂
      wCtrl := c, w1 := t₁, w2 := t₂, hCtrl1 := h₁, hCtrl2 := h₂, h12 := h₁₂
      wOut1 := t₁, wOut2 := t₂, hOut12 := h₁₂
      p1 := P, p2 := P, p3 := P
      hlen := rfl
      hlnn_p1 := fun h => by cases h
      hlnn_p2 := fun h => by cases h
      hlnn_p3 := fun h => by cases h
      hlnn_ctrl1 := fun h => by cases h
      hlnn_12 := fun h => by cases h
      γ := γ, ϕ := ϕ, α₁ := α₁, α₂ := α₂, β₃ := β₃, α₄ := α₄, β₅ := β₅
      R₁ := R₁, R₂ := R₂, gU₁ := gU₁, gU₂ := gU₂
      v₆ := v₆, v₇ := v₇, hv₆ := hv₆, hv₇ := hv₇
      heq := fun W₆ W₇ h6 h7 => by
        rw [hmaster, hP]
        refine congrArg (fun M : Matrix.unitaryGroup (Fin 3 → Bool) ℂ =>
          Complex.exp (Complex.I * (γ : ℂ)) • M.val) ?_
        have hp3 := pair3_conj_eq h₁ h₂ h₁₂ hv₆ hv₇ W₆ W₇ gU₁ gU₂ h6 h7
        calc _ = (ctrl1 c t₁ h₁ (piRotGate hv₆) * ctrl1 c t₂ h₂ (piRotGate hv₇) *
              place1 t₁ gU₁⁻¹ * place1 t₂ gU₂⁻¹) *
            (cnotAt t₁ t₂ h₁₂ * place1 t₁ (rotYGate β₅) * cnotAt c t₁ h₁ *
              place1 t₁ (rotYGate (-β₅ - Real.pi / 2)) * cnotAt t₂ t₁ h₁₂.symm *
              place1 t₁ (rotYGate (Real.pi / 2 + β₃)) * place1 t₂ (rotZGate α₄) *
              (cnotAt c t₁ h₁ * cnotAt c t₂ h₂) * place1 t₁ (rotYGate (-β₃)) *
              place1 t₂ (rotZGate (Real.pi / 2 - α₄)) * cnotAt t₁ t₂ h₁₂ *
              place1 t₁ R₁ * place1 t₂ R₂ * (cnotAt c t₁ h₁ * cnotAt c t₂ h₂) *
              place1 c (rotZGate ϕ) * place1 t₁ (rotZGate (-α₁)) *
              place1 t₂ (rotZGate (-α₂))) := by simp only [mul_assoc]
          _ = _ := by rw [hp3]; simp only [mul_assoc]
      hx_p1 := by rw [hP]; exact x_conj_cnot_pair h₁ h₂ h₁₂
      hx_p2 := by rw [hP]; exact x_conj_cnot_pair h₁ h₂ h₁₂
    }⟩
  · -- Case 2: LNN (`13` CNOTs) — split into `c = 0 ∨ c = 2` (top/bottom) and `c = 1` (middle).
    have htop_adj :
        ∀ {a b d : Fin 3} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
          (_ : Int.natAbs ((a : ℤ) - (b : ℤ)) = 1)
          (_ : Int.natAbs ((b : ℤ) - (d : ℤ)) = 1)
          (W : Cslib.Quantum.Gate 2),
          Nonempty (CU4Skeleton a b d hab had hbd W true) := by
      intro a b d hab had hbd hadj1 hadj2 W
      obtain ⟨γ, ϕ, α₁, α₂, β₃, α₄, β₅, R₁, R₂, gU₁, gU₂, v₆, v₇, hv₆, hv₇, hmaster⟩ :=
        cu4_master_decomp hab had hbd W
      let P : List CnotEdge := [⟨b, d, hbd⟩, ⟨a, b, hab⟩, ⟨b, d, hbd⟩]
      have hP : cnotListMatrix P = cnotAt a b hab * cnotAt a d had := by
        simp only [P, cnotListMatrix_cons, cnotListMatrix_nil, one_mul]
        exact (cnot_cnot_eq_lnn hab had hbd).symm
      have hP_lnn : ∀ e ∈ P, e.isAdj := by
        intro e he
        simp only [P, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact hadj2
        · exact hadj1
        · exact hadj2
      refine ⟨{
        wInC := a, wIn1 := b, wIn2 := d, hInC1 := hab, hInC2 := had, hIn12 := hbd
        wCtrl := a, w1 := b, w2 := d, hCtrl1 := hab, hCtrl2 := had, h12 := hbd
        wOut1 := b, wOut2 := d, hOut12 := hbd
        p1 := P, p2 := P, p3 := P
        hlen := rfl
        hlnn_p1 := fun _ => hP_lnn
        hlnn_p2 := fun _ => hP_lnn
        hlnn_p3 := fun _ => hP_lnn
        hlnn_ctrl1 := fun _ => hadj1
        hlnn_12 := fun _ => hadj2
        γ := γ, ϕ := ϕ, α₁ := α₁, α₂ := α₂, β₃ := β₃, α₄ := α₄, β₅ := β₅
        R₁ := R₁, R₂ := R₂, gU₁ := gU₁, gU₂ := gU₂
        v₆ := v₆, v₇ := v₇, hv₆ := hv₆, hv₇ := hv₇
        heq := fun W₆ W₇ h6 h7 => by
          rw [hmaster, hP]
          refine congrArg (fun M : Matrix.unitaryGroup (Fin 3 → Bool) ℂ =>
            Complex.exp (Complex.I * (γ : ℂ)) • M.val) ?_
          have hp3 := pair3_conj_eq hab had hbd hv₆ hv₇ W₆ W₇ gU₁ gU₂ h6 h7
          calc _ = (ctrl1 a b hab (piRotGate hv₆) * ctrl1 a d had (piRotGate hv₇) *
                place1 b gU₁⁻¹ * place1 d gU₂⁻¹) *
              (cnotAt b d hbd * place1 b (rotYGate β₅) * cnotAt a b hab *
                place1 b (rotYGate (-β₅ - Real.pi / 2)) * cnotAt d b hbd.symm *
                place1 b (rotYGate (Real.pi / 2 + β₃)) * place1 d (rotZGate α₄) *
                (cnotAt a b hab * cnotAt a d had) * place1 b (rotYGate (-β₃)) *
                place1 d (rotZGate (Real.pi / 2 - α₄)) * cnotAt b d hbd *
                place1 b R₁ * place1 d R₂ * (cnotAt a b hab * cnotAt a d had) *
                place1 a (rotZGate ϕ) * place1 b (rotZGate (-α₁)) *
                place1 d (rotZGate (-α₂))) := by simp only [mul_assoc]
            _ = _ := by rw [hp3]; simp only [mul_assoc]
        hx_p1 := by rw [hP]; exact x_conj_cnot_pair hab had hbd
        hx_p2 := by rw [hP]; exact x_conj_cnot_pair hab had hbd
      }⟩
    by_cases hc1 : c = 1
    · -- LNN Mid (`c = 1`, swap `(t₁, c)` = `(a, b)` where `a = t₁, b = c, d = t₂`).
      have hadj1 : Int.natAbs ((t₁ : ℤ) - (c : ℤ)) = 1 := by
        subst hc1; fin_cases t₁ <;> simp_all
      have hadj1' : Int.natAbs ((c : ℤ) - (t₁ : ℤ)) = 1 := by
        rw [show (c : ℤ) - (t₁ : ℤ) = -((t₁ : ℤ) - (c : ℤ)) by ring, Int.natAbs_neg]; exact hadj1
      have hadj2 : Int.natAbs ((c : ℤ) - (t₂ : ℤ)) = 1 := by
        subst hc1; fin_cases t₂ <;> simp_all
      obtain ⟨γ, ϕ, α₁, α₂, β₃, α₄, β₅, R₁, R₂, gU₁, gU₂, v₆, v₇, hv₆, hv₇, hmaster⟩ :=
        cu4_master_decomp h₁.symm h₁₂ h₂ V
      let P1 : List CnotEdge := [⟨c, t₂, h₂⟩, ⟨t₁, c, h₁.symm⟩, ⟨c, t₁, h₁⟩]
      let P2 : List CnotEdge := [⟨c, t₂, h₂⟩, ⟨t₁, c, h₁.symm⟩, ⟨c, t₂, h₂⟩]
      let P3 : List CnotEdge := [⟨c, t₁, h₁⟩, ⟨t₁, c, h₁.symm⟩, ⟨c, t₂, h₂⟩]
      have hP1 : cnotListMatrix P1 =
          (cnotAt t₁ c h₁.symm * cnotAt t₁ t₂ h₁₂) * swapAt t₁ c h₁.symm := by
        simp only [P1, cnotListMatrix_cons, cnotListMatrix_nil, one_mul]
        have hsw : cnotAt t₁ t₂ h₁₂ * swapAt t₁ c h₁.symm =
            swapAt t₁ c h₁.symm * cnotAt c t₂ h₂ := by
          rw [← ctrl1_not_eq_cnotAt, ← ctrl1_not_eq_cnotAt]
          exact ctrl1_swap_comm h₁.symm h₁₂ h₂ Cslib.Quantum.Gate.not
        calc cnotAt c t₁ h₁ * cnotAt t₁ c h₁.symm * cnotAt c t₂ h₂
          _ = (cnotAt t₁ c h₁.symm * swapAt t₁ c h₁.symm) * cnotAt c t₂ h₂ := by
                rw [← cnot_mul_swap_eq h₁.symm]
          _ = cnotAt t₁ c h₁.symm * (swapAt t₁ c h₁.symm * cnotAt c t₂ h₂) := by rw [mul_assoc]
          _ = cnotAt t₁ c h₁.symm * (cnotAt t₁ t₂ h₁₂ * swapAt t₁ c h₁.symm) := by rw [← hsw]
          _ = _ := by rw [← mul_assoc]
      have hP2 : cnotListMatrix P2 = cnotAt t₁ c h₁.symm * cnotAt t₁ t₂ h₁₂ := by
        simp only [P2, cnotListMatrix_cons, cnotListMatrix_nil, one_mul]
        exact (cnot_cnot_eq_lnn h₁.symm h₁₂ h₂).symm
      have hP3 : cnotListMatrix P3 =
          swapAt t₁ c h₁.symm * (cnotAt t₁ c h₁.symm * cnotAt t₁ t₂ h₁₂) := by
        simp only [P3, cnotListMatrix_cons, cnotListMatrix_nil, one_mul]
        have hcomm : cnotAt t₁ c h₁.symm * cnotAt t₁ t₂ h₁₂ =
            cnotAt t₁ t₂ h₁₂ * cnotAt t₁ c h₁.symm := by
          rw [← ctrl1_not_eq_cnotAt, ← ctrl1_not_eq_cnotAt]
          exact ctrl1_ctrl1_same_ctrl_comm h₁.symm h₁₂ h₂ Cslib.Quantum.Gate.not
            Cslib.Quantum.Gate.not
        have hsw : cnotAt c t₂ h₂ * swapAt t₁ c h₁.symm =
            swapAt t₁ c h₁.symm * cnotAt t₁ t₂ h₁₂ := by
          rw [← ctrl1_not_eq_cnotAt, ← ctrl1_not_eq_cnotAt]
          exact ctrl1_swap_comm' h₁.symm h₁₂ h₂ Cslib.Quantum.Gate.not
        calc cnotAt c t₂ h₂ * cnotAt t₁ c h₁.symm * cnotAt c t₁ h₁
          _ = cnotAt c t₂ h₂ * (swapAt t₁ c h₁.symm * cnotAt t₁ c h₁.symm) := by
                rw [mul_assoc, ← swap_mul_cnot_eq h₁.symm]
          _ = (cnotAt c t₂ h₂ * swapAt t₁ c h₁.symm) * cnotAt t₁ c h₁.symm := by rw [← mul_assoc]
          _ = swapAt t₁ c h₁.symm * (cnotAt t₁ t₂ h₁₂ * cnotAt t₁ c h₁.symm) := by
                rw [hsw, mul_assoc]
          _ = _ := by rw [← hcomm]
      refine ⟨{
        wInC := c, wIn1 := t₁, wIn2 := t₂, hInC1 := h₁, hInC2 := h₂, hIn12 := h₁₂
        wCtrl := t₁, w1 := c, w2 := t₂, hCtrl1 := h₁.symm, hCtrl2 := h₁₂, h12 := h₂
        wOut1 := t₁, wOut2 := t₂, hOut12 := h₁₂
        p1 := P1, p2 := P2, p3 := P3
        hlen := rfl
        hlnn_p1 := fun _ e he => by
          simp only [P1, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl
          · exact hadj2
          · exact hadj1
          · exact hadj1'
        hlnn_p2 := fun _ e he => by
          simp only [P2, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl
          · exact hadj2
          · exact hadj1
          · exact hadj2
        hlnn_p3 := fun _ e he => by
          simp only [P3, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl
          · exact hadj1'
          · exact hadj1
          · exact hadj2
        hlnn_ctrl1 := fun _ => hadj1
        hlnn_12 := fun _ => hadj2
        γ := γ, ϕ := ϕ, α₁ := α₁, α₂ := α₂, β₃ := β₃, α₄ := α₄, β₅ := β₅
        R₁ := R₁, R₂ := R₂, gU₁ := gU₁, gU₂ := gU₂
        v₆ := v₆, v₇ := v₇, hv₆ := hv₆, hv₇ := hv₇
        heq := fun W₆ W₇ h6 h7 => by
          rw [← ctrl2_swap_ctrl_tgt1 h₁ h₂ h₁₂ V]
          simp only [Submonoid.coe_mul]
          rw [hmaster]
          simp only [Matrix.mul_smul, Matrix.smul_mul]
          have hconj :
              swapAt t₁ c h₁.symm *
                (ctrl1 t₁ c h₁.symm (piRotGate hv₆) * ctrl1 t₁ t₂ h₁₂ (piRotGate hv₇) *
                  place1 c gU₁⁻¹ * place1 t₂ gU₂⁻¹ *
                  cnotAt c t₂ h₂ *
                  place1 c (rotYGate β₅) * cnotAt t₁ c h₁.symm *
                  place1 c (rotYGate (-β₅ - Real.pi / 2)) *
                  cnotAt t₂ c h₂.symm *
                  place1 c (rotYGate (Real.pi / 2 + β₃)) * place1 t₂ (rotZGate α₄) *
                  (cnotAt t₁ c h₁.symm * cnotAt t₁ t₂ h₁₂) *
                  place1 c (rotYGate (-β₃)) * place1 t₂ (rotZGate (Real.pi / 2 - α₄)) *
                  cnotAt c t₂ h₂ *
                  place1 c R₁ * place1 t₂ R₂ *
                  (cnotAt t₁ c h₁.symm * cnotAt t₁ t₂ h₁₂) *
                  place1 t₁ (rotZGate ϕ) * place1 c (rotZGate (-α₁)) *
                  place1 t₂ (rotZGate (-α₂))) *
                swapAt t₁ c h₁.symm =
              place1 t₁ W₆ * place1 t₂ W₇ * cnotListMatrix P3 *
                place1 c (W₆⁻¹ * gU₁⁻¹) * place1 t₂ (W₇⁻¹ * gU₂⁻¹) *
                cnotAt c t₂ h₂ *
                place1 c (rotYGate β₅) * cnotAt t₁ c h₁.symm *
                place1 c (rotYGate (-β₅ - Real.pi / 2)) *
                cnotAt t₂ c h₂.symm *
                place1 c (rotYGate (Real.pi / 2 + β₃)) * place1 t₂ (rotZGate α₄) *
                cnotListMatrix P2 *
                place1 c (rotYGate (-β₃)) * place1 t₂ (rotZGate (Real.pi / 2 - α₄)) *
                cnotAt c t₂ h₂ *
                place1 c R₁ * place1 t₂ R₂ *
                cnotListMatrix P1 *
                place1 c (rotZGate ϕ) * place1 t₁ (rotZGate (-α₁)) *
                place1 t₂ (rotZGate (-α₂)) := by
            have hp3 := pair3_conj_eq h₁.symm h₁₂ h₂ hv₆ hv₇ W₆ W₇ gU₁ gU₂ h6 h7
            have hL :
                swapAt t₁ c h₁.symm * (place1 c W₆ * place1 t₂ W₇) =
                  place1 t₁ W₆ * place1 t₂ W₇ * swapAt t₁ c h₁.symm := by
              calc swapAt t₁ c h₁.symm * (place1 c W₆ * place1 t₂ W₇)
                _ = (swapAt t₁ c h₁.symm * place1 c W₆) * place1 t₂ W₇ := by rw [mul_assoc]
                _ = place1 t₁ W₆ * (swapAt t₁ c h₁.symm * place1 t₂ W₇) := by
                      rw [← place1_swap_comm' h₁.symm W₆, mul_assoc]
                _ = place1 t₁ W₆ * place1 t₂ W₇ * swapAt t₁ c h₁.symm := by
                      rw [← place1_swap_comm_third h₁.symm h₁₂ h₂ W₇, mul_assoc]
            have hR :
                (place1 t₁ (rotZGate ϕ) * place1 c (rotZGate (-α₁)) *
                  place1 t₂ (rotZGate (-α₂))) * swapAt t₁ c h₁.symm =
                swapAt t₁ c h₁.symm *
                  (place1 c (rotZGate ϕ) * place1 t₁ (rotZGate (-α₁)) *
                    place1 t₂ (rotZGate (-α₂))) := by
              calc (place1 t₁ (rotZGate ϕ) * place1 c (rotZGate (-α₁)) *
                    place1 t₂ (rotZGate (-α₂))) * swapAt t₁ c h₁.symm
                _ = place1 t₁ (rotZGate ϕ) * (place1 c (rotZGate (-α₁)) * swapAt t₁ c h₁.symm) *
                      place1 t₂ (rotZGate (-α₂)) := by
                      rw [mul_assoc, place1_swap_comm_third h₁.symm h₁₂ h₂]; simp only [mul_assoc]
                _ = (place1 t₁ (rotZGate ϕ) * swapAt t₁ c h₁.symm) *
                      place1 t₁ (rotZGate (-α₁)) * place1 t₂ (rotZGate (-α₂)) := by
                      rw [place1_swap_comm h₁.symm]; simp only [mul_assoc]
                _ = _ := by rw [place1_swap_comm' h₁.symm]; simp only [mul_assoc]
            rw [hP1, hP2, hP3]
            calc _ = swapAt t₁ c h₁.symm *
                  ((ctrl1 t₁ c h₁.symm (piRotGate hv₆) * ctrl1 t₁ t₂ h₁₂ (piRotGate hv₇) *
                    place1 c gU₁⁻¹ * place1 t₂ gU₂⁻¹) *
                  (cnotAt c t₂ h₂ * place1 c (rotYGate β₅) * cnotAt t₁ c h₁.symm *
                    place1 c (rotYGate (-β₅ - Real.pi / 2)) * cnotAt t₂ c h₂.symm *
                    place1 c (rotYGate (Real.pi / 2 + β₃)) * place1 t₂ (rotZGate α₄) *
                    (cnotAt t₁ c h₁.symm * cnotAt t₁ t₂ h₁₂) * place1 c (rotYGate (-β₃)) *
                    place1 t₂ (rotZGate (Real.pi / 2 - α₄)) * cnotAt c t₂ h₂ *
                    place1 c R₁ * place1 t₂ R₂ * (cnotAt t₁ c h₁.symm * cnotAt t₁ t₂ h₁₂) *
                    (place1 t₁ (rotZGate ϕ) * place1 c (rotZGate (-α₁)) *
                      place1 t₂ (rotZGate (-α₂))))) * swapAt t₁ c h₁.symm := by
                    simp only [mul_assoc]
              _ = (swapAt t₁ c h₁.symm * (place1 c W₆ * place1 t₂ W₇)) *
                    (cnotAt t₁ c h₁.symm * cnotAt t₁ t₂ h₁₂) *
                    place1 c (W₆⁻¹ * gU₁⁻¹) * place1 t₂ (W₇⁻¹ * gU₂⁻¹) *
                    cnotAt c t₂ h₂ * place1 c (rotYGate β₅) * cnotAt t₁ c h₁.symm *
                    place1 c (rotYGate (-β₅ - Real.pi / 2)) * cnotAt t₂ c h₂.symm *
                    place1 c (rotYGate (Real.pi / 2 + β₃)) * place1 t₂ (rotZGate α₄) *
                    (cnotAt t₁ c h₁.symm * cnotAt t₁ t₂ h₁₂) * place1 c (rotYGate (-β₃)) *
                    place1 t₂ (rotZGate (Real.pi / 2 - α₄)) * cnotAt c t₂ h₂ *
                    place1 c R₁ * place1 t₂ R₂ * (cnotAt t₁ c h₁.symm * cnotAt t₁ t₂ h₁₂) *
                    ((place1 t₁ (rotZGate ϕ) * place1 c (rotZGate (-α₁)) *
                      place1 t₂ (rotZGate (-α₂))) * swapAt t₁ c h₁.symm) := by
                    rw [hp3]; simp only [mul_assoc]
              _ = _ := by rw [hL, hR]; simp only [mul_assoc]
          simpa only [Submonoid.coe_mul] using
            congrArg (fun M : Matrix.unitaryGroup (Fin 3 → Bool) ℂ =>
              Complex.exp (Complex.I * (γ : ℂ)) • M.val) hconj
        hx_p1 := by
          rw [hP1]
          have hsw :
              swapAt t₁ c h₁.symm * place1 t₁ Cslib.Quantum.Gate.not *
                  place1 t₂ Cslib.Quantum.Gate.not =
                place1 c Cslib.Quantum.Gate.not * place1 t₂ Cslib.Quantum.Gate.not *
                  swapAt t₁ c h₁.symm := by
            calc swapAt t₁ c h₁.symm * place1 t₁ Cslib.Quantum.Gate.not *
                  place1 t₂ Cslib.Quantum.Gate.not
              _ = place1 c Cslib.Quantum.Gate.not *
                    (swapAt t₁ c h₁.symm * place1 t₂ Cslib.Quantum.Gate.not) := by
                    rw [← place1_swap_comm h₁.symm, mul_assoc]
              _ = _ := by rw [← place1_swap_comm_third h₁.symm h₁₂ h₂, mul_assoc]
          calc place1 c Cslib.Quantum.Gate.not * place1 t₂ Cslib.Quantum.Gate.not *
                ((cnotAt t₁ c h₁.symm * cnotAt t₁ t₂ h₁₂) * swapAt t₁ c h₁.symm) *
                place1 t₁ Cslib.Quantum.Gate.not * place1 t₂ Cslib.Quantum.Gate.not
            _ = place1 c Cslib.Quantum.Gate.not * place1 t₂ Cslib.Quantum.Gate.not *
                  (cnotAt t₁ c h₁.symm * cnotAt t₁ t₂ h₁₂) *
                  (swapAt t₁ c h₁.symm * place1 t₁ Cslib.Quantum.Gate.not *
                    place1 t₂ Cslib.Quantum.Gate.not) := by simp only [mul_assoc]
            _ = (place1 c Cslib.Quantum.Gate.not * place1 t₂ Cslib.Quantum.Gate.not *
                  (cnotAt t₁ c h₁.symm * cnotAt t₁ t₂ h₁₂) *
                  place1 c Cslib.Quantum.Gate.not * place1 t₂ Cslib.Quantum.Gate.not) *
                  swapAt t₁ c h₁.symm := by rw [hsw]; simp only [mul_assoc]
            _ = _ := by rw [x_conj_cnot_pair h₁.symm h₁₂ h₂]
        hx_p2 := by rw [hP2]; exact x_conj_cnot_pair h₁.symm h₁₂ h₂
      }⟩
    · -- LNN Top (`c = 0 ∨ c = 2`).
      have hc02 : c = 0 ∨ c = 2 := by fin_cases c <;> simp_all
      by_cases ht1 : t₁ = 1
      · have hadj1 : Int.natAbs ((c : ℤ) - (t₁ : ℤ)) = 1 := by
          rcases hc02 with rfl | rfl <;> subst ht1 <;> decide
        have hadj2 : Int.natAbs ((t₁ : ℤ) - (t₂ : ℤ)) = 1 := by
          rcases hc02 with rfl | rfl <;> subst ht1 <;> fin_cases t₂ <;> simp_all
        exact htop_adj h₁ h₂ h₁₂ hadj1 hadj2 V
      · have ht2 : t₂ = 1 := by
          rcases hc02 with rfl | rfl <;> fin_cases t₁ <;> fin_cases t₂ <;> simp_all
        have hadj1 : Int.natAbs ((c : ℤ) - (t₂ : ℤ)) = 1 := by
          rcases hc02 with rfl | rfl <;> subst ht2 <;> decide
        have hadj2 : Int.natAbs ((t₂ : ℤ) - (t₁ : ℤ)) = 1 := by
          rcases hc02 with rfl | rfl <;> subst ht2 <;> fin_cases t₁ <;> simp_all
        obtain ⟨S⟩ := htop_adj h₂ h₁ h₁₂.symm hadj1 hadj2 (swapGate * V * swapGate)
        exact ⟨{
          S with
          heq := fun W₆ W₇ h6 h7 => by
            rw [ctrl2_swap_targets h₁ h₂ h₁₂ V]
            exact S.heq W₆ W₇ h6 h7
        }⟩


end Papers.arxiv_2402_12356
