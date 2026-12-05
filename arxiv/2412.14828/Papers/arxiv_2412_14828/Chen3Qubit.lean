module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialiang Tang, Jialin Zhang, Xiaoming Sun,
   "Quantum circuit synthesis with SQiSW", arXiv:2412.14828, https://arxiv.org/abs/2412.14828,
   DOI: https://doi.org/10.22331/q-2025-10-20-1889. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14828.QSD
import Mathlib.Analysis.Complex.Arg
import TauCeti.Analysis.Matrix.Normal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# 11 Two-Qubit Gate Decomposition of Arbitrary 3-Qubit Gates (`main.tex:420-469`)

Proves Lemma 5 (`main.tex:420-469`, citing Chen et al. 2023) unconditionally under standard Lean
axioms: every 3-qubit unitary gate `U : Gate 3` decomposes into 11 two-qubit gates on wires
`(0, 1)`, `(0, 2)`, and `(1, 2)` with the exact architecture of `main.tex:439-462`, where four
gates are diagonal, the central gate is `CZ` on `(0, 2)`, and the two gates `V₅, V₆` on `(0, 1)`
are products of a diagonal gate and a `q[1]`-controlled `Ry` rotation on `q[0]`.

## Main results

- `lemma_5_three_qubit_eleven_two_qubit_gates`: Exact 11-gate structural decomposition of any
  `U : Gate 3` matching `main.tex:439-462`.
- `lemma_5_eleven_two_qubit_circuit`: Circuit packaging as a length-11 two-qubit `Circuit 3`.
-/

public section

namespace Papers.arxiv_2412_14828

open Complex Matrix Cslib.Quantum
open scoped Real

/-! ### Trigonometric identity and eigenvalue pairing in `U(4)` -/

private lemma sin_four_sum_eq (a b c : ℝ) :
    Real.sin a + Real.sin b + Real.sin c - Real.sin (a + b + c) =
      4 * Real.sin ((a + b) / 2) * Real.sin ((a + c) / 2) * Real.sin ((b + c) / 2) := by
  set x := (a + b) / 2
  set y := (a + c) / 2
  set z := (b + c) / 2
  have ha : a = (x + y) - z := by dsimp only [x, y, z]; ring
  have hb : b = (x - y) + z := by dsimp only [x, y, z]; ring
  have hc : c = (y - x) + z := by dsimp only [x, y, z]; ring
  have habc : a + b + c = (x + y) + z := by dsimp only [x, y, z]; ring
  rw [habc, ha, hb, hc]
  simp only [Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub]
  ring

private lemma cexp_I_eq_one_of_sin_half_eq_zero {r : ℝ} (h : Real.sin (r / 2) = 0) :
    Complex.exp (I * (r : ℂ)) = 1 := by
  rw [mul_comm, Complex.exp_mul_I]
  have hsin : Real.sin r = 0 := by
    rw [show r = 2 * (r / 2) by ring, Real.sin_two_mul, h]; ring
  have hcos : Real.cos r = 1 := by
    have hcs : Real.cos (r / 2) ^ 2 = 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (r / 2), h]
    rw [show r = 2 * (r / 2) by ring, Real.cos_two_mul, hcs]; ring
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  simp

private lemma exists_rz_kron_I_eigenvalue_pair (M : Gate 2) :
    ∃ (θ₀ : ℝ) (Vm : Matrix (Fin 4) (Fin 4) ℂ) (μ : Fin 4 → ℂ),
      Vm ∈ unitaryGroup (Fin 4) ℂ ∧
      (∀ i, ‖μ i‖ = 1) ∧
      μ 0 * μ 3 = μ 1 * μ 2 ∧
      star Vm * (gate2EquivUnitaryFin4 (kroneckerGate (gateRz θ₀) 1 * M) :
        Matrix (Fin 4) (Fin 4) ℂ) * Vm = Matrix.diagonal μ := by
  let UM : Matrix (Fin 4) (Fin 4) ℂ := gate2EquivUnitaryFin4 M
  have hUM_u : UM ∈ unitaryGroup (Fin 4) ℂ := (gate2EquivUnitaryFin4 M).2
  obtain ⟨φ, hW0_su⟩ := exists_phase_mul_mem_specialUnitaryGroup hUM_u
  let W0 : Matrix (Fin 4) (Fin 4) ℂ := Complex.exp (I * (φ : ℂ)) • UM
  have hW0_u : W0 ∈ unitaryGroup (Fin 4) ℂ := hW0_su.1
  have hW0_det : W0.det = 1 := hW0_su.2
  let K (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
    gate2EquivUnitaryFin4 (kroneckerGate (gateRz θ) 1)
  have hK_diag (θ : ℝ) : K θ = Matrix.diagonal
      ![Complex.exp (-(I * ((θ : ℂ) / 2))), Complex.exp (-(I * ((θ : ℂ) / 2))),
        Complex.exp (I * ((θ : ℂ) / 2)), Complex.exp (I * ((θ : ℂ) / 2))] := by
    dsimp only [K]
    rw [gate2EquivUnitaryFin4_kroneckerGate, gate1EquivUnitaryFin2_gateRz, map_one,
      Submonoid.coe_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [kronFin2_apply, matRz_apply, Matrix.one_apply]
  have hK_det (θ : ℝ) : (K θ).det = 1 := by
    rw [hK_diag, Matrix.det_diagonal, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ← Complex.exp_add]
    have h0 : -(I * ((θ : ℂ) / 2)) + -(I * ((θ : ℂ) / 2)) +
        I * ((θ : ℂ) / 2) + I * ((θ : ℂ) / 2) = 0 := by ring
    rw [h0, Complex.exp_zero]
  have hK_2pi : K (2 * Real.pi) = -K 0 := by
    rw [hK_diag, hK_diag]
    have hp : Complex.exp (I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm, Complex.exp_pi_mul_I]
    have hm : Complex.exp (-(I * (Real.pi : ℂ))) = -1 := by
      rw [Complex.exp_neg, hp]; norm_num
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hp, hm]
  let g : ℝ → ℝ := fun θ => ((K θ * W0).trace).im
  have hg_eq (θ : ℝ) : g θ =
      (Complex.exp (-(I * ((θ : ℂ) / 2))) * (W0 0 0 + W0 1 1) +
       Complex.exp (I * ((θ : ℂ) / 2)) * (W0 2 2 + W0 3 3)).im := by
    dsimp only [g]
    rw [hK_diag]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    congr 1; simp; ring
  have hg_cont : Continuous g := by
    have hfun : g = fun θ : ℝ =>
        (Complex.exp (-(I * ((θ : ℂ) / 2))) * (W0 0 0 + W0 1 1) +
         Complex.exp (I * ((θ : ℂ) / 2)) * (W0 2 2 + W0 3 3)).im := funext hg_eq
    rw [hfun]
    fun_prop
  have hg_2pi : g (2 * Real.pi) = -g 0 := by
    dsimp only [g]
    rw [hK_2pi, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_im]
  obtain ⟨θ₀, _, hθ₀⟩ : ∃ θ₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), g θ₀ = 0 := by
    have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    by_cases h0 : g 0 ≤ 0
    · exact intermediate_value_Icc hle hg_cont.continuousOn ⟨h0, by linarith⟩
    · exact intermediate_value_Icc' hle hg_cont.continuousOn ⟨by linarith, by linarith⟩
  let A : Matrix (Fin 4) (Fin 4) ℂ := K θ₀ * W0
  have hA_u : A ∈ unitaryGroup (Fin 4) ℂ :=
    mul_mem (gate2EquivUnitaryFin4 (kroneckerGate (gateRz θ₀) 1)).2 hW0_u
  have hA_det : A.det = 1 := by
    dsimp only [A]; rw [Matrix.det_mul, hK_det, hW0_det, mul_one]
  have hA_im : (A.trace).im = 0 := hθ₀
  have : IsStarNormal A := by
    refine ⟨?_⟩
    change star A * A = A * star A
    rw [mem_unitaryGroup_iff'.mp hA_u, mem_unitaryGroup_iff.mp hA_u]
  obtain ⟨V0, hV0_u, d, hdiag0⟩ := Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal A
  have hd_u : Matrix.diagonal d ∈ unitaryGroup (Fin 4) ℂ := by
    rw [← hdiag0]
    exact mul_mem (mul_mem (Unitary.star_mem hV0_u) hA_u) hV0_u
  have hd_norm (i : Fin 4) : ‖d i‖ = 1 := by
    have h := congrFun (congrFun (mem_unitaryGroup_iff.mp hd_u) i) i
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, star_apply, Complex.star_def,
      Matrix.one_apply_eq] at h
    rw [Finset.sum_eq_single i] at h
    · simp only [↓reduceIte] at h
      have hre := congrArg Complex.re h
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hre
      nlinarith only [norm_nonneg (d i), hre]
    · intro k _ hk; simp [Ne.symm hk]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  have hd_prod : d 0 * d 1 * d 2 * d 3 = 1 := by
    have hdet : (Matrix.diagonal d).det = 1 := by
      rw [← hdiag0, Matrix.det_mul, Matrix.det_mul, mul_comm (star V0).det, mul_assoc,
        ← Matrix.det_mul, mem_unitaryGroup_iff'.mp hV0_u, Matrix.det_one, mul_one, hA_det]
    rw [Matrix.det_diagonal, Fin.prod_univ_four] at hdet
    exact hdet
  have hd_tr_im : (d 0 + d 1 + d 2 + d 3).im = 0 := by
    have htr : (Matrix.diagonal d).trace = A.trace := by
      rw [← hdiag0, Matrix.trace_mul_cycle, mem_unitaryGroup_iff.mp hV0_u, one_mul]
    rw [Matrix.trace_diagonal, Fin.sum_univ_four] at htr
    rw [htr, hA_im]
  let t0 : ℝ := Complex.arg (d 0)
  let t1 : ℝ := Complex.arg (d 1)
  let t2 : ℝ := Complex.arg (d 2)
  have hd_exp (i : Fin 4) : d i = Complex.exp (I * (Complex.arg (d i) : ℂ)) := by
    have h := Complex.norm_mul_exp_arg_mul_I (d i)
    rw [hd_norm i, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h.symm
  have hd0 : d 0 = Complex.exp (I * (t0 : ℂ)) := hd_exp 0
  have hd1 : d 1 = Complex.exp (I * (t1 : ℂ)) := hd_exp 1
  have hd2 : d 2 = Complex.exp (I * (t2 : ℂ)) := hd_exp 2
  have hd3 : d 3 = Complex.exp (-(I * ((t0 + t1 + t2 : ℝ) : ℂ))) := by
    have hmul : d 0 * d 1 * d 2 = Complex.exp (I * ((t0 + t1 + t2 : ℝ) : ℂ)) := by
      rw [hd0, hd1, hd2, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hne : d 0 * d 1 * d 2 ≠ 0 := by rw [hmul]; exact Complex.exp_ne_zero _
    have h3 : d 3 = (d 0 * d 1 * d 2)⁻¹ := eq_inv_of_mul_eq_one_right hd_prod
    rw [h3, hmul, ← Complex.exp_neg]
  have him_sin : Real.sin t0 + Real.sin t1 + Real.sin t2 - Real.sin (t0 + t1 + t2) = 0 := by
    have him (r : ℝ) : (Complex.exp (I * (r : ℂ))).im = Real.sin r := by
      rw [mul_comm, Complex.exp_mul_I]
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have him_neg (r : ℝ) : (Complex.exp (-(I * (r : ℂ)))).im = -Real.sin r := by
      have h : -(I * (r : ℂ)) = I * ((-r : ℝ) : ℂ) := by push_cast; ring
      rw [h, him, Real.sin_neg]
    rw [hd0, hd1, hd2, hd3] at hd_tr_im
    simp only [Complex.add_im, him, him_neg] at hd_tr_im
    linarith
  rw [sin_four_sum_eq] at him_sin
  have hzero : Real.sin ((t0 + t1) / 2) = 0 ∨ Real.sin ((t0 + t2) / 2) = 0 ∨
      Real.sin ((t1 + t2) / 2) = 0 := by
    rcases mul_eq_zero.mp him_sin with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · rcases mul_eq_zero.mp h1 with h4 | hs1
        · norm_num at h4
        · exact Or.inl hs1
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  have hpair_perm : ∃ σ : Equiv.Perm (Fin 4), d (σ 0) * d (σ 3) = d (σ 1) * d (σ 2) := by
    rcases hzero with h01 | h02 | h12
    · have h01' : d 0 * d 1 = 1 := by
        rw [hd0, hd1, ← Complex.exp_add, show I * (t0 : ℂ) + I * (t1 : ℂ) =
          I * ((t0 + t1 : ℝ) : ℂ) by push_cast; ring]
        exact cexp_I_eq_one_of_sin_half_eq_zero h01
      have h23' : d 2 * d 3 = 1 := by
        have h : (d 0 * d 1) * (d 2 * d 3) = 1 := by linear_combination hd_prod
        rw [h01', one_mul] at h; exact h
      refine ⟨Equiv.swap 1 3, ?_⟩
      simp [Equiv.swap_apply_of_ne_of_ne, h01', mul_comm (d 3) (d 2), h23']
    · have h02' : d 0 * d 2 = 1 := by
        rw [hd0, hd2, ← Complex.exp_add, show I * (t0 : ℂ) + I * (t2 : ℂ) =
          I * ((t0 + t2 : ℝ) : ℂ) by push_cast; ring]
        exact cexp_I_eq_one_of_sin_half_eq_zero h02
      have h13' : d 1 * d 3 = 1 := by
        have h : (d 0 * d 2) * (d 1 * d 3) = 1 := by linear_combination hd_prod
        rw [h02', one_mul] at h; exact h
      refine ⟨Equiv.swap 2 3, ?_⟩
      simp [Equiv.swap_apply_of_ne_of_ne, h02', h13']
    · have h12' : d 1 * d 2 = 1 := by
        rw [hd1, hd2, ← Complex.exp_add, show I * (t1 : ℂ) + I * (t2 : ℂ) =
          I * ((t1 + t2 : ℝ) : ℂ) by push_cast; ring]
        exact cexp_I_eq_one_of_sin_half_eq_zero h12
      have h03' : d 0 * d 3 = 1 := by
        have h : (d 1 * d 2) * (d 0 * d 3) = 1 := by linear_combination hd_prod
        rw [h12', one_mul] at h; exact h
      refine ⟨1, ?_⟩
      simp [h03', h12']
  obtain ⟨σ, hσ_pair⟩ := hpair_perm
  let Pσ : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j => if i = σ j then 1 else 0
  have hPσ_u : Pσ ∈ unitaryGroup (Fin 4) ℂ := by
    rw [mem_unitaryGroup_iff]
    ext i j
    simp only [Pσ, Matrix.mul_apply, star_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · intro k _ hk
      have hne : i ≠ σ k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  let Vm : Matrix (Fin 4) (Fin 4) ℂ := V0 * Pσ
  have hVm_u : Vm ∈ unitaryGroup (Fin 4) ℂ := mul_mem hV0_u hPσ_u
  have hdiag_perm : star Vm * A * Vm = Matrix.diagonal (d ∘ σ) := by
    have hstep : star Pσ * Matrix.diagonal d * Pσ = Matrix.diagonal (d ∘ σ) := by
      ext i j
      simp only [Pσ, Matrix.mul_apply, star_apply, Matrix.of_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single (σ j)]
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single (σ j)]
        · by_cases hij : i = j
          · subst hij; simp
          · have hne : σ j ≠ σ i := fun h => hij (σ.injective h.symm)
            simp [hij, hne]
        · intro k _ hk; simp [hk]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro k _ hk; simp [hk]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    calc
      star Vm * A * Vm = star Pσ * (star V0 * A * V0) * Pσ := by
        dsimp only [Vm]; rw [star_mul]; simp only [Matrix.mul_assoc]
      _ = star Pσ * Matrix.diagonal d * Pσ := by rw [hdiag0]
      _ = Matrix.diagonal (d ∘ σ) := hstep
  let μ : Fin 4 → ℂ := fun i => Complex.exp (-(I * (φ : ℂ))) * d (σ i)
  refine ⟨θ₀, Vm, μ, hVm_u, ?_, ?_, ?_⟩
  · intro i
    dsimp only [μ]
    rw [norm_mul, show -(I * (φ : ℂ)) = ((-φ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, hd_norm]
  · dsimp only [μ]
    calc
      Complex.exp (-(I * (φ : ℂ))) * d (σ 0) * (Complex.exp (-(I * (φ : ℂ))) * d (σ 3))
          = Complex.exp (-(I * (φ : ℂ))) ^ 2 * (d (σ 0) * d (σ 3)) := by ring
      _ = Complex.exp (-(I * (φ : ℂ))) ^ 2 * (d (σ 1) * d (σ 2)) := by rw [hσ_pair]
      _ = Complex.exp (-(I * (φ : ℂ))) * d (σ 1) * (Complex.exp (-(I * (φ : ℂ))) * d (σ 2)) := by
            ring
  · have hA_eq : A = Complex.exp (I * (φ : ℂ)) • (K θ₀ * UM) := by
      dsimp only [A, W0]; rw [Matrix.mul_smul]
    have hKU : (gate2EquivUnitaryFin4 (kroneckerGate (gateRz θ₀) 1 * M) :
        Matrix (Fin 4) (Fin 4) ℂ) = K θ₀ * UM := by
      rw [map_mul, Submonoid.coe_mul]
    rw [hKU]
    have hscale := congrArg (fun X => Complex.exp (-(I * (φ : ℂ))) • X) hdiag_perm
    rw [hA_eq, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.exp_add,
      neg_add_cancel, Complex.exp_zero, one_smul] at hscale
    rw [hscale]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [μ]
    · simp [hij]

/-! ### Qubit-0 controlled 3-qubit multiplexor and Chen's demultiplexing -/

private noncomputable def firstCtrlMultiplexor (U₀ U₁ : Gate 2) : Gate 3 :=
  ⟨Matrix.of fun y x =>
      if y 0 = x 0 then
        ((if x 0 then U₁ else U₀) : Matrix _ _ ℂ) (y ∘ Fin.succEmb 2) (x ∘ Fin.succEmb 2)
      else 0, by
    rw [mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    let eCons : (Fin 3 → Bool) ≃ Bool × (Fin 2 → Bool) :=
      { toFun := fun v => (v 0, v ∘ Fin.succEmb 2)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun v => by
          funext i; refine Fin.cases rfl (fun j => rfl) i
        right_inv := fun p => Prod.ext rfl (by funext j; rfl) }
    have hsum := Fintype.sum_equiv eCons
      (fun v =>
        (if y 0 = v 0 then
          ((if v 0 then U₁ else U₀) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
            (y ∘ Fin.succEmb 2) (v ∘ Fin.succEmb 2) else 0) *
        star (if x 0 = v 0 then
          ((if v 0 then U₁ else U₀) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
            (x ∘ Fin.succEmb 2) (v ∘ Fin.succEmb 2) else 0))
      (fun p =>
        (if y 0 = p.1 then
          ((if p.1 then U₁ else U₀) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
            (y ∘ Fin.succEmb 2) p.2 else 0) *
        star (if x 0 = p.1 then
          ((if p.1 then U₁ else U₀) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
            (x ∘ Fin.succEmb 2) p.2 else 0))
      (fun v => by rfl)
    simp only [star_apply, Matrix.of_apply]
    rw [hsum]
    rw [Fintype.sum_prod_type]
    have hEq : y = x ↔ y 0 = x 0 ∧ y ∘ Fin.succEmb 2 = x ∘ Fin.succEmb 2 := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, hs⟩; funext i
        refine Fin.cases h0 (fun j => congrFun hs j) i
    rw [if_congr hEq rfl rfl]
    by_cases hb : y 0 = x 0
    · rw [Finset.sum_eq_single (x 0)]
      · simp only [hb, ↓reduceIte, true_and]
        have hU := congrFun (congrFun (mem_unitaryGroup_iff.mp
          (if x 0 then U₁ else U₀).2) (y ∘ Fin.succEmb 2)) (x ∘ Fin.succEmb 2)
        cases hx : x 0 <;> simpa [hx, Matrix.mul_apply, star_apply, Matrix.one_apply] using hU
      · intro b _ hne; refine Finset.sum_eq_zero fun _ _ => ?_; simp [hb, hne.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right_iff.mpr fun h => absurd h.1 hb]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun _ _ => ?_
      by_cases hyb : y 0 = b
      · have hxb : x 0 ≠ b := fun h => hb (hyb.trans h.symm)
        simp [hyb, hxb]
      · simp [hyb]⟩

private lemma firstCtrlMultiplexor_apply (U₀ U₁ : Gate 2) (y x : Fin 3 → Bool) :
    (firstCtrlMultiplexor U₀ U₁ : Matrix _ _ ℂ) y x =
      if y 0 = x 0 then
        ((if x 0 then U₁ else U₀) : Matrix _ _ ℂ) (y ∘ Fin.succEmb 2) (x ∘ Fin.succEmb 2)
      else 0 := by rfl

private lemma firstCtrlMultiplexor_mul (U₀ U₁ V₀ V₁ : Gate 2) :
    firstCtrlMultiplexor U₀ U₁ * firstCtrlMultiplexor V₀ V₁ =
      firstCtrlMultiplexor (U₀ * V₀) (U₁ * V₁) := by
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, firstCtrlMultiplexor_apply]
  let eCons : (Fin 3 → Bool) ≃ Bool × (Fin 2 → Bool) :=
    { toFun := fun v => (v 0, v ∘ Fin.succEmb 2)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun v => by funext i; refine Fin.cases rfl (fun j => rfl) i
      right_inv := fun p => Prod.ext rfl (by funext j; rfl) }
  simp_rw [firstCtrlMultiplexor_apply]
  have hsum := Fintype.sum_equiv eCons
    (fun v =>
      (if y 0 = v 0 then
        ((if v 0 then U₁ else U₀) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
          (y ∘ Fin.succEmb 2) (v ∘ Fin.succEmb 2) else 0) *
      (if v 0 = x 0 then
        ((if x 0 then V₁ else V₀) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
          (v ∘ Fin.succEmb 2) (x ∘ Fin.succEmb 2) else 0))
    (fun p =>
      (if y 0 = p.1 then
        ((if p.1 then U₁ else U₀) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
          (y ∘ Fin.succEmb 2) p.2 else 0) *
      (if p.1 = x 0 then
        ((if x 0 then V₁ else V₀) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
          p.2 (x ∘ Fin.succEmb 2) else 0))
    (fun v => by rfl)
  rw [hsum]
  rw [Fintype.sum_prod_type]
  by_cases hb : y 0 = x 0
  · rw [ite_eq_left_iff.mpr fun h => absurd hb h, Finset.sum_eq_single (x 0)]
    · cases hx : x 0 <;> simp [hb, hx, Submonoid.coe_mul, Matrix.mul_apply]
    · intro b _ hne; refine Finset.sum_eq_zero fun _ _ => ?_; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [ite_eq_right_iff.mpr fun h => absurd h hb]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun _ _ => ?_
    by_cases hxb : b = x 0
    · have hyb : y 0 ≠ b := fun h => hb (h.trans hxb)
      simp [hyb]
    · simp [hxb]

private lemma firstCtrlMultiplexor_star (U₀ U₁ : Gate 2) :
    star (firstCtrlMultiplexor U₀ U₁) = firstCtrlMultiplexor (star U₀) (star U₁) := by
  apply Subtype.ext; ext y x
  change star ((firstCtrlMultiplexor U₀ U₁ : Matrix _ _ ℂ) x y) = _
  rw [firstCtrlMultiplexor_apply, firstCtrlMultiplexor_apply]
  have hiff : x 0 = y 0 ↔ y 0 = x 0 := eq_comm
  rw [if_congr hiff rfl rfl]
  by_cases h : y 0 = x 0
  · simp only [h, ↓reduceIte]
    cases hx : x 0 <;> rfl
  · simp only [h, ↓reduceIte, star_zero]

private lemma place_w12_eq_firstCtrlMultiplexor (G : Gate 2) :
    place (wire2 (1 : Fin 3) 2 (by decide)) G = firstCtrlMultiplexor G G := by
  have he : wire2 (1 : Fin 3) 2 (by decide) = Fin.succEmb 2 := by
    ext i; fin_cases i <;> simp [wire2_zero, wire2_one, Fin.succEmb]
  rw [he]
  apply Subtype.ext; ext y x
  rw [place_apply, firstCtrlMultiplexor_apply]
  have hiff : (∀ j : Fin 3, (¬∃ i : Fin 2, Fin.succEmb 2 i = j) → y j = x j) ↔ y 0 = x 0 := by
    constructor
    · intro h; exact h 0 fun ⟨i, hi⟩ => Fin.succ_ne_zero i hi
    · intro h j hj; revert hj
      refine Fin.cases (fun _ => h) (fun i hj => absurd ⟨i, rfl⟩ hj) j
  rw [if_congr hiff rfl rfl]
  split_ifs <;> rfl

private lemma diagGate2_of_phases (f : (Fin 2 → Bool) → ℝ) :
    ∃ D : Gate 2, IsDiagonalGate D ∧
      ∀ y x : Fin 2 → Bool, (D : Matrix _ _ ℂ) y x =
        if y = x then Complex.exp (I * (f x : ℂ)) else 0 := by
  let M : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
    Matrix.diagonal fun x => Complex.exp (I * (f x : ℂ))
  have hM_u : M ∈ unitaryGroup (Fin 2 → Bool) ℂ := by
    rw [mem_unitaryGroup_iff]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [M, Matrix.mul_apply, Matrix.diagonal_apply, star_apply, Complex.star_def,
        Matrix.one_apply_eq]
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, ← Complex.exp_conj, ← Complex.exp_add]
        have h0 : I * (f a : ℂ) + (starRingEnd ℂ) (I * (f a : ℂ)) = 0 := by
          simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
        rw [h0, Complex.exp_zero]
      · intro k _ hk; simp [Ne.symm hk]
      · intro hm; exact absurd (Finset.mem_univ a) hm
    · simp only [M, Matrix.mul_apply, Matrix.diagonal_apply, star_apply, Matrix.one_apply_ne hab]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : a = k
      · subst h1; simp [Ne.symm hab]
      · simp [h1]
  refine ⟨⟨M, hM_u⟩, ?_, fun y x => ?_⟩
  · rw [isDiagonalGate_iff]
    intro y x hyx
    change M y x = 0
    simp [M, hyx]
  · change M y x = _
    by_cases h : y = x
    · subst h; simp [M]
    · simp [M, h]

private lemma chen_demux_firstCtrl (R₀ R₁ : Gate 2) :
    ∃ (D_R V₁ V₂ Δ₁ Δ₂ : Gate 2),
      IsDiagonalGate D_R ∧ IsDiagonalGate Δ₁ ∧ IsDiagonalGate Δ₂ ∧
      firstCtrlMultiplexor R₀ R₁ =
        place (wire2 (0 : Fin 3) 1 (by decide)) D_R *
        place (wire2 (1 : Fin 3) 2 (by decide)) V₁ *
        place (wire2 (0 : Fin 3) 1 (by decide)) Δ₂ *
        place (wire2 (0 : Fin 3) 2 (by decide)) Δ₁ *
        place (wire2 (1 : Fin 3) 2 (by decide)) V₂ := by
  let w01 : Fin 2 ↪ Fin 3 := wire2 (0 : Fin 3) 1 (by decide)
  let w02 : Fin 2 ↪ Fin 3 := wire2 (0 : Fin 3) 2 (by decide)
  let w12 : Fin 2 ↪ Fin 3 := wire2 (1 : Fin 3) 2 (by decide)
  obtain ⟨θ₀, Vm, μ, hVm_u, hμ_norm, hμ_pair, hdiag⟩ :=
    exists_rz_kron_I_eigenvalue_pair (R₀ * star R₁)
  let γ : Fin 4 → ℝ := fun i =>
    match i with
    | ⟨0, _⟩ => -Complex.arg (μ 0)
    | ⟨1, _⟩ => -Complex.arg (μ 1)
    | ⟨2, _⟩ => -Complex.arg (μ 2)
    | ⟨3, _⟩ => -Complex.arg (μ 1) + -Complex.arg (μ 2) - -Complex.arg (μ 0)
  have hγ_exp (i : Fin 4) : Complex.exp (-(I * (γ i : ℂ))) = μ i := by
    have h012 (k : Fin 4) : Complex.exp (-(I * ((-Complex.arg (μ k) : ℝ) : ℂ))) = μ k := by
      have h : -(I * ((-Complex.arg (μ k) : ℝ) : ℂ)) = (Complex.arg (μ k) : ℂ) * I := by
        push_cast; ring
      rw [h]
      have harg := Complex.norm_mul_exp_arg_mul_I (μ k)
      rw [hμ_norm k, Complex.ofReal_one, one_mul] at harg
      exact harg
    fin_cases i
    · exact h012 0
    · exact h012 1
    · exact h012 2
    · change Complex.exp (-(I * ((-Complex.arg (μ 1) + -Complex.arg (μ 2) -
          -Complex.arg (μ 0) : ℝ) : ℂ))) = μ 3
      have hsplit : -(I * ((-Complex.arg (μ 1) + -Complex.arg (μ 2) -
          -Complex.arg (μ 0) : ℝ) : ℂ)) =
          -(I * ((-Complex.arg (μ 1) : ℝ) : ℂ)) + -(I * ((-Complex.arg (μ 2) : ℝ) : ℂ)) -
            -(I * ((-Complex.arg (μ 0) : ℝ) : ℂ)) := by push_cast; ring
      rw [hsplit, Complex.exp_sub, Complex.exp_add, h012 1, h012 2, h012 0]
      have hne0 : μ 0 ≠ 0 := by intro h; have := hμ_norm 0; simp [h] at this
      rw [div_eq_iff hne0]
      linear_combination -hμ_pair
  have hγ_sum : γ 0 + γ 3 = γ 1 + γ 2 := by dsimp only [γ]; ring
  let V₁ : Gate 2 := gate2EquivUnitaryFin4.symm ⟨Vm, hVm_u⟩
  obtain ⟨Dmid, _, hDmid_apply⟩ := diagGate2_of_phases (fun x => -(γ (bit2EquivFin4 x) / 2))
  have hDmid_sq : (gate2EquivUnitaryFin4 (Dmid * Dmid) : Matrix (Fin 4) (Fin 4) ℂ) =
      Matrix.diagonal μ := by
    rw [map_mul, Submonoid.coe_mul]
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply]
    have hD_fin (a b : Fin 4) : (gate2EquivUnitaryFin4 Dmid : Matrix (Fin 4) (Fin 4) ℂ) a b =
        if a = b then Complex.exp (-(I * ((γ b : ℂ) / 2))) else 0 := by
      have h := hDmid_apply (bit2EquivFin4.symm a) (bit2EquivFin4.symm b)
      rw [gate2_apply_eq_fin4] at h
      simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_eq, neg_mul, Complex.ofReal_neg,
        Complex.ofReal_div, Complex.ofReal_ofNat, mul_neg] using h
    simp_rw [hD_fin]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, ← Complex.exp_add]
        have h : -(I * ((γ i : ℂ) / 2)) + -(I * ((γ i : ℂ) / 2)) = -(I * (γ i : ℂ)) := by ring
        rw [h, hγ_exp i]
      · intro k _ hk; simp [Ne.symm hk]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hik : i = k
      · subst hik; simp [hij]
      · simp [hik]
  have hV1_mul : V₁ * (Dmid * Dmid) * star V₁ = kroneckerGate (gateRz θ₀) 1 * (R₀ * star R₁) := by
    apply gate2EquivUnitaryFin4.injective
    apply Subtype.ext
    rw [map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul, gate2EquivUnitaryFin4_star,
      hDmid_sq]
    have hV1_eq : (gate2EquivUnitaryFin4 V₁ : Matrix (Fin 4) (Fin 4) ℂ) = Vm := by
      simp [V₁]
    rw [hV1_eq, ← hdiag]
    calc
      Vm * (star Vm * (gate2EquivUnitaryFin4 (kroneckerGate (gateRz θ₀) 1 * (R₀ * star R₁)) :
            Matrix (Fin 4) (Fin 4) ℂ) * Vm) * star Vm
          = (Vm * star Vm) * (gate2EquivUnitaryFin4 (kroneckerGate (gateRz θ₀) 1 * (R₀ * star R₁)) :
              Matrix (Fin 4) (Fin 4) ℂ) * (Vm * star Vm) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [mem_unitaryGroup_iff.mp hVm_u, one_mul, mul_one]
  let V₂ : Gate 2 := star Dmid * star V₁ * (kroneckerGate (gateRz θ₀) 1 * R₀)
  have hblk0 : V₁ * Dmid * V₂ = kroneckerGate (gateRz θ₀) 1 * R₀ := by
    have hV1u : V₁ * star V₁ = 1 := Subtype.ext (mem_unitaryGroup_iff.mp V₁.2)
    have hDu : Dmid * star Dmid = 1 := Subtype.ext (mem_unitaryGroup_iff.mp Dmid.2)
    dsimp only [V₂]
    calc
      V₁ * Dmid * (star Dmid * star V₁ * (kroneckerGate (gateRz θ₀) 1 * R₀))
          = V₁ * (Dmid * star Dmid) * star V₁ * (kroneckerGate (gateRz θ₀) 1 * R₀) := by
            simp only [mul_assoc]
      _ = (V₁ * star V₁) * (kroneckerGate (gateRz θ₀) 1 * R₀) := by rw [hDu, mul_one]
      _ = kroneckerGate (gateRz θ₀) 1 * R₀ := by rw [hV1u, one_mul]
  have hblk1 : V₁ * star Dmid * V₂ = R₁ := by
    have hst : V₁ * (star Dmid * star Dmid) * star V₁ =
        R₁ * star R₀ * star (kroneckerGate (gateRz θ₀) 1) := by
      have h := congrArg star hV1_mul
      simpa only [star_mul, star_star, mul_assoc] using h
    have hR0u : star R₀ * R₀ = 1 := Subtype.ext (mem_unitaryGroup_iff'.mp R₀.2)
    have hKu : star (kroneckerGate (gateRz θ₀) 1) * kroneckerGate (gateRz θ₀) 1 = 1 :=
      Subtype.ext (mem_unitaryGroup_iff'.mp (kroneckerGate (gateRz θ₀) 1).2)
    dsimp only [V₂]
    calc
      V₁ * star Dmid * (star Dmid * star V₁ * (kroneckerGate (gateRz θ₀) 1 * R₀))
          = (V₁ * (star Dmid * star Dmid) * star V₁) * (kroneckerGate (gateRz θ₀) 1 * R₀) := by
            simp only [mul_assoc]
      _ = R₁ * star R₀ * (star (kroneckerGate (gateRz θ₀) 1) * kroneckerGate (gateRz θ₀) 1) *
            R₀ := by rw [hst]; simp only [mul_assoc]
      _ = R₁ * (star R₀ * R₀) := by rw [hKu, mul_one]; simp only [mul_assoc]
      _ = R₁ := by rw [hR0u, mul_one]
  -- Factor `firstCtrlMultiplexor Dmid (star Dmid) = place w01 Δ₂ * place w02 Δ₁`.
  let fα (b0 b1 : Bool) : ℝ :=
    (if b0 then (1 : ℝ) else -1) * (if b1 then γ 2 else γ 0) / 2
  let fβ (b0 b2 : Bool) : ℝ :=
    (if b0 then (1 : ℝ) else -1) * (if b2 then γ 1 - γ 0 else 0) / 2
  obtain ⟨Δ₂, hΔ₂_diag, hΔ₂_apply⟩ := diagGate2_of_phases (fun v => fα (v 0) (v 1))
  obtain ⟨Δ₁, hΔ₁_diag, hΔ₁_apply⟩ := diagGate2_of_phases (fun v => fβ (v 0) (v 1))
  have hmid_factor : firstCtrlMultiplexor Dmid (star Dmid) = place w01 Δ₂ * place w02 Δ₁ := by
    have hplace_diag (e : Fin 2 ↪ Fin 3) (D : Gate 2) (φD : (Fin 2 → Bool) → ℝ)
        (hD : ∀ u v, (D : Matrix _ _ ℂ) u v = if u = v then Complex.exp (I * (φD v : ℂ)) else 0)
        (y x : Fin 3 → Bool) :
        (place e D : Matrix _ _ ℂ) y x =
          if y = x then Complex.exp (I * (φD (x ∘ e) : ℂ)) else 0 := by
      rw [place_apply]
      by_cases hyx : y = x
      · subst hyx
        rw [ite_eq_left_iff.mpr fun h => absurd (fun _ _ => rfl) h, hD]
        simp
      · rw [ite_eq_right_iff.mpr fun h => absurd h hyx]
        split_ifs with hrest
        · rw [hD]
          have hne : y ∘ e ≠ x ∘ e := by
            intro heq; apply hyx; funext j
            by_cases hm : ∃ i : Fin 2, e i = j
            · rcases hm with ⟨i, rfl⟩; exact congrFun heq i
            · exact hrest j hm
          simp [hne]
        · rfl
    apply Subtype.ext; ext y x
    rw [firstCtrlMultiplexor_apply, Submonoid.coe_mul, Matrix.mul_apply]
    simp_rw [hplace_diag w01 Δ₂ _ hΔ₂_apply, hplace_diag w02 Δ₁ _ hΔ₁_apply]
    by_cases hyx : y = x
    · subst hyx
      rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte, ← Complex.exp_add]
        have hcomp01 : (y ∘ w01) 0 = y 0 ∧ (y ∘ w01) 1 = y 1 := by
          simp [w01, wire2_zero, wire2_one]
        have hcomp02 : (y ∘ w02) 0 = y 0 ∧ (y ∘ w02) 1 = y 2 := by
          simp [w02, wire2_zero, wire2_one]
        rw [hcomp01.1, hcomp01.2, hcomp02.1, hcomp02.2]
        have hstD (v : Fin 2 → Bool) : ((star Dmid : Gate 2) : Matrix _ _ ℂ) v v =
            Complex.exp (I * ((γ (bit2EquivFin4 v) / 2 : ℝ) : ℂ)) := by
          change star ((Dmid : Matrix _ _ ℂ) v v) = _
          rw [hDmid_apply]
          simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj]
          congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
        have hbit : bit2EquivFin4 (y ∘ Fin.succEmb 2) =
            if y 1 then (if y 2 then 3 else 2) else (if y 2 then 1 else 0) := by
          rw [bit2EquivFin4_apply]
          cases h1 : y 1 <;> cases h2 : y 2 <;> simp [Function.comp_apply, h1, h2]
        have hγ3 : γ 3 = γ 1 + γ 2 - γ 0 := by linarith [hγ_sum]
        cases h0 : y 0
        · simp only [Bool.false_eq_true, ↓reduceIte, hDmid_apply]
          congr 1
          rw [hbit]
          cases y 1 <;> cases y 2 <;> simp [fα, fβ, hγ3] <;> ring
        · simp only [↓reduceIte, hstD]
          congr 1
          rw [hbit]
          cases y 1 <;> cases y 2 <;> simp [fα, fβ, hγ3] <;> ring
      · intro z _ hz; simp [Ne.symm hz]
      · intro hm; exact absurd (Finset.mem_univ y) hm
    · have hsum0 : ∑ z : Fin 3 → Bool,
          (if y = z then Complex.exp (I * (fα ((z ∘ w01) 0) ((z ∘ w01) 1) : ℂ)) else 0) *
          (if z = x then Complex.exp (I * (fβ ((x ∘ w02) 0) ((x ∘ w02) 1) : ℂ)) else 0) = 0 := by
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases h1 : y = z
        · subst h1; simp [hyx]
        · simp [h1]
      rw [hsum0]
      by_cases h0 : y 0 = x 0
      · simp only [h0, ↓reduceIte]
        have hne : y ∘ Fin.succEmb 2 ≠ x ∘ Fin.succEmb 2 := by
          intro hs; apply hyx; funext i; refine Fin.cases h0 (fun j => congrFun hs j) i
        cases hx0 : x 0
        · simp only [Bool.false_eq_true, ↓reduceIte, hDmid_apply]
          rw [ite_eq_right_iff.mpr fun h => absurd h hne]
        · simp only [↓reduceIte]
          change star ((Dmid : Matrix _ _ ℂ) (x ∘ Fin.succEmb 2) (y ∘ Fin.succEmb 2)) = 0
          rw [hDmid_apply, ite_eq_right_iff.mpr fun h => absurd h hne.symm, star_zero]
      · simp only [h0, ↓reduceIte]
  -- Define diagonal 2-qubit gate `D_R` on `(0, 1)` implementing `ctrl_{q0=0}(Rz(-θ₀) ⊗ I, I)`.
  obtain ⟨D_R, hDR_diag, hDR_apply⟩ := diagGate2_of_phases
    (fun v => if v 0 then 0 else if v 1 then -(θ₀ / 2) else θ₀ / 2)
  have hDR_eq : place w01 D_R = firstCtrlMultiplexor (kroneckerGate (gateRz (-θ₀)) 1) 1 := by
    apply Subtype.ext; ext y x
    rw [place_apply, firstCtrlMultiplexor_apply]
    have hrest_iff : (∀ j : Fin 3, (¬∃ i : Fin 2, w01 i = j) → y j = x j) ↔ y 2 = x 2 := by
      constructor
      · intro h; exact h 2 fun ⟨i, hi⟩ => by fin_cases i <;> simp [w01] at hi
      · intro h j hj; fin_cases j
        · exact absurd ⟨0, by simp [w01]⟩ hj
        · exact absurd ⟨1, by simp [w01]⟩ hj
        · exact h
    rw [if_congr hrest_iff rfl rfl]
    by_cases hyx : y = x
    · subst hyx
      rw [ite_eq_left_iff.mpr fun h => absurd rfl h, ite_eq_left_iff.mpr fun h => absurd rfl h,
        hDR_apply]
      simp only [↓reduceIte]
      have hw0 : (y ∘ w01) 0 = y 0 := by simp [w01]
      have hw1 : (y ∘ w01) 1 = y 1 := by simp [w01]
      rw [hw0, hw1]
      cases h0 : y 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [gate2_apply_eq_fin4, gate2EquivUnitaryFin4_kroneckerGate, gate1EquivUnitaryFin2_gateRz,
          map_one, Submonoid.coe_one, kronFin2_apply]
        cases h1 : y 1 <;> cases h2 : y 2 <;>
          simp [bit2EquivFin4_apply, matRz_apply, h1, h2] <;>
          congr 1 <;> ring
      · simp
    · by_cases h2 : y 2 = x 2
      · rw [ite_eq_left_iff.mpr fun h => absurd h2 h, hDR_apply]
        have hne01 : y ∘ w01 ≠ x ∘ w01 := by
          intro h; apply hyx; funext j; fin_cases j
          · simpa [w01] using congrFun h 0
          · simpa [w01] using congrFun h 1
          · exact h2
        rw [ite_eq_right_iff.mpr fun h => absurd h hne01]
        symm
        by_cases h0 : y 0 = x 0
        · simp only [h0, ↓reduceIte]
          have hne12 : y ∘ Fin.succEmb 2 ≠ x ∘ Fin.succEmb 2 := by
            intro h; apply hyx; funext j; refine Fin.cases h0 (fun i => congrFun h i) j
          cases hx0 : x 0
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [gate2_apply_eq_fin4, gate2EquivUnitaryFin4_kroneckerGate,
              gate1EquivUnitaryFin2_gateRz, map_one, Submonoid.coe_one, kronFin2_apply]
            have hne1 : y 1 ≠ x 1 := by
              intro h1; apply hne12; funext i; fin_cases i
              · exact h1
              · exact h2
            cases hy1 : y 1 <;> cases hx1 : x 1 <;> cases hx2 : x 2
            all_goals
              first | exact absurd (hy1.trans hx1.symm) hne1
                    | simp [bit2EquivFin4_apply, matRz_apply, h2, hy1, hx1, hx2]
          · simp only [↓reduceIte, Submonoid.coe_one, Matrix.one_apply,
              ite_eq_right_iff.mpr fun h => absurd h hne12]
        · simp only [h0, ↓reduceIte]
      · rw [ite_eq_right_iff.mpr fun h => absurd h h2]
        symm
        by_cases h0 : y 0 = x 0
        · simp only [h0, ↓reduceIte]
          have hne12 : y ∘ Fin.succEmb 2 ≠ x ∘ Fin.succEmb 2 := by
            intro h; exact h2 (congrFun h 1)
          cases hx0 : x 0
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [gate2_apply_eq_fin4, gate2EquivUnitaryFin4_kroneckerGate,
              gate1EquivUnitaryFin2_gateRz, map_one, Submonoid.coe_one, kronFin2_apply]
            cases hy2 : y 2 <;> cases hx2 : x 2 <;> cases hy1 : y 1 <;> cases hx1 : x 1
            all_goals
              first | exact absurd (hy2.trans hx2.symm) h2
                    | simp [bit2EquivFin4_apply, matRz_apply, hy1, hx1, hy2, hx2]
          · simp only [↓reduceIte, Submonoid.coe_one, Matrix.one_apply,
              ite_eq_right_iff.mpr fun h => absurd h hne12]
        · simp only [h0, ↓reduceIte]
  have hrz_cancel : kroneckerGate (gateRz (-θ₀)) 1 * kroneckerGate (gateRz θ₀) 1 = 1 := by
    rw [kroneckerGate_mul, mul_one]
    have h1 : gateRz (-θ₀) * gateRz θ₀ = 1 := by
      apply gate1EquivUnitaryFin2.injective; apply Subtype.ext
      rw [map_mul, Submonoid.coe_mul, map_one, Submonoid.coe_one,
        gate1EquivUnitaryFin2_gateRz, gate1EquivUnitaryFin2_gateRz]
      ext i j; fin_cases i <;> fin_cases j
      · suffices Complex.exp (-(I * ((-θ₀ / 2 : ℝ) : ℂ)) + -(I * ((θ₀ / 2 : ℝ) : ℂ))) = 1 by
          simpa [matRz_apply, Matrix.mul_apply, ← Complex.exp_add] using this
        rw [show -(I * ((-θ₀ / 2 : ℝ) : ℂ)) + -(I * ((θ₀ / 2 : ℝ) : ℂ)) = 0 by push_cast; ring,
          Complex.exp_zero]
      · simp [matRz_apply, Matrix.mul_apply]
      · simp [matRz_apply, Matrix.mul_apply]
      · suffices Complex.exp (I * ((-θ₀ / 2 : ℝ) : ℂ) + I * ((θ₀ / 2 : ℝ) : ℂ)) = 1 by
          simpa [matRz_apply, Matrix.mul_apply, ← Complex.exp_add] using this
        rw [show I * ((-θ₀ / 2 : ℝ) : ℂ) + I * ((θ₀ / 2 : ℝ) : ℂ) = 0 by push_cast; ring,
          Complex.exp_zero]
    rw [h1, kroneckerGate_one]
  refine ⟨D_R, V₁, V₂, Δ₁, Δ₂, hDR_diag, hΔ₁_diag, hΔ₂_diag, ?_⟩
  change firstCtrlMultiplexor R₀ R₁ =
    place w01 D_R * place w12 V₁ * place w01 Δ₂ * place w02 Δ₁ * place w12 V₂
  calc
    firstCtrlMultiplexor R₀ R₁
        = firstCtrlMultiplexor (kroneckerGate (gateRz (-θ₀)) 1) 1 *
            firstCtrlMultiplexor (kroneckerGate (gateRz θ₀) 1 * R₀) R₁ := by
          rw [firstCtrlMultiplexor_mul, ← mul_assoc, hrz_cancel, one_mul, one_mul]
    _ = firstCtrlMultiplexor (kroneckerGate (gateRz (-θ₀)) 1) 1 *
          (firstCtrlMultiplexor V₁ V₁ * firstCtrlMultiplexor Dmid (star Dmid) *
            firstCtrlMultiplexor V₂ V₂) := by
          congr 1
          rw [firstCtrlMultiplexor_mul, firstCtrlMultiplexor_mul, hblk0, hblk1]
    _ = place w01 D_R * place w12 V₁ * place w01 Δ₂ * place w02 Δ₁ * place w12 V₂ := by
          rw [← hDR_eq, ← place_w12_eq_firstCtrlMultiplexor V₁,
            ← place_w12_eq_firstCtrlMultiplexor V₂, hmid_factor]
          simp only [w01, w02, w12, mul_assoc]

/-! ### Conjugation by `swap(0, 2)` and Lemma 5 (`main.tex:420-469`) -/

private lemma place_comp_emb_c {k m n : ℕ} (e₁ : Fin k ↪ Fin m) (e₂ : Fin m ↪ Fin n) (G : Gate k) :
    place e₂ (place e₁ G) = place (e₁.trans e₂) G := by
  apply Subtype.ext
  ext y x
  rw [place_apply, place_apply, place_apply]
  by_cases h1 : ∀ j : Fin n, (¬∃ i : Fin m, e₂ i = j) → y j = x j
  · rw [ite_eq_left_iff.mpr fun h => absurd h1 h]
    by_cases h2 : ∀ j : Fin m, (¬∃ i : Fin k, e₁ i = j) → (y ∘ e₂) j = (x ∘ e₂) j
    · rw [ite_eq_left_iff.mpr fun h => absurd h2 h]
      have h3 : ∀ j : Fin n, (¬∃ i : Fin k, (e₁.trans e₂) i = j) → y j = x j := by
        intro j hj
        by_cases hm : ∃ l : Fin m, e₂ l = j
        · rcases hm with ⟨l, rfl⟩
          exact h2 l fun ⟨i, hi⟩ => hj ⟨i, by simp [Function.Embedding.trans_apply, hi]⟩
        · exact h1 j hm
      rw [ite_eq_left_iff.mpr fun h => absurd h3 h]
      rfl
    · rw [ite_eq_right_iff.mpr fun h => absurd h h2]
      have h3 : ¬∀ j : Fin n, (¬∃ i : Fin k, (e₁.trans e₂) i = j) → y j = x j := by
        intro hall
        apply h2
        intro l hl
        exact hall (e₂ l) fun ⟨i, hi⟩ => hl ⟨i, e₂.injective hi⟩
      rw [ite_eq_right_iff.mpr fun h => absurd h h3]
  · rw [ite_eq_right_iff.mpr fun h => absurd h h1]
    have h3 : ¬∀ j : Fin n, (¬∃ i : Fin k, (e₁.trans e₂) i = j) → y j = x j := by
      intro hall
      apply h1
      intro j hj
      exact hall j fun ⟨i, hi⟩ => hj ⟨e₁ i, hi⟩
    rw [ite_eq_right_iff.mpr fun h => absurd h h3]

private def swap02Perm : (Fin 3 → Bool) ≃ (Fin 3 → Bool) :=
  Equiv.arrowCongr (Equiv.swap (0 : Fin 3) 2) (Equiv.refl Bool)

private lemma swap02Perm_invol (x : Fin 3 → Bool) : swap02Perm (swap02Perm x) = x := by
  funext i; fin_cases i <;> simp [swap02Perm]

private noncomputable def swap02Gate : Gate 3 := Gate.ofPerm swap02Perm

private lemma swap02Gate_mul_self : swap02Gate * swap02Gate = 1 := by
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, Submonoid.coe_one, Matrix.one_apply]
  simp_rw [swap02Gate, Gate.ofPerm_apply]
  rw [Finset.sum_eq_single (swap02Perm x)]
  · simp [swap02Perm_invol]
  · intro z _ hz; simp [hz]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma swap02Gate_conj_place {k : ℕ} (e : Fin k ↪ Fin 3) (G : Gate k) :
    swap02Gate * place e G * swap02Gate =
      place (e.trans (Equiv.swap (0 : Fin 3) 2).toEmbedding) G := by
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply]
  have hL (z : Fin 3 → Bool) :
      ((swap02Gate : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) *
        (place e G : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)) y z =
        (place e G : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) (swap02Perm y) z := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (swap02Perm y)]
    · rw [swap02Gate, Gate.ofPerm_apply, swap02Perm_invol]; simp
    · intro w _ hne; rw [swap02Gate, Gate.ofPerm_apply]
      have hne' : y ≠ swap02Perm w := fun h => hne (by rw [h, swap02Perm_invol])
      simp [hne']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hL, swap02Gate, Gate.ofPerm_apply]
  rw [Finset.sum_eq_single (swap02Perm x)]
  · simp only [↓reduceIte, mul_one, place_apply]
    have hiff : (∀ j : Fin 3, (¬∃ i, e i = j) → swap02Perm y j = swap02Perm x j) ↔
        (∀ j : Fin 3, (¬∃ i, (e.trans (Equiv.swap (0 : Fin 3) 2).toEmbedding) i = j) →
          y j = x j) := by
      constructor
      · intro h j hj
        have h1 := h (Equiv.swap (0 : Fin 3) 2 j) fun ⟨i, hi⟩ =>
          hj ⟨i, by simp [hi]⟩
        simpa [swap02Perm] using h1
      · intro h j hj
        have h1 := h (Equiv.swap (0 : Fin 3) 2 j) fun ⟨i, hi⟩ =>
          hj ⟨i, (Equiv.swap (0 : Fin 3) 2).injective (by simpa using hi)⟩
        simpa [swap02Perm] using h1
    rw [if_congr hiff rfl rfl]
    split_ifs
    · have hf1 : swap02Perm y ∘ e = y ∘ e.trans (Equiv.swap (0 : Fin 3) 2).toEmbedding := by
        funext i; simp [swap02Perm]
      have hf2 : swap02Perm x ∘ e = x ∘ e.trans (Equiv.swap (0 : Fin 3) 2).toEmbedding := by
        funext i; simp [swap02Perm]
      rw [hf1, hf2]
    · rfl
  · intro z _ hne; simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma swap02Gate_conj_lastCtrl (A B : Gate 2) :
    swap02Gate * lastCtrlMultiplexor A B * swap02Gate =
      firstCtrlMultiplexor (swap * A * swap) (swap * B * swap) := by
  have hrev2 (G : Gate 2) (u v : Fin 2 → Bool) :
      ((swap * G * swap : Gate 2) : Matrix _ _ ℂ) u v =
        (G : Matrix _ _ ℂ) (u ∘ wire2 (1 : Fin 2) 0 (by decide))
          (v ∘ wire2 (1 : Fin 2) 0 (by decide)) := by
    rw [swap_conj_eq_place, place_apply]
    have htriv : ∀ j : Fin 2, (¬∃ i : Fin 2, wire2 (1 : Fin 2) 0 (by decide) i = j) →
        u j = v j := by
      intro j hj; fin_cases j
      · exact absurd ⟨1, by simp⟩ hj
      · exact absurd ⟨0, by simp⟩ hj
    rw [ite_eq_left_iff.mpr fun h => absurd htriv h]
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply]
  have hL (z : Fin 3 → Bool) :
      ((swap02Gate : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) *
        (lastCtrlMultiplexor A B : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)) y z =
        (lastCtrlMultiplexor A B : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) (swap02Perm y) z := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (swap02Perm y)]
    · rw [swap02Gate, Gate.ofPerm_apply, swap02Perm_invol]; simp
    · intro w _ hne; rw [swap02Gate, Gate.ofPerm_apply]
      have hne' : y ≠ swap02Perm w := fun h => hne (by rw [h, swap02Perm_invol])
      simp [hne']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hL, swap02Gate, Gate.ofPerm_apply]
  rw [Finset.sum_eq_single (swap02Perm x)]
  · simp only [↓reduceIte, mul_one, lastCtrlMultiplexor_apply, firstCtrlMultiplexor_apply]
    have hp2 (v : Fin 3 → Bool) : swap02Perm v (Fin.last 2) = v 0 := by
      simp [swap02Perm, Fin.last]
    have hsw1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
    have hinit (v : Fin 3 → Bool) :
        Fin.init (swap02Perm v) = (v ∘ Fin.succEmb 2) ∘ wire2 (1 : Fin 2) 0 (by decide) := by
      funext i; fin_cases i <;> simp [swap02Perm, Fin.init, hsw1]
    rw [hp2 y, hp2 x, hinit y, hinit x]
    by_cases h0 : y 0 = x 0
    · simp only [h0, ↓reduceIte]
      cases hx0 : x 0 <;> simp [hrev2]
    · simp only [h0, ↓reduceIte]
  · intro z _ hne; simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma place_w02_cz_eq_firstCtrl :
    place (wire2 (0 : Fin 3) 2 (by decide)) cz =
      firstCtrlMultiplexor 1 (kroneckerGate 1 gateZ) := by
  let w02 : Fin 2 ↪ Fin 3 := wire2 (0 : Fin 3) 2 (by decide)
  apply Subtype.ext; ext y x
  rw [place_apply, firstCtrlMultiplexor_apply]
  have hrest_iff : (∀ j : Fin 3, (¬∃ i : Fin 2, w02 i = j) → y j = x j) ↔ y 1 = x 1 := by
    constructor
    · intro h; exact h 1 fun ⟨i, hi⟩ => by fin_cases i <;> simp [w02] at hi
    · intro h j hj; fin_cases j
      · exact absurd ⟨0, by simp [w02]⟩ hj
      · exact h
      · exact absurd ⟨1, by simp [w02]⟩ hj
  rw [if_congr hrest_iff rfl rfl]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left_iff.mpr fun h => absurd rfl h, ite_eq_left_iff.mpr fun h => absurd rfl h]
    rw [gate2_apply_eq_fin4, gate2EquivUnitaryFin4_cz, czMatrix_apply]
    cases h0 : y 0
    · simp only [Bool.false_eq_true, ↓reduceIte, Submonoid.coe_one, Matrix.one_apply]
      cases h2 : y 2 <;> simp [bit2EquivFin4_apply, h0, h2]
    · simp only [↓reduceIte]
      rw [gate2_apply_eq_fin4, gate2EquivUnitaryFin4_kroneckerGate, map_one, Submonoid.coe_one,
        gate1EquivUnitaryFin2_gateZ, kronFin2_apply]
      cases h1 : y 1 <;> cases h2 : y 2 <;>
        simp [bit2EquivFin4_apply, matZ_apply, h0, h1, h2]
  · by_cases h1 : y 1 = x 1
    · rw [ite_eq_left_iff.mpr fun h => absurd h1 h, gate2_apply_eq_fin4,
        gate2EquivUnitaryFin4_cz, czMatrix_apply]
      have hne02 : bit2EquivFin4 (y ∘ w02) ≠ bit2EquivFin4 (x ∘ w02) := by
        intro h; have heq := bit2EquivFin4.injective h; apply hyx; funext j; fin_cases j
        · simpa [w02] using congrFun heq 0
        · exact h1
        · simpa [w02] using congrFun heq 1
      rw [ite_eq_right_iff.mpr fun h => absurd h hne02]
      symm
      by_cases h0 : y 0 = x 0
      · simp only [h0, ↓reduceIte]
        have hne2 : y 2 ≠ x 2 := by
          intro h2; apply hyx; funext j; fin_cases j
          · exact h0
          · exact h1
          · exact h2
        have hne12 : y ∘ Fin.succEmb 2 ≠ x ∘ Fin.succEmb 2 := fun h => hne2 (congrFun h 1)
        cases hx0 : x 0
        · simp only [Bool.false_eq_true, ↓reduceIte, Submonoid.coe_one, Matrix.one_apply,
            ite_eq_right_iff.mpr fun h => absurd h hne12]
        · simp only [↓reduceIte]
          rw [gate2_apply_eq_fin4, gate2EquivUnitaryFin4_kroneckerGate, map_one, Submonoid.coe_one,
            gate1EquivUnitaryFin2_gateZ, kronFin2_apply]
          cases hy2 : y 2 <;> cases hx2 : x 2 <;> cases hx1 : x 1
          all_goals
            first | exact absurd (hy2.trans hx2.symm) hne2
                  | simp [bit2EquivFin4_apply, matZ_apply, h1, hx1, hy2, hx2]
      · simp only [h0, ↓reduceIte]
    · rw [ite_eq_right_iff.mpr fun h => absurd h h1]
      symm
      by_cases h0 : y 0 = x 0
      · simp only [h0, ↓reduceIte]
        have hne12 : y ∘ Fin.succEmb 2 ≠ x ∘ Fin.succEmb 2 := fun h => h1 (congrFun h 0)
        cases hx0 : x 0
        · simp only [Bool.false_eq_true, ↓reduceIte, Submonoid.coe_one, Matrix.one_apply,
            ite_eq_right_iff.mpr fun h => absurd h hne12]
        · simp only [↓reduceIte]
          rw [gate2_apply_eq_fin4, gate2EquivUnitaryFin4_kroneckerGate, map_one, Submonoid.coe_one,
            gate1EquivUnitaryFin2_gateZ, kronFin2_apply]
          cases hy1 : y 1 <;> cases hx1 : x 1 <;> cases hy2 : y 2 <;> cases hx2 : x 2
          all_goals
            first | exact absurd (hy1.trans hx1.symm) h1
                  | simp [bit2EquivFin4_apply, matZ_apply, hy1, hx1, hy2, hx2]
      · simp only [h0, ↓reduceIte]

/-- **Lemma 5 (`main.tex:420-469`, Chen et al. 2023)**: Every 3-qubit unitary gate `U : Gate 3`
decomposes into `11` two-qubit gates on wires `(0, 1)`, `(0, 2)`, and `(1, 2)` in the exact layout
of `main.tex:439-462`, with four diagonal gates `Δ₁, Δ₂, Δ₃, Δ₄`, a central `CZ` gate on `(0, 2)`,
and `V₅, V₆` on `(0, 1)` each equal to a diagonal gate times a `q[1]`-controlled `Ry` rotation on
`q[0]`. -/
theorem lemma_5_three_qubit_eleven_two_qubit_gates (U : Gate 3) :
    ∃ (V₁ V₂ V₃ V₄ Δ₁ Δ₂ Δ₃ Δ₄ D₅ D₆ : Gate 2) (α β : (Fin 1 → Bool) → ℝ),
      IsDiagonalGate Δ₁ ∧ IsDiagonalGate Δ₂ ∧ IsDiagonalGate Δ₃ ∧ IsDiagonalGate Δ₄ ∧
      IsDiagonalGate D₅ ∧ IsDiagonalGate D₆ ∧
      let w01 : Fin 2 ↪ Fin 3 := wire2 (0 : Fin 3) 1 (by decide)
      let w02 : Fin 2 ↪ Fin 3 := wire2 (0 : Fin 3) 2 (by decide)
      let w12 : Fin 2 ↪ Fin 3 := wire2 (1 : Fin 3) 2 (by decide)
      let V₅ : Gate 2 := D₅ * (swap * multiplexorRy β * swap)
      let V₆ : Gate 2 := (swap * multiplexorRy α * swap) * D₆
      U = place w12 V₄ * place w02 Δ₄ * place w01 Δ₃ * place w12 V₃ *
          place w01 V₅ * place w02 cz * place w01 V₆ *
          place w12 V₁ * place w01 Δ₂ * place w02 Δ₁ * place w12 V₂ := by
  let w01 : Fin 2 ↪ Fin 3 := wire2 (0 : Fin 3) 1 (by decide)
  let w02 : Fin 2 ↪ Fin 3 := wire2 (0 : Fin 3) 2 (by decide)
  let w12 : Fin 2 ↪ Fin 3 := wire2 (1 : Fin 3) 2 (by decide)
  obtain ⟨L₀, L₁, R₀, R₁, θ, hcsd⟩ :=
    lemma_7_cosine_sine_decomposition (swap02Gate * U * swap02Gate)
  have hstep := multiplexorRy_step_cz (s := 1) θ
  dsimp only at hstep
  set α : (Fin 1 → Bool) → ℝ := fun c => (θ (Fin.cons false c) + θ (Fin.cons true c)) / 2
  set β : (Fin 1 → Bool) → ℝ := fun c => (θ (Fin.cons false c) - θ (Fin.cons true c)) / 2
  have hU_conj : U = swap02Gate * (swap02Gate * U * swap02Gate) * swap02Gate := by
    calc
      U = 1 * U * 1 := by simp
      _ = (swap02Gate * swap02Gate) * U * (swap02Gate * swap02Gate) := by rw [swap02Gate_mul_self]
      _ = swap02Gate * (swap02Gate * U * swap02Gate) * swap02Gate := by simp only [mul_assoc]
  have hcz_conj : swap02Gate *
      place (wire2 (0 : Fin 3) (Fin.last 2) (by simp [Fin.ext_iff])) cz * swap02Gate =
      place w02 cz := by
    rw [swap02Gate_conj_place]
    have hswap_cz : swap * cz * swap = cz := by
      apply gate2EquivUnitaryFin4.injective; apply Subtype.ext
      rw [map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul,
        gate2EquivUnitaryFin4_swap, gate2EquivUnitaryFin4_cz]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [swapMatrix_apply, czMatrix_apply, Matrix.mul_apply]
    have hcomp : ((wire2 (0 : Fin 3) (Fin.last 2) (by simp [Fin.ext_iff])).trans
        (Equiv.swap (0 : Fin 3) 2).toEmbedding) =
        (wire2 (1 : Fin 2) 0 (by decide)).trans w02 := by
      ext i; fin_cases i <;> simp [w02, Fin.last]
    rw [hcomp, ← place_comp_emb_c, ← swap_conj_eq_place, hswap_cz]
  have hmux_conj (γ : (Fin 1 → Bool) → ℝ) :
      swap02Gate * place (Fin.succEmb 2) (multiplexorRy γ) * swap02Gate =
        place w01 (swap * multiplexorRy γ * swap) := by
    rw [swap02Gate_conj_place, swap_conj_eq_place, place_comp_emb_c]
    refine congrArg (fun f => place f (multiplexorRy γ)) ?_
    have hsw1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
    ext i; fin_cases i <;> simp [w01, Fin.succEmb, hsw1]
  have hU_mid : U =
      firstCtrlMultiplexor (swap * L₀ * swap) (swap * L₁ * swap * kroneckerGate 1 gateZ) *
      place w01 (swap * multiplexorRy β * swap) *
      place w02 cz *
      place w01 (swap * multiplexorRy α * swap) *
      firstCtrlMultiplexor (swap * R₀ * swap) (swap * R₁ * swap) := by
    rw [hU_conj, hcsd, hstep]
    have hsplit : ∀ A B C D E F : Gate 3,
        swap02Gate * (A * (B * C * D * E) * F) * swap02Gate =
          (swap02Gate * A * swap02Gate) * (swap02Gate * B * swap02Gate) *
          (swap02Gate * C * swap02Gate) * (swap02Gate * D * swap02Gate) *
          (swap02Gate * E * swap02Gate) * (swap02Gate * F * swap02Gate) := by
      intro A B C D E F
      simp only [mul_assoc, ← mul_assoc swap02Gate swap02Gate, swap02Gate_mul_self, one_mul]
    rw [hsplit, swap02Gate_conj_lastCtrl, swap02Gate_conj_lastCtrl, hcz_conj, hmux_conj, hmux_conj,
      place_w02_cz_eq_firstCtrl, firstCtrlMultiplexor_mul, mul_one]
  obtain ⟨D₆, V₁, V₂, Δ₁, Δ₂, hD₆_diag, hΔ₁_diag, hΔ₂_diag, hR⟩ :=
    chen_demux_firstCtrl (swap * R₀ * swap) (swap * R₁ * swap)
  obtain ⟨D₅s, V₃s, V₄s, Δ₄s, Δ₃s, hD₅s_diag, hΔ₄s_diag, hΔ₃s_diag, hLs⟩ :=
    chen_demux_firstCtrl (star (swap * L₀ * swap))
      (star (swap * L₁ * swap * kroneckerGate 1 gateZ))
  have hstar_diag {G : Gate 2} (hG : IsDiagonalGate G) : IsDiagonalGate (star G) := by
    rw [isDiagonalGate_iff] at hG ⊢
    intro y x hyx
    change star ((G : Matrix _ _ ℂ) x y) = 0
    rw [hG x y hyx.symm, star_zero]
  have hL : firstCtrlMultiplexor (swap * L₀ * swap) (swap * L₁ * swap * kroneckerGate 1 gateZ) =
      place w12 (star V₄s) * place w02 (star Δ₄s) * place w01 (star Δ₃s) *
      place w12 (star V₃s) * place w01 (star D₅s) := by
    have h := congrArg star hLs
    rw [firstCtrlMultiplexor_star, star_star, star_star] at h
    simp only [star_mul, place_star, mul_assoc] at h
    simpa only [mul_assoc] using h
  refine ⟨V₁, V₂, star V₃s, star V₄s, Δ₁, Δ₂, star Δ₃s, star Δ₄s, star D₅s, D₆, α, β,
    hΔ₁_diag, hΔ₂_diag, hstar_diag hΔ₃s_diag, hstar_diag hΔ₄s_diag, hstar_diag hD₅s_diag,
    hD₆_diag, ?_⟩
  dsimp only
  rw [hU_mid, hL, hR]
  dsimp only [w01, w02, w12]
  simp only [map_mul, mul_assoc]

/-- Circuit form of Lemma 5 (`main.tex:420-469`): every 3-qubit gate is synthesized by a circuit of
exactly `11` two-qubit gates. -/
theorem lemma_5_eleven_two_qubit_circuit (U : Gate 3) :
    ∃ C : Circuit 3, C.length = 11 ∧ (∀ g ∈ C, g.arity = 2) ∧ Circuit.matrix C = U := by
  obtain ⟨V₁, V₂, V₃, V₄, Δ₁, Δ₂, Δ₃, Δ₄, D₅, D₆, α, β, _, _, _, _, _, _, hU⟩ :=
    lemma_5_three_qubit_eleven_two_qubit_gates U
  dsimp only at hU
  let w01 : Fin 2 ↪ Fin 3 := wire2 (0 : Fin 3) 1 (by decide)
  let w02 : Fin 2 ↪ Fin 3 := wire2 (0 : Fin 3) 2 (by decide)
  let w12 : Fin 2 ↪ Fin 3 := wire2 (1 : Fin 3) 2 (by decide)
  let V₅ : Gate 2 := D₅ * (swap * multiplexorRy β * swap)
  let V₆ : Gate 2 := (swap * multiplexorRy α * swap) * D₆
  refine ⟨[⟨2, V₂, w12⟩, ⟨2, Δ₁, w02⟩, ⟨2, Δ₂, w01⟩, ⟨2, V₁, w12⟩, ⟨2, V₆, w01⟩,
    ⟨2, cz, w02⟩, ⟨2, V₅, w01⟩, ⟨2, V₃, w12⟩, ⟨2, Δ₃, w01⟩, ⟨2, Δ₄, w02⟩, ⟨2, V₄, w12⟩],
    rfl, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix,
      hU, V₅, V₆, w01, w02, w12, mul_assoc]

end Papers.arxiv_2412_14828
