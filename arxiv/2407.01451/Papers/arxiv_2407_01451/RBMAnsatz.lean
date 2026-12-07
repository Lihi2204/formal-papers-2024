module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghua Chen, Bowen Yan, Shawn X. Cui,
   "Representing arbitrary ground states of the toric code by a restricted Boltzmann machine",
   arXiv:2407.01451 (v3), https://arxiv.org/abs/2407.01451v3, DOI:
   https://doi.org/10.1103/PhysRevB.111.045101. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01451.ToricCode
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Restricted Boltzmann Machine (RBM) and Further Restricted RBM (FRRBM) Ansätze

This module formalizes Sections 3 and 4 (Equations (5)–(14)) and Figures 2–3 of Penghua Chen,
Bowen Yan, and Shawn X. Cui, *Representing arbitrary ground states of the toric code by a
restricted Boltzmann machine* (`arXiv:2407.01451v3`).

## Main declarations

- `RBMParams`, `rbmWaveUncontracted`, `rbmWave`, `rbmWaveUncontracted_eq_rbmWave`, `rbmState`:
  general two-layer RBM wave function and exact trace-out identity (Equations (5)–(7)).
- `FRRBMParams`, `gammaVertex`, `gammaFace`, `frrbmWave`, `frrbmState`: translation-invariant
  Further Restricted RBM wave function with local vertex and face hidden neurons
  (Equations (8)–(10)).
- `faceOp_frrbmState_eq_self_iff`, `vertexOp_frrbmState_eq_self_iff`: exact wave-function
  stabilizer criteria (Equations (11)–(14)).
- `dengIsotropicParams`, `frrbmWave_dengIsotropic_eq`, `dengIsotropic_isToricGroundState`,
  `dengIsotropic_ne_zero`: exact closed-form wave function and proof that the isotropic
  parameter set $(a_j, b_f, w_{f,j}, b_v, w_{v,j}) = (0, 0, \frac{\pi}{4}i, 0, \frac{\pi}{2}i)$
  produces a non-trivial ground state of the 2D toric code on any $L_x \times L_y$ torus
  ($L_x, L_y \ge 2$).
-/

namespace Papers.arxiv_2407_01451

open QuantumInformation
open scoped BigOperators

public section

/-- Network weights $\mathcal{W} = (a_j, b_i, w_{i,j})$ of a general Restricted Boltzmann Machine
with $N$ visible spins and $M$ hidden auxiliary spins (Section 3). -/
structure RBMParams (N M : ℕ) where
  /-- Visible layer bias weights $a_j \in \mathbb{C}$. -/
  a : Fin N → ℂ
  /-- Hidden layer bias weights $b_i \in \mathbb{C}$. -/
  b : Fin M → ℂ
  /-- Visible-hidden interaction weights $w_{i,j} \in \mathbb{C}$. -/
  w : Fin M → Fin N → ℂ

/-- Uncontracted RBM wave function summing over all $2^M$ hidden spin configurations
$\{h_i\} \in \{+1, -1\}^M$ (Equation (5)). -/
noncomputable def rbmWaveUncontracted {N M : ℕ} (W : RBMParams N M) (S : Fin N → Bool) : ℂ :=
  ∑ h : Fin M → Bool,
    Complex.exp
      ((∑ j : Fin N, W.a j * (bitSpin (S j) : ℂ)) +
        (∑ i : Fin M, W.b i * (bitSpin (h i) : ℂ)) +
        (∑ i : Fin M, ∑ j : Fin N, (bitSpin (h i) : ℂ) * W.w i j * (bitSpin (S j) : ℂ)))

/-- Traced-out RBM wave function obtained by summing out the non-interacting hidden spins
(Equation (7)). -/
noncomputable def rbmWave {N M : ℕ} (W : RBMParams N M) (S : Fin N → Bool) : ℂ :=
  Complex.exp (∑ j : Fin N, W.a j * (bitSpin (S j) : ℂ)) *
    ∏ i : Fin M, (2 * Complex.cosh (W.b i + ∑ j : Fin N, W.w i j * (bitSpin (S j) : ℂ)))

private lemma two_mul_cosh_eq_sum_bool (z : ℂ) :
    2 * Complex.cosh z = ∑ b : Bool, Complex.exp (z * (bitSpin b : ℂ)) := by
  rw [Fintype.sum_bool, Complex.cosh]
  simp only [bitSpin_true, bitSpin_false, Complex.ofReal_neg, Complex.ofReal_one, mul_neg,
    mul_one]
  ring

/-- **Hidden-Layer Trace-Out Identity (Equation (7))**: summing over all $2^M$ hidden spin
configurations in Equation (5) yields the product-of-cosines wave function. -/
theorem rbmWaveUncontracted_eq_rbmWave {N M : ℕ} (W : RBMParams N M) (S : Fin N → Bool) :
    rbmWaveUncontracted W S = rbmWave W S := by
  unfold rbmWaveUncontracted rbmWave
  have hterm : ∀ h : Fin M → Bool,
      Complex.exp
        ((∑ j : Fin N, W.a j * (bitSpin (S j) : ℂ)) +
          (∑ i : Fin M, W.b i * (bitSpin (h i) : ℂ)) +
          (∑ i : Fin M, ∑ j : Fin N, (bitSpin (h i) : ℂ) * W.w i j * (bitSpin (S j) : ℂ))) =
      Complex.exp (∑ j : Fin N, W.a j * (bitSpin (S j) : ℂ)) *
        ∏ i : Fin M, Complex.exp
          ((W.b i + ∑ j : Fin N, W.w i j * (bitSpin (S j) : ℂ)) * (bitSpin (h i) : ℂ)) := by
    intro h
    rw [← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    have hsum :
        (∑ i : Fin M, W.b i * (bitSpin (h i) : ℂ)) +
          (∑ i : Fin M, ∑ j : Fin N, (bitSpin (h i) : ℂ) * W.w i j * (bitSpin (S j) : ℂ)) =
        ∑ i : Fin M,
          (W.b i + ∑ j : Fin N, W.w i j * (bitSpin (S j) : ℂ)) * (bitSpin (h i) : ℂ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [add_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [add_assoc, hsum]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  have hprod :
      (∏ i : Fin M, (2 * Complex.cosh (W.b i + ∑ j : Fin N, W.w i j * (bitSpin (S j) : ℂ)))) =
      ∏ i : Fin M, ∑ b : Bool,
        Complex.exp ((W.b i + ∑ j : Fin N, W.w i j * (bitSpin (S j) : ℂ)) * (bitSpin b : ℂ)) := by
    refine Finset.prod_congr rfl fun i _ ↦ two_mul_cosh_eq_sum_bool _
  rw [hprod, Fintype.prod_sum]

/-- Quantum state $|\Psi\rangle = \sum_S \Psi_M(S; \mathcal{W}) |S\rangle$ encoded by an RBM
(Equation (6)). -/
noncomputable def rbmState {N M : ℕ} (W : RBMParams N M) : QubitSpace N :=
  WithLp.toLp 2 (fun S ↦ rbmWave W S)

@[simp]
lemma rbmState_apply {N M : ℕ} (W : RBMParams N M) (S : Fin N → Bool) :
    (rbmState W).ofLp S = rbmWave W S := by
  unfold rbmState
  rfl

/-- Translation-invariant parameters $\mathcal{W} = (a, b_v, w_{v,1\dots 4}, b_f, w_{f,1\dots 4})$
of the Further Restricted Boltzmann Machine (FRRBM, Section 4 and Figure 3). -/
structure FRRBMParams where
  /-- Uniform visible bias $a_j = a$ (set to $0$ in Sections 4–5). -/
  a : ℂ
  /-- Vertex-type hidden neuron bias $b_v$. -/
  bv : ℂ
  /-- Vertex-type hidden neuron weights $(w_{v,1}, w_{v,2}, w_{v,3}, w_{v,4})$ in clockwise
  order starting from East. -/
  wv : Fin 4 → ℂ
  /-- Face-type hidden neuron bias $b_f$. -/
  bf : ℂ
  /-- Face-type hidden neuron weights $(w_{f,1}, w_{f,2}, w_{f,3}, w_{f,4})$ in clockwise
  order starting from East. -/
  wf : Fin 4 → ℂ

section TorusFRRBM

variable (W : FRRBMParams) (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]

/-- Local vertex factor $\Gamma_v(S; \mathcal{W}) = 2\cosh(b_v + \sum_{j \in s(v)} w_{v,j}
\sigma_j^z)$ (Equation (9)). -/
noncomputable def gammaVertex (v : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) : ℂ :=
  2 * Complex.cosh
    (W.bv + W.wv 0 * spinAtC S (vertexEdge1 v) + W.wv 1 * spinAtC S (vertexEdge2 v) +
      W.wv 2 * spinAtC S (vertexEdge3 v) + W.wv 3 * spinAtC S (vertexEdge4 v))

lemma gammaVertex_def (v : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) :
    gammaVertex W Lx Ly v S =
      2 * Complex.cosh
        (W.bv + W.wv 0 * spinAtC S (vertexEdge1 v) + W.wv 1 * spinAtC S (vertexEdge2 v) +
          W.wv 2 * spinAtC S (vertexEdge3 v) + W.wv 3 * spinAtC S (vertexEdge4 v)) := by
  unfold gammaVertex
  rfl

/-- Local face factor $\Gamma_f(S; \mathcal{W}) = 2\cosh(b_f + \sum_{j \in s(f)} w_{f,j}
\sigma_j^z)$ (Equation (10)). -/
noncomputable def gammaFace (f : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) : ℂ :=
  2 * Complex.cosh
    (W.bf + W.wf 0 * spinAtC S (faceEdge1 f) + W.wf 1 * spinAtC S (faceEdge2 f) +
      W.wf 2 * spinAtC S (faceEdge3 f) + W.wf 3 * spinAtC S (faceEdge4 f))

lemma gammaFace_def (f : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) :
    gammaFace W Lx Ly f S =
      2 * Complex.cosh
        (W.bf + W.wf 0 * spinAtC S (faceEdge1 f) + W.wf 1 * spinAtC S (faceEdge2 f) +
          W.wf 2 * spinAtC S (faceEdge3 f) + W.wf 3 * spinAtC S (faceEdge4 f)) := by
  unfold gammaFace
  rfl

/-- Translation-invariant FRRBM wave function $\Psi_M(S; \mathcal{W})$ on the $L_x \times L_y$
torus (Equation (8)). -/
noncomputable def frrbmWave (S : SpinConfig Lx Ly) : ℂ :=
  Complex.exp (W.a * ∑ i : Fin (numQubits Lx Ly), (bitSpin (S i) : ℂ)) *
    (∏ v : Fin Lx × Fin Ly, gammaVertex W Lx Ly v S) *
    (∏ f : Fin Lx × Fin Ly, gammaFace W Lx Ly f S)

lemma frrbmWave_def (S : SpinConfig Lx Ly) :
    frrbmWave W Lx Ly S =
      Complex.exp (W.a * ∑ i : Fin (numQubits Lx Ly), (bitSpin (S i) : ℂ)) *
        (∏ v : Fin Lx × Fin Ly, gammaVertex W Lx Ly v S) *
        (∏ f : Fin Lx × Fin Ly, gammaFace W Lx Ly f S) := by
  unfold frrbmWave
  rfl

/-- Quantum state $|\Psi_{\mathrm{FRRBM}}\rangle = \sum_S \Psi_M(S; \mathcal{W}) |S\rangle$. -/
noncomputable def frrbmState : QubitSpace (numQubits Lx Ly) :=
  WithLp.toLp 2 (fun S ↦ frrbmWave W Lx Ly S)

@[simp]
lemma frrbmState_apply (S : SpinConfig Lx Ly) :
    (frrbmState W Lx Ly).ofLp S = frrbmWave W Lx Ly S := by
  unfold frrbmState
  rfl

/-- Face stabilizer condition $B_f |\Psi\rangle = |\Psi\rangle$ for all $f \in F$ holds iff
every configuration $S$ with non-vanishing amplitude $\Psi(S) \neq 0$ has trivial flux
$\prod_{e \in s(f)} \sigma_e^z = +1$ at every face $f$ (Equation (11)). -/
theorem faceOp_frrbmState_eq_self_iff :
    (∀ f : Fin Lx × Fin Ly, faceOp f (frrbmState W Lx Ly) = frrbmState W Lx Ly) ↔
      (∀ S : SpinConfig Lx Ly, frrbmWave W Lx Ly S ≠ 0 →
        ∀ f : Fin Lx × Fin Ly, faceFlux f S = 1) := by
  constructor
  · intro h S hS f
    have hval := congr_arg (fun ψ : QubitSpace (numQubits Lx Ly) ↦ ψ.ofLp S) (h f)
    simp only [faceOp_apply, frrbmState_apply, faceFluxC_def] at hval
    have hval' : (faceFlux f S : ℂ) * frrbmWave W Lx Ly S = (1 : ℂ) * frrbmWave W Lx Ly S := by
      rw [one_mul]
      exact hval
    have hfluxR : (faceFlux f S : ℂ) = ((1 : ℝ) : ℂ) := by
      simpa using mul_right_cancel₀ hS hval'
    exact Complex.ofReal_injective hfluxR
  · intro h f
    ext S
    simp only [faceOp_apply, frrbmState_apply, faceFluxC_def]
    by_cases hS : frrbmWave W Lx Ly S = 0
    · simp [hS]
    · simp [h S hS f]

/-- Vertex stabilizer condition $A_v |\Psi\rangle = |\Psi\rangle$ for all $v \in V$ holds iff
$\Psi(h_v(S)) = \Psi(S)$ for every vertex $v$ and spin configuration $S$ (Equation (14)). -/
theorem vertexOp_frrbmState_eq_self_iff :
    (∀ v : Fin Lx × Fin Ly, vertexOp v (frrbmState W Lx Ly) = frrbmState W Lx Ly) ↔
      (∀ (v : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly),
        frrbmWave W Lx Ly (vertexFlip v S) = frrbmWave W Lx Ly S) := by
  constructor
  · intro h v S
    have hval := congr_arg (fun ψ : QubitSpace (numQubits Lx Ly) ↦ ψ.ofLp S) (h v)
    simpa using hval
  · intro h v
    ext S
    simp only [vertexOp_apply, frrbmState_apply]
    exact h v S

end TorusFRRBM

/-- The isotropic ground-state parameter set $(a, b_v, w_{v,j}, b_f, w_{f,j}) =
(0, 0, \frac{\pi}{2} i, 0, \frac{\pi}{4} i)$ of Deng–Das Sarma–Li (Section 4). -/
noncomputable def dengIsotropicParams : FRRBMParams where
  a := 0
  bv := 0
  wv := fun _ ↦ (Real.pi / 2 : ℂ) * Complex.I
  bf := 0
  wf := fun _ ↦ (Real.pi / 4 : ℂ) * Complex.I

@[simp] lemma dengIsotropicParams_a : dengIsotropicParams.a = 0 := by
  unfold dengIsotropicParams; rfl

@[simp] lemma dengIsotropicParams_bv : dengIsotropicParams.bv = 0 := by
  unfold dengIsotropicParams; rfl

@[simp] lemma dengIsotropicParams_wv (j : Fin 4) :
    dengIsotropicParams.wv j = (Real.pi / 2 : ℂ) * Complex.I := by
  unfold dengIsotropicParams; rfl

@[simp] lemma dengIsotropicParams_bf : dengIsotropicParams.bf = 0 := by
  unfold dengIsotropicParams; rfl

@[simp] lemma dengIsotropicParams_wf (j : Fin 4) :
    dengIsotropicParams.wf j = (Real.pi / 4 : ℂ) * Complex.I := by
  unfold dengIsotropicParams; rfl

private def boolBit (b : Bool) : ℕ :=
  if b then 1 else 0

private lemma I_pow_two_mul_boolBit (b : Bool) :
    Complex.I ^ (2 * boolBit b) = (bitSpin b : ℂ) := by
  cases b <;> simp [boolBit, pow_two]

private lemma cosh_quarter_pi_I_bool_sum (b1 b2 b3 b4 : Bool) :
    Complex.cosh (((Real.pi / 4 : ℂ) * Complex.I) * (bitSpin b1 : ℂ) +
      ((Real.pi / 4 : ℂ) * Complex.I) * (bitSpin b2 : ℂ) +
      ((Real.pi / 4 : ℂ) * Complex.I) * (bitSpin b3 : ℂ) +
      ((Real.pi / 4 : ℂ) * Complex.I) * (bitSpin b4 : ℂ)) =
    if bitSpin b1 * bitSpin b2 * bitSpin b3 * bitSpin b4 = 1 then
      -(Complex.I ^ (boolBit b1 + boolBit b2 + boolBit b3 + boolBit b4))
    else 0 := by
  have harg :
      ((Real.pi / 4 : ℂ) * Complex.I) * (bitSpin b1 : ℂ) +
        ((Real.pi / 4 : ℂ) * Complex.I) * (bitSpin b2 : ℂ) +
        ((Real.pi / 4 : ℂ) * Complex.I) * (bitSpin b3 : ℂ) +
        ((Real.pi / 4 : ℂ) * Complex.I) * (bitSpin b4 : ℂ) =
      (((Real.pi / 4) * (bitSpin b1 + bitSpin b2 + bitSpin b3 + bitSpin b4) : ℝ) : ℂ) *
        Complex.I := by
    push_cast
    ring
  rw [harg, Complex.cosh_mul_I]
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4
  all_goals
    simp only [bitSpin_false, bitSpin_true, boolBit, ↓reduceIte]
    norm_num
    first | done | { ring_nf; norm_num; simp [← div_eq_mul_inv, Complex.cos_pi_div_two] }

private lemma gammaVertex_dengIsotropic {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (v : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) :
    gammaVertex dengIsotropicParams Lx Ly v S =
      2 * (spinAtC S (vertexEdge1 v) * spinAtC S (vertexEdge2 v) *
        spinAtC S (vertexEdge3 v) * spinAtC S (vertexEdge4 v)) := by
  unfold gammaVertex
  simp only [dengIsotropicParams_bv, dengIsotropicParams_wv, spinAtC_def, spinAt_def]
  have harg :
      (0 : ℂ) +
        (Real.pi / 2 : ℂ) * Complex.I * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge1 v))) : ℂ) +
        (Real.pi / 2 : ℂ) * Complex.I * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge2 v))) : ℂ) +
        (Real.pi / 2 : ℂ) * Complex.I * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge3 v))) : ℂ) +
        (Real.pi / 2 : ℂ) * Complex.I * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge4 v))) : ℂ) =
      (((Real.pi / 2) * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge1 v))) +
        bitSpin (S (edgeEquiv Lx Ly (vertexEdge2 v))) +
        bitSpin (S (edgeEquiv Lx Ly (vertexEdge3 v))) +
        bitSpin (S (edgeEquiv Lx Ly (vertexEdge4 v)))) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.cosh_mul_I]
  cases S (edgeEquiv Lx Ly (vertexEdge1 v)) <;>
    cases S (edgeEquiv Lx Ly (vertexEdge2 v)) <;>
    cases S (edgeEquiv Lx Ly (vertexEdge3 v)) <;>
    cases S (edgeEquiv Lx Ly (vertexEdge4 v))
  all_goals
    simp only [bitSpin_false, bitSpin_true]
    norm_num
    first | done | { ring_nf; rw [mul_comm (Real.pi : ℂ) 2, Complex.cos_two_pi] }

private lemma prod_gammaVertex_dengIsotropic (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (S : SpinConfig Lx Ly) :
    (∏ v : Fin Lx × Fin Ly, gammaVertex dengIsotropicParams Lx Ly v S) =
      (2 : ℂ) ^ (Lx * Ly) := by
  simp_rw [gammaVertex_dengIsotropic]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hcard : Fintype.card (Fin Lx × Fin Ly) = Lx * Ly := by simp
  rw [hcard]
  have hprod :
      (∏ v : Fin Lx × Fin Ly,
        spinAtC S (vertexEdge1 v) * spinAtC S (vertexEdge2 v) *
          spinAtC S (vertexEdge3 v) * spinAtC S (vertexEdge4 v)) = 1 := by
    simp_rw [mul_assoc]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have he13 : (∏ v : Fin Lx × Fin Ly, spinAtC S (vertexEdge3 v)) =
        ∏ v : Fin Lx × Fin Ly, spinAtC S (vertexEdge1 v) := by
      refine Fintype.prod_equiv (Equiv.prodCongr (Equiv.subRight (1 : Fin Lx)) (Equiv.refl _))
        _ _ fun v ↦ ?_
      simp
    have he24 : (∏ v : Fin Lx × Fin Ly, spinAtC S (vertexEdge2 v)) =
        ∏ v : Fin Lx × Fin Ly, spinAtC S (vertexEdge4 v) := by
      refine Fintype.prod_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.subRight (1 : Fin Ly)))
        _ _ fun v ↦ ?_
      simp
    rw [he13, he24]
    calc
      (∏ v, spinAtC S (vertexEdge1 v)) *
          ((∏ v, spinAtC S (vertexEdge4 v)) *
            ((∏ v, spinAtC S (vertexEdge1 v)) * (∏ v, spinAtC S (vertexEdge4 v))))
        = (∏ v, (spinAtC S (vertexEdge1 v) * spinAtC S (vertexEdge1 v))) *
          (∏ v, (spinAtC S (vertexEdge4 v) * spinAtC S (vertexEdge4 v))) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring
      _ = 1 := by
            simp only [spinAtC_def, ← Complex.ofReal_mul, spinAt_mul_self, Complex.ofReal_one,
              Finset.prod_const_one, mul_one]
  rw [hprod, mul_one]

private lemma prod_pow_eq_pow_sum_univ {α : Type*} [Fintype α] (a : ℂ) (f : α → ℕ) :
    (∏ x : α, a ^ f x) = a ^ (∑ x : α, f x) := by
  classical
  induction (Finset.univ : Finset α) using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, pow_add, ih]

/-- Exact closed-form evaluation of the isotropic FRRBM wave function on any $L_x \times L_y$
torus: $\Psi_{\mathrm{deng}}(S) = 2^{L_x L_y} (-2)^{L_x L_y} \prod_{e \in E} \sigma_e^z$ on every
flux-free configuration $S$, and $0$ whenever any face has flux $-1$. -/
theorem frrbmWave_dengIsotropic_eq (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (S : SpinConfig Lx Ly) :
    frrbmWave dengIsotropicParams Lx Ly S =
      if ∀ f : Fin Lx × Fin Ly, faceFlux f S = 1 then
        (2 : ℂ) ^ (Lx * Ly) * (-2 : ℂ) ^ (Lx * Ly) *
          (∏ i : Fin (numQubits Lx Ly), (bitSpin (S i) : ℂ))
      else 0 := by
  unfold frrbmWave
  simp only [dengIsotropicParams_a, zero_mul, Complex.exp_zero, one_mul]
  rw [prod_gammaVertex_dengIsotropic]
  split_ifs with hflux
  · rw [mul_assoc]
    congr 1
    have hface : ∀ f : Fin Lx × Fin Ly,
        gammaFace dengIsotropicParams Lx Ly f S =
          (-2 : ℂ) * Complex.I ^
            (boolBit (S (edgeEquiv Lx Ly (faceEdge1 f))) +
             boolBit (S (edgeEquiv Lx Ly (faceEdge2 f))) +
             boolBit (S (edgeEquiv Lx Ly (faceEdge3 f))) +
             boolBit (S (edgeEquiv Lx Ly (faceEdge4 f)))) := by
      intro f
      unfold gammaFace
      simp only [dengIsotropicParams_bf, dengIsotropicParams_wf, zero_add, spinAtC_def, spinAt_def]
      rw [cosh_quarter_pi_I_bool_sum]
      have hf1 : bitSpin (S (edgeEquiv Lx Ly (faceEdge1 f))) *
          bitSpin (S (edgeEquiv Lx Ly (faceEdge2 f))) *
          bitSpin (S (edgeEquiv Lx Ly (faceEdge3 f))) *
          bitSpin (S (edgeEquiv Lx Ly (faceEdge4 f))) = 1 := by
        simpa [faceFlux_def, spinAt_def] using hflux f
      simp only [hf1, ↓reduceIte]
      ring
    simp_rw [hface]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    have hcard : Fintype.card (Fin Lx × Fin Ly) = Lx * Ly := by simp
    rw [hcard]
    congr 1
    rw [prod_pow_eq_pow_sum_univ]
    have hsum13 :
        (∑ f : Fin Lx × Fin Ly, boolBit (S (edgeEquiv Lx Ly (faceEdge1 f)))) =
        ∑ f : Fin Lx × Fin Ly, boolBit (S (edgeEquiv Lx Ly (faceEdge3 f))) := by
      refine Fintype.sum_equiv (Equiv.prodCongr (Equiv.addRight (1 : Fin Lx)) (Equiv.refl _))
        _ _ fun f ↦ ?_
      simp
    have hsum42 :
        (∑ f : Fin Lx × Fin Ly, boolBit (S (edgeEquiv Lx Ly (faceEdge4 f)))) =
        ∑ f : Fin Lx × Fin Ly, boolBit (S (edgeEquiv Lx Ly (faceEdge2 f))) := by
      refine Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight (1 : Fin Ly)))
        _ _ fun f ↦ ?_
      simp
    have hsum_all :
        (∑ f : Fin Lx × Fin Ly,
          (boolBit (S (edgeEquiv Lx Ly (faceEdge1 f))) +
           boolBit (S (edgeEquiv Lx Ly (faceEdge2 f))) +
           boolBit (S (edgeEquiv Lx Ly (faceEdge3 f))) +
           boolBit (S (edgeEquiv Lx Ly (faceEdge4 f))))) =
        2 * ∑ i : Fin (numQubits Lx Ly), boolBit (S i) := by
      simp only [Finset.sum_add_distrib]
      rw [hsum13, hsum42]
      have hEdge : (∑ i : Fin (numQubits Lx Ly), boolBit (S i)) =
          (∑ f : Fin Lx × Fin Ly, boolBit (S (edgeEquiv Lx Ly (faceEdge2 f)))) +
          (∑ f : Fin Lx × Fin Ly, boolBit (S (edgeEquiv Lx Ly (faceEdge3 f)))) := by
        rw [← Equiv.sum_comp (edgeEquiv Lx Ly) (fun i ↦ boolBit (S i)), Fintype.sum_sum_type]
        simp
      omega
    rw [hsum_all]
    have hpow : ∀ (W : Finset (Fin (numQubits Lx Ly))),
        Complex.I ^ (2 * ∑ i ∈ W, boolBit (S i)) = ∏ i ∈ W, (bitSpin (S i) : ℂ) := by
      intro W
      induction W using Finset.induction_on with
      | empty => simp
      | @insert a W' ha ih =>
        rw [Finset.sum_insert ha, mul_add, pow_add, ih, Finset.prod_insert ha,
          I_pow_two_mul_boolBit]
    exact hpow Finset.univ
  · rw [mul_eq_zero]
    right
    push Not at hflux
    obtain ⟨f, hf⟩ := hflux
    refine Finset.prod_eq_zero (Finset.mem_univ f) ?_
    unfold gammaFace
    simp only [dengIsotropicParams_bf, dengIsotropicParams_wf, zero_add, mul_eq_zero,
      OfNat.ofNat_ne_zero, false_or, spinAtC_def, spinAt_def]
    rw [cosh_quarter_pi_I_bool_sum]
    have hf' : ¬(bitSpin (S (edgeEquiv Lx Ly (faceEdge1 f))) *
        bitSpin (S (edgeEquiv Lx Ly (faceEdge2 f))) *
        bitSpin (S (edgeEquiv Lx Ly (faceEdge3 f))) *
        bitSpin (S (edgeEquiv Lx Ly (faceEdge4 f))) = 1) := by
      simpa [faceFlux_def, spinAt_def] using hf
    simp only [hf', ↓reduceIte]

/-- On any $L_x \times L_y$ torus ($L_x, L_y \ge 2$), the isotropic FRRBM state
`frrbmState dengIsotropicParams Lx Ly` is a ground state of the 2D toric code (Section 4). -/
theorem dengIsotropic_isToricGroundState (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    IsToricGroundState Lx Ly (frrbmState dengIsotropicParams Lx Ly) := by
  rw [isToricGroundState_iff]
  refine ⟨?_, ?_⟩
  · rw [vertexOp_frrbmState_eq_self_iff]
    intro v₀ S
    rw [frrbmWave_dengIsotropic_eq, frrbmWave_dengIsotropic_eq]
    have hflux_iff : (∀ f : Fin Lx × Fin Ly, faceFlux f (vertexFlip v₀ S) = 1) ↔
        (∀ f : Fin Lx × Fin Ly, faceFlux f S = 1) := by
      refine forall_congr' fun f ↦ ?_
      rw [faceFlux_vertexFlip hLx hLy]
    split_ifs with h1 h2 h2
    · congr 1
      rw [← Equiv.prod_comp (edgeEquiv Lx Ly) (fun i ↦ (bitSpin (vertexFlip v₀ S i) : ℂ)),
        ← Equiv.prod_comp (edgeEquiv Lx Ly) (fun i ↦ (bitSpin (S i) : ℂ))]
      have hterm : ∀ e : TorusEdge Lx Ly,
          (bitSpin (vertexFlip v₀ S (edgeEquiv Lx Ly e)) : ℂ) =
            (if e ∈ vertexEdges v₀ then (-1 : ℂ) else 1) *
              (bitSpin (S (edgeEquiv Lx Ly e)) : ℂ) := by
        intro e
        rw [vertexFlip_def, flipEdges_apply]
        by_cases he : e ∈ vertexEdges v₀ <;> cases S (edgeEquiv Lx Ly e) <;> simp [he]
      simp_rw [hterm, Finset.prod_mul_distrib]
      suffices hsign : (∏ e : TorusEdge Lx Ly,
          if e ∈ vertexEdges v₀ then (-1 : ℂ) else 1) = 1 by
        rw [hsign, one_mul]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
        Finset.filter_mem_eq_inter, Finset.univ_inter, vertexEdges_card hLx hLy v₀]
      norm_num
    · exact False.elim (h2 (hflux_iff.mp h1))
    · exact False.elim (h1 (hflux_iff.mpr h2))
    · rfl
  · rw [faceOp_frrbmState_eq_self_iff]
    intro S hS f
    rw [frrbmWave_dengIsotropic_eq] at hS
    split_ifs at hS with hflux
    · exact hflux f
    · exact False.elim (hS rfl)

/-- The isotropic FRRBM state has non-vanishing amplitude on the all-down reference configuration
$S_1$ and is therefore non-zero. -/
theorem dengIsotropic_ne_zero (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    frrbmState dengIsotropicParams Lx Ly ≠ 0 := by
  intro h
  have hval := congr_arg (fun ψ : QubitSpace (numQubits Lx Ly) ↦ ψ.ofLp (configS1 Lx Ly)) h
  simp only [frrbmState_apply, WithLp.ofLp_zero, Pi.zero_apply] at hval
  rw [frrbmWave_dengIsotropic_eq] at hval
  have hflux : ∀ f : Fin Lx × Fin Ly, faceFlux f (configS1 Lx Ly) = 1 := by
    intro f
    rw [faceFlux_def]
    simp [spinAt_def, configS1_apply]
  split_ifs at hval
  simp only [mul_eq_zero, pow_eq_zero_iff', OfNat.ofNat_ne_zero, ne_eq, false_and, neg_eq_zero,
    or_self, false_or] at hval
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hval
  cases configS1 Lx Ly i <;> simp at hi

end

end Papers.arxiv_2407_01451
