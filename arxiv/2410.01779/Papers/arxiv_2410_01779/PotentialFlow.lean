module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuandong Tian, "Composing Global Solutions
   to Reasoning Tasks via Algebraic Objects in Neural Nets", arXiv:2410.01779 (v4),
   https://arxiv.org/abs/2410.01779v4. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2410_01779.LossDecoupling

/-!
# Sum-Potential Gradient Flow, Full MP Jacobian, and Chain-Rule Loss Descent

This module formalizes Appendix E, Lemma 6 (`theorem:dyn-of-mp`, `proofs2.tex:481-500`), the
modified-loss Wirtinger infrastructure for Theorem 6 (`lemma:infinitem`), and the Appendix E ripple
effects dynamics (`proofs2.tex:573-577`) of `arXiv:2410.01779v4` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_01779.mpWeightFlow`, `Papers.arxiv_2410_01779.mpPotentialFlow`,
  `Papers.arxiv_2410_01779.mp_dynamics_eq`, `Papers.arxiv_2410_01779.mp_dynamics_inner_nonneg`
* `Papers.arxiv_2410_01779.MPIndex`, `Papers.arxiv_2410_01779.evalMP`,
  `Papers.arxiv_2410_01779.spCrossPartialDeriv`, `Papers.arxiv_2410_01779.spSelfPartialDeriv`,
  `Papers.arxiv_2410_01779.mpZJacobian`, `Papers.arxiv_2410_01779.hasDerivAt_evalMP_coord`
* `Papers.arxiv_2410_01779.SpatialWeight`, `Papers.arxiv_2410_01779.fourierToSpatial`,
  `Papers.arxiv_2410_01779.spatialToFourier`, `Papers.arxiv_2410_01779.fourierWeightJacobian`,
  `Papers.arxiv_2410_01779.fullMPWeightJacobian`,
  `Papers.arxiv_2410_01779.hasDerivAt_evalMP_spatial_coord`,
  `Papers.arxiv_2410_01779.fullMPWeightJacobian_mul_conjTranspose`
* `Papers.arxiv_2410_01779.spectralLossOfMap`, `Papers.arxiv_2410_01779.fullLossGrad`,
  `Papers.arxiv_2410_01779.hasDerivAt_spectralLossOfMap_re`,
  `Papers.arxiv_2410_01779.hasDerivAt_spectralLossOfMap_mpPotentialFlow_nonpos`,
  `Papers.arxiv_2410_01779.hasDerivAt_spectralLossOfMap_spatialFlow_nonpos`
* `Papers.arxiv_2410_01779.spCrossJacobian`, `Papers.arxiv_2410_01779.spCrossGramEntry`,
  `Papers.arxiv_2410_01779.modifiedSpectralLoss`,
  `Papers.arxiv_2410_01779.hasDerivAt_modifiedSpectralLossOfMap_mpPotentialFlow_nonpos`
* `Papers.arxiv_2410_01779.decoupledDiagTraj`, `Papers.arxiv_2410_01779.decoupledDiagTraj_ode`,
  `Papers.arxiv_2410_01779.rippleFlow`, `Papers.arxiv_2410_01779.rippleFlow_eq_zero_iff`,
  `Papers.arxiv_2410_01779.rippleLinearizedJacobian_charpoly`,
  `Papers.arxiv_2410_01779.rippleLinearizedJacobian_complex_roots`

## Source correspondence

* Appendix E, Lemma 6 (`theorem:dyn-of-mp`, `proofs2.tex:481-500`): `mpWeightFlow`,
  `mpPotentialFlow`, `mp_dynamics_eq`, `mp_dynamics_inner_eq_sum_norm_sq`,
  `mp_dynamics_inner_re_eq`, `mp_dynamics_inner_nonneg`, `mp_dynamics_inner_im_eq_zero`,
  `MPIndex`, `card_mpIndex`, `evalMP`, `spCrossPartialDeriv`, `spSelfPartialDeriv`,
  `hasDerivAt_spCross_coord`, `hasDerivAt_spSelf_coord`, `mpPartialDeriv`, `mpZJacobian`,
  `hasDerivAt_evalMP_coord`, `SpatialWeight`, `fourierToSpatial`, `spatialToFourier`,
  `spatialToFourier_fourierToSpatial`, `fourierWeightJacobian`, `fullMPWeightJacobian`,
  `hasDerivAt_evalMP_spatial_coord`, `fullMPWeightJacobian_mul_conjTranspose`,
  `spectralLossAtOfMap`, `spectralLossOfMap`, `spectralLoss_eq_ofMap`, `fullLossGrad`,
  `fullLossConjGrad`, `hasDerivAt_spectralLossOfMap_re`,
  `hasDerivAt_spectralLossOfMap_coord_re`, `hasDerivAt_spectralLossOfMap_coord_re_parts`,
  `hasDerivAt_spectralLossOfMap_mpPotentialFlow_nonpos`,
  `hasDerivAt_spectralLossOfMap_spatialFlow_nonpos`.
* Section 6, Theorem 6 (`lemma:infinitem`, `proofs2.tex:550-570`) modified-loss helpers:
  `spCrossJacobian`, `spCrossGramEntry`, `spCrossJacobian_mul_conjTranspose`, `spCrossGramEntry_eq`,
  `modifiedSpectralLossAt`, `modifiedSpectralLoss`, `modifiedLossGrad`, `modifiedLossConjGrad`,
  `spCross_mpPotentialFlow_eq`, `spCross_mpPotentialFlow_inner_nonneg`,
  `modifiedSpectralLossOfMap`, `modifiedSpectralLoss_eq_ofMap`, `modifiedSpectralLoss_im_eq_zero`,
  `hasDerivAt_modifiedSpectralLossOfMap_re`, `hasDerivAt_modifiedSpectralLossOfMap_coord_re`,
  `hasDerivAt_modifiedSpectralLossOfMap_coord_re_parts`,
  `hasDerivAt_modifiedSpectralLossOfMap_mpPotentialFlow_nonpos`.
* Appendix E, Ripple Effects Remark (`proofs2.tex:573-577`): `decoupledDiagTraj`,
  `decoupledDiagTraj_def`, `decoupledDiagTraj_ode`, `rippleFlow`, `rippleFlow_def`,
  `rippleFlow_symmetric_reduction`, `rippleEquilibrium`, `rippleEquilibrium_def`,
  `rippleFlow_eq_zero_iff`, `rippleLinearizedJacobian`, `rippleLinearizedJacobian_def`,
  `ripple_linearized_second_order_ode`, `rippleLinearizedJacobian_charpoly`,
  `rippleLinearizedJacobian_complex_roots`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_01779

open scoped BigOperators

/-! ### Abstract Chain-Rule Sum-Potential Gradient Flow -/

/-- Gradient flow $\dot{\mathcal{W}} = -J^* \overline{\nabla_{\mathbf{r}} \ell}$ on network
parameters $\mathcal{W}$. -/
def mpWeightFlow {I W : Type*} [Fintype I] (J : Matrix I W ℂ) (g_r : I → ℂ) : W → ℂ :=
  -(J.conjTranspose.mulVec g_r)
theorem mpWeightFlow_def {I W : Type*} [Fintype I] (J : Matrix I W ℂ) (g_r : I → ℂ) :
    mpWeightFlow J g_r = -(J.conjTranspose.mulVec g_r) := by rfl
@[simp] theorem mpWeightFlow_apply {I W : Type*} [Fintype I] (J : Matrix I W ℂ) (g_r : I → ℂ)
    (w : W) : mpWeightFlow J g_r w = -(J.conjTranspose.mulVec g_r w) := by rfl

/-- Induced chain-rule dynamics $\dot{\mathbf{r}} = J \dot{\mathcal{W}}$ on sum potentials. -/
def mpPotentialFlow {I W : Type*} [Fintype I] [Fintype W] (J : Matrix I W ℂ)
    (g_r : I → ℂ) : I → ℂ := J.mulVec (mpWeightFlow J g_r)
theorem mpPotentialFlow_def {I W : Type*} [Fintype I] [Fintype W] (J : Matrix I W ℂ)
    (g_r : I → ℂ) : mpPotentialFlow J g_r = J.mulVec (mpWeightFlow J g_r) := by rfl
@[simp] theorem mpPotentialFlow_apply {I W : Type*} [Fintype I] [Fintype W] (J : Matrix I W ℂ)
    (g_r : I → ℂ) (i : I) : mpPotentialFlow J g_r i = J.mulVec (mpWeightFlow J g_r) i := by rfl

/-- The induced dynamics of sum potentials satisfies
$\dot{\mathbf{r}} = -(J J^*) \overline{\nabla_{\mathbf{r}} \ell}$. -/
theorem mp_dynamics_eq {I W : Type*} [Fintype I] [Fintype W] (J : Matrix I W ℂ) (g_r : I → ℂ) :
    mpPotentialFlow J g_r = -((J * J.conjTranspose).mulVec g_r) := by
  rw [mpPotentialFlow_def, mpWeightFlow_def, Matrix.mulVec_neg, Matrix.mulVec_mulVec]

/-- The Hermitian inner product between $-\overline{\nabla_{\mathbf{r}} \ell}$ and
$\dot{\mathbf{r}}$ equals $\|J^* \overline{\nabla_{\mathbf{r}} \ell}\|_2^2$. -/
theorem mp_dynamics_inner_eq_sum_norm_sq {I W : Type*} [Fintype I] [Fintype W]
    (J : Matrix I W ℂ) (g_r : I → ℂ) :
    ∑ i : I, star (-g_r i) * mpPotentialFlow J g_r i =
      ∑ w : W, (‖J.conjTranspose.mulVec g_r w‖ : ℂ) ^ 2 := by
  let v : W → ℂ := J.conjTranspose.mulVec g_r
  change ∑ i : I, star (-g_r i) * (∑ w : W, J i w * (-v w)) = ∑ w : W, (‖v w‖ : ℂ) ^ 2
  simp only [star_neg, mul_neg, neg_mul, neg_neg, Finset.sum_neg_distrib]
  calc
    ∑ i : I, star (g_r i) * ∑ w : W, J i w * v w =
      ∑ w : W, (∑ i : I, star (g_r i) * J i w) * v w := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ w : W, star (v w) * v w := Finset.sum_congr rfl fun w _ => by
        congr 1; change ∑ i : I, star (g_r i) * J i w = star (∑ i : I, star (J i w) * g_r i)
        rw [star_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [star_mul, mul_comm]
    _ = ∑ w : W, (‖v w‖ : ℂ) ^ 2 :=
        Finset.sum_congr rfl fun _ _ => by rw [mul_comm, Complex.star_def, Complex.mul_conj']

/-- Real part of the inner product between $-\overline{\nabla_{\mathbf{r}} \ell}$ and
$\dot{\mathbf{r}}$. -/
theorem mp_dynamics_inner_re_eq {I W : Type*} [Fintype I] [Fintype W]
    (J : Matrix I W ℂ) (g_r : I → ℂ) :
    (∑ i : I, star (-g_r i) * mpPotentialFlow J g_r i).re =
      ∑ w : W, ‖J.conjTranspose.mulVec g_r w‖ ^ 2 := by
  rw [mp_dynamics_inner_eq_sum_norm_sq, Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ => by norm_cast

/-- Non-negative inner product alignment of $\dot{\mathbf{r}}$ with
$-\overline{\nabla_{\mathbf{r}} \ell}$. -/
theorem mp_dynamics_inner_nonneg {I W : Type*} [Fintype I] [Fintype W]
    (J : Matrix I W ℂ) (g_r : I → ℂ) :
    0 ≤ (∑ i : I, star (-g_r i) * mpPotentialFlow J g_r i).re := by
  rw [mp_dynamics_inner_re_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Zero imaginary part of the inner product between $-\overline{\nabla_{\mathbf{r}} \ell}$ and
$\dot{\mathbf{r}}$. -/
theorem mp_dynamics_inner_im_eq_zero {I W : Type*} [Fintype I] [Fintype W]
    (J : Matrix I W ℂ) (g_r : I → ℂ) :
    (∑ i : I, star (-g_r i) * mpPotentialFlow J g_r i).im = 0 := by
  rw [mp_dynamics_inner_eq_sum_norm_sq, Complex.im_sum]
  exact Finset.sum_eq_zero fun _ _ => by norm_cast

/-! ### Complete MP Vector ($4 |K|^3$) and Coordinate Derivatives in Fourier Weights -/

/-- Single-coordinate update of $\mathbf{z} \in \mathcal{Z}_q$ at $(p, m, j)$. -/
def RawWeight.updateCoord {K : Type*} [DecidableEq K] {q : ℕ}
    (z : RawWeight K q) (p : ParamIndex) (m : K) (j : Fin q) (w : ℂ) : RawWeight K q :=
  fun p' m' j' => if p' = p ∧ m' = m ∧ j' = j then w else z p' m' j'
@[simp] theorem RawWeight.updateCoord_apply {K : Type*} [DecidableEq K] {q : ℕ}
    (z : RawWeight K q) (p : ParamIndex) (m : K) (j : Fin q) (w : ℂ)
    (p' : ParamIndex) (m' : K) (j' : Fin q) :
    RawWeight.updateCoord z p m j w p' m' j' =
      if p' = p ∧ m' = m ∧ j' = j then w else z p' m' j' := by rfl

@[simp] theorem RawWeight.updateCoord_self {K : Type*} [DecidableEq K] {q : ℕ}
    (z : RawWeight K q) (p : ParamIndex) (m : K) (j : Fin q) :
    RawWeight.updateCoord z p m j (z p m j) = z := by
  ext p' m' j'; by_cases h : p' = p ∧ m' = m ∧ j' = j
  · rcases h with ⟨rfl, rfl, rfl⟩; simp
  · simp [h]

/-- Partial derivative $\frac{\partial r_{k_1 k_2 k_3}}{\partial z_{p m j}}(\mathbf{z})$ of the
cubic cross sum potential $r_{k_1 k_2 k_3}(\mathbf{z})$. -/
def spCrossPartialDeriv {K : Type*} [DecidableEq K] {q : ℕ}
    (z : RawWeight K q) (k₁ k₂ k₃ : K) (p : ParamIndex) (m : K) (j : Fin q) : ℂ :=
  match p with
  | .a => if m = k₁ then z .b k₂ j * z .c k₃ j else 0
  | .b => if m = k₂ then z .a k₁ j * z .c k₃ j else 0
  | .c => if m = k₃ then z .a k₁ j * z .b k₂ j else 0
@[simp] theorem spCrossPartialDeriv_a {K : Type*} [DecidableEq K] {q : ℕ} (z : RawWeight K q)
    (k₁ k₂ k₃ m : K) (j : Fin q) :
    spCrossPartialDeriv z k₁ k₂ k₃ .a m j = if m = k₁ then z .b k₂ j * z .c k₃ j else 0 := by rfl
@[simp] theorem spCrossPartialDeriv_b {K : Type*} [DecidableEq K] {q : ℕ} (z : RawWeight K q)
    (k₁ k₂ k₃ m : K) (j : Fin q) :
    spCrossPartialDeriv z k₁ k₂ k₃ .b m j = if m = k₂ then z .a k₁ j * z .c k₃ j else 0 := by rfl
@[simp] theorem spCrossPartialDeriv_c {K : Type*} [DecidableEq K] {q : ℕ} (z : RawWeight K q)
    (k₁ k₂ k₃ m : K) (j : Fin q) :
    spCrossPartialDeriv z k₁ k₂ k₃ .c m j = if m = k₃ then z .a k₁ j * z .b k₂ j else 0 := by rfl

/-- Exact affine expansion of $r_{k_1 k_2 k_3}$ under a single-coordinate perturbation. -/
theorem spCross_updateCoord {K : Type*} [DecidableEq K] {q : ℕ}
    (z : RawWeight K q) (k₁ k₂ k₃ : K) (p : ParamIndex) (m : K) (j : Fin q) (w : ℂ) :
    spCross k₁ k₂ k₃ (WeightSpace.ofRaw (RawWeight.updateCoord z p m j w)) =
      spCross k₁ k₂ k₃ (WeightSpace.ofRaw z) +
        (w - z p m j) * spCrossPartialDeriv z k₁ k₂ k₃ p m j := by
  rw [spCross_ofRaw, spCross_ofRaw, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ (fun j' => z .a k₁ j' * z .b k₂ j' * z .c k₃ j')
      (Finset.mem_univ j)]
  have htail : ∑ j' ∈ Finset.univ.erase j,
      RawWeight.updateCoord z p m j w .a k₁ j' * RawWeight.updateCoord z p m j w .b k₂ j' *
        RawWeight.updateCoord z p m j w .c k₃ j' =
      ∑ j' ∈ Finset.univ.erase j, z .a k₁ j' * z .b k₂ j' * z .c k₃ j' :=
    Finset.sum_congr rfl fun j' hj' => by simp [(Finset.mem_erase.mp hj').1]
  rw [htail]
  cases p <;> [by_cases hm : m = k₁; by_cases hm : m = k₂; by_cases hm : m = k₃]
  · subst hm; simp; ring
  · simp [hm, Ne.symm hm]
  · subst hm; simp; ring
  · simp [hm, Ne.symm hm]
  · subst hm; simp; ring
  · simp [hm, Ne.symm hm]

/-- Complex coordinate derivative of $r_{k_1 k_2 k_3}$ along coordinate $(p, m, j)$. -/
theorem hasDerivAt_spCross_coord {K : Type*} [DecidableEq K] {q : ℕ}
    (z : RawWeight K q) (k₁ k₂ k₃ : K) (p : ParamIndex) (m : K) (j : Fin q) :
    HasDerivAt
      (fun w : ℂ => spCross k₁ k₂ k₃ (WeightSpace.ofRaw (RawWeight.updateCoord z p m j w)))
      (spCrossPartialDeriv z k₁ k₂ k₃ p m j) (z p m j) := by
  simp_rw [spCross_updateCoord]
  simpa using (((hasDerivAt_id (z p m j)).sub_const (z p m j)).mul_const
    (spCrossPartialDeriv z k₁ k₂ k₃ p m j)).const_add (spCross k₁ k₂ k₃ (WeightSpace.ofRaw z))

/-- Partial derivative $\frac{\partial r_{p k_1 k_2 k_3}}{\partial z_{p' m j}}(\mathbf{z})$ of
the same-bank cubic sum potential $r_{p k_1 k_2 k_3}(\mathbf{z}) = \sum_j z_{p k_1 j} z_{p k_2 j}
z_{c k_3 j}$, summing over repeated occurrences of $(p', m)$. -/
def spSelfPartialDeriv {K : Type*} [DecidableEq K] {q : ℕ} (z : RawWeight K q)
    (p : ParamIndex) (k₁ k₂ k₃ : K) (p' : ParamIndex) (m : K) (j : Fin q) : ℂ :=
  (if p' = p ∧ m = k₁ then z p k₂ j * z .c k₃ j else 0) +
  (if p' = p ∧ m = k₂ then z p k₁ j * z .c k₃ j else 0) +
  (if p' = .c ∧ m = k₃ then z p k₁ j * z p k₂ j else 0)
theorem spSelfPartialDeriv_def {K : Type*} [DecidableEq K] {q : ℕ} (z : RawWeight K q)
    (p : ParamIndex) (k₁ k₂ k₃ : K) (p' : ParamIndex) (m : K) (j : Fin q) :
    spSelfPartialDeriv z p k₁ k₂ k₃ p' m j =
      (if p' = p ∧ m = k₁ then z p k₂ j * z .c k₃ j else 0) +
      (if p' = p ∧ m = k₂ then z p k₁ j * z .c k₃ j else 0) +
      (if p' = .c ∧ m = k₃ then z p k₁ j * z p k₂ j else 0) := by rfl

private theorem hasDerivAt_coordSlot {K : Type*} [DecidableEq K] {q : ℕ} (z : RawWeight K q)
    (p' : ParamIndex) (m : K) (j : Fin q) (p : ParamIndex) (k : K) :
    HasDerivAt (fun w : ℂ => RawWeight.updateCoord z p' m j w p k j)
      (if p' = p ∧ m = k then 1 else 0) (z p' m j) := by
  by_cases h : p' = p ∧ m = k
  · rcases h with ⟨rfl, rfl⟩
    have hf : (fun w : ℂ => RawWeight.updateCoord z p' m j w p' m j) = id :=
      funext fun w => by simp
    rw [hf]; simp only [and_self, ↓reduceIte]; exact hasDerivAt_id (z p' m j)
  · have hf : (fun w : ℂ => RawWeight.updateCoord z p' m j w p k j) = fun _ => z p k j :=
      funext fun w => by
        simp only [RawWeight.updateCoord_apply, ite_eq_right_iff]
        intro ⟨h1, h2, _⟩; exact absurd ⟨h1.symm, h2.symm⟩ h
    rw [hf]; simp only [h, ↓reduceIte]; exact hasDerivAt_const _ _

/-- Complex coordinate derivative of $r_{p k_1 k_2 k_3}$ along coordinate $(p', m, j)$. -/
theorem hasDerivAt_spSelf_coord {K : Type*} [DecidableEq K] {q : ℕ}
    (z : RawWeight K q) (p : ParamIndex) (k₁ k₂ k₃ : K)
    (p' : ParamIndex) (m : K) (j : Fin q) :
    HasDerivAt
      (fun w : ℂ => spSelf p k₁ k₂ k₃ (WeightSpace.ofRaw (RawWeight.updateCoord z p' m j w)))
      (spSelfPartialDeriv z p k₁ k₂ k₃ p' m j) (z p' m j) := by
  have hterm := ((hasDerivAt_coordSlot z p' m j p k₁).mul
    (hasDerivAt_coordSlot z p' m j p k₂)).mul (hasDerivAt_coordSlot z p' m j .c k₃)
  simp only [RawWeight.updateCoord_self] at hterm
  have hrest : HasDerivAt (fun _ : ℂ =>
      ∑ j' ∈ Finset.univ.erase j, z p k₁ j' * z p k₂ j' * z .c k₃ j') 0 (z p' m j) :=
    hasDerivAt_const _ _
  have heq : (fun w : ℂ =>
      spSelf p k₁ k₂ k₃ (WeightSpace.ofRaw (RawWeight.updateCoord z p' m j w))) =
      fun w : ℂ => RawWeight.updateCoord z p' m j w p k₁ j *
        RawWeight.updateCoord z p' m j w p k₂ j * RawWeight.updateCoord z p' m j w .c k₃ j +
      ∑ j' ∈ Finset.univ.erase j, z p k₁ j' * z p k₂ j' * z .c k₃ j' := by
    funext w
    rw [spSelf_ofRaw, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    exact Finset.sum_congr rfl fun j' hj' => by simp [(Finset.mem_erase.mp hj').1]
  rw [heq]
  convert hterm.add hrest using 1
  simp only [Pi.mul_apply, RawWeight.updateCoord_self, add_zero, spSelfPartialDeriv_def]
  split_ifs <;> ring

/-- Index type for the complete $4 |K|^3$-dimensional MP vector
$\mathbf{r} = [r_{k_1 k_2 k}, r_{p k_1 k_2 k}]$. -/
abbrev MPIndex (K : Type*) : Type _ := (K × K × K) ⊕ (ParamIndex × K × K × K)

/-- The complete MP vector has dimension $4 |K|^3$. -/
theorem card_mpIndex (K : Type*) [Fintype K] :
    Fintype.card (MPIndex K) = 4 * Fintype.card K ^ 3 := by
  simp only [MPIndex, Fintype.card_sum, Fintype.card_prod, ParamIndex.card_eq]; ring

/-- Evaluation of the complete MP vector $\mathbf{r}(\mathbf{z}) = [r_{k_1 k_2 k}(\mathbf{z}),
r_{p k_1 k_2 k}(\mathbf{z})]$ on `WeightSpace K`. -/
def evalMP {K : Type*} (z : WeightSpace K) : MPIndex K → ℂ
  | .inl (k₁, k₂, k) => spCross k₁ k₂ k z
  | .inr (p, k₁, k₂, k) => spSelf p k₁ k₂ k z
@[simp] theorem evalMP_inl {K : Type*} (z : WeightSpace K) (k₁ k₂ k : K) :
    evalMP z (.inl (k₁, k₂, k)) = spCross k₁ k₂ k z := by rfl
@[simp] theorem evalMP_inr {K : Type*} (z : WeightSpace K) (p : ParamIndex) (k₁ k₂ k : K) :
    evalMP z (.inr (p, k₁, k₂, k)) = spSelf p k₁ k₂ k z := by rfl

/-- Partial derivative $\frac{\partial r_{\mathrm{idx}}}{\partial z_{p' m j}}(\mathbf{z})$
for any entry `idx : MPIndex K` of the full MP vector. -/
def mpPartialDeriv {K : Type*} [DecidableEq K] {q : ℕ} (z : RawWeight K q)
    (idx : MPIndex K) (p' : ParamIndex) (m : K) (j : Fin q) : ℂ :=
  match idx with
  | .inl (k₁, k₂, k) => spCrossPartialDeriv z k₁ k₂ k p' m j
  | .inr (p, k₁, k₂, k) => spSelfPartialDeriv z p k₁ k₂ k p' m j
@[simp] theorem mpPartialDeriv_inl {K : Type*} [DecidableEq K] {q : ℕ} (z : RawWeight K q)
    (k₁ k₂ k : K) (p' : ParamIndex) (m : K) (j : Fin q) :
    mpPartialDeriv z (.inl (k₁, k₂, k)) p' m j = spCrossPartialDeriv z k₁ k₂ k p' m j := by rfl
@[simp] theorem mpPartialDeriv_inr {K : Type*} [DecidableEq K] {q : ℕ} (z : RawWeight K q)
    (p : ParamIndex) (k₁ k₂ k : K) (p' : ParamIndex) (m : K) (j : Fin q) :
    mpPartialDeriv z (.inr (p, k₁, k₂, k)) p' m j =
      spSelfPartialDeriv z p k₁ k₂ k p' m j := by rfl

/-- Complete Jacobian $\frac{\partial \mathbf{r}}{\partial \mathbf{z}}(\mathbf{z})$ mapping
all $3 |K| q$ Fourier parameters to the $4 |K|^3$ MP coordinates. -/
def mpZJacobian {K : Type*} [DecidableEq K] {q : ℕ} (z : RawWeight K q) :
    Matrix (MPIndex K) (ParamIndex × K × Fin q) ℂ :=
  fun idx w => mpPartialDeriv z idx w.1 w.2.1 w.2.2
@[simp] theorem mpZJacobian_apply {K : Type*} [DecidableEq K] {q : ℕ} (z : RawWeight K q)
    (idx : MPIndex K) (w : ParamIndex × K × Fin q) :
    mpZJacobian z idx w = mpPartialDeriv z idx w.1 w.2.1 w.2.2 := by rfl

/-- Complex coordinate derivative of `evalMP` along any Fourier parameter `(p', m, j)`. -/
theorem hasDerivAt_evalMP_coord {K : Type*} [DecidableEq K] {q : ℕ}
    (z : RawWeight K q) (idx : MPIndex K) (p' : ParamIndex) (m : K) (j : Fin q) :
    HasDerivAt
      (fun w : ℂ => evalMP (WeightSpace.ofRaw (RawWeight.updateCoord z p' m j w)) idx)
      (mpPartialDeriv z idx p' m j) (z p' m j) := by
  rcases idx with ⟨k₁, k₂, k⟩ | ⟨p, k₁, k₂, k⟩
  · exact hasDerivAt_spCross_coord z k₁ k₂ k p' m j
  · exact hasDerivAt_spSelf_coord z p k₁ k₂ k p' m j

/-! ### Spatial Weight Transform, Fourier Jacobian $\partial \mathbf{z}/\partial \mathcal{W}$,
and Full Chain-Rule Jacobian $J$ -/

/-- Original spatial-domain parameter tensor $\mathcal{W} \in \mathbb{C}^{3 \times G \times q}$. -/
abbrev SpatialWeight (G : Type*) (q : ℕ) : Type _ := ParamIndex → G → Fin q → ℂ

/-- Single-coordinate update of $\mathcal{W}$ at `(p, g, j)`. -/
def SpatialWeight.updateCoord {G : Type*} [DecidableEq G] {q : ℕ}
    (W : SpatialWeight G q) (p : ParamIndex) (g : G) (j : Fin q) (w : ℂ) : SpatialWeight G q :=
  fun p' g' j' => if p' = p ∧ g' = g ∧ j' = j then w else W p' g' j'
@[simp] theorem SpatialWeight.updateCoord_apply {G : Type*} [DecidableEq G] {q : ℕ}
    (W : SpatialWeight G q) (p : ParamIndex) (g : G) (j : Fin q) (w : ℂ)
    (p' : ParamIndex) (g' : G) (j' : Fin q) :
    W.updateCoord p g j w p' g' j' =
      if p' = p ∧ g' = g ∧ j' = j then w else W p' g' j' := by rfl

@[simp] theorem SpatialWeight.updateCoord_self {G : Type*} [DecidableEq G] {q : ℕ}
    (W : SpatialWeight G q) (p : ParamIndex) (g : G) (j : Fin q) :
    W.updateCoord p g j (W p g j) = W := by
  ext p' g' j'; by_cases h : p' = p ∧ g' = g ∧ j' = j
  · rcases h with ⟨rfl, rfl, rfl⟩; simp
  · simp [h]

/-- Linear inverse-Fourier synthesis mapping Fourier weights $\mathbf{z}$ to spatial weights
$\mathcal{W}$ via $\varphi : K \simeq_+ \hat{G}$: $\mathbf{w}_{p j}(g) = \sum_k z_{p k j}
\varphi_k(g)$ ($p \in \{a, b\}$) and $\sum_k z_{c k j} \overline{\varphi_k(g)}$ ($p = c$). -/
noncomputable def fourierToSpatial {G K : Type*} [AddCommGroup G] [AddCommGroup K] [Fintype K]
    {q : ℕ} (φ : K ≃+ AddChar G ℂ) (z : RawWeight K q) : SpatialWeight G q :=
  fun p g j => ∑ k : K, z p k j * match p with
    | .a | .b => (φ k) g
    | .c => star ((φ k) g)

/-- On zero-DC Fourier weights `z.IsZeroDC`, `fourierToSpatial` reproduces `spatialWeightA`,
`spatialWeightB`, and `spatialWeightC`. -/
theorem fourierToSpatial_eq_spatialWeights_of_isZeroDC {G K : Type*} [AddCommGroup G]
    [AddCommGroup K] [Fintype K] [DecidableEq K] {q : ℕ} (φ : K ≃+ AddChar G ℂ)
    {z : RawWeight K q} (hDC : z.IsZeroDC) (j : Fin q) (g : G) :
    fourierToSpatial φ z .a g j = spatialWeightA φ z j g ∧
      fourierToSpatial φ z .b g j = spatialWeightB φ z j g ∧
      fourierToSpatial φ z .c g j = spatialWeightC φ z j g := by
  exact ⟨(spatialWeightA_eq_sum_univ_of_isZeroDC φ hDC j g).symm,
    (spatialWeightB_eq_sum_univ_of_isZeroDC φ hDC j g).symm,
    (spatialWeightC_eq_sum_univ_of_isZeroDC φ hDC j g).symm⟩

/-- Linear Fourier transform mapping spatial weights $\mathcal{W}$ to Fourier weights
$\mathbf{z}(\mathcal{W})$ via $\varphi : K \simeq_+ \hat{G}$. -/
noncomputable def spatialToFourier {G K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] {q : ℕ} (φ : K ≃+ AddChar G ℂ) (W : SpatialWeight G q) : RawWeight K q :=
  fun p k j => ((Fintype.card G : ℂ)⁻¹) * ∑ g : G, W p g j * match p with
    | .a | .b => star ((φ k) g)
    | .c => (φ k) g
theorem spatialToFourier_def {G K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] {q : ℕ} (φ : K ≃+ AddChar G ℂ) (W : SpatialWeight G q)
    (p : ParamIndex) (k : K) (j : Fin q) :
    spatialToFourier φ W p k j = ((Fintype.card G : ℂ)⁻¹) * ∑ g : G, W p g j * match p with
      | .a | .b => star ((φ k) g)
      | .c => (φ k) g := by rfl

private theorem sum_phi_mul_star_phi_eq {G K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] [DecidableEq K] (φ : K ≃+ AddChar G ℂ) (k k' : K) :
    ∑ g : G, (φ k) g * star ((φ k') g) = if k = k' then (Fintype.card G : ℂ) else 0 := by
  classical
  rw [sum_char_mul_star_char (φ k) (φ k')]
  have hk : (φ k = φ k') ↔ (k = k') := φ.injective.eq_iff
  by_cases h : k = k' <;> simp [hk, h]

/-- `spatialToFourier φ` is a left inverse to `fourierToSpatial φ`. -/
theorem spatialToFourier_fourierToSpatial {G K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] [Fintype K] {q : ℕ} (φ : K ≃+ AddChar G ℂ)
    (z : RawWeight K q) :
    spatialToFourier φ (fourierToSpatial φ z) = z := by
  classical
  have hd : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext p k j; rw [spatialToFourier_def]; dsimp only [fourierToSpatial]
  cases p
  · simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
    have hsum : ∑ k' : K, ∑ g : G, z .a k' j * ((φ k') g * star ((φ k) g)) =
        ∑ k' : K, z .a k' j * if k' = k then (Fintype.card G : ℂ) else 0 :=
      Finset.sum_congr rfl fun k' _ => by rw [← Finset.mul_sum, sum_phi_mul_star_phi_eq φ k' k]
    rw [hsum, Finset.sum_eq_single k (fun _ _ hk' => by simp [hk'])
      (fun h => False.elim (h (Finset.mem_univ k)))]; simp only [↓reduceIte]
    rw [mul_left_comm, inv_mul_cancel₀ hd, mul_one]
  · simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
    have hsum : ∑ k' : K, ∑ g : G, z .b k' j * ((φ k') g * star ((φ k) g)) =
        ∑ k' : K, z .b k' j * if k' = k then (Fintype.card G : ℂ) else 0 :=
      Finset.sum_congr rfl fun k' _ => by rw [← Finset.mul_sum, sum_phi_mul_star_phi_eq φ k' k]
    rw [hsum, Finset.sum_eq_single k (fun _ _ hk' => by simp [hk'])
      (fun h => False.elim (h (Finset.mem_univ k)))]; simp only [↓reduceIte]
    rw [mul_left_comm, inv_mul_cancel₀ hd, mul_one]
  · simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
    have hsum : ∑ k' : K, ∑ g : G, z .c k' j * (star ((φ k') g) * (φ k) g) =
        ∑ k' : K, z .c k' j * if k = k' then (Fintype.card G : ℂ) else 0 :=
      Finset.sum_congr rfl fun k' _ => by
        rw [← Finset.mul_sum]; simp_rw [mul_comm (star ((φ k') _))]
        rw [sum_phi_mul_star_phi_eq φ k k']
    rw [hsum, Finset.sum_eq_single k (fun _ _ hk' => by simp [Ne.symm hk'])
      (fun h => False.elim (h (Finset.mem_univ k)))]; simp only [↓reduceIte]
    rw [mul_left_comm, inv_mul_cancel₀ hd, mul_one]

/-- Jacobian matrix $\frac{\partial \mathbf{z}}{\partial \mathcal{W}}$ of the linear Fourier
transform `spatialToFourier φ`. -/
noncomputable def fourierWeightJacobian {G K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] (q : ℕ) (φ : K ≃+ AddChar G ℂ) :
    Matrix (ParamIndex × K × Fin q) (ParamIndex × G × Fin q) ℂ :=
  fun zk wg =>
    if zk.1 = wg.1 ∧ zk.2.2 = wg.2.2 then
      ((Fintype.card G : ℂ)⁻¹) * match zk.1 with
        | .a | .b => star ((φ zk.2.1) wg.2.1)
        | .c => (φ zk.2.1) wg.2.1
    else 0
theorem fourierWeightJacobian_apply {G K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] (q : ℕ) (φ : K ≃+ AddChar G ℂ)
    (zk : ParamIndex × K × Fin q) (wg : ParamIndex × G × Fin q) :
    fourierWeightJacobian q φ zk wg =
      if zk.1 = wg.1 ∧ zk.2.2 = wg.2.2 then
        ((Fintype.card G : ℂ)⁻¹) * match zk.1 with
          | .a | .b => star ((φ zk.2.1) wg.2.1)
          | .c => (φ zk.2.1) wg.2.1
      else 0 := by rfl

/-- Exact affine change of `spatialToFourier φ W` under a single spatial-coordinate perturbation. -/
theorem spatialToFourier_updateCoord {G K : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup K] {q : ℕ} (φ : K ≃+ AddChar G ℂ) (W : SpatialWeight G q)
    (p' : ParamIndex) (g' : G) (j' : Fin q) (w : ℂ) (p : ParamIndex) (k : K) (j : Fin q) :
    spatialToFourier φ (W.updateCoord p' g' j' w) p k j =
      spatialToFourier φ W p k j +
        (w - W p' g' j') * fourierWeightJacobian q φ (p, k, j) (p', g', j') := by
  refine eq_add_of_sub_eq' ?_
  rw [spatialToFourier_def, spatialToFourier_def, fourierWeightJacobian_apply, ← mul_sub,
    ← Finset.sum_sub_distrib]
  by_cases hpj : p = p' ∧ j = j'
  · rcases hpj with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    rw [Finset.sum_eq_single g' (fun g _ hg => by simp [hg])
      (fun h => False.elim (h (Finset.mem_univ g')))]
    simp only [SpatialWeight.updateCoord_apply, and_self, ↓reduceIte]; ring
  · simp only [hpj, ↓reduceIte, mul_zero]
    rw [Finset.sum_eq_zero fun g _ => ?_, mul_zero]
    have hneq : ¬(p = p' ∧ g = g' ∧ j = j') := fun h => hpj ⟨h.1, h.2.2⟩
    simp [hneq]

/-- Complete chain-rule Jacobian $J = \frac{\partial \mathbf{r}}{\partial \mathbf{z}}
\frac{\partial \mathbf{z}}{\partial \mathcal{W}}$ mapping spatial weights
$\mathcal{W} \in \mathbb{C}^{3 |G| q}$ to the $4 |K|^3$ MP vector $\mathbf{r}$. -/
noncomputable def fullMPWeightJacobian {G K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] [Fintype K] [DecidableEq K] {q : ℕ} (φ : K ≃+ AddChar G ℂ)
    (W : SpatialWeight G q) : Matrix (MPIndex K) (ParamIndex × G × Fin q) ℂ :=
  mpZJacobian (spatialToFourier φ W) * fourierWeightJacobian q φ
theorem fullMPWeightJacobian_def {G K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] [Fintype K] [DecidableEq K] {q : ℕ} (φ : K ≃+ AddChar G ℂ)
    (W : SpatialWeight G q) :
    fullMPWeightJacobian φ W = mpZJacobian (spatialToFourier φ W) * fourierWeightJacobian q φ := by
  rfl

private theorem hasDerivAt_spatialToFourier_coord {G K : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [AddCommGroup K] {q : ℕ} (φ : K ≃+ AddChar G ℂ) (W : SpatialWeight G q)
    (p' : ParamIndex) (g' : G) (j' : Fin q) (p : ParamIndex) (k : K) (j : Fin q) :
    HasDerivAt (fun w : ℂ => spatialToFourier φ (W.updateCoord p' g' j' w) p k j)
      (fourierWeightJacobian q φ (p, k, j) (p', g', j')) (W p' g' j') := by
  simp_rw [spatialToFourier_updateCoord]
  simpa using (((hasDerivAt_id (W p' g' j')).sub_const (W p' g' j')).mul_const
    (fourierWeightJacobian q φ (p, k, j) (p', g', j'))).const_add (spatialToFourier φ W p k j)

private theorem sum_spatialCoeff_eq_mul {G K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] [Fintype K] [DecidableEq K] {q : ℕ} (φ : K ≃+ AddChar G ℂ)
    (W : SpatialWeight G q) (p' : ParamIndex) (g' : G) (j' : Fin q)
    (idx : MPIndex K) :
    (∑ j : Fin q,
      match idx with
      | .inl (k₁, k₂, k₃) =>
        (fourierWeightJacobian q φ (.a, k₁, j) (p', g', j') *
            spatialToFourier φ W .b k₂ j +
          spatialToFourier φ W .a k₁ j *
            fourierWeightJacobian q φ (.b, k₂, j) (p', g', j')) *
          spatialToFourier φ W .c k₃ j +
        spatialToFourier φ W .a k₁ j * spatialToFourier φ W .b k₂ j *
          fourierWeightJacobian q φ (.c, k₃, j) (p', g', j')
      | .inr (p, k₁, k₂, k₃) =>
        (fourierWeightJacobian q φ (p, k₁, j) (p', g', j') *
            spatialToFourier φ W p k₂ j +
          spatialToFourier φ W p k₁ j *
            fourierWeightJacobian q φ (p, k₂, j) (p', g', j')) *
          spatialToFourier φ W .c k₃ j +
        spatialToFourier φ W p k₁ j * spatialToFourier φ W p k₂ j *
          fourierWeightJacobian q φ (.c, k₃, j) (p', g', j')) =
      fullMPWeightJacobian φ W idx (p', g', j') := by
  let z := spatialToFourier φ W
  let J_F := fourierWeightJacobian q φ
  have hpick : ∀ (p₀ : ParamIndex) (k₀ : K) (c : Fin q → ℂ),
      (∑ p : ParamIndex, ∑ k : K, ∑ j : Fin q,
        (if p = p₀ ∧ k = k₀ then c j else 0) * J_F (p, k, j) (p', g', j')) =
      ∑ j : Fin q, c j * J_F (p₀, k₀, j) (p', g', j') := fun p₀ k₀ c => by
    rw [Finset.sum_eq_single p₀ _ (fun h => False.elim (h (Finset.mem_univ p₀)))]
    · rw [Finset.sum_eq_single k₀ _ (fun h => False.elim (h (Finset.mem_univ k₀)))]
      · simp
      · intro k _ hk; exact Finset.sum_eq_zero fun j _ => by simp [hk]
    · intro p _ hp
      exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ => by simp [hp]
  rw [fullMPWeightJacobian_def, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rcases idx with ⟨k₁, k₂, k₃⟩ | ⟨p, k₁, k₂, k₃⟩
  · have hm : (∑ p : ParamIndex, ∑ k : K, ∑ j : Fin q,
        mpZJacobian z (.inl (k₁, k₂, k₃)) (p, k, j) * J_F (p, k, j) (p', g', j')) =
        (∑ j : Fin q, z .b k₂ j * z .c k₃ j * J_F (.a, k₁, j) (p', g', j')) +
        (∑ j : Fin q, z .a k₁ j * z .c k₃ j * J_F (.b, k₂, j) (p', g', j')) +
        (∑ j : Fin q, z .a k₁ j * z .b k₂ j * J_F (.c, k₃, j) (p', g', j')) := by
      rw [ParamIndex.sum_univ]; simp only [mpZJacobian_apply, mpPartialDeriv_inl,
        spCrossPartialDeriv_a, spCrossPartialDeriv_b, spCrossPartialDeriv_c]
      congr 1
      · congr 1
        · rw [Finset.sum_eq_single k₁ _ (fun h => False.elim (h (Finset.mem_univ _)))]
          · simp only [↓reduceIte]
          · intro k _ hk; exact Finset.sum_eq_zero fun j _ => by simp [hk]
        · rw [Finset.sum_eq_single k₂ _ (fun h => False.elim (h (Finset.mem_univ _)))]
          · simp only [↓reduceIte]
          · intro k _ hk; exact Finset.sum_eq_zero fun j _ => by simp [hk]
      · rw [Finset.sum_eq_single k₃ _ (fun h => False.elim (h (Finset.mem_univ _)))]
        · simp only [↓reduceIte]
        · intro k _ hk; exact Finset.sum_eq_zero fun j _ => by simp [hk]
    change _ = ∑ p : ParamIndex, ∑ k : K, ∑ j : Fin q,
      mpZJacobian z (.inl (k₁, k₂, k₃)) (p, k, j) * J_F (p, k, j) (p', g', j')
    rw [hm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · change _ = ∑ q' : ParamIndex, ∑ k : K, ∑ j : Fin q,
      mpZJacobian z (.inr (p, k₁, k₂, k₃)) (q', k, j) * J_F (q', k, j) (p', g', j')
    have hsp : ∀ q' k j,
        mpZJacobian z (.inr (p, k₁, k₂, k₃)) (q', k, j) * J_F (q', k, j) (p', g', j') =
          (if q' = p ∧ k = k₁ then z p k₂ j * z .c k₃ j else 0) * J_F (q', k, j) (p', g', j') +
          (if q' = p ∧ k = k₂ then z p k₁ j * z .c k₃ j else 0) * J_F (q', k, j) (p', g', j') +
          (if q' = .c ∧ k = k₃ then z p k₁ j * z p k₂ j else 0) * J_F (q', k, j) (p', g', j') :=
      fun q' k j => by
        rw [mpZJacobian_apply, mpPartialDeriv_inr, spSelfPartialDeriv_def]; ring
    simp_rw [hsp, Finset.sum_add_distrib, hpick, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Exact chain-rule derivative of `evalMP (WeightSpace.ofRaw (spatialToFourier φ W)) idx`
with respect to each spatial parameter `W p' g' j'`, proving `HasDerivAt` equals
`fullMPWeightJacobian φ W idx (p', g', j')`. -/
theorem hasDerivAt_evalMP_spatial_coord {G K : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [AddCommGroup K] [Fintype K] [DecidableEq K] {q : ℕ}
    (φ : K ≃+ AddChar G ℂ) (W : SpatialWeight G q)
    (idx : MPIndex K) (p' : ParamIndex) (g' : G) (j' : Fin q) :
    HasDerivAt
      (fun w : ℂ =>
        evalMP (WeightSpace.ofRaw (spatialToFourier φ (W.updateCoord p' g' j' w))) idx)
      (fullMPWeightJacobian φ W idx (p', g', j')) (W p' g' j') := by
  have hd := fun p k j => hasDerivAt_spatialToFourier_coord φ W p' g' j' p k j
  rw [← sum_spatialCoeff_eq_mul φ W p' g' j' idx]
  rcases idx with ⟨k₁, k₂, k₃⟩ | ⟨p, k₁, k₂, k₃⟩
  · have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin q)))
      (fun j _ => ((hd .a k₁ j).mul (hd .b k₂ j)).mul (hd .c k₃ j))
    simp only [Pi.mul_apply, SpatialWeight.updateCoord_self] at hsum
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
    simp [evalMP_inl, spCross_ofRaw]
  · have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin q)))
      (fun j _ => ((hd p k₁ j).mul (hd p k₂ j)).mul (hd .c k₃ j))
    simp only [Pi.mul_apply, SpatialWeight.updateCoord_self] at hsum
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
    simp [evalMP_inr, spSelf_ofRaw]

/-- Orthonormality of the Fourier transform Jacobian:
$\left(\frac{\partial \mathbf{z}}{\partial \mathcal{W}}\right)
\left(\frac{\partial \mathbf{z}}{\partial \mathcal{W}}\right)^* = |G|^{-1} I$. -/
theorem fourierWeightJacobian_mul_conjTranspose {G K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] [DecidableEq K] (q : ℕ) (φ : K ≃+ AddChar G ℂ) :
    fourierWeightJacobian q φ * (fourierWeightJacobian q φ).conjTranspose =
      ((Fintype.card G : ℂ)⁻¹) •
        (1 : Matrix (ParamIndex × K × Fin q) (ParamIndex × K × Fin q) ℂ) := by
  classical
  have hd : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext ⟨p₁, k₁, j₁⟩ ⟨p₂, k₂, j₂⟩
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Matrix.conjTranspose_apply, fourierWeightJacobian_apply]
  by_cases hp : p₁ = p₂ <;> by_cases hj : j₁ = j₂
  · subst hp; subst hj
    rw [Finset.sum_eq_single p₁
      (fun p _ hp' => Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun j _ => by
        simp [Ne.symm hp'])
      (fun h => False.elim (h (Finset.mem_univ p₁)))]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single j₁
      (fun j _ hj' => Finset.sum_eq_zero fun g _ => by simp [Ne.symm hj'])
      (fun h => False.elim (h (Finset.mem_univ j₁)))]
    simp only [and_self, ↓reduceIte]
    cases p₁
    · simp only [star_mul, star_inv₀, star_natCast, star_star]
      rw [show (∑ g : G, (Fintype.card G : ℂ)⁻¹ * star ((φ k₁) g) *
            ((φ k₂) g * (Fintype.card G : ℂ)⁻¹)) =
          (Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹ *
            ∑ g : G, (φ k₂) g * star ((φ k₁) g) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
      rw [sum_phi_mul_star_phi_eq φ k₂ k₁]
      by_cases hk : k₁ = k₂
      · simp only [hk, ↓reduceIte, mul_assoc, inv_mul_cancel₀ hd, mul_one]
      · have hne : (ParamIndex.a, k₁, j₁) ≠ (.a, k₂, j₁) := fun h => hk (by cases h; rfl)
        simp [Ne.symm hk, hne]
    · simp only [star_mul, star_inv₀, star_natCast, star_star]
      rw [show (∑ g : G, (Fintype.card G : ℂ)⁻¹ * star ((φ k₁) g) *
            ((φ k₂) g * (Fintype.card G : ℂ)⁻¹)) =
          (Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹ *
            ∑ g : G, (φ k₂) g * star ((φ k₁) g) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
      rw [sum_phi_mul_star_phi_eq φ k₂ k₁]
      by_cases hk : k₁ = k₂
      · simp only [hk, ↓reduceIte, mul_assoc, inv_mul_cancel₀ hd, mul_one]
      · have hne : (ParamIndex.b, k₁, j₁) ≠ (.b, k₂, j₁) := fun h => hk (by cases h; rfl)
        simp [Ne.symm hk, hne]
    · simp only [star_mul, star_inv₀, star_natCast]
      rw [show (∑ g : G, (Fintype.card G : ℂ)⁻¹ * (φ k₁) g *
            (star ((φ k₂) g) * (Fintype.card G : ℂ)⁻¹)) =
          (Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹ *
            ∑ g : G, (φ k₁) g * star ((φ k₂) g) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
      rw [sum_phi_mul_star_phi_eq φ k₁ k₂]
      by_cases hk : k₁ = k₂
      · simp only [hk, ↓reduceIte, mul_assoc, inv_mul_cancel₀ hd, mul_one]
      · have hne : (ParamIndex.c, k₁, j₁) ≠ (.c, k₂, j₁) := fun h => hk (by cases h; rfl)
        simp [hk, hne]
  all_goals
    have hzero : (p₁, k₁, j₁) ≠ (p₂, k₂, j₂) := by intro h; cases h; tauto
    simp only [hzero, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero
      fun j _ => ?_
    by_cases h1 : p₁ = p ∧ j₁ = j
    · have h2 : ¬(p₂ = p ∧ j₂ = j) := fun h2 => by
        rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; tauto
      simp [h2]
    · simp [h1]

/-- The spatial-parameter Gram matrix $J J^*$ equals $|G|^{-1} J_{\mathbf{z}} J_{\mathbf{z}}^*$
at $\mathbf{z} = \mathbf{z}(\mathcal{W})$. -/
theorem fullMPWeightJacobian_mul_conjTranspose {G K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] [Fintype K] [DecidableEq K] {q : ℕ}
    (φ : K ≃+ AddChar G ℂ) (W : SpatialWeight G q) :
    fullMPWeightJacobian φ W * (fullMPWeightJacobian φ W).conjTranspose =
      ((Fintype.card G : ℂ)⁻¹) •
        (mpZJacobian (spatialToFourier φ W) *
          (mpZJacobian (spatialToFourier φ W)).conjTranspose) := by
  rw [fullMPWeightJacobian_def, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (fourierWeightJacobian q φ),
    fourierWeightJacobian_mul_conjTranspose, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]

/-! ### Full Spectral Loss Map, Wirtinger Gradient, and Directional Descent -/

/-- Per-frequency full spectral loss evaluated directly on the $4 |K|^3$-dimensional MP vector
$\mathbf{r} : \mathrm{MPIndex}\ K \to \mathbb{C}$. -/
noncomputable def spectralLossAtOfMap {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (r : MPIndex K → ℂ) (k : K) : ℂ :=
  -2 * r (.inl (k, k, k)) +
    (∑ k₁ : K, ∑ k₂ : K, (‖r (.inl (k₁, k₂, k))‖ : ℂ) ^ 2) +
    (1 / 4 : ℂ) *
      (‖∑ k' : K, (r (.inr (.a, k', -k', k)) + r (.inr (.b, k', -k', k)))‖ : ℂ) ^ 2 +
    (1 / 4 : ℂ) * ∑ m ∈ Finset.univ.erase (0 : K),
      ((‖∑ k' : K, r (.inr (.a, k', m - k', k))‖ : ℂ) ^ 2 +
        (‖∑ k' : K, r (.inr (.b, k', m - k', k))‖ : ℂ) ^ 2)
theorem spectralLossAtOfMap_def {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (r : MPIndex K → ℂ) (k : K) :
    spectralLossAtOfMap r k = -2 * r (.inl (k, k, k)) +
      (∑ k₁ : K, ∑ k₂ : K, (‖r (.inl (k₁, k₂, k))‖ : ℂ) ^ 2) +
      (1 / 4 : ℂ) *
        (‖∑ k' : K, (r (.inr (.a, k', -k', k)) + r (.inr (.b, k', -k', k)))‖ : ℂ) ^ 2 +
      (1 / 4 : ℂ) * ∑ m ∈ Finset.univ.erase (0 : K),
        ((‖∑ k' : K, r (.inr (.a, k', m - k', k))‖ : ℂ) ^ 2 +
          (‖∑ k' : K, r (.inr (.b, k', m - k', k))‖ : ℂ) ^ 2) := by rfl

/-- Full analytic spectral loss $\ell(\mathbf{r})$ viewed directly as a function on
$\mathbf{r} : \mathrm{MPIndex}\ K \to \mathbb{C}$. -/
noncomputable def spectralLossOfMap {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (r : MPIndex K → ℂ) : ℂ :=
  ((Fintype.card K : ℂ)⁻¹) * (∑ k ∈ Finset.univ.erase (0 : K), spectralLossAtOfMap r k) +
    ((Fintype.card K : ℂ) - 1) / (Fintype.card K : ℂ)
theorem spectralLossOfMap_def {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (r : MPIndex K → ℂ) :
    spectralLossOfMap r =
      ((Fintype.card K : ℂ)⁻¹) * (∑ k ∈ Finset.univ.erase (0 : K), spectralLossAtOfMap r k) +
        ((Fintype.card K : ℂ) - 1) / (Fintype.card K : ℂ) := by rfl

/-- `spectralLoss z` equals `spectralLossOfMap (evalMP z)` for every `z : WeightSpace K`. -/
theorem spectralLoss_eq_ofMap {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (z : WeightSpace K) : spectralLoss z = spectralLossOfMap (evalMP z) := by
  rfl

/-- Exact Wirtinger partial derivative $\nabla_{\mathbf{r}} \ell$ of the full spectral loss
with respect to each component of $\mathbf{r} : \mathrm{MPIndex}\ K \to \mathbb{C}$. -/
noncomputable def fullLossGrad {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (r : MPIndex K → ℂ) : MPIndex K → ℂ
  | .inl (k₁, k₂, k) =>
    if k = 0 then 0
    else ((Fintype.card K : ℂ)⁻¹) *
      (-2 * (if k₁ = k ∧ k₂ = k then 1 else 0) + 2 * star (r (.inl (k₁, k₂, k))))
  | .inr (p, k₁, k₂, k) =>
    if k = 0 then 0
    else match p with
      | .c => 0
      | .a | .b =>
        ((Fintype.card K : ℂ)⁻¹) * (1 / 2 : ℂ) *
          if k₁ + k₂ = 0 then
            star (∑ k' : K, (r (.inr (.a, k', -k', k)) + r (.inr (.b, k', -k', k))))
          else
            star (∑ k' : K, r (.inr (p, k', (k₁ + k₂) - k', k)))

/-- Complex-conjugate gradient $\overline{\nabla_{\mathbf{r}} \ell}$ of the full spectral
loss driving $\dot{\mathbf{r}} = -J J^* \overline{\nabla_{\mathbf{r}} \ell}$. -/
noncomputable def fullLossConjGrad {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (r : MPIndex K → ℂ) (idx : MPIndex K) : ℂ :=
  star (fullLossGrad r idx)
theorem fullLossConjGrad_apply {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (r : MPIndex K → ℂ) (idx : MPIndex K) :
    fullLossConjGrad r idx = star (fullLossGrad r idx) := by rfl

private theorem norm_sq_shift_real (s v : ℂ) (t : ℝ) :
    ‖s + (t : ℂ) * v‖ ^ 2 = ‖s‖ ^ 2 + (v * (2 * star s)).re * t + ‖v‖ ^ 2 * (t * t) := by
  have h : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [h, h, h]; simp; ring

private theorem sum_cross_fullLossGrad {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (r v : MPIndex K → ℂ) :
    ((Fintype.card K : ℝ)⁻¹ * ∑ k ∈ Finset.univ.erase (0 : K),
      (-2 * (v (.inl (k, k, k))).re +
        ∑ k₁ : K, ∑ k₂ : K, (v (.inl (k₁, k₂, k)) * (2 * star (r (.inl (k₁, k₂, k))))).re)) =
      ∑ k₁ : K, ∑ k₂ : K, ∑ k : K,
        (v (.inl (k₁, k₂, k)) * fullLossGrad r (.inl (k₁, k₂, k))).re := by
  have hsplit : ∀ k : K,
      -2 * (v (.inl (k, k, k))).re +
        ∑ k₁ : K, ∑ k₂ : K, (v (.inl (k₁, k₂, k)) * (2 * star (r (.inl (k₁, k₂, k))))).re =
      ∑ k₁ : K, ∑ k₂ : K, (v (.inl (k₁, k₂, k)) *
        (-2 * (if k₁ = k ∧ k₂ = k then 1 else 0) +
          2 * star (r (.inl (k₁, k₂, k))))).re := fun k => by
    have hdiag : -2 * (v (.inl (k, k, k))).re =
        ∑ k₁ : K, ∑ k₂ : K, (v (.inl (k₁, k₂, k)) *
          (-2 * (if k₁ = k ∧ k₂ = k then 1 else 0))).re := by
      symm; rw [Finset.sum_eq_single k _ (fun h => False.elim (h (Finset.mem_univ k)))]
      · rw [Finset.sum_eq_single k _ (fun h => False.elim (h (Finset.mem_univ k)))]
        · simp; ring
        · intro k₂ _ hk₂; simp [hk₂]
      · intro k₁ _ hk₁; exact Finset.sum_eq_zero fun k₂ _ => by simp [hk₁]
    rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k₁ _ => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k₂ _ => by rw [← Complex.add_re, ← mul_add]
  simp_rw [hsplit]
  calc (Fintype.card K : ℝ)⁻¹ * ∑ k ∈ Finset.univ.erase (0 : K),
        ∑ k₁ : K, ∑ k₂ : K, (v (.inl (k₁, k₂, k)) *
          (-2 * (if k₁ = k ∧ k₂ = k then 1 else 0) +
            2 * star (r (.inl (k₁, k₂, k))))).re
      = ∑ k ∈ Finset.univ.erase (0 : K), ∑ k₁ : K, ∑ k₂ : K,
          (v (.inl (k₁, k₂, k)) * fullLossGrad r (.inl (k₁, k₂, k))).re := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ => ?_
        simp only [fullLossGrad, hk0, ↓reduceIte]
        rw [← Complex.re_ofReal_mul]; congr 1; push_cast; ring
    _ = ∑ k₁ : K, ∑ k₂ : K, ∑ k ∈ Finset.univ.erase (0 : K),
          (v (.inl (k₁, k₂, k)) * fullLossGrad r (.inl (k₁, k₂, k))).re := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k₁ : K, ∑ k₂ : K, ∑ k : K,
          (v (.inl (k₁, k₂, k)) * fullLossGrad r (.inl (k₁, k₂, k))).re := by
        refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : K))]
        simp only [fullLossGrad, ↓reduceIte, mul_zero, Complex.zero_re, zero_add]

private theorem sum_self_fullLossGrad {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (r v : MPIndex K → ℂ) :
    ((Fintype.card K : ℝ)⁻¹ * ∑ k ∈ Finset.univ.erase (0 : K),
      ((1 / 4 : ℝ) * ((∑ k' : K, (v (.inr (.a, k', -k', k)) + v (.inr (.b, k', -k', k)))) *
          (2 * star (∑ k' : K, (r (.inr (.a, k', -k', k)) + r (.inr (.b, k', -k', k)))))).re +
        (1 / 4 : ℝ) * ∑ m ∈ Finset.univ.erase (0 : K),
          (((∑ k' : K, v (.inr (.a, k', m - k', k))) *
              (2 * star (∑ k' : K, r (.inr (.a, k', m - k', k))))).re +
            ((∑ k' : K, v (.inr (.b, k', m - k', k))) *
              (2 * star (∑ k' : K, r (.inr (.b, k', m - k', k))))).re))) =
      ∑ p : ParamIndex, ∑ k₁ : K, ∑ k₂ : K, ∑ k : K,
        (v (.inr (p, k₁, k₂, k)) * fullLossGrad r (.inr (p, k₁, k₂, k))).re := by
  have hk_term : ∀ k ∈ Finset.univ.erase (0 : K),
      (1 / 4 : ℝ) * ((∑ k' : K, (v (.inr (.a, k', -k', k)) + v (.inr (.b, k', -k', k)))) *
          (2 * star (∑ k' : K, (r (.inr (.a, k', -k', k)) + r (.inr (.b, k', -k', k)))))).re +
        (1 / 4 : ℝ) * ∑ m ∈ Finset.univ.erase (0 : K),
          (((∑ k' : K, v (.inr (.a, k', m - k', k))) *
              (2 * star (∑ k' : K, r (.inr (.a, k', m - k', k))))).re +
            ((∑ k' : K, v (.inr (.b, k', m - k', k))) *
              (2 * star (∑ k' : K, r (.inr (.b, k', m - k', k))))).re) =
      ∑ k₁ : K, ∑ k₂ : K,
        ((v (.inr (.a, k₁, k₂, k)) * ((1 / 2 : ℂ) * if k₁ + k₂ = 0 then
            star (∑ k' : K, (r (.inr (.a, k', -k', k)) + r (.inr (.b, k', -k', k))))
          else star (∑ k' : K, r (.inr (.a, k', (k₁ + k₂) - k', k))))).re +
         (v (.inr (.b, k₁, k₂, k)) * ((1 / 2 : ℂ) * if k₁ + k₂ = 0 then
            star (∑ k' : K, (r (.inr (.a, k', -k', k)) + r (.inr (.b, k', -k', k))))
          else star (∑ k' : K, r (.inr (.b, k', (k₁ + k₂) - k', k))))).re) := fun k _ => by
    let Sn : ℂ := star (∑ k' : K, (r (.inr (.a, k', -k', k)) + r (.inr (.b, k', -k', k))))
    have h1 : (1 / 4 : ℝ) * ((∑ k' : K, (v (.inr (.a, k', -k', k)) + v (.inr (.b, k', -k', k)))) *
          (2 * Sn)).re =
        ∑ k₁ : K, ((v (.inr (.a, k₁, -k₁, k)) * ((1 / 2 : ℂ) * Sn)).re +
          (v (.inr (.b, k₁, -k₁, k)) * ((1 / 2 : ℂ) * Sn)).re) := by
      rw [Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [← Complex.re_ofReal_mul, ← Complex.add_re]; congr 1; push_cast; ring
    have h2 : (1 / 4 : ℝ) * ∑ m ∈ Finset.univ.erase (0 : K),
          (((∑ k' : K, v (.inr (.a, k', m - k', k))) *
              (2 * star (∑ k' : K, r (.inr (.a, k', m - k', k))))).re +
            ((∑ k' : K, v (.inr (.b, k', m - k', k))) *
              (2 * star (∑ k' : K, r (.inr (.b, k', m - k', k))))).re) =
        ∑ m ∈ Finset.univ.erase (0 : K), ∑ k₁ : K,
          ((v (.inr (.a, k₁, m - k₁, k)) *
              ((1 / 2 : ℂ) * star (∑ k' : K, r (.inr (.a, k', m - k', k))))).re +
            (v (.inr (.b, k₁, m - k₁, k)) *
              ((1 / 2 : ℂ) * star (∑ k' : K, r (.inr (.b, k', m - k', k))))).re) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul, Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k' _ => ?_
      simp only [← Complex.add_re, ← Complex.re_ofReal_mul]; congr 1; push_cast; ring
    have hreidx : (∑ m ∈ Finset.univ.erase (0 : K), ∑ k₁ : K,
          ((v (.inr (.a, k₁, m - k₁, k)) *
              ((1 / 2 : ℂ) * star (∑ k' : K, r (.inr (.a, k', m - k', k))))).re +
            (v (.inr (.b, k₁, m - k₁, k)) *
              ((1 / 2 : ℂ) * star (∑ k' : K, r (.inr (.b, k', m - k', k))))).re)) =
        ∑ k₁ : K, ∑ k₂ : K, if k₁ + k₂ = 0 then 0 else
          ((v (.inr (.a, k₁, k₂, k)) *
              ((1 / 2 : ℂ) * star (∑ k' : K, r (.inr (.a, k', (k₁ + k₂) - k', k))))).re +
            (v (.inr (.b, k₁, k₂, k)) *
              ((1 / 2 : ℂ) * star (∑ k' : K, r (.inr (.b, k', (k₁ + k₂) - k', k))))).re) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₁ _ => ?_
      symm; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (-k₁))]
      simp only [add_neg_cancel, ↓reduceIte, zero_add]; symm
      refine Finset.sum_bij (fun m _ => m - k₁)
        (fun m hm => Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_erase.mp hm).1 (by rw [← sub_add_cancel m k₁, h, neg_add_cancel]),
            Finset.mem_univ _⟩)
        (fun m₁ _ m₂ _ h => sub_left_inj.mp h)
        (fun k₂ hk₂ => ⟨k₁ + k₂, Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_erase.mp hk₂).1 (eq_neg_of_add_eq_zero_right h), Finset.mem_univ _⟩,
          add_sub_cancel_left k₁ k₂⟩)
        (fun m hm => by
          have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
          rw [add_sub_cancel, ite_eq_right_iff.mpr fun h => False.elim (hm0 h)])
    have h1_pair : (∑ k₁ : K, ((v (.inr (.a, k₁, -k₁, k)) * ((1 / 2 : ℂ) * Sn)).re +
          (v (.inr (.b, k₁, -k₁, k)) * ((1 / 2 : ℂ) * Sn)).re)) =
        ∑ k₁ : K, ∑ k₂ : K, if k₁ + k₂ = 0 then
          ((v (.inr (.a, k₁, k₂, k)) * ((1 / 2 : ℂ) * Sn)).re +
            (v (.inr (.b, k₁, k₂, k)) * ((1 / 2 : ℂ) * Sn)).re) else 0 :=
      Finset.sum_congr rfl fun k₁ _ => by
        symm; rw [Finset.sum_eq_single (-k₁) (fun k₂ _ hk₂ =>
          ite_eq_right_iff.mpr fun h => False.elim (hk₂ (eq_neg_of_add_eq_zero_right h)))
          (fun h => False.elim (h (Finset.mem_univ (-k₁))))]
        simp [add_neg_cancel]
    rw [h1, h2, h1_pair, hreidx, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k₁ _ => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k₂ _ => by
        dsimp only [Sn]; split_ifs <;> [exact add_zero _; exact zero_add _]
  calc (Fintype.card K : ℝ)⁻¹ * ∑ k ∈ Finset.univ.erase (0 : K),
        ((1 / 4 : ℝ) * ((∑ k' : K, (v (.inr (.a, k', -k', k)) + v (.inr (.b, k', -k', k)))) *
            (2 * star (∑ k' : K, (r (.inr (.a, k', -k', k)) + r (.inr (.b, k', -k', k)))))).re +
          (1 / 4 : ℝ) * ∑ m ∈ Finset.univ.erase (0 : K),
            (((∑ k' : K, v (.inr (.a, k', m - k', k))) *
                (2 * star (∑ k' : K, r (.inr (.a, k', m - k', k))))).re +
              ((∑ k' : K, v (.inr (.b, k', m - k', k))) *
                (2 * star (∑ k' : K, r (.inr (.b, k', m - k', k))))).re))
      = ∑ k ∈ Finset.univ.erase (0 : K), ∑ k₁ : K, ∑ k₂ : K,
          ((v (.inr (.a, k₁, k₂, k)) * fullLossGrad r (.inr (.a, k₁, k₂, k))).re +
           (v (.inr (.b, k₁, k₂, k)) * fullLossGrad r (.inr (.b, k₁, k₂, k))).re) := by
        rw [Finset.sum_congr rfl hk_term, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ => ?_
        simp only [← Complex.add_re, ← Complex.re_ofReal_mul, fullLossGrad, hk0, ↓reduceIte]
        congr 1; push_cast; ring
    _ = ∑ k₁ : K, ∑ k₂ : K, ∑ k ∈ Finset.univ.erase (0 : K),
          ((v (.inr (.a, k₁, k₂, k)) * fullLossGrad r (.inr (.a, k₁, k₂, k))).re +
           (v (.inr (.b, k₁, k₂, k)) * fullLossGrad r (.inr (.b, k₁, k₂, k))).re) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k₁ : K, ∑ k₂ : K, ∑ k : K,
          ((v (.inr (.a, k₁, k₂, k)) * fullLossGrad r (.inr (.a, k₁, k₂, k))).re +
           (v (.inr (.b, k₁, k₂, k)) * fullLossGrad r (.inr (.b, k₁, k₂, k))).re) := by
        refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : K))]
        simp only [fullLossGrad, ↓reduceIte, mul_zero, Complex.zero_re, add_zero, zero_add]
    _ = ∑ p : ParamIndex, ∑ k₁ : K, ∑ k₂ : K, ∑ k : K,
          (v (.inr (p, k₁, k₂, k)) * fullLossGrad r (.inr (p, k₁, k₂, k))).re := by
        rw [ParamIndex.sum_univ]
        simp only [fullLossGrad, mul_zero, Complex.zero_re, Finset.sum_const_zero, add_zero,
          ite_self]
        simp_rw [Finset.sum_add_distrib]

private theorem spectralLossOfMap_re_shift {K : Type*} [AddCommGroup K] [Fintype K]
    [DecidableEq K] (r v : MPIndex K → ℂ) (t : ℝ) :
    (spectralLossOfMap (fun idx => r idx + (t : ℂ) * v idx)).re =
      (spectralLossOfMap r).re + (∑ idx : MPIndex K, (v idx * fullLossGrad r idx).re) * t +
        ((Fintype.card K : ℝ)⁻¹ * ∑ k ∈ Finset.univ.erase (0 : K),
          ((∑ k₁ : K, ∑ k₂ : K, ‖v (.inl (k₁, k₂, k))‖ ^ 2) +
            (1 / 4 : ℝ) * ‖∑ k' : K, (v (.inr (.a, k', -k', k)) + v (.inr (.b, k', -k', k)))‖ ^ 2 +
            (1 / 4 : ℝ) * ∑ m ∈ Finset.univ.erase (0 : K),
              (‖∑ k' : K, v (.inr (.a, k', m - k', k))‖ ^ 2 +
                ‖∑ k' : K, v (.inr (.b, k', m - k', k))‖ ^ 2))) * (t * t) := by
  have hAt_shift : ∀ k : K,
      (spectralLossAtOfMap (fun idx => r idx + (t : ℂ) * v idx) k).re =
        (spectralLossAtOfMap r k).re +
          ((-2 * (v (.inl (k, k, k))).re +
              ∑ k₁ : K, ∑ k₂ : K,
                (v (.inl (k₁, k₂, k)) * (2 * star (r (.inl (k₁, k₂, k))))).re) +
            ((1 / 4 : ℝ) * ((∑ k' : K, (v (.inr (.a, k', -k', k)) + v (.inr (.b, k', -k', k)))) *
                (2 * star (∑ k' : K, (r (.inr (.a, k', -k', k)) +
                  r (.inr (.b, k', -k', k)))))).re +
              (1 / 4 : ℝ) * ∑ m ∈ Finset.univ.erase (0 : K),
                (((∑ k' : K, v (.inr (.a, k', m - k', k))) *
                  (2 * star (∑ k' : K, r (.inr (.a, k', m - k', k))))).re +
                ((∑ k' : K, v (.inr (.b, k', m - k', k))) *
                  (2 * star (∑ k' : K, r (.inr (.b, k', m - k', k))))).re))) * t +
          ((∑ k₁ : K, ∑ k₂ : K, ‖v (.inl (k₁, k₂, k))‖ ^ 2) +
            (1 / 4 : ℝ) * ‖∑ k' : K, (v (.inr (.a, k', -k', k)) + v (.inr (.b, k', -k', k)))‖ ^ 2 +
            (1 / 4 : ℝ) * ∑ m ∈ Finset.univ.erase (0 : K),
              (‖∑ k' : K, v (.inr (.a, k', m - k', k))‖ ^ 2 +
                ‖∑ k' : K, v (.inr (.b, k', m - k', k))‖ ^ 2)) * (t * t) := fun k => by
    simp only [spectralLossAtOfMap_def, Complex.add_re, Complex.re_sum]
    have hre1 : ∀ w : ℂ, (-2 * w).re = -2 * w.re := fun w => by simp [Complex.mul_re]
    have hre_quarter : ∀ x : ℝ, ((1 / 4 : ℂ) * (x : ℂ)).re = (1 / 4 : ℝ) * x := fun x => by
      rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hre_q : ∀ x : ℝ, ((1 / 4 : ℂ) * (x : ℂ) ^ 2).re = (1 / 4 : ℝ) * x ^ 2 := fun x => by
      rw [← Complex.ofReal_pow, hre_quarter]
    have hnorm : ∀ w : ℂ, ((‖w‖ : ℂ) ^ 2).re = ‖w‖ ^ 2 := fun w => by norm_cast
    have hsum_q : ∀ g₁ g₂ : K → ℝ,
        ((1 / 4 : ℂ) * ∑ m ∈ Finset.univ.erase (0 : K),
          ((g₁ m : ℂ) ^ 2 + (g₂ m : ℂ) ^ 2)).re =
        (1 / 4 : ℝ) * ∑ m ∈ Finset.univ.erase (0 : K), (g₁ m ^ 2 + g₂ m ^ 2) := fun g₁ g₂ => by
      have hcast : ∑ m ∈ Finset.univ.erase (0 : K), ((g₁ m : ℂ) ^ 2 + (g₂ m : ℂ) ^ 2) =
          ((∑ m ∈ Finset.univ.erase (0 : K), (g₁ m ^ 2 + g₂ m ^ 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun m _ => by push_cast; rfl
      rw [hcast, hre_quarter]
    simp only [hre1, hnorm, Complex.add_re, hre_q]
    rw [hsum_q, hsum_q]
    have hlin_diag : -2 * ((r (.inl (k, k, k))).re + ((t : ℂ) * v (.inl (k, k, k))).re) =
        -2 * (r (.inl (k, k, k))).re + (-2 * (v (.inl (k, k, k))).re) * t := by
      simp [Complex.mul_re]; ring
    have hc_shift : ∀ k₁ k₂ : K,
        ‖r (.inl (k₁, k₂, k)) + (t : ℂ) * v (.inl (k₁, k₂, k))‖ ^ 2 =
          ‖r (.inl (k₁, k₂, k))‖ ^ 2 +
            (v (.inl (k₁, k₂, k)) * (2 * star (r (.inl (k₁, k₂, k))))).re * t +
            ‖v (.inl (k₁, k₂, k))‖ ^ 2 * (t * t) := fun k₁ k₂ =>
      norm_sq_shift_real (r (.inl (k₁, k₂, k))) (v (.inl (k₁, k₂, k))) t
    have hn_eq : (∑ k' : K, (r (.inr (.a, k', -k', k)) + (t : ℂ) * v (.inr (.a, k', -k', k)) +
          (r (.inr (.b, k', -k', k)) + (t : ℂ) * v (.inr (.b, k', -k', k))))) =
        (∑ k' : K, (r (.inr (.a, k', -k', k)) + r (.inr (.b, k', -k', k)))) +
          (t : ℂ) * ∑ k' : K, (v (.inr (.a, k', -k', k)) + v (.inr (.b, k', -k', k))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hstar_eq : ∀ p m,
        (∑ k' : K, (r (.inr (p, k', m - k', k)) + (t : ℂ) * v (.inr (p, k', m - k', k)))) =
        (∑ k' : K, r (.inr (p, k', m - k', k))) +
          (t : ℂ) * ∑ k' : K, v (.inr (p, k', m - k', k)) := fun p m => by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [hlin_diag, hn_eq, norm_sq_shift_real]
    simp_rw [hc_shift, hstar_eq, norm_sq_shift_real, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  have hsum_mp : ∑ idx : MPIndex K, (v idx * fullLossGrad r idx).re =
      (∑ k₁ : K, ∑ k₂ : K, ∑ k : K, (v (.inl (k₁, k₂, k)) * fullLossGrad r (.inl (k₁, k₂, k))).re) +
        (∑ p : ParamIndex, ∑ k₁ : K, ∑ k₂ : K, ∑ k : K,
          (v (.inr (p, k₁, k₂, k)) * fullLossGrad r (.inr (p, k₁, k₂, k))).re) := by
    rw [Fintype.sum_sum_type]; congr 1
    · rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Fintype.sum_prod_type]
    · rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Fintype.sum_prod_type]
  rw [hsum_mp, ← sum_cross_fullLossGrad, ← sum_self_fullLossGrad, ← mul_add,
    ← Finset.sum_add_distrib]
  rw [spectralLossOfMap_def, spectralLossOfMap_def, Complex.add_re, Complex.add_re,
    Complex.mul_re, Complex.mul_re,
    show ((Fintype.card K : ℂ)⁻¹).re = (Fintype.card K : ℝ)⁻¹ by simp,
    show ((Fintype.card K : ℂ)⁻¹).im = 0 by simp, zero_mul, sub_zero, Complex.re_sum,
    Complex.re_sum]
  rw [Finset.sum_congr rfl fun k _ => hAt_shift k, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul]
  ring

/-- Exact real directional derivative of the full `spectralLossOfMap` along `v` at `r`, pairing
`v` with the Wirtinger gradient `fullLossGrad r`. -/
theorem hasDerivAt_spectralLossOfMap_re {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (r v : MPIndex K → ℂ) :
    HasDerivAt (fun t : ℝ => (spectralLossOfMap (fun idx => r idx + (t : ℂ) * v idx)).re)
      (∑ idx : MPIndex K, (v idx * fullLossGrad r idx).re) 0 := by
  let qcoeff : ℝ := (Fintype.card K : ℝ)⁻¹ * ∑ k ∈ Finset.univ.erase (0 : K),
    ((∑ k₁ : K, ∑ k₂ : K, ‖v (.inl (k₁, k₂, k))‖ ^ 2) +
      (1 / 4 : ℝ) * ‖∑ k' : K, (v (.inr (.a, k', -k', k)) + v (.inr (.b, k', -k', k)))‖ ^ 2 +
      (1 / 4 : ℝ) * ∑ m ∈ Finset.univ.erase (0 : K),
        (‖∑ k' : K, v (.inr (.a, k', m - k', k))‖ ^ 2 +
          ‖∑ k' : K, v (.inr (.b, k', m - k', k))‖ ^ 2))
  have hfun : (fun t : ℝ => (spectralLossOfMap (fun idx => r idx + (t : ℂ) * v idx)).re) =
      fun t : ℝ => (spectralLossOfMap r).re +
        (∑ idx : MPIndex K, (v idx * fullLossGrad r idx).re) * t + qcoeff * (t * t) :=
    funext fun t => spectralLossOfMap_re_shift r v t
  rw [hfun]
  have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul
    (∑ idx : MPIndex K, (v idx * fullLossGrad r idx).re)).const_add (spectralLossOfMap r).re
  have h2 := ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).const_mul qcoeff
  convert h1.add h2 using 1 <;> [rfl; simp]

/-- Real coordinate derivative of `spectralLossOfMap` at coordinate `idx` along `v : ℂ`. -/
theorem hasDerivAt_spectralLossOfMap_coord_re {K : Type*} [AddCommGroup K] [Fintype K]
    [DecidableEq K] (r : MPIndex K → ℂ) (idx : MPIndex K) (v : ℂ) :
    HasDerivAt
      (fun t : ℝ => (spectralLossOfMap (Function.update r idx (r idx + (t : ℂ) * v))).re)
      ((v * fullLossGrad r idx).re) 0 := by
  let vmap : MPIndex K → ℂ := fun idx' => if idx' = idx then v else 0
  have heq : (fun t : ℝ =>
      (spectralLossOfMap (Function.update r idx (r idx + (t : ℂ) * v))).re) =
      fun t : ℝ => (spectralLossOfMap (fun idx' => r idx' + (t : ℂ) * vmap idx')).re := by
    funext t; congr 2; funext idx'; by_cases h : idx' = idx <;> simp [vmap, h]
  have hsum : (∑ idx' : MPIndex K, (vmap idx' * fullLossGrad r idx').re) =
      (v * fullLossGrad r idx).re := by
    rw [Finset.sum_eq_single idx _ (fun h => False.elim (h (Finset.mem_univ idx)))]
    · simp [vmap]
    · intro idx' _ hne; simp [vmap, hne]
  rw [heq, ← hsum]; exact hasDerivAt_spectralLossOfMap_re r vmap

/-- The real and imaginary coordinate derivatives of `Re(spectralLossOfMap r)` at `idx` equal
the real and imaginary parts of `fullLossConjGrad r idx`. -/
theorem hasDerivAt_spectralLossOfMap_coord_re_parts {K : Type*} [AddCommGroup K] [Fintype K]
    [DecidableEq K] (r : MPIndex K → ℂ) (idx : MPIndex K) :
    HasDerivAt
        (fun t : ℝ => (spectralLossOfMap (Function.update r idx (r idx + t))).re)
        (fullLossConjGrad r idx).re 0 ∧
      HasDerivAt
        (fun t : ℝ => (spectralLossOfMap (Function.update r idx (r idx + t * Complex.I))).re)
        (fullLossConjGrad r idx).im 0 := by
  have hre : ((1 : ℂ) * fullLossGrad r idx).re = (fullLossConjGrad r idx).re := by
    rw [one_mul, fullLossConjGrad_apply, Complex.star_def, Complex.conj_re]
  have him : (Complex.I * fullLossGrad r idx).re = (fullLossConjGrad r idx).im := by
    rw [fullLossConjGrad_apply, Complex.star_def, Complex.conj_im, Complex.mul_re,
      Complex.I_re, Complex.I_im]; ring
  refine ⟨?_, ?_⟩
  · have h := hasDerivAt_spectralLossOfMap_coord_re r idx 1
    rw [hre] at h; simpa only [mul_one] using h
  · have h := hasDerivAt_spectralLossOfMap_coord_re r idx Complex.I
    rwa [him] at h

/-- Along the full MP gradient flow $\dot{\mathbf{r}} = -J J^* \overline{\nabla_{\mathbf{r}}
\ell}$ for any Jacobian $J : \mathbb{C}^{(4|K|^3) \times W}$, the real full spectral loss
has non-positive directional derivative $-\|\dot{\mathcal{W}}\|_2^2 \le 0$. -/
theorem hasDerivAt_spectralLossOfMap_mpPotentialFlow_nonpos {K W : Type*} [AddCommGroup K]
    [Fintype K] [DecidableEq K] [Fintype W] (J : Matrix (MPIndex K) W ℂ) (z : WeightSpace K) :
    let r : MPIndex K → ℂ := evalMP z
    let v : MPIndex K → ℂ := mpPotentialFlow J (fullLossConjGrad r)
    HasDerivAt (fun t : ℝ => (spectralLossOfMap (fun idx => r idx + (t : ℂ) * v idx)).re)
      (-(∑ idx : MPIndex K, star (-fullLossConjGrad r idx) * v idx).re) 0 ∧
      (-(∑ idx : MPIndex K, star (-fullLossConjGrad r idx) * v idx).re) ≤ 0 := by
  intro r v
  have heq : (∑ idx : MPIndex K, (v idx * fullLossGrad r idx).re) =
      -(∑ idx : MPIndex K, star (-fullLossConjGrad r idx) * v idx).re := by
    rw [Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [show fullLossGrad r idx = star (fullLossConjGrad r idx) by
      rw [fullLossConjGrad_apply, star_star]]
    simp [mul_comm]
  have hnonneg := mp_dynamics_inner_nonneg J (fullLossConjGrad r)
  exact ⟨heq ▸ hasDerivAt_spectralLossOfMap_re r v, by linarith⟩

/-- Concrete Lemma 6 directional descent of the full spectral loss along the full spatial-weight
chain-rule flow $J = \frac{\partial \mathbf{r}}{\partial \mathbf{z}}
\frac{\partial \mathbf{z}}{\partial \mathcal{W}}$. -/
theorem hasDerivAt_spectralLossOfMap_spatialFlow_nonpos {G K : Type*} [AddCommGroup G]
    [Fintype G] [AddCommGroup K] [Fintype K] [DecidableEq K] {q : ℕ}
    (φ : K ≃+ AddChar G ℂ) (W : SpatialWeight G q) :
    let r : MPIndex K → ℂ := evalMP (WeightSpace.ofRaw (spatialToFourier φ W))
    let v : MPIndex K → ℂ := mpPotentialFlow (fullMPWeightJacobian φ W) (fullLossConjGrad r)
    HasDerivAt (fun t : ℝ => (spectralLossOfMap (fun idx => r idx + (t : ℂ) * v idx)).re)
      (-(∑ idx : MPIndex K, star (-fullLossConjGrad r idx) * v idx).re) 0 ∧
      (-(∑ idx : MPIndex K, star (-fullLossConjGrad r idx) * v idx).re) ≤ 0 :=
  hasDerivAt_spectralLossOfMap_mpPotentialFlow_nonpos (fullMPWeightJacobian φ W)
    (WeightSpace.ofRaw (spatialToFourier φ W))

/-! ### Modified Spectral Loss Map and Cross-Potential Gram Matrix (Theorem 6 Support) -/

/-- Concrete Jacobian matrix $J_{\mathrm{cross}}(\mathbf{z}) \in
\mathbb{C}^{K^3 \times (3 \times K \times q)}$ of the cross sum-potential map. -/
def spCrossJacobian {K : Type*} [DecidableEq K] {q : ℕ} (z : RawWeight K q) :
    Matrix (K × K × K) (ParamIndex × K × Fin q) ℂ :=
  fun idx w => spCrossPartialDeriv z idx.1 idx.2.1 idx.2.2 w.1 w.2.1 w.2.2
@[simp] theorem spCrossJacobian_apply {K : Type*} [DecidableEq K] {q : ℕ} (z : RawWeight K q)
    (idx : K × K × K) (w : ParamIndex × K × Fin q) :
    spCrossJacobian z idx w =
      spCrossPartialDeriv z idx.1 idx.2.1 idx.2.2 w.1 w.2.1 w.2.2 := by rfl

/-- Jacobian Gram matrix entry $h_{idx, idx'}(\mathbf{z})$ of $H = J J^*$. -/
def spCrossGramEntry {K : Type*} [Fintype K] [DecidableEq K] {q : ℕ}
    (z : RawWeight K q) (idx idx' : K × K × K) : ℂ :=
  ∑ p : ParamIndex, ∑ m : K, ∑ j : Fin q,
    spCrossPartialDeriv z idx.1 idx.2.1 idx.2.2 p m j *
      star (spCrossPartialDeriv z idx'.1 idx'.2.1 idx'.2.2 p m j)
theorem spCrossGramEntry_def {K : Type*} [Fintype K] [DecidableEq K] {q : ℕ}
    (z : RawWeight K q) (idx idx' : K × K × K) :
    spCrossGramEntry z idx idx' = ∑ p : ParamIndex, ∑ m : K, ∑ j : Fin q,
      spCrossPartialDeriv z idx.1 idx.2.1 idx.2.2 p m j *
        star (spCrossPartialDeriv z idx'.1 idx'.2.1 idx'.2.2 p m j) := by rfl

/-- The $(idx, idx')$ entry of $J(\mathbf{z}) J(\mathbf{z})^*$ equals
`spCrossGramEntry z idx idx'`. -/
theorem spCrossJacobian_mul_conjTranspose {K : Type*} [Fintype K] [DecidableEq K] {q : ℕ}
    (z : RawWeight K q) (idx idx' : K × K × K) :
    (spCrossJacobian z * (spCrossJacobian z).conjTranspose) idx idx' =
      spCrossGramEntry z idx idx' := by
  rw [Matrix.mul_apply, spCrossGramEntry_def, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => by rw [Fintype.sum_prod_type]; rfl

/-- Closed-form expansion of $h_{(k_1, k_2, k_3), (k_1', k_2', k_3')}(\mathbf{z})$. -/
theorem spCrossGramEntry_eq {K : Type*} [Fintype K] [DecidableEq K] {q : ℕ}
    (z : RawWeight K q) (k₁ k₂ k₃ k₁' k₂' k₃' : K) :
    spCrossGramEntry z (k₁, k₂, k₃) (k₁', k₂', k₃') =
      (if k₁ = k₁' then
        ∑ j : Fin q, z .b k₂ j * star (z .b k₂' j) * (z .c k₃ j * star (z .c k₃' j)) else 0) +
      (if k₂ = k₂' then
        ∑ j : Fin q, z .a k₁ j * star (z .a k₁' j) * (z .c k₃ j * star (z .c k₃' j)) else 0) +
      (if k₃ = k₃' then
        ∑ j : Fin q, z .a k₁ j * star (z .a k₁' j) * (z .b k₂ j * star (z .b k₂' j)) else 0) := by
  have hbank (u u' v v' : Fin q → ℂ) (a a' : K) :
      (∑ m : K, ∑ j : Fin q, (if m = a then u j * v j else 0) *
        star (if m = a' then u' j * v' j else 0)) =
      if a = a' then ∑ j : Fin q, u j * star (u' j) * (v j * star (v' j)) else 0 := by
    rw [Finset.sum_eq_single a]
    · by_cases h : a = a'
      · subst h; simp only [ite_true, star_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      · simp [h]
    · intro m _ hm; simp [hm]
    · intro h; exact False.elim (h (Finset.mem_univ a))
  rw [spCrossGramEntry_def, ParamIndex.sum_univ]
  simp only [spCrossPartialDeriv_a, spCrossPartialDeriv_b, spCrossPartialDeriv_c, hbank]

/-- Per-frequency modified spectral loss
$\tilde{\ell}_k(\mathbf{z}) := -2 r_{kkk}(\mathbf{z}) + \sum_{k_1, k_2} |r_{k_1 k_2 k}|^2$. -/
noncomputable def modifiedSpectralLossAt {K : Type*} [Fintype K]
    (z : WeightSpace K) (k : K) : ℂ :=
  -2 * spCross k k k z + ∑ k₁ : K, ∑ k₂ : K, (‖spCross k₁ k₂ k z‖ : ℂ) ^ 2
theorem modifiedSpectralLossAt_def {K : Type*} [Fintype K] (z : WeightSpace K) (k : K) :
    modifiedSpectralLossAt z k =
      -2 * spCross k k k z + ∑ k₁ : K, ∑ k₂ : K, (‖spCross k₁ k₂ k z‖ : ℂ) ^ 2 := by rfl

/-- Total modified spectral loss $\tilde{\ell}(\mathbf{z}) :=
\sum_k \tilde{\ell}_k(\mathbf{z})$. -/
noncomputable def modifiedSpectralLoss {K : Type*} [Fintype K] (z : WeightSpace K) : ℂ :=
  ∑ k : K, modifiedSpectralLossAt z k
theorem modifiedSpectralLoss_def {K : Type*} [Fintype K] (z : WeightSpace K) :
    modifiedSpectralLoss z = ∑ k : K, modifiedSpectralLossAt z k := by rfl

/-- Formal Wirtinger partial derivative $\frac{\partial \tilde{\ell}}{\partial r_{k_1 k_2 k}} =
-2 \mathbb{I}(k_1 = k_2 = k) + 2 \overline{r_{k_1 k_2 k}}$. -/
def modifiedLossGrad {K : Type*} [DecidableEq K] (r : K × K × K → ℂ) (idx : K × K × K) : ℂ :=
  -2 * (if idx.1 = idx.2.1 ∧ idx.2.1 = idx.2.2 then 1 else 0) + 2 * star (r idx)
@[simp] theorem modifiedLossGrad_apply {K : Type*} [DecidableEq K]
    (r : K × K × K → ℂ) (idx : K × K × K) :
    modifiedLossGrad r idx =
      -2 * (if idx.1 = idx.2.1 ∧ idx.2.1 = idx.2.2 then 1 else 0) + 2 * star (r idx) := by rfl

/-- Complex-conjugate gradient $\overline{\nabla_{\mathbf{r}} \tilde{\ell}}$ driving
$\dot{\mathbf{r}} = -J J^* \overline{\nabla_{\mathbf{r}} \tilde{\ell}}$. -/
def modifiedLossConjGrad {K : Type*} [DecidableEq K] (r : K × K × K → ℂ) (idx : K × K × K) : ℂ :=
  star (modifiedLossGrad r idx)
@[simp] theorem modifiedLossConjGrad_apply {K : Type*} [DecidableEq K]
    (r : K × K × K → ℂ) (k₁ k₂ k : K) :
    modifiedLossConjGrad r (k₁, k₂, k) =
      -2 * (if k₁ = k₂ ∧ k₂ = k then 1 else 0) + 2 * r (k₁, k₂, k) := by
  change star (modifiedLossGrad r (k₁, k₂, k)) = _; by_cases h : k₁ = k₂ ∧ k₂ = k <;> simp [h]

/-- Concrete chain-rule sum-potential dynamics instantiated on `spCrossJacobian z`. -/
theorem spCross_mpPotentialFlow_eq {K : Type*} [Fintype K] [DecidableEq K] {q : ℕ}
    (z : RawWeight K q) (g_r : K × K × K → ℂ) (idx : K × K × K) :
    mpPotentialFlow (spCrossJacobian z) g_r idx =
      -∑ idx' : K × K × K, spCrossGramEntry z idx idx' * g_r idx' := by
  rw [congr_fun (mp_dynamics_eq (spCrossJacobian z) g_r) idx]
  simp only [Pi.neg_apply, Matrix.mulVec, dotProduct]
  congr 1; exact Finset.sum_congr rfl fun idx' _ => by rw [spCrossJacobian_mul_conjTranspose]

/-- Non-negative inner product alignment for the concrete sum-potential velocity driven by
`modifiedLossConjGrad`. -/
theorem spCross_mpPotentialFlow_inner_nonneg {K : Type*} [Fintype K] [DecidableEq K] {q : ℕ}
    (z : RawWeight K q) :
    let g_r := modifiedLossConjGrad
      (fun idx => spCross idx.1 idx.2.1 idx.2.2 (WeightSpace.ofRaw z))
    0 ≤ (∑ idx : K × K × K, star (-g_r idx) * mpPotentialFlow (spCrossJacobian z) g_r idx).re :=
  mp_dynamics_inner_nonneg (spCrossJacobian z) _

/-- Modified spectral loss $\tilde{\ell}(\mathbf{r}) := \sum_k (-2 r_{kkk} +
\sum_{k_1, k_2} |r_{k_1 k_2 k}|^2)$ viewed directly as a function of the triple-potential array
$\mathbf{r} : K^3 \to \mathbb{C}$. -/
noncomputable def modifiedSpectralLossOfMap {K : Type*} [Fintype K] (r : K × K × K → ℂ) : ℂ :=
  ∑ k : K, (-2 * r (k, k, k) + ∑ k₁ : K, ∑ k₂ : K, (‖r (k₁, k₂, k)‖ : ℂ) ^ 2)
theorem modifiedSpectralLossOfMap_def {K : Type*} [Fintype K] (r : K × K × K → ℂ) :
    modifiedSpectralLossOfMap r =
      ∑ k : K, (-2 * r (k, k, k) + ∑ k₁ : K, ∑ k₂ : K, (‖r (k₁, k₂, k)‖ : ℂ) ^ 2) := by rfl

theorem modifiedSpectralLoss_eq_ofMap {K : Type*} [Fintype K] (z : WeightSpace K) :
    modifiedSpectralLoss z =
      modifiedSpectralLossOfMap (fun idx => spCross idx.1 idx.2.1 idx.2.2 z) := by
  rw [modifiedSpectralLoss_def, modifiedSpectralLossOfMap_def]; simp_rw [modifiedSpectralLossAt_def]

/-- For any Hermitian weight $\mathbf{z}$, `modifiedSpectralLoss z` is real-valued. -/
theorem modifiedSpectralLoss_im_eq_zero {K : Type*} [AddCommGroup K] [Fintype K] (z : WeightSpace K)
    (hz : z.IsHermitian) : (modifiedSpectralLoss z).im = 0 := by
  have hconj : ∑ k : K, star (spCross k k k z) = ∑ k : K, spCross k k k z := by
    calc ∑ k : K, star (spCross k k k z)
        = ∑ k : K, spCross (-k) (-k) (-k) z :=
          Finset.sum_congr rfl fun k _ => (spCross_neg_of_isHermitian k k k hz).symm
      _ = ∑ k : K, spCross k k k z := Equiv.sum_comp (Equiv.neg K) (fun k => spCross k k k z)
  have him_sum : (∑ k : K, spCross k k k z).im = 0 := by
    have him := congr_arg Complex.im hconj
    rw [Complex.im_sum, Complex.im_sum] at him
    have hneg : (∑ k : K, (star (spCross k k k z)).im) = -∑ k : K, (spCross k k k z).im := by
      simp_rw [Complex.star_def, Complex.conj_im, Finset.sum_neg_distrib]
    rw [hneg] at him; rw [Complex.im_sum]; linarith
  rw [modifiedSpectralLoss_def]; simp_rw [modifiedSpectralLossAt_def]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Complex.add_im]
  have h1 : (-2 * ∑ k : K, spCross k k k z).im = 0 := by simp [Complex.mul_im, him_sum]
  have h2 : (∑ k : K, ∑ k₁ : K, ∑ k₂ : K, (‖spCross k₁ k₂ k z‖ : ℂ) ^ 2).im = 0 := by
    rw [Complex.im_sum]; refine Finset.sum_eq_zero fun _ _ => ?_
    rw [Complex.im_sum]; refine Finset.sum_eq_zero fun _ _ => ?_
    rw [Complex.im_sum]; exact Finset.sum_eq_zero fun _ _ => by norm_cast
  rw [h1, h2, add_zero]

private theorem modifiedSpectralLossOfMap_re_eq {K : Type*} [Fintype K] [DecidableEq K]
    (r : K × K × K → ℂ) :
    (modifiedSpectralLossOfMap r).re = ∑ idx : K × K × K,
      (-2 * (if idx.1 = idx.2.1 ∧ idx.2.1 = idx.2.2 then (r idx).re else 0) + ‖r idx‖ ^ 2) := by
  have hlin : (∑ k : K, -2 * (r (k, k, k)).re) = ∑ idx : K × K × K,
      -2 * (if idx.1 = idx.2.1 ∧ idx.2.1 = idx.2.2 then (r idx).re else 0) := by
    rw [Fintype.sum_prod_type]; symm; refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Fintype.sum_prod_type,
      Finset.sum_eq_single k₁ _ (fun h => False.elim (h (Finset.mem_univ _)))]
    · rw [Finset.sum_eq_single k₁ _ (fun h => False.elim (h (Finset.mem_univ _)))]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
    · intro k₂ _ hk₂; exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hk₂]
  have hsq : (∑ k : K, ∑ k₁ : K, ∑ k₂ : K, ‖r (k₁, k₂, k)‖ ^ 2) =
      ∑ idx : K × K × K, ‖r idx‖ ^ 2 := by
    calc (∑ k : K, ∑ k₁ : K, ∑ k₂ : K, ‖r (k₁, k₂, k)‖ ^ 2)
        = ∑ k₁ : K, ∑ k : K, ∑ k₂ : K, ‖r (k₁, k₂, k)‖ ^ 2 := Finset.sum_comm
      _ = ∑ k₁ : K, ∑ k₂ : K, ∑ k : K, ‖r (k₁, k₂, k)‖ ^ 2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ idx : K × K × K, ‖r idx‖ ^ 2 := by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun k₁ _ =>
            (Fintype.sum_prod_type fun p : K × K => ‖r (k₁, p)‖ ^ 2).symm
  rw [modifiedSpectralLossOfMap_def, Complex.re_sum]
  simp_rw [Complex.add_re]
  rw [Finset.sum_add_distrib]
  have h1 : (∑ k : K, (-2 * r (k, k, k)).re) = ∑ k : K, -2 * (r (k, k, k)).re :=
    Finset.sum_congr rfl fun _ _ => by simp [Complex.mul_re]
  have h2 : (∑ k : K, (∑ k₁ : K, ∑ k₂ : K, (‖r (k₁, k₂, k)‖ : ℂ) ^ 2).re) =
      ∑ k : K, ∑ k₁ : K, ∑ k₂ : K, ‖r (k₁, k₂, k)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.re_sum]; refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Complex.re_sum]; exact Finset.sum_congr rfl fun k₂ _ => by norm_cast
  rw [h1, h2, hlin, hsq, ← Finset.sum_add_distrib]

private theorem modifiedSpectralLossOfMap_re_shift {K : Type*} [Fintype K] [DecidableEq K]
    (r v : K × K × K → ℂ) (t : ℝ) :
    (modifiedSpectralLossOfMap (fun idx => r idx + (t : ℂ) * v idx)).re =
      (modifiedSpectralLossOfMap r).re +
        (∑ idx : K × K × K, (v idx * modifiedLossGrad r idx).re) * t +
        (∑ idx : K × K × K, ‖v idx‖ ^ 2) * (t * t) := by
  rw [modifiedSpectralLossOfMap_re_eq, modifiedSpectralLossOfMap_re_eq, Finset.sum_mul,
    Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun idx _ => ?_
  have hnr : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hgrad : (v idx * modifiedLossGrad r idx).re =
      -2 * (if idx.1 = idx.2.1 ∧ idx.2.1 = idx.2.2 then (v idx).re else 0) +
        2 * ((v idx).re * (r idx).re + (v idx).im * (r idx).im) := by
    rw [modifiedLossGrad_apply]; split_ifs <;> simp <;> ring
  rw [hnr, hnr, hnr, hgrad]; split_ifs <;> simp <;> ring

/-- Exact real directional derivative of `modifiedSpectralLossOfMap` along `v` at `r`, pairing
`v` with the formal gradient `modifiedLossGrad r`. -/
theorem hasDerivAt_modifiedSpectralLossOfMap_re {K : Type*} [Fintype K] [DecidableEq K]
    (r v : K × K × K → ℂ) :
    HasDerivAt (fun t : ℝ => (modifiedSpectralLossOfMap (fun idx => r idx + (t : ℂ) * v idx)).re)
      (∑ idx : K × K × K, (v idx * modifiedLossGrad r idx).re) 0 := by
  simp_rw [modifiedSpectralLossOfMap_re_shift]
  have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul
    (∑ idx : K × K × K, (v idx * modifiedLossGrad r idx).re)).const_add
    (modifiedSpectralLossOfMap r).re
  have h2 := ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).const_mul
    (∑ idx : K × K × K, ‖v idx‖ ^ 2)
  convert h1.add h2 using 1 <;> [rfl; simp]

/-- Real coordinate derivative of `modifiedSpectralLossOfMap` at coordinate `idx` along real
direction `v : ℂ`. -/
theorem hasDerivAt_modifiedSpectralLossOfMap_coord_re {K : Type*} [Fintype K] [DecidableEq K]
    (r : K × K × K → ℂ) (idx : K × K × K) (v : ℂ) :
    HasDerivAt
      (fun t : ℝ => (modifiedSpectralLossOfMap (Function.update r idx (r idx + (t : ℂ) * v))).re)
      ((v * modifiedLossGrad r idx).re) 0 := by
  let vmap : K × K × K → ℂ := fun idx' => if idx' = idx then v else 0
  have heq : (fun t : ℝ =>
      (modifiedSpectralLossOfMap (Function.update r idx (r idx + (t : ℂ) * v))).re) =
      fun t : ℝ => (modifiedSpectralLossOfMap (fun idx' => r idx' + (t : ℂ) * vmap idx')).re := by
    funext t; congr 2; funext idx'
    by_cases h : idx' = idx <;> simp [vmap, h]
  have hsum : (∑ idx' : K × K × K, (vmap idx' * modifiedLossGrad r idx').re) =
      (v * modifiedLossGrad r idx).re := by
    rw [Finset.sum_eq_single idx _ (fun h => False.elim (h (Finset.mem_univ idx)))]
    · simp [vmap]
    · intro idx' _ hne; simp [vmap, hne]
  rw [heq, ← hsum]; exact hasDerivAt_modifiedSpectralLossOfMap_re r vmap

/-- The real and imaginary coordinate derivatives of `Re(modifiedSpectralLossOfMap r)` at `idx`
equal the real and imaginary parts of `modifiedLossConjGrad r idx`. -/
theorem hasDerivAt_modifiedSpectralLossOfMap_coord_re_parts {K : Type*} [Fintype K]
    [DecidableEq K] (r : K × K × K → ℂ) (idx : K × K × K) :
    HasDerivAt
        (fun t : ℝ => (modifiedSpectralLossOfMap (Function.update r idx (r idx + t))).re)
        (modifiedLossConjGrad r idx).re 0 ∧
      HasDerivAt
        (fun t : ℝ =>
          (modifiedSpectralLossOfMap (Function.update r idx (r idx + t * Complex.I))).re)
        (modifiedLossConjGrad r idx).im 0 := by
  have hre : ((1 : ℂ) * modifiedLossGrad r idx).re = (modifiedLossConjGrad r idx).re := by
    rw [one_mul, modifiedLossConjGrad, Complex.star_def, Complex.conj_re]
  have him : (Complex.I * modifiedLossGrad r idx).re = (modifiedLossConjGrad r idx).im := by
    rw [modifiedLossConjGrad, Complex.star_def, Complex.conj_im, Complex.mul_re,
      Complex.I_re, Complex.I_im]; ring
  refine ⟨?_, ?_⟩
  · have h := hasDerivAt_modifiedSpectralLossOfMap_coord_re r idx 1
    rw [hre] at h; simpa only [mul_one] using h
  · have h := hasDerivAt_modifiedSpectralLossOfMap_coord_re r idx Complex.I
    rwa [him] at h

/-- Along the sum-potential flow $\dot{\mathbf{r}} = -J J^* \overline{\nabla_{\mathbf{r}}
\tilde{\ell}}$, the real modified spectral loss has non-positive directional derivative. -/
theorem hasDerivAt_modifiedSpectralLossOfMap_mpPotentialFlow_nonpos {K : Type*} [Fintype K]
    [DecidableEq K] {q : ℕ} (z : RawWeight K q) :
    let r : K × K × K → ℂ := fun idx => spCross idx.1 idx.2.1 idx.2.2 (WeightSpace.ofRaw z)
    let v : K × K × K → ℂ := mpPotentialFlow (spCrossJacobian z) (modifiedLossConjGrad r)
    HasDerivAt (fun t : ℝ => (modifiedSpectralLossOfMap (fun idx => r idx + (t : ℂ) * v idx)).re)
      (-(∑ idx : K × K × K, star (-modifiedLossConjGrad r idx) * v idx).re) 0 ∧
      (-(∑ idx : K × K × K, star (-modifiedLossConjGrad r idx) * v idx).re) ≤ 0 := by
  intro r v
  have heq : (∑ idx : K × K × K, (v idx * modifiedLossGrad r idx).re) =
      -(∑ idx : K × K × K, star (-modifiedLossConjGrad r idx) * v idx).re := by
    rw [Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [show modifiedLossGrad r idx = star (modifiedLossConjGrad r idx) by
      rw [modifiedLossConjGrad, star_star]]
    simp [mul_comm]
  exact ⟨heq ▸ hasDerivAt_modifiedSpectralLossOfMap_re r v,
    by linarith [spCross_mpPotentialFlow_inner_nonneg z]⟩

/-! ### Appendix E Ripple Effects: Decoupled Trajectory and Coupled Oscillatory Dynamics -/

/-- Decoupled diagonal MP trajectory $r_{kkk}(t) = 1 - e^{-t}$ (`proofs2.tex:573`). -/
noncomputable def decoupledDiagTraj (t : ℝ) : ℝ := 1 - Real.exp (-t)
@[simp] theorem decoupledDiagTraj_def (t : ℝ) : decoupledDiagTraj t = 1 - Real.exp (-t) := by rfl

/-- Exact ODE solution and limit of `decoupledDiagTraj`: $r_{kkk}(0) = 0$,
$\dot{r}_{kkk}(t) = 1 - r_{kkk}(t)$, and $\lim_{t \to \infty} r_{kkk}(t) = 1$. -/
theorem decoupledDiagTraj_ode :
    decoupledDiagTraj 0 = 0 ∧
      (∀ t : ℝ, HasDerivAt decoupledDiagTraj (1 - decoupledDiagTraj t) t) ∧
      Filter.Tendsto decoupledDiagTraj Filter.atTop (nhds 1) := by
  refine ⟨by simp, fun t => ?_, ?_⟩
  · convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t).neg.exp using 1
    · funext s; exact decoupledDiagTraj_def s
    · dsimp; rw [decoupledDiagTraj_def]; ring
  · rw [show decoupledDiagTraj = fun x : ℝ => 1 - Real.exp (-x) from funext decoupledDiagTraj_def]
    simpa using tendsto_const_nhds.sub
      (Real.tendsto_exp_comp_nhds_zero.mpr Filter.tendsto_neg_atTop_atBot)

/-- Coupled symmetric 1D vector field $(\dot{r}, \dot{\kappa}) = (-\kappa r, (2\alpha - 1)r - c_0)$
modeling pre-stabilization ripples of $(r, \kappa)$ (`proofs2.tex:574-576`). -/
def rippleFlow (α c₀ : ℝ) (state : ℝ × ℝ) : ℝ × ℝ :=
  (-state.2 * state.1, (2 * α - 1) * state.1 - c₀)
@[simp] theorem rippleFlow_def (α c₀ : ℝ) (state : ℝ × ℝ) :
    rippleFlow α c₀ state = (-state.2 * state.1, (2 * α - 1) * state.1 - c₀) := by rfl

/-- Reduction of the symmetric 1D gradient system with $r_{kkk} = r_0 - r$ and $r_{k_1 k_2 k} = r$
to `rippleFlow` (`proofs2.tex:575`). -/
theorem rippleFlow_symmetric_reduction (α c₀ r₀ r κ : ℝ) :
    (κ * ((r₀ - r) - r₀), α * (r₀ - (r₀ - r)) - (1 - α) * r - c₀) = rippleFlow α c₀ (r, κ) := by
  ext <;> simp; ring

/-- Equilibrium point $(r^*, \kappa^*) = (c_0 / (2\alpha - 1), 0)$ of `rippleFlow`. -/
noncomputable def rippleEquilibrium (α c₀ : ℝ) : ℝ × ℝ := (c₀ / (2 * α - 1), 0)
@[simp] theorem rippleEquilibrium_def (α c₀ : ℝ) :
    rippleEquilibrium α c₀ = (c₀ / (2 * α - 1), 0) := by rfl

/-- Unique equilibrium of `rippleFlow α c₀` when $2\alpha \neq 1$ and $c_0 \neq 0$. -/
theorem rippleFlow_eq_zero_iff {α c₀ : ℝ} (hα : 2 * α ≠ 1) (hc₀ : c₀ ≠ 0) (state : ℝ × ℝ) :
    rippleFlow α c₀ state = (0, 0) ↔ state = rippleEquilibrium α c₀ := by
  rcases state with ⟨r, κ⟩; have h2α : 2 * α - 1 ≠ 0 := sub_ne_zero.mpr hα
  rw [rippleFlow_def, rippleEquilibrium_def, Prod.mk.injEq, Prod.mk.injEq]
  refine ⟨fun ⟨hrκ, hr⟩ => ?_, ?_⟩
  · have hr_eq : r = c₀ / (2 * α - 1) := (eq_div_iff h2α).mpr (by linarith)
    refine ⟨hr_eq, ?_⟩
    rcases mul_eq_zero.mp hrκ with hneg | hzero
    · exact neg_eq_zero.mp hneg
    · exact False.elim ((hr_eq ▸ div_ne_zero hc₀ h2α) hzero)
  · rintro ⟨rfl, rfl⟩; exact ⟨by ring, by rw [mul_div_cancel₀ c₀ h2α, sub_self]⟩

/-- Linearized $2 \times 2$ Jacobian of `rippleFlow` at `rippleEquilibrium α c₀`. -/
noncomputable def rippleLinearizedJacobian (α c₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -(c₀ / (2 * α - 1)); 2 * α - 1, 0]
theorem rippleLinearizedJacobian_def (α c₀ : ℝ) :
    rippleLinearizedJacobian α c₀ = !![0, -(c₀ / (2 * α - 1)); 2 * α - 1, 0] := by rfl

/-- Second-order harmonic oscillator equation $\delta\ddot{r}(t) = -c_0 \delta r(t)$ induced by the
linearized `(δr, δκ)` dynamics around `rippleEquilibrium α c₀` (`proofs2.tex:577`). -/
theorem ripple_linearized_second_order_ode {α c₀ t : ℝ} (hα : 2 * α ≠ 1) (δr δκ : ℝ → ℝ)
    (hκ : HasDerivAt δκ ((2 * α - 1) * δr t) t) :
    HasDerivAt (fun s => -(c₀ / (2 * α - 1)) * δκ s) (-c₀ * δr t) t := by
  convert hκ.const_mul (-(c₀ / (2 * α - 1))) using 1
  calc -c₀ * δr t = -(c₀ / (2 * α - 1) * (2 * α - 1)) * δr t := by
        rw [div_mul_cancel₀ c₀ (sub_ne_zero.mpr hα)]
    _ = -(c₀ / (2 * α - 1)) * ((2 * α - 1) * δr t) := by ring

/-- Characteristic polynomial $X^2 + c_0$ of `rippleLinearizedJacobian α c₀` (`proofs2.tex:577`). -/
theorem rippleLinearizedJacobian_charpoly {α : ℝ} (hα : 2 * α ≠ 1) (c₀ : ℝ) :
    (rippleLinearizedJacobian α c₀).charpoly = Polynomial.X ^ 2 + Polynomial.C c₀ := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  have h00 : (rippleLinearizedJacobian α c₀).charmatrix 0 0 = Polynomial.X := by
    simp [rippleLinearizedJacobian_def]
  have h11 : (rippleLinearizedJacobian α c₀).charmatrix 1 1 = Polynomial.X := by
    simp [rippleLinearizedJacobian_def]
  have h01 : (rippleLinearizedJacobian α c₀).charmatrix 0 1 = Polynomial.C (c₀ / (2 * α - 1)) := by
    rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp [rippleLinearizedJacobian_def]
  have h10 : (rippleLinearizedJacobian α c₀).charmatrix 1 0 = -Polynomial.C (2 * α - 1) := by
    rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp [rippleLinearizedJacobian_def]
  rw [h00, h11, h01, h10, ← neg_mul_eq_mul_neg, sub_neg_eq_add, ← Polynomial.C_mul, ← sq,
    div_mul_cancel₀ c₀ (sub_ne_zero.mpr hα)]

/-- Purely imaginary roots $\pm i \sqrt{c_0}$ and absence of real roots of the linearized ripple
characteristic polynomial when $2\alpha \neq 1$ and $c_0 > 0$ (`proofs2.tex:577`). -/
theorem rippleLinearizedJacobian_complex_roots {α c₀ : ℝ} (hα : 2 * α ≠ 1) (hc₀ : 0 < c₀) :
    (∀ z : ℂ, Polynomial.aeval z (rippleLinearizedJacobian α c₀).charpoly = 0 ↔
        z = Complex.I * (Real.sqrt c₀ : ℂ) ∨ z = -(Complex.I * (Real.sqrt c₀ : ℂ))) ∧
      (∀ z : ℂ, Polynomial.aeval z (rippleLinearizedJacobian α c₀).charpoly = 0 → z.im ≠ 0) ∧
      (∀ x : ℝ, Polynomial.eval x (rippleLinearizedJacobian α c₀).charpoly ≠ 0) := by
  have hroots : ∀ z : ℂ, Polynomial.aeval z (rippleLinearizedJacobian α c₀).charpoly = 0 ↔
      z = Complex.I * (Real.sqrt c₀ : ℂ) ∨ z = -(Complex.I * (Real.sqrt c₀ : ℂ)) := fun z => by
    rw [rippleLinearizedJacobian_charpoly hα]
    simp only [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change z ^ 2 + (c₀ : ℂ) = 0 ↔ _
    let ω : ℂ := Complex.I * (Real.sqrt c₀ : ℂ)
    have hω : ω ^ 2 = -(c₀ : ℂ) := by
      calc ω ^ 2 = Complex.I ^ 2 * (Real.sqrt c₀ : ℂ) ^ 2 := by ring
        _ = -(c₀ : ℂ) := by
          rw [Complex.I_sq, neg_one_mul, ← Complex.ofReal_pow, Real.sq_sqrt hc₀.le]
    rw [show z ^ 2 + (c₀ : ℂ) = (z - ω) * (z + ω) by rw [← sub_neg_eq_add, ← hω]; ring,
      mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  refine ⟨hroots, fun z hz => ?_, fun x => ?_⟩
  · rcases (hroots z).mp hz with rfl | rfl <;> simp [(Real.sqrt_pos.mpr hc₀).ne']
  · rw [rippleLinearizedJacobian_charpoly hα]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    exact (by positivity : 0 < x ^ 2 + c₀).ne'

end Papers.arxiv_2410_01779
