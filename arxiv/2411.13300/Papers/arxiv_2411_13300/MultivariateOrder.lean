module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Michel, Jasper Nalbach, Pierre
   Mathonet, Naïm Zénaïdi, Christopher W. Brown, Erika Ábrahám, James H. Davenport, Matthew
   England, "On Projective Delineability", arXiv:2411.13300 (v1),
   https://arxiv.org/abs/2411.13300v1, DOI: https://doi.org/10.1109/SYNASC65383.2024.00015.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13300.ProjectiveRoots
public import TauCeti.RingTheory.MvPolynomial.OrderAt

import Mathlib.Data.Matrix.Block

/-!
# Multivariate Extensions and Order of Vanishing

This module formalizes Section 3.4 of Michel et al., *On Projective Delineability*
(`arXiv:2411.13300v1`): pointwise evaluation maps $E_{\mathbf{x}}$, multivariate extensions of
pull-backs, homogenizations, and projective transformations acting on the last variable,
flattening isomorphisms to `MvPolynomial`, ambient vanishing orders via `MvPolynomial.orderAt`,
well-definedness of projective order `projOrderAt`, and Proposition `prop:order`.

## Main declarations

- `Papers.arxiv_2411_13300.MvPoly`, `Papers.arxiv_2411_13300.PolyMv`,
  `Papers.arxiv_2411_13300.FormMv`: abbreviations for $\mathbb{R}[\mathbf{x}]$,
  $\mathbb{R}[\mathbf{x}; x_n]$, and $\mathbb{R}[\mathbf{x}; x_n, y]$ ($m = n - 1$).
- `Papers.arxiv_2411_13300.evalAt`, `Papers.arxiv_2411_13300.evalAtForm`: evaluation
  operators $E_{\mathbf{x}}$ on $\mathbb{R}[\mathbf{x}; x_n]$ and
  $\mathbb{R}[\mathbf{x}; x_n, y]$, with commutation laws (`evalAt_pullback`,
  `evalAtForm_homogenize`, `evalAtForm_rightComp`, `evalAt_actPoly`).
- `Papers.arxiv_2411_13300.liftMat`, `Papers.arxiv_2411_13300.liftGL`: lifting real
  $2 \times 2$ matrices and $\mathrm{GL}(2, \mathbb{R})$ to $\mathbb{R}[\mathbf{x}]$.
- `Papers.arxiv_2411_13300.liftPhi`, `Papers.arxiv_2411_13300.liftMuA`,
  `Papers.arxiv_2411_13300.liftPhiA`, `Papers.arxiv_2411_13300.liftIotaA`: extended
  geometric maps $\mathrm{id} \times \varphi$, $\mathrm{id} \times \mu_A$,
  $\mathrm{id} \times \varphi_A$, and $\mathrm{id} \times \iota_A$ on $\mathbb{R}^m \times X$.
- `Papers.arxiv_2411_13300.natDegree_eq_sInf_evalAt_le`: characterization of
  $\deg_{x_n}(P)$ via fiberwise evaluations $E_{\mathbf{x}}(P)$.
- `Papers.arxiv_2411_13300.flattenPoly`, `Papers.arxiv_2411_13300.flattenForm`: flattening
  polynomials and binary forms over $\mathbb{R}[\mathbf{x}]$ into multivariate polynomials.
- `Papers.arxiv_2411_13300.compLinear`, `Papers.arxiv_2411_13300.orderAt_compLinear_gl`,
  `Papers.arxiv_2411_13300.orderAt_compLinear_fin`,
  `Papers.arxiv_2411_13300.orderAt_flattenForm_smul`,
  `Papers.arxiv_2411_13300.projOrderAt`,
  `Papers.arxiv_2411_13300.orderAt_flattenPoly_eq_orderAt_homogenize`,
  `Papers.arxiv_2411_13300.orderAt_flattenPoly_eq_projOrderAt`: Proposition `prop:order`
  (items 1–3) and invariance of projective order under $\mathrm{GL}(2, \mathbb{R})$.

## Source correspondence

- `preliminaries.tex`, Section 3.4 (lines 128–195):
  `evalAt`, `evalAtForm`, `natDegree_eq_sInf_evalAt_le`, `liftPhi`, `liftMuA`, `liftPhiA`,
  `liftIotaA`, `orderAt_compLinear_fin`, `orderAt_flattenForm_smul`, `projOrderAt`,
  `orderAt_flattenPoly_eq_orderAt_homogenize`.

## Formalization Notes

None.
-/

@[expose] public section

open Polynomial Projectivization
open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2411_13300

/-! ### Multivariate evaluation and lifted matrix actions -/

/-- Multivariate polynomials $\mathbb{R}[x_1, \dots, x_m]$ in $m = n - 1$ base variables. -/
abbrev MvPoly (m : ℕ) : Type := MvPolynomial (Fin m) ℝ

/-- Multivariate polynomials $\mathbb{R}[\mathbf{x}; x_n]$ viewed as univariate polynomials in
the distinguished variable $x_n$ over $\mathbb{R}[\mathbf{x}]$. -/
abbrev PolyMv (m : ℕ) : Type := Polynomial (MvPolynomial (Fin m) ℝ)

/-- Multivariate binary forms $\mathbb{R}[\mathbf{x}; x_n, y]$ viewed as polynomials in
$(x_n, y)$ over $\mathbb{R}[\mathbf{x}]$. -/
abbrev FormMv (m : ℕ) : Type := MvPolynomial (Fin 2) (MvPolynomial (Fin m) ℝ)

/-- Evaluation $E_{\mathbf{x}}(P) \in \mathbb{R}[x_n]$ of a polynomial
$P \in \mathbb{R}[\mathbf{x}; x_n]$ at $\mathbf{x} \in \mathbb{R}^m$ (`preliminaries.tex`,
Section 3.4). -/
noncomputable def evalAt {m : ℕ} (x : Fin m → ℝ)
    (P : Polynomial (MvPolynomial (Fin m) ℝ)) : ℝ[X] :=
  P.map (MvPolynomial.eval x)

lemma evalAt_def {m : ℕ} (x : Fin m → ℝ) (P : PolyMv m) :
    evalAt x P = P.map (MvPolynomial.eval x) := rfl

@[simp] lemma evalAt_zero {m : ℕ} (x : Fin m → ℝ) : evalAt x 0 = 0 := by simp [evalAt_def]
@[simp] lemma evalAt_one {m : ℕ} (x : Fin m → ℝ) : evalAt x 1 = 1 := by simp [evalAt_def]
@[simp] lemma evalAt_add {m : ℕ} (x : Fin m → ℝ) (P Q : PolyMv m) :
    evalAt x (P + Q) = evalAt x P + evalAt x Q := by simp [evalAt_def]
@[simp] lemma evalAt_mul {m : ℕ} (x : Fin m → ℝ) (P Q : PolyMv m) :
    evalAt x (P * Q) = evalAt x P * evalAt x Q := by simp [evalAt_def]
@[simp] lemma evalAt_pow {m : ℕ} (x : Fin m → ℝ) (P : PolyMv m) (k : ℕ) :
    evalAt x (P ^ k) = evalAt x P ^ k := by simp [evalAt_def]
@[simp] lemma evalAt_C {m : ℕ} (x : Fin m → ℝ) (c : MvPoly m) :
    evalAt x (Polynomial.C c) = Polynomial.C (MvPolynomial.eval x c) := by simp [evalAt_def]
@[simp] lemma evalAt_X {m : ℕ} (x : Fin m → ℝ) :
    evalAt x (Polynomial.X : PolyMv m) = Polynomial.X := by simp [evalAt_def]

@[simp]
lemma coeff_evalAt {m : ℕ} (x : Fin m → ℝ) (P : PolyMv m) (k : ℕ) :
    (evalAt x P).coeff k = MvPolynomial.eval x (P.coeff k) :=
  Polynomial.coeff_map (MvPolynomial.eval x) k

lemma natDegree_evalAt_le {m : ℕ} (x : Fin m → ℝ) (P : PolyMv m) :
    (evalAt x P).natDegree ≤ P.natDegree :=
  Polynomial.natDegree_map_le

/-- Evaluation $E_{\mathbf{x}}(g) \in \mathbb{R}[x_n, y]$ of a multivariate binary form
$g \in \mathbb{R}[\mathbf{x}; x_n, y]$ at $\mathbf{x} \in \mathbb{R}^m$ (`preliminaries.tex`,
Section 3.4). -/
noncomputable def evalAtForm {m : ℕ} (x : Fin m → ℝ)
    (g : MvPolynomial (Fin 2) (MvPolynomial (Fin m) ℝ)) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.map (MvPolynomial.eval x) g

lemma evalAtForm_def {m : ℕ} (x : Fin m → ℝ) (g : FormMv m) :
    evalAtForm x g = MvPolynomial.map (MvPolynomial.eval x) g := rfl

@[simp] lemma evalAtForm_zero {m : ℕ} (x : Fin m → ℝ) : evalAtForm x 0 = 0 := by
  simp [evalAtForm_def]
@[simp] lemma evalAtForm_one {m : ℕ} (x : Fin m → ℝ) : evalAtForm x 1 = 1 := by
  simp [evalAtForm_def]
@[simp] lemma evalAtForm_add {m : ℕ} (x : Fin m → ℝ) (g₁ g₂ : FormMv m) :
    evalAtForm x (g₁ + g₂) = evalAtForm x g₁ + evalAtForm x g₂ := by simp [evalAtForm_def]
@[simp] lemma evalAtForm_mul {m : ℕ} (x : Fin m → ℝ) (g₁ g₂ : FormMv m) :
    evalAtForm x (g₁ * g₂) = evalAtForm x g₁ * evalAtForm x g₂ := by simp [evalAtForm_def]
@[simp] lemma evalAtForm_pow {m : ℕ} (x : Fin m → ℝ) (g : FormMv m) (k : ℕ) :
    evalAtForm x (g ^ k) = evalAtForm x g ^ k := by simp [evalAtForm_def]
@[simp] lemma evalAtForm_C {m : ℕ} (x : Fin m → ℝ) (c : MvPoly m) :
    evalAtForm x (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.eval x c) := by
  simp [evalAtForm_def]
@[simp] lemma evalAtForm_X {m : ℕ} (x : Fin m → ℝ) (i : Fin 2) :
    evalAtForm x (MvPolynomial.X i) = MvPolynomial.X i := by simp [evalAtForm_def]

lemma isHomogeneous_evalAtForm {m d : ℕ} (x : Fin m → ℝ) {g : FormMv m}
    (hg : g.IsHomogeneous d) : (evalAtForm x g).IsHomogeneous d :=
  hg.map (MvPolynomial.eval x)

/-- Lifting a $2 \times 2$ real matrix to a constant matrix over $\mathbb{R}[x_1, \dots, x_m]$. -/
noncomputable abbrev liftMat (m : ℕ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin m) ℝ) :=
  A.map MvPolynomial.C

lemma liftMat_mul (m : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    liftMat m (A * B) = liftMat m A * liftMat m B :=
  (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ).mapMatrix.map_mul A B

lemma liftMat_one (m : ℕ) : liftMat m (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
  (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ).mapMatrix.map_one

lemma liftMat_det (m : ℕ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (liftMat m A).det = MvPolynomial.C A.det :=
  ((MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ).map_det A).symm

lemma map_eval_liftMat {m : ℕ} (x : Fin m → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (MvPolynomial.eval x).mapMatrix (liftMat m A) = A := by
  ext i j; simp [liftMat]

/-- Lifting $A \in \mathrm{GL}(2, \mathbb{R})$ to $\mathrm{GL}(2, \mathbb{R}[x_1, \dots, x_m])$. -/
noncomputable def liftGL (m : ℕ) (A : GL (Fin 2) ℝ) : GL (Fin 2) (MvPolynomial (Fin m) ℝ) :=
  Matrix.GeneralLinearGroup.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ) A

@[simp] lemma liftGL_val (m : ℕ) (A : GL (Fin 2) ℝ) : (liftGL m A).1 = liftMat m A.1 := rfl
@[simp] lemma liftGL_one (m : ℕ) : liftGL m 1 = 1 := map_one _
@[simp] lemma liftGL_mul (m : ℕ) (A B : GL (Fin 2) ℝ) :
    liftGL m (A * B) = liftGL m A * liftGL m B := map_mul _ A B
@[simp] lemma liftGL_inv (m : ℕ) (A : GL (Fin 2) ℝ) : liftGL m A⁻¹ = (liftGL m A)⁻¹ := map_inv _ A

/-! ### Commutation of evaluation $E_{\mathbf{x}}$ with operators -/

lemma evalAt_pullback {m : ℕ} (x : Fin m → ℝ) (g : FormMv m) :
    evalAt x (pullback g) = pullback (evalAtForm x g) :=
  map_pullback (MvPolynomial.eval x) g

lemma evalAtForm_homogenize {m : ℕ} (x : Fin m → ℝ) (d : ℕ) (P : PolyMv m) :
    evalAtForm x (homogenize d P) = homogenize d (evalAt x P) :=
  map_homogenize (MvPolynomial.eval x) d P

lemma evalAtForm_rightComp {m : ℕ} (x : Fin m → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (g : FormMv m) :
    evalAtForm x (rightComp (A.map MvPolynomial.C) g) = rightComp A (evalAtForm x g) := by
  rw [evalAtForm_def, map_rightComp, map_eval_liftMat, evalAtForm_def]

lemma evalAt_pullbackA {m : ℕ} (x : Fin m → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (g : FormMv m) :
    evalAt x (pullbackA (A.map MvPolynomial.C) g) = pullbackA A (evalAtForm x g) := by
  rw [pullbackA_def, evalAt_pullback, evalAtForm_rightComp, pullbackA_def]

lemma evalAtForm_homogenizeA {m : ℕ} (x : Fin m → ℝ) (A : GL (Fin 2) ℝ) (d : ℕ) (P : PolyMv m) :
    evalAtForm x (homogenizeA (liftGL m A) d P) = homogenizeA A d (evalAt x P) := by
  rw [homogenizeA_def, ← liftGL_inv, liftGL_val, evalAtForm_rightComp, evalAtForm_homogenize,
    homogenizeA_def]

lemma evalAt_actPoly {m : ℕ} (x : Fin m → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (d : ℕ)
    (P : PolyMv m) :
    evalAt x (actPoly (A.map MvPolynomial.C) d P) = actPoly A d (evalAt x P) := by
  rw [evalAt_def, map_actPoly, map_eval_liftMat, evalAt_def]

/-! ### Extended geometric maps on $\mathbb{R}^m \times X$ -/

/-- Extended affine embedding $\mathrm{id}_{\mathbb{R}^m} \times \varphi :
\mathbb{R}^m \times \mathbb{R} \to \mathbb{R}^m \times \mathbb{RP}^1$. -/
noncomputable def liftPhi (m : ℕ) : (Fin m → ℝ) × ℝ → (Fin m → ℝ) × RP1 :=
  Prod.map id phi

/-- Extended projective homeomorphism $\mathrm{id}_{\mathbb{R}^m} \times \mu_A :
\mathbb{R}^m \times \mathbb{RP}^1 \simeq_t \mathbb{R}^m \times \mathbb{RP}^1$. -/
noncomputable def liftMuA (m : ℕ) (A : GL (Fin 2) ℝ) :
    ((Fin m → ℝ) × RP1) ≃ₜ ((Fin m → ℝ) × RP1) :=
  (Homeomorph.refl (Fin m → ℝ)).prodCongr (muA A)

/-- Extended generalized affine embedding $\mathrm{id}_{\mathbb{R}^m} \times \varphi_A :
\mathbb{R}^m \times \mathbb{R} \to \mathbb{R}^m \times \mathbb{RP}^1$. -/
noncomputable def liftPhiA (m : ℕ) (A : GL (Fin 2) ℝ) : (Fin m → ℝ) × ℝ → (Fin m → ℝ) × RP1 :=
  Prod.map id (phiA A)

/-- Extended affine line embedding $\mathrm{id}_{\mathbb{R}^m} \times \iota_A :
\mathbb{R}^m \times \mathbb{R} \to \mathbb{R}^m \times \mathbb{R}^2$. -/
def liftIotaA (m : ℕ) (A : GL (Fin 2) ℝ) : (Fin m → ℝ) × ℝ → (Fin m → ℝ) × (Fin 2 → ℝ) :=
  Prod.map id (iotaA A)

@[simp] lemma liftPhi_apply (m : ℕ) (x : Fin m → ℝ) (u : ℝ) : liftPhi m (x, u) = (x, phi u) := rfl
@[simp] lemma liftMuA_apply (m : ℕ) (A : GL (Fin 2) ℝ) (x : Fin m → ℝ) (p : RP1) :
    liftMuA m A (x, p) = (x, muA A p) := rfl
@[simp] lemma liftPhiA_apply (m : ℕ) (A : GL (Fin 2) ℝ) (x : Fin m → ℝ) (u : ℝ) :
    liftPhiA m A (x, u) = (x, phiA A u) := rfl
@[simp] lemma liftIotaA_apply (m : ℕ) (A : GL (Fin 2) ℝ) (x : Fin m → ℝ) (u : ℝ) :
    liftIotaA m A (x, u) = (x, iotaA A u) := rfl
@[simp] lemma liftMuA_one (m : ℕ) (z : (Fin m → ℝ) × RP1) : liftMuA m 1 z = z := by
  rcases z with ⟨x, p⟩; simp
@[simp] lemma liftMuA_mul (m : ℕ) (A B : GL (Fin 2) ℝ) (z : (Fin m → ℝ) × RP1) :
    liftMuA m (A * B) z = liftMuA m A (liftMuA m B z) := by rcases z with ⟨x, p⟩; simp
@[simp] lemma liftMuA_symm (m : ℕ) (A : GL (Fin 2) ℝ) : (liftMuA m A).symm = liftMuA m A⁻¹ := by
  ext ⟨x, p⟩ <;> rfl

lemma continuous_liftPhi (m : ℕ) : Continuous (liftPhi m) :=
  continuous_id.prodMap continuous_phi

lemma continuous_liftPhiA (m : ℕ) (A : GL (Fin 2) ℝ) : Continuous (liftPhiA m A) :=
  continuous_id.prodMap (continuous_phiA A)

lemma liftPhiA_eq_liftMuA_comp_liftPhi (m : ℕ) (A : GL (Fin 2) ℝ) (z : (Fin m → ℝ) × ℝ) :
    liftPhiA m A z = liftMuA m A (liftPhi m z) := by
  rcases z with ⟨x, u⟩
  simp [phiA_eq_muA_comp_phi]

/-! ### Characterization of $\deg_{x_n}(P)$ via pointwise evaluation -/

/-- A real multivariate polynomial that vanishes at every point of $\mathbb{R}^m$ is zero. -/
lemma mvPolynomial_eq_zero_of_forall_eval_eq_zero {m : ℕ} {f : MvPolynomial (Fin m) ℝ}
    (hf : ∀ x : Fin m → ℝ, MvPolynomial.eval x f = 0) : f = 0 := by
  induction m with
  | zero =>
    obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) f
    simpa using hf Fin.elim0
  | succ m ih =>
    apply (MvPolynomial.finSuccEquiv ℝ m).injective
    rw [map_zero]
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    refine ih fun x ↦ ?_
    have hpoly : (MvPolynomial.finSuccEquiv ℝ m f).map (MvPolynomial.eval x) = 0 := by
      refine Polynomial.funext fun u ↦ ?_
      rw [Polynomial.eval_zero, ← MvPolynomial.eval_eq_eval_mv_eval', hf]
    have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff k) hpoly
    simpa [Polynomial.coeff_map] using hcoeff

/-- Characterization of $\mathbb{R}[\mathbf{x}; x_n, y]_d$ (`preliminaries.tex`, Section 3.4):
$g \in \mathbb{R}[\mathbf{x}; x_n, y]$ is homogeneous of degree $d$ in $(x_n, y)$ iff
$E_{\mathbf{x}}(g) \in \mathbb{R}[x_n, y]_d$ for every $\mathbf{x} \in \mathbb{R}^m$. -/
lemma isHomogeneous_iff_forall_evalAtForm {m d : ℕ} (g : FormMv m) :
    g.IsHomogeneous d ↔ ∀ x : Fin m → ℝ, (evalAtForm x g).IsHomogeneous d := by
  refine ⟨fun hg x ↦ isHomogeneous_evalAtForm x hg, fun h μ hμ ↦ ?_⟩
  have hex : ∃ x : Fin m → ℝ, MvPolynomial.eval x (g.coeff μ) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hμ (mvPolynomial_eq_zero_of_forall_eval_eq_zero hall)
  obtain ⟨x, hx⟩ := hex
  exact h x (by simpa [evalAtForm_def, MvPolynomial.coeff_map] using hx)

/-- A polynomial $P \in \mathbb{R}[\mathbf{x}; x_n]$ has degree at most $d$ in $x_n$ iff every
fiber $E_{\mathbf{x}}(P) \in \mathbb{R}[x_n]$ has degree at most $d$. -/
lemma natDegree_le_iff_forall_evalAt_le {m d : ℕ} (P : PolyMv m) :
    P.natDegree ≤ d ↔ ∀ x : Fin m → ℝ, (evalAt x P).natDegree ≤ d := by
  refine ⟨fun hP x ↦ (natDegree_evalAt_le x P).trans hP, fun h ↦ ?_⟩
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_
  refine mvPolynomial_eq_zero_of_forall_eval_eq_zero fun x ↦ ?_
  rw [← coeff_evalAt]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h x) hk)

/-- Characterization of $\deg_{x_n}(P)$ (`preliminaries.tex`, Section 3.4):
$\deg_{x_n}(P) = \min \{ d \in \mathbb{N} \mid \forall \mathbf{x} \in \mathbb{R}^m,\,
\deg(E_{\mathbf{x}}(P)) \le d \}$. -/
lemma natDegree_eq_sInf_evalAt_le {m : ℕ} (P : PolyMv m) :
    P.natDegree = sInf {d : ℕ | ∀ x : Fin m → ℝ, (evalAt x P).natDegree ≤ d} := by
  refine le_antisymm ?_ (Nat.sInf_le ((natDegree_le_iff_forall_evalAt_le P).1 le_rfl))
  refine le_csInf ⟨P.natDegree, (natDegree_le_iff_forall_evalAt_le P).1 le_rfl⟩ fun d hd ↦ ?_
  exact (natDegree_le_iff_forall_evalAt_le P).2 hd

/-! ### Flattening multivariate polynomials and binary forms -/

/-- Flattening $P \in \mathbb{R}[\mathbf{x}; x_n]$ to an $(m + 1)$-variate polynomial in
`MvPolynomial (Fin (m + 1)) ℝ`, placing the distinguished variable $x_n$ at index `0` to match
`MvPolynomial.finSuccEquiv` and `TauCeti.RingTheory.MvPolynomial.OrderAt`. -/
noncomputable def flattenPoly {m : ℕ} (P : Polynomial (MvPolynomial (Fin m) ℝ)) :
    MvPolynomial (Fin (m + 1)) ℝ :=
  (MvPolynomial.finSuccEquiv ℝ m).symm P

lemma flattenPoly_def {m : ℕ} (P : PolyMv m) :
    flattenPoly P = (MvPolynomial.finSuccEquiv ℝ m).symm P := rfl

@[simp] lemma flattenPoly_zero {m : ℕ} : flattenPoly (0 : PolyMv m) = 0 := map_zero _
@[simp] lemma flattenPoly_one {m : ℕ} : flattenPoly (1 : PolyMv m) = 1 := map_one _
lemma flattenPoly_add {m : ℕ} (P Q : PolyMv m) :
    flattenPoly (P + Q) = flattenPoly P + flattenPoly Q := map_add _ P Q
lemma flattenPoly_mul {m : ℕ} (P Q : PolyMv m) :
    flattenPoly (P * Q) = flattenPoly P * flattenPoly Q := map_mul _ P Q
lemma flattenPoly_pow {m : ℕ} (P : PolyMv m) (k : ℕ) :
    flattenPoly (P ^ k) = flattenPoly P ^ k := map_pow _ P k
lemma flattenPoly_injective {m : ℕ} : Function.Injective (flattenPoly (m := m)) :=
  (MvPolynomial.finSuccEquiv ℝ m).symm.injective

@[simp]
lemma flattenPoly_X {m : ℕ} : flattenPoly (Polynomial.X : PolyMv m) = MvPolynomial.X 0 := by
  apply (MvPolynomial.finSuccEquiv ℝ m).injective
  simp [flattenPoly_def, MvPolynomial.finSuccEquiv_X_zero]

@[simp]
lemma flattenPoly_C {m : ℕ} (c : MvPoly m) :
    flattenPoly (Polynomial.C c) = MvPolynomial.rename Fin.succ c := by
  apply (MvPolynomial.finSuccEquiv ℝ m).injective
  rw [flattenPoly_def, AlgEquiv.apply_symm_apply]
  induction c using MvPolynomial.induction_on with
  | C r => simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp, MvPolynomial.finSuccEquiv_X_succ]

lemma eval_flattenPoly {m : ℕ} (P : PolyMv m) (x : Fin m → ℝ) (u : ℝ) :
    MvPolynomial.eval (Fin.cons u x) (flattenPoly P) = (evalAt x P).eval u := by
  rw [MvPolynomial.eval_eq_eval_mv_eval', flattenPoly_def, AlgEquiv.apply_symm_apply, evalAt_def]

/-- Flattening $g \in \mathbb{R}[\mathbf{x}; x_n, y]$ into an element of
`MvPolynomial (Fin 2 ⊕ Fin m) ℝ`, with `Sum.inl` indexing $(x_n, y)$ and `Sum.inr` indexing
$\mathbf{x}$. -/
noncomputable def flattenForm {m : ℕ} (g : MvPolynomial (Fin 2) (MvPolynomial (Fin m) ℝ)) :
    MvPolynomial (Fin 2 ⊕ Fin m) ℝ :=
  (MvPolynomial.sumAlgEquiv ℝ (Fin 2) (Fin m)).symm g

lemma flattenForm_def {m : ℕ} (g : FormMv m) :
    flattenForm g = (MvPolynomial.sumAlgEquiv ℝ (Fin 2) (Fin m)).symm g := rfl

@[simp] lemma flattenForm_zero {m : ℕ} : flattenForm (0 : FormMv m) = 0 := map_zero _
@[simp] lemma flattenForm_one {m : ℕ} : flattenForm (1 : FormMv m) = 1 := map_one _
lemma flattenForm_add {m : ℕ} (g₁ g₂ : FormMv m) :
    flattenForm (g₁ + g₂) = flattenForm g₁ + flattenForm g₂ := map_add _ g₁ g₂
lemma flattenForm_mul {m : ℕ} (g₁ g₂ : FormMv m) :
    flattenForm (g₁ * g₂) = flattenForm g₁ * flattenForm g₂ := map_mul _ g₁ g₂
lemma flattenForm_pow {m : ℕ} (g : FormMv m) (k : ℕ) :
    flattenForm (g ^ k) = flattenForm g ^ k := map_pow _ g k
lemma flattenForm_injective {m : ℕ} : Function.Injective (flattenForm (m := m)) :=
  (MvPolynomial.sumAlgEquiv ℝ (Fin 2) (Fin m)).symm.injective

@[simp]
lemma flattenForm_X {m : ℕ} (i : Fin 2) :
    flattenForm (MvPolynomial.X i : FormMv m) = MvPolynomial.X (Sum.inl i) :=
  MvPolynomial.sumAlgEquiv_symm_X ℝ (Fin 2) (Fin m) i

@[simp]
lemma flattenForm_C {m : ℕ} (c : MvPoly m) :
    flattenForm (MvPolynomial.C c : FormMv m) = MvPolynomial.rename Sum.inr c := by
  apply (MvPolynomial.sumAlgEquiv ℝ (Fin 2) (Fin m)).injective
  rw [flattenForm_def, AlgEquiv.apply_symm_apply]
  have h := congrArg (fun f ↦ f c) (MvPolynomial.sumAlgEquiv_comp_rename_inr (R := ℝ)
    (S₁ := Fin 2) (S₂ := Fin m))
  exact h.symm

lemma flattenForm_C_C {m : ℕ} (r : ℝ) :
    flattenForm (MvPolynomial.C (MvPolynomial.C r) : FormMv m) = MvPolynomial.C r :=
  MvPolynomial.sumAlgEquiv_symm_C_C ℝ (Fin 2) (Fin m) r

lemma eval_flattenForm {m : ℕ} (g : FormMv m) (x : Fin m → ℝ) (v : Fin 2 → ℝ) :
    MvPolynomial.eval (Sum.elim v x) (flattenForm g) = MvPolynomial.eval v (evalAtForm x g) := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    rw [flattenForm_C, MvPolynomial.eval_rename, evalAtForm_C, MvPolynomial.eval_C]
    rfl
  | add p q hp hq =>
    rw [flattenForm_add, evalAtForm_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [flattenForm_mul, flattenForm_X, evalAtForm_mul, evalAtForm_X, map_mul, map_mul, hp]
    simp

/-! ### Linear composition and Proposition `prop:order` -/

/-- Right composition of a multivariate polynomial $f \in \mathbb{R}[\sigma]$ with a linear map
given by a matrix $A \in M_{\sigma}(\mathbb{R})$, sending $X_i \mapsto \sum_j A_{ij} X_j$. -/
noncomputable def compLinear {σ : Type*} [Fintype σ] (A : Matrix σ σ ℝ) :
    MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial σ ℝ :=
  MvPolynomial.aeval fun i ↦ ∑ j : σ, MvPolynomial.C (A i j) * MvPolynomial.X j

lemma compLinear_apply {σ : Type*} [Fintype σ] (A : Matrix σ σ ℝ) (f : MvPolynomial σ ℝ) :
    compLinear A f =
      MvPolynomial.aeval (fun i ↦ ∑ j : σ, MvPolynomial.C (A i j) * MvPolynomial.X j) f := rfl

lemma eval_compLinear {σ : Type*} [Fintype σ] (A : Matrix σ σ ℝ)
    (f : MvPolynomial σ ℝ) (v : σ → ℝ) :
    MvPolynomial.eval v (compLinear A f) = MvPolynomial.eval (A *ᵥ v) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    simp [compLinear_apply, Matrix.mulVec, dotProduct]

lemma compLinear_one {σ : Type*} [Fintype σ] [DecidableEq σ] (f : MvPolynomial σ ℝ) :
    compLinear (1 : Matrix σ σ ℝ) f = f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, hp]
    simp [compLinear_apply, Matrix.one_apply]

lemma compLinear_mul {σ : Type*} [Fintype σ] (A B : Matrix σ σ ℝ) (f : MvPolynomial σ ℝ) :
    compLinear (A * B) f = compLinear B (compLinear A f) := by
  have hhom : compLinear (A * B) = (compLinear B).comp (compLinear A) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, compLinear_apply, MvPolynomial.aeval_X, map_sum, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Matrix.mul_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  exact congrArg (fun φ ↦ φ f) hhom

/-- Flattening commutes with `rightComp`: acting by $A \in M_2(\mathbb{R})$ on the binary-form
variables equals linear composition by the block-diagonal matrix $\mathrm{diag}(A, I_m)$. -/
lemma flattenForm_rightComp {m : ℕ} (A : Matrix (Fin 2) (Fin 2) ℝ) (g : FormMv m) :
    flattenForm (rightComp (liftMat m A) g) =
      compLinear (Matrix.fromBlocks A 0 0 (1 : Matrix (Fin m) (Fin m) ℝ)) (flattenForm g) := by
  let M : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℝ := Matrix.fromBlocks A 0 0 1
  have hM_inr : ∀ j : Fin m, compLinear M (MvPolynomial.X (Sum.inr j)) =
      MvPolynomial.X (Sum.inr j) := fun j ↦ by
    simp [M, compLinear_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hM_rename : ∀ c : MvPoly m,
      compLinear M (MvPolynomial.rename Sum.inr c) = MvPolynomial.rename Sum.inr c := fun c ↦ by
    induction c using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j hp => simp [hp, hM_inr]
  induction g using MvPolynomial.induction_on with
  | C c => rw [rightComp_C, flattenForm_C, hM_rename]
  | add p q hp hq => rw [map_add, flattenForm_add, flattenForm_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, flattenForm_mul, flattenForm_mul, map_mul, hp, flattenForm_X]
    congr 1
    fin_cases i
    · change flattenForm (rightComp (liftMat m A) (MvPolynomial.X 0)) =
        compLinear M (MvPolynomial.X (Sum.inl 0))
      rw [rightComp_X_zero, flattenForm_add, flattenForm_mul, flattenForm_mul,
        flattenForm_X, flattenForm_X]
      simp [M, liftMat, compLinear_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
    · change flattenForm (rightComp (liftMat m A) (MvPolynomial.X 1)) =
        compLinear M (MvPolynomial.X (Sum.inl 1))
      rw [rightComp_X_one, flattenForm_add, flattenForm_mul, flattenForm_mul,
        flattenForm_X, flattenForm_X]
      simp [M, liftMat, compLinear_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- Proposition `prop:order` (item 1): for any invertible linear transformation
$A \in \mathrm{GL}(\sigma, \mathbb{R})$, the ambient vanishing order satisfies
$\mathrm{ord}(f \circ A, v) = \mathrm{ord}(f, A v)$. -/
theorem orderAt_compLinear_gl {σ : Type*} [Fintype σ] [DecidableEq σ]
    (f : MvPolynomial σ ℝ) (A : GL σ ℝ) (v : σ → ℝ) :
    (compLinear A.1 f).orderAt v = f.orderAt (A.1 *ᵥ v) := by
  have hle : ∀ (B : Matrix σ σ ℝ) (g : MvPolynomial σ ℝ) (w : σ → ℝ),
      g.orderAt (B *ᵥ w) ≤ (compLinear B g).orderAt w := fun B g w ↦ by
    have h := MvPolynomial.orderAt_le_orderAt_aeval
      (fun i ↦ ∑ j : σ, MvPolynomial.C (B i j) * MvPolynomial.X j) w g
    have heq : (fun i ↦ MvPolynomial.eval w
        (∑ j : σ, MvPolynomial.C (B i j) * MvPolynomial.X j)) = B *ᵥ w := by
      ext i; simp [Matrix.mulVec, dotProduct]
    rwa [heq] at h
  refine le_antisymm ?_ (hle A.1 f v)
  have hinv := hle A⁻¹.1 (compLinear A.1 f) (A.1 *ᵥ v)
  have hAAinv : A.1 * A⁻¹.1 = 1 := A.val_inv
  have hAinvA : A⁻¹.1 * A.1 = 1 := A.inv_val
  rw [← compLinear_mul, hAAinv, compLinear_one, Matrix.mulVec_mulVec, hAinvA,
    Matrix.one_mulVec] at hinv
  exact hinv

/-- Proposition `prop:order` (item 1, indexed by `Fin k`): for $f \in \mathbb{R}[x_1, \dots, x_k]$
and $A \in \mathrm{GL}(k, \mathbb{R})$, $\mathrm{ord}(f \circ A, v) = \mathrm{ord}(f, A v)$. -/
theorem orderAt_compLinear_fin {k : ℕ} (f : MvPolynomial (Fin k) ℝ)
    (A : GL (Fin k) ℝ) (v : Fin k → ℝ) :
    (compLinear A.1 f).orderAt v = f.orderAt (A.1 *ᵥ v) :=
  orderAt_compLinear_gl f A v

private def blockGL (m : ℕ) (A : GL (Fin 2) ℝ) : GL (Fin 2 ⊕ Fin m) ℝ where
  val := Matrix.fromBlocks A.1 0 0 1
  inv := Matrix.fromBlocks A⁻¹.1 0 0 1
  val_inv := by
    rw [Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  inv_val := by
    rw [Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]

private lemma blockGL_mulVec {m : ℕ} (A : GL (Fin 2) ℝ) (v : Fin 2 → ℝ) (x : Fin m → ℝ) :
    (blockGL m A).1 *ᵥ Sum.elim v x = Sum.elim (A.1 *ᵥ v) x := by
  change Matrix.fromBlocks A.1 0 0 1 *ᵥ Sum.elim v x = Sum.elim (A.1 *ᵥ v) x
  rw [Matrix.fromBlocks_mulVec]
  ext (i | j) <;> simp

private lemma rightComp_smul_one_of_isHomogeneous {R : Type*} [CommRing R] {d : ℕ}
    {g : MvPolynomial (Fin 2) R} (hg : g.IsHomogeneous d) (c : R) :
    rightComp (c • (1 : Matrix (Fin 2) (Fin 2) R)) g = MvPolynomial.C (c ^ d) * g := by
  have hgsum : g = ∑ μ ∈ g.support, MvPolynomial.monomial μ (g.coeff μ) := MvPolynomial.as_sum g
  conv_lhs => rw [hgsum, map_sum]
  conv_rhs => rw [hgsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  have hdeg : μ 0 + μ 1 = d := by
    have h := hg (MvPolynomial.mem_support_iff.1 hμ)
    rwa [fin2_weight_one] at h
  have hmon : MvPolynomial.monomial μ (g.coeff μ) =
      MvPolynomial.C (g.coeff μ) * MvPolynomial.X 0 ^ μ 0 * MvPolynomial.X 1 ^ μ 1 := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two, mul_assoc]
  rw [hmon, map_mul, map_mul, map_pow, map_pow, rightComp_C, rightComp_X_zero, rightComp_X_one]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_one, mul_zero,
    Fin.reduceEq, ↓reduceIte, map_zero, zero_mul, add_zero, zero_add, mul_pow, ← map_pow]
  rw [← hdeg, pow_add, map_mul]
  ring

/-- Proposition `prop:order` (item 2): for a multivariate binary form
$g \in \mathbb{R}[\mathbf{x}; x_n, y]_d$ and any nonzero scalar $c \in \mathbb{R}^\times$,
$\mathrm{ord}(g, (\mathbf{x}, c v)) = \mathrm{ord}(g, (\mathbf{x}, v))$. -/
theorem orderAt_flattenForm_smul {m d : ℕ} {g : FormMv m}
    (hg : g.IsHomogeneous d) (x : Fin m → ℝ) (v : Fin 2 → ℝ) (c : ℝ) (hc : c ≠ 0) :
    (flattenForm g).orderAt (Sum.elim (c • v) x) = (flattenForm g).orderAt (Sum.elim v x) := by
  let S : GL (Fin 2) ℝ :=
    { val := c • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      inv := c⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      val_inv := by simp [hc]
      inv_val := by simp [hc] }
  have hmul : S.1 *ᵥ v = c • v := by simp [S, Matrix.smul_mulVec]
  have hord := orderAt_compLinear_gl (flattenForm g) (blockGL m S) (Sum.elim v x)
  rw [blockGL_mulVec, hmul] at hord
  rw [← hord]
  have hlift : liftMat m S.1 =
      (MvPolynomial.C c : MvPoly m) • (1 : Matrix (Fin 2) (Fin 2) (MvPoly m)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, liftMat]
  have hcomp : compLinear (blockGL m S).1 (flattenForm g) =
      MvPolynomial.C (c ^ d) * flattenForm g := by
    change compLinear (Matrix.fromBlocks S.1 0 0 1) (flattenForm g) = _
    rw [← flattenForm_rightComp, hlift, rightComp_smul_one_of_isHomogeneous hg,
      flattenForm_mul, ← map_pow, flattenForm_C_C]
  rw [hcomp]
  have hu : IsUnit (MvPolynomial.C (c ^ d) : MvPolynomial (Fin 2 ⊕ Fin m) ℝ) :=
    (isUnit_iff_ne_zero.2 (pow_ne_zero d hc)).map MvPolynomial.C
  exact MvPolynomial.orderAt_eq_of_associated (associated_unit_mul_left _ _ hu) _

/-! ### Projective vanishing order `projOrderAt` -/

/-- The ambient vanishing order of a multivariate binary form
$g \in \mathbb{R}[\mathbf{x}; x_n, y]_d$ at a projective point $(\mathbf{x}, p) \in
\mathbb{R}^m \times \mathbb{RP}^1$, justified by Proposition `prop:order` item 2. -/
noncomputable def projOrderAt {m : ℕ} (g : FormMv m) (x : Fin m → ℝ) (p : RP1) : ℕ∞ :=
  (flattenForm g).orderAt (Sum.elim p.rep x)

lemma projOrderAt_mk {m d : ℕ} {g : FormMv m} (hg : g.IsHomogeneous d)
    (x : Fin m → ℝ) (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    projOrderAt g x (Projectivization.mk ℝ v hv) = (flattenForm g).orderAt (Sum.elim v x) := by
  unfold projOrderAt
  have hrep : Projectivization.mk ℝ (Projectivization.mk ℝ v hv).rep
      (Projectivization.mk ℝ v hv).rep_ne_zero = Projectivization.mk ℝ v hv :=
    Projectivization.mk_rep _
  rw [Projectivization.mk_eq_mk_iff] at hrep
  obtain ⟨a, ha⟩ := hrep
  rw [← ha]
  exact orderAt_flattenForm_smul hg x v a.1 a.ne_zero

lemma projOrderAt_eq_top_iff {m : ℕ} {g : FormMv m} (x : Fin m → ℝ) (p : RP1) :
    projOrderAt g x p = ⊤ ↔ g = 0 := by
  rw [projOrderAt, MvPolynomial.orderAt_eq_top_iff]
  exact ⟨fun h ↦ flattenForm_injective (by simpa using h), fun h ↦ by simp [h]⟩

lemma projOrderAt_pos_iff {m d : ℕ} {g : FormMv m} (hg : g.IsHomogeneous d)
    (x : Fin m → ℝ) (p : RP1) :
    0 < projOrderAt g x p ↔ IsProjRoot (evalAtForm x g) p := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [projOrderAt_mk hg x v hv, MvPolynomial.orderAt_pos_iff, eval_flattenForm,
      isProjRoot_mk_iff (isHomogeneous_evalAtForm x hg) v hv]

/-- $\mathrm{GL}(2, \mathbb{R})$-equivariance of projective vanishing order:
$\mathrm{ord}(R_A g, (\mathbf{x}, p)) = \mathrm{ord}(g, (\mathbf{x}, \mu_A(p)))$. -/
theorem projOrderAt_rightComp {m d : ℕ} {g : FormMv m} (hg : g.IsHomogeneous d)
    (A : GL (Fin 2) ℝ) (x : Fin m → ℝ) (p : RP1) :
    projOrderAt (rightComp (liftMat m A.1) g) x p = projOrderAt g x (muA A p) := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [muA_mk, projOrderAt_mk (isHomogeneous_rightComp _ hg) x v hv,
      projOrderAt_mk hg x (A.1 *ᵥ v), flattenForm_rightComp]
    have hord := orderAt_compLinear_gl (flattenForm g) (blockGL m A) (Sum.elim v x)
    rw [blockGL_mulVec] at hord
    exact hord

lemma projOrderAt_homogenize_actPoly {m d : ℕ} (A : GL (Fin 2) ℝ) (P : PolyMv m)
    (x : Fin m → ℝ) (p : RP1) :
    projOrderAt (homogenize d (actPoly (liftMat m A.1) d P)) x p =
      projOrderAt (homogenize d P) x (muA A p) := by
  rw [homogenize_actPoly, projOrderAt_rightComp (isHomogeneous_homogenize d P)]

/-! ### Proposition `prop:order` (item 3): homogenization preserves ambient order -/

private lemma le_orderAt_sum {σ ι : Type*} {s : Finset ι} {f : ι → MvPolynomial σ ℝ}
    {a : σ → ℝ} {k : ℕ∞} (h : ∀ i ∈ s, k ≤ (f i).orderAt a) :
    k ≤ (∑ i ∈ s, f i).orderAt a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (le_min (h i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))).trans
      (MvPolynomial.min_orderAt_le_orderAt_add _ _ _)

private lemma degree_finsupp_cons {m : ℕ} (μ : Fin m →₀ ℕ) (l : ℕ) :
    (μ.cons l).degree = l + μ.degree := by
  simp only [Finsupp.degree_apply]
  have h1 : ∑ i ∈ (μ.cons l).support, (μ.cons l) i = ∑ i : Fin (m + 1), (μ.cons l) i :=
    Finset.sum_subset (Finset.subset_univ _) fun _ _ h ↦ Finsupp.notMem_support_iff.1 h
  have h2 : ∑ i ∈ μ.support, μ i = ∑ i : Fin m, μ i :=
    Finset.sum_subset (Finset.subset_univ _) fun _ _ h ↦ Finsupp.notMem_support_iff.1 h
  rw [h1, h2, Fin.sum_univ_succ]
  simp

private lemma aeval_pullback_flattenForm {m : ℕ} (g : FormMv m) :
    MvPolynomial.aeval
        (Sum.elim ![MvPolynomial.X (0 : Fin (m + 1)), (1 : MvPolynomial (Fin (m + 1)) ℝ)]
          (fun j : Fin m ↦ MvPolynomial.X j.succ))
        (flattenForm g) =
      flattenPoly (pullback g) := by
  induction g using MvPolynomial.induction_on with
  | C c =>
    rw [flattenForm_C, pullback_C, flattenPoly_C, MvPolynomial.aeval_rename]
    change MvPolynomial.aeval (fun j : Fin m ↦ MvPolynomial.X j.succ) c =
      MvPolynomial.rename Fin.succ c
    rw [MvPolynomial.rename_eq_aeval]
    rfl
  | add p q hp hq =>
    rw [flattenForm_add, map_add, map_add, flattenPoly_add, hp, hq]
  | mul_X p i hp =>
    rw [flattenForm_mul, flattenForm_X, map_mul, map_mul, flattenPoly_mul, hp]
    fin_cases i <;> simp

/-- Proposition `prop:order` (item 3): for $P \in \mathbb{R}[\mathbf{x}; x_n]_{\le d}$,
$\mathrm{ord}(P, (\mathbf{x}, u)) = \mathrm{ord}(H^d(P), (\mathbf{x}, (u, 1)))$. -/
theorem orderAt_flattenPoly_eq_orderAt_homogenize {m d : ℕ}
    {P : Polynomial (MvPolynomial (Fin m) ℝ)} (hP : P.natDegree ≤ d)
    (x : Fin m → ℝ) (u : ℝ) :
    (flattenPoly P).orderAt (Fin.cons u x) =
      (flattenForm (homogenize d P)).orderAt (Sum.elim ![u, 1] x) := by
  refine le_antisymm ?_ ?_
  · set Q : PolyMv m := Polynomial.taylor (MvPolynomial.C u) P
    have hQ_deg : Q.natDegree ≤ d := by simpa [Q] using hP
    have hP_taylor : P = ∑ l ∈ Finset.range (d + 1),
        Polynomial.C (Q.coeff l) * (Polynomial.X - Polynomial.C (MvPolynomial.C u)) ^ l := by
      have hsum : (Q.sum fun l a ↦
          Polynomial.C a * (Polynomial.X - Polynomial.C (MvPolynomial.C u)) ^ l) = P :=
        Polynomial.sum_taylor_eq P (MvPolynomial.C u)
      rw [← hsum, Polynomial.sum_def]
      refine Finset.sum_subset (fun l hl ↦ Finset.mem_range.2 (Nat.lt_succ_of_le
        ((Polynomial.le_natDegree_of_mem_supp l hl).trans hQ_deg))) fun l _ hl ↦ ?_
      simp [Polynomial.notMem_support_iff.1 hl]
    let lin : FormMv m :=
      MvPolynomial.X 0 - MvPolynomial.C (MvPolynomial.C u) * MvPolynomial.X 1
    have hlin_hom : lin.IsHomogeneous 1 := by
      have h0 : (MvPolynomial.X (0 : Fin 2) : FormMv m).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_X _ 0
      have h1 : (MvPolynomial.C (MvPolynomial.C u) * MvPolynomial.X (1 : Fin 2) :
          FormMv m).IsHomogeneous 1 := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (MvPolynomial.C u)).mul
          (MvPolynomial.isHomogeneous_X _ 1)
      simpa [lin, sub_eq_add_neg] using h0.add (by simpa using h1.neg)
    let H : FormMv m := ∑ l ∈ Finset.range (d + 1),
      MvPolynomial.C (Q.coeff l) * lin ^ l * MvPolynomial.X 1 ^ (d - l)
    have hH_hom : H.IsHomogeneous d := by
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun l hl ↦ ?_
      have hld : l ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
      have h1 : (MvPolynomial.C (Q.coeff l) * lin ^ l).IsHomogeneous l := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (Q.coeff l)).mul (hlin_hom.pow l)
      have h2 : (MvPolynomial.X (1 : Fin 2) ^ (d - l) : FormMv m).IsHomogeneous (d - l) := by
        simpa using (MvPolynomial.isHomogeneous_X _ (1 : Fin 2)).pow (d - l)
      simpa [Nat.add_sub_cancel' hld] using h1.mul h2
    have hH_eq : homogenize d P = H := by
      refine pullback_injective_on_homogeneous (isHomogeneous_homogenize d P) hH_hom ?_
      rw [pullback_homogenize hP, map_sum, hP_taylor]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [lin]
    have hcoeff_le : ∀ l : ℕ,
        (flattenPoly P).orderAt (Fin.cons u x) ≤ (Q.coeff l).orderAt x + (l : ℕ∞) := fun l ↦ by
      by_cases htop : (Q.coeff l).orderAt x = ⊤
      · simp [htop]
      · obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.1 htop
        obtain ⟨⟨μ, hμ_ne, hμ_deg⟩, _⟩ := MvPolynomial.orderAt_eq_coe_iff.1 hr.symm
        have hcons_ne : (MvPolynomial.taylor (Fin.cons u x) (flattenPoly P)).coeff (μ.cons l) ≠
            0 := by
          rw [MvPolynomial.coeff_taylor_cons, Fin.tail_cons, Fin.cons_zero, flattenPoly_def,
            AlgEquiv.apply_symm_apply]
          exact hμ_ne
        have hord := MvPolynomial.orderAt_le hcons_ne
        rw [degree_finsupp_cons, hμ_deg] at hord
        simpa [← hr, add_comm] using hord
    rw [hH_eq, show flattenForm H = ∑ l ∈ Finset.range (d + 1),
        flattenForm (MvPolynomial.C (Q.coeff l) * lin ^ l * MvPolynomial.X 1 ^ (d - l)) from
      map_sum (MvPolynomial.sumAlgEquiv ℝ (Fin 2) (Fin m)).symm _ _]
    refine le_orderAt_sum fun l _ ↦ ?_
    rw [flattenForm_mul, flattenForm_mul, flattenForm_C, flattenForm_pow, flattenForm_pow,
      flattenForm_X, MvPolynomial.orderAt_mul, MvPolynomial.orderAt_mul,
      MvPolynomial.orderAt_rename Sum.inr_injective]
    have hlin_ord : (1 : ℕ∞) ≤ (flattenForm lin).orderAt (Sum.elim ![u, 1] x) := by
      rw [Order.one_le_iff_pos, MvPolynomial.orderAt_pos_iff, eval_flattenForm]
      simp [lin, evalAtForm_def]
    have hpow_ord : (l : ℕ∞) ≤ ((flattenForm lin) ^ l).orderAt (Sum.elim ![u, 1] x) := by
      rw [MvPolynomial.orderAt_pow]
      simpa using nsmul_le_nsmul_right hlin_ord l
    have hcomp : Sum.elim ![u, 1] x ∘ Sum.inr = x := rfl
    rw [hcomp]
    exact (hcoeff_le l).trans ((add_le_add le_rfl hpow_ord).trans le_self_add)
  · let φ : Fin 2 ⊕ Fin m → MvPolynomial (Fin (m + 1)) ℝ :=
      Sum.elim ![MvPolynomial.X 0, 1] (fun j ↦ MvPolynomial.X j.succ)
    have hord := MvPolynomial.orderAt_le_orderAt_aeval φ (Fin.cons u x)
      (flattenForm (homogenize d P))
    have hpt : (fun i ↦ MvPolynomial.eval (Fin.cons u x) (φ i)) = Sum.elim ![u, 1] x := by
      ext (i | j)
      · fin_cases i <;> simp [φ]
      · simp [φ]
    rw [hpt, aeval_pullback_flattenForm, pullback_homogenize hP] at hord
    exact hord

/-- Proposition `prop:order` (item 3, projective form): for
$P \in \mathbb{R}[\mathbf{x}; x_n]_{\le d}$,
$\mathrm{ord}(P, (\mathbf{x}, u)) = \mathrm{ord}(H^d(P), (\mathbf{x}, \varphi(u)))$. -/
theorem orderAt_flattenPoly_eq_projOrderAt {m d : ℕ}
    {P : Polynomial (MvPolynomial (Fin m) ℝ)} (hP : P.natDegree ≤ d)
    (x : Fin m → ℝ) (u : ℝ) :
    (flattenPoly P).orderAt (Fin.cons u x) = projOrderAt (homogenize d P) x (phi u) := by
  rw [orderAt_flattenPoly_eq_orderAt_homogenize hP, phi_def,
    projOrderAt_mk (isHomogeneous_homogenize d P), iota_def]

/-- Order transport under $\mathrm{GL}(2, \mathbb{R})$-action on bounded-degree polynomials:
$\mathrm{ord}(A^{*d} P, (\mathbf{x}, u)) = \mathrm{ord}(H^d(P), (\mathbf{x}, \varphi_A(u)))$. -/
theorem orderAt_flattenPoly_actPoly {m d : ℕ} (A : GL (Fin 2) ℝ)
    (P : Polynomial (MvPolynomial (Fin m) ℝ)) (x : Fin m → ℝ) (u : ℝ) :
    (flattenPoly (actPoly (liftMat m A.1) d P)).orderAt (Fin.cons u x) =
      projOrderAt (homogenize d P) x (phiA A u) := by
  rw [orderAt_flattenPoly_eq_projOrderAt (natDegree_actPoly_le _ d P),
    projOrderAt_homogenize_actPoly, phiA_eq_muA_comp_phi]

end Papers.arxiv_2411_13300
