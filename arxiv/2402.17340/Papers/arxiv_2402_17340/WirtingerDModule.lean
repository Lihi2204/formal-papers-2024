module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroyuki Ochiai, "A D-module approach to
   invariant distributions with finitely many orbits", arXiv:2402.17340 (v2),
   https://arxiv.org/abs/2402.17340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.RingTheory.WeylAlgebra.Presentation
public import PaperLib.Analysis.Distribution.Leibniz
public import TauCeti.Analysis.Distribution.ComplexPairing
public import TauCeti.Analysis.Distribution.SmulLeft
public import TauCeti.Analysis.Distribution.TensorProduct
public import TauCeti.Analysis.Distribution.LinearEquiv
public import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.Distribution.Constancy.Basic
import TauCeti.Analysis.Distribution.TestFunction.Integral
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Wirtinger $\mathcal{D}$-Module Action on Distributions and Abstract Solution Spaces

Formalization of the Wirtinger Weyl-algebra representation on complex-valued Schwartz
distributions, linear transport functoriality, the canonical hyperplane Dirac distribution
$\delta(z_{m+1}, \overline{z_{m+1}})$, and the abstract $\mathcal{D}$-module solution-space API
for Sections 2.5 and 3.1 of Hiroyuki Ochiai, *A D-module approach to invariant distributions with
finitely many orbits* (`arXiv:2402.17340v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_17340.wirtingerReCoord`, `Papers.arxiv_2402_17340.wirtingerImCoord`,
  `Papers.arxiv_2402_17340.wirtingerReVec`, `Papers.arxiv_2402_17340.wirtingerImVec`,
  `Papers.arxiv_2402_17340.wirtingerXOp`, `Papers.arxiv_2402_17340.wirtingerDOp`,
  `Papers.arxiv_2402_17340.isWeylPair_wirtinger`, `Papers.arxiv_2402_17340.wirtingerAlgHom`.
- `Papers.arxiv_2402_17340.transportDistEquiv`,
  `Papers.arxiv_2402_17340.complexPairing_transportDistEquiv`,
  `Papers.arxiv_2402_17340.transportDistEquiv_wirtingerAlgHom`,
  `Papers.arxiv_2402_17340.dsupport_wirtingerAlgHom_subset`,
  `Papers.arxiv_2402_17340.wirtinger_mul_conj_smulLeftCLM`.
- `Papers.arxiv_2402_17340.splitLastCLE`, `Papers.arxiv_2402_17340.wirtingerDeltaBase`,
  `Papers.arxiv_2402_17340.wirtingerDelta`, `Papers.arxiv_2402_17340.wirtingerDelta_ne_zero`,
  `Papers.arxiv_2402_17340.wirtinger_X_last_smul_delta`,
  `Papers.arxiv_2402_17340.wirtinger_X_conj_last_smul_delta`,
  `Papers.arxiv_2402_17340.wirtinger_D_castSucc_smul_delta`,
  `Papers.arxiv_2402_17340.wirtinger_D_conj_castSucc_smul_delta`,
  `Papers.arxiv_2402_17340.dsupport_wirtingerDelta_subset`.
- `Papers.arxiv_2402_17340.instIsScalarTowerComplexWeylOfAlgHom`,
  `Papers.arxiv_2402_17340.solSpace`, `Papers.arxiv_2402_17340.solSpace_antitone`,
  `Papers.arxiv_2402_17340.homQuotientEquivSolSpace`,
  `Papers.arxiv_2402_17340.iSupIndep_solSpace_of_eigen`,
  `Papers.arxiv_2402_17340.injective_coeLinearMap_solSpace_of_eigen`.

## Source correspondence

- `main.tex` (§2.5, lines 574–616; §3.1, lines 783–801).

## Formalization Notes

None in the general Wirtinger framework and solution-space statements here (the $n = 3$
character and $\mathcal{I}_3$ erratum is documented in `Papers/arxiv_2402_17340/DModuleN3.lean`).
-/

public section

namespace Papers.arxiv_2402_17340

open LineDeriv
open scoped Distributions

/-! ### Coordinate functionals, basis vectors, and Wirtinger Weyl-algebra action -/

private noncomputable def smulLeftEnd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : TopologicalSpace.Opens E} {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    Module.End ℂ 𝓓'(Ω, ℂ) where
  toFun := Distribution.smulLeftCLM hg
  map_add' := map_add _
  map_smul' _ _ := by ext φ; simp [Distribution.smulLeftCLM_apply]

private lemma smulLeftEnd_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : TopologicalSpace.Opens E} {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (T : 𝓓'(Ω, ℂ)) :
    smulLeftEnd hg T = Distribution.smulLeftCLM hg T := rfl

private noncomputable def lineDerivEnd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : TopologicalSpace.Opens E} (v : E) : Module.End ℂ 𝓓'(Ω, ℂ) where
  toFun T := ∂_{v} T
  map_add' := LineDeriv.lineDerivOp_add v
  map_smul' _ _ := by ext φ; simp [Distribution.lineDerivOp_apply_apply]

private lemma smulLeftEnd_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : TopologicalSpace.Opens E} {g h : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    (smulLeftEnd hg : Module.End ℂ 𝓓'(Ω, ℂ)) * smulLeftEnd hh =
      smulLeftEnd hh * smulLeftEnd hg := by
  ext T φ
  change Distribution.smulLeftCLM hg (Distribution.smulLeftCLM hh T) φ =
    Distribution.smulLeftCLM hh (Distribution.smulLeftCLM hg T) φ
  rw [Distribution.smulLeftCLM_comm hg hh T]

private lemma lineDerivEnd_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : TopologicalSpace.Opens E} (v w : E) :
    (lineDerivEnd v : Module.End ℂ 𝓓'(Ω, ℂ)) * lineDerivEnd w =
      lineDerivEnd w * lineDerivEnd v := by
  ext T φ
  change (∂_{v} (∂_{w} T)) φ = (∂_{w} (∂_{v} T)) φ
  rw [Distribution.lineDerivOp_comm T v w]

private lemma lineDerivEnd_mul_smulLeftEnd_clm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : TopologicalSpace.Opens E} (v : E) (L : E →L[ℝ] ℝ) :
    (lineDerivEnd v : Module.End ℂ 𝓓'(Ω, ℂ)) * smulLeftEnd L.contDiff =
      smulLeftEnd L.contDiff * lineDerivEnd v + (L v : ℂ) • (1 : Module.End ℂ 𝓓'(Ω, ℂ)) := by
  ext T φ
  change (∂_{v} (Distribution.smulLeftCLM L.contDiff T)) φ =
    (Distribution.smulLeftCLM L.contDiff (∂_{v} T) + (L v : ℂ) • T) φ
  have hr : L v • T = (L v : ℂ) • T := by ext ψ; simp [Complex.real_smul]
  rw [Distribution.lineDerivOp_smulLeftCLM_clm L T v, hr, add_comm]

section WirtingerOperators

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Real part coordinate functional $x \mapsto \mathrm{Re}((e x)_k)$. -/
noncomputable def wirtingerReCoord (e : E ≃L[ℝ] (Fin n → ℂ)) (k : Fin n) : E →L[ℝ] ℝ :=
  Complex.reCLM.comp ((ContinuousLinearMap.proj k).comp e.toContinuousLinearMap)

/-- Definitional unfolding of `wirtingerReCoord`. -/
theorem wirtingerReCoord_def (e : E ≃L[ℝ] (Fin n → ℂ)) (k : Fin n) : wirtingerReCoord e k =
    Complex.reCLM.comp ((ContinuousLinearMap.proj k).comp e.toContinuousLinearMap) := by rfl

/-- Pointwise evaluation of `wirtingerReCoord`. -/
@[simp] theorem wirtingerReCoord_apply (e : E ≃L[ℝ] (Fin n → ℂ)) (k : Fin n) (x : E) :
    wirtingerReCoord e k x = (e x k).re := by rfl

/-- Imaginary part coordinate functional $x \mapsto \mathrm{Im}((e x)_k)$. -/
noncomputable def wirtingerImCoord (e : E ≃L[ℝ] (Fin n → ℂ)) (k : Fin n) : E →L[ℝ] ℝ :=
  Complex.imCLM.comp ((ContinuousLinearMap.proj k).comp e.toContinuousLinearMap)

/-- Definitional unfolding of `wirtingerImCoord`. -/
theorem wirtingerImCoord_def (e : E ≃L[ℝ] (Fin n → ℂ)) (k : Fin n) : wirtingerImCoord e k =
    Complex.imCLM.comp ((ContinuousLinearMap.proj k).comp e.toContinuousLinearMap) := by rfl

/-- Pointwise evaluation of `wirtingerImCoord`. -/
@[simp] theorem wirtingerImCoord_apply (e : E ≃L[ℝ] (Fin n → ℂ)) (k : Fin n) (x : E) :
    wirtingerImCoord e k x = (e x k).im := by rfl

/-- Real coordinate basis vector $e^{-1}(\mathbf{e}_k)$ in $E$. -/
noncomputable def wirtingerReVec (e : E ≃L[ℝ] (Fin n → ℂ)) (k : Fin n) : E :=
  e.symm (Pi.single k (1 : ℂ))

/-- Definitional unfolding of `wirtingerReVec`. -/
theorem wirtingerReVec_def (e : E ≃L[ℝ] (Fin n → ℂ)) (k : Fin n) :
    wirtingerReVec e k = e.symm (Pi.single k (1 : ℂ)) := by rfl

/-- Imaginary coordinate basis vector $e^{-1}(i \mathbf{e}_k)$ in $E$. -/
noncomputable def wirtingerImVec (e : E ≃L[ℝ] (Fin n → ℂ)) (k : Fin n) : E :=
  e.symm (Pi.single k Complex.I)

/-- Definitional unfolding of `wirtingerImVec`. -/
theorem wirtingerImVec_def (e : E ≃L[ℝ] (Fin n → ℂ)) (k : Fin n) :
    wirtingerImVec e k = e.symm (Pi.single k Complex.I) := by rfl

theorem wirtingerReCoord_reVec (e : E ≃L[ℝ] (Fin n → ℂ)) (j k : Fin n) :
    wirtingerReCoord e j (wirtingerReVec e k) = if j = k then 1 else 0 := by
  simp only [wirtingerReCoord_apply, wirtingerReVec, ContinuousLinearEquiv.apply_symm_apply,
    Pi.single_apply]
  split_ifs <;> simp

theorem wirtingerReCoord_imVec (e : E ≃L[ℝ] (Fin n → ℂ)) (j k : Fin n) :
    wirtingerReCoord e j (wirtingerImVec e k) = 0 := by
  simp only [wirtingerReCoord_apply, wirtingerImVec, ContinuousLinearEquiv.apply_symm_apply,
    Pi.single_apply]
  split_ifs <;> simp

theorem wirtingerImCoord_reVec (e : E ≃L[ℝ] (Fin n → ℂ)) (j k : Fin n) :
    wirtingerImCoord e j (wirtingerReVec e k) = 0 := by
  simp only [wirtingerImCoord_apply, wirtingerReVec, ContinuousLinearEquiv.apply_symm_apply,
    Pi.single_apply]
  split_ifs <;> simp

theorem wirtingerImCoord_imVec (e : E ≃L[ℝ] (Fin n → ℂ)) (j k : Fin n) :
    wirtingerImCoord e j (wirtingerImVec e k) = if j = k then 1 else 0 := by
  simp only [wirtingerImCoord_apply, wirtingerImVec, ContinuousLinearEquiv.apply_symm_apply,
    Pi.single_apply]
  split_ifs <;> simp

/-- Wirtinger coordinate multiplication operator on `𝓓'(⊤, ℂ)`: `z_k = x_k + i y_k` for
`Sum.inl k` and `z̄_k = x_k - i y_k` for `Sum.inr k`. -/
noncomputable def wirtingerXOp (e : E ≃L[ℝ] (Fin n → ℂ)) (i : Fin (n + n)) :
    Module.End ℂ 𝓓'((⊤ : TopologicalSpace.Opens E), ℂ) :=
  match finSumFinEquiv.symm i with
  | Sum.inl k =>
      smulLeftEnd (wirtingerReCoord e k).contDiff +
        Complex.I • smulLeftEnd (wirtingerImCoord e k).contDiff
  | Sum.inr k =>
      smulLeftEnd (wirtingerReCoord e k).contDiff -
        Complex.I • smulLeftEnd (wirtingerImCoord e k).contDiff

@[simp] theorem wirtingerXOp_castAdd_apply (e : E ≃L[ℝ] (Fin n → ℂ)) (k : Fin n)
    (T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℂ)) :
    wirtingerXOp e (Fin.castAdd n k) T =
      Distribution.smulLeftCLM (wirtingerReCoord e k).contDiff T +
        Complex.I • Distribution.smulLeftCLM (wirtingerImCoord e k).contDiff T := by
  rw [wirtingerXOp, finSumFinEquiv_symm_apply_castAdd]; rfl

theorem wirtingerXOp_natAdd_apply (e : E ≃L[ℝ] (Fin n → ℂ)) (k : Fin n)
    (T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℂ)) :
    wirtingerXOp e (Fin.natAdd n k) T =
      Distribution.smulLeftCLM (wirtingerReCoord e k).contDiff T -
        Complex.I • Distribution.smulLeftCLM (wirtingerImCoord e k).contDiff T := by
  rw [wirtingerXOp, finSumFinEquiv_symm_apply_natAdd]; rfl

/-- Wirtinger differential operator on `𝓓'(⊤, ℂ)`:
`∂/∂z_k = (1/2) (∂_{x_k} - i ∂_{y_k})` for `Sum.inl k` and
`∂/∂z̄_k = (1/2) (∂_{x_k} + i ∂_{y_k})` for `Sum.inr k`. -/
noncomputable def wirtingerDOp (e : E ≃L[ℝ] (Fin n → ℂ)) (i : Fin (n + n)) :
    Module.End ℂ 𝓓'((⊤ : TopologicalSpace.Opens E), ℂ) :=
  match finSumFinEquiv.symm i with
  | Sum.inl k =>
      (2 : ℂ)⁻¹ •
        (lineDerivEnd (wirtingerReVec e k) - Complex.I • lineDerivEnd (wirtingerImVec e k))
  | Sum.inr k =>
      (2 : ℂ)⁻¹ •
        (lineDerivEnd (wirtingerReVec e k) + Complex.I • lineDerivEnd (wirtingerImVec e k))

@[simp] theorem wirtingerDOp_castAdd_apply (e : E ≃L[ℝ] (Fin n → ℂ)) (k : Fin n)
    (T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℂ)) :
    wirtingerDOp e (Fin.castAdd n k) T =
      (2 : ℂ)⁻¹ • (∂_{wirtingerReVec e k} T - Complex.I • ∂_{wirtingerImVec e k} T) := by
  rw [wirtingerDOp, finSumFinEquiv_symm_apply_castAdd]; rfl

theorem wirtingerDOp_natAdd_apply (e : E ≃L[ℝ] (Fin n → ℂ)) (k : Fin n)
    (T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℂ)) :
    wirtingerDOp e (Fin.natAdd n k) T =
      (2 : ℂ)⁻¹ • (∂_{wirtingerReVec e k} T + Complex.I • ∂_{wirtingerImVec e k} T) := by
  rw [wirtingerDOp, finSumFinEquiv_symm_apply_natAdd]; rfl

private lemma isWeylPair_wirtinger_d_mul_x (e : E ≃L[ℝ] (Fin n → ℂ)) (i j : Fin (n + n)) :
    wirtingerDOp e i * wirtingerXOp e j =
      wirtingerXOp e j * wirtingerDOp e i + if i = j then 1 else 0 := by
  have hcomm_re_re (a b : Fin n) :
      (lineDerivEnd (wirtingerReVec e a) : Module.End ℂ 𝓓'((⊤ : TopologicalSpace.Opens E), ℂ)) *
          smulLeftEnd (wirtingerReCoord e b).contDiff =
        smulLeftEnd (wirtingerReCoord e b).contDiff * lineDerivEnd (wirtingerReVec e a) +
          (if b = a then (1 : ℂ) else 0) • 1 := by
    rw [lineDerivEnd_mul_smulLeftEnd_clm, wirtingerReCoord_reVec]; split_ifs <;> simp
  have hcomm_re_im (a b : Fin n) :
      (lineDerivEnd (wirtingerReVec e a) : Module.End ℂ 𝓓'((⊤ : TopologicalSpace.Opens E), ℂ)) *
          smulLeftEnd (wirtingerImCoord e b).contDiff =
        smulLeftEnd (wirtingerImCoord e b).contDiff * lineDerivEnd (wirtingerReVec e a) := by
    rw [lineDerivEnd_mul_smulLeftEnd_clm, wirtingerImCoord_reVec]; simp
  have hcomm_im_re (a b : Fin n) :
      (lineDerivEnd (wirtingerImVec e a) : Module.End ℂ 𝓓'((⊤ : TopologicalSpace.Opens E), ℂ)) *
          smulLeftEnd (wirtingerReCoord e b).contDiff =
        smulLeftEnd (wirtingerReCoord e b).contDiff * lineDerivEnd (wirtingerImVec e a) := by
    rw [lineDerivEnd_mul_smulLeftEnd_clm, wirtingerReCoord_imVec]; simp
  have hcomm_im_im (a b : Fin n) :
      (lineDerivEnd (wirtingerImVec e a) : Module.End ℂ 𝓓'((⊤ : TopologicalSpace.Opens E), ℂ)) *
          smulLeftEnd (wirtingerImCoord e b).contDiff =
        smulLeftEnd (wirtingerImCoord e b).contDiff * lineDerivEnd (wirtingerImVec e a) +
          (if b = a then (1 : ℂ) else 0) • 1 := by
    rw [lineDerivEnd_mul_smulLeftEnd_clm, wirtingerImCoord_imVec]; split_ifs <;> simp
  have hgen (a b : Fin n) (s₁ s₂ : ℂ) :
      ((2 : ℂ)⁻¹ • ((lineDerivEnd (wirtingerReVec e a) :
          Module.End ℂ 𝓓'((⊤ : TopologicalSpace.Opens E), ℂ)) +
          s₁ • lineDerivEnd (wirtingerImVec e a))) *
          (smulLeftEnd (wirtingerReCoord e b).contDiff +
            s₂ • smulLeftEnd (wirtingerImCoord e b).contDiff) =
        (smulLeftEnd (wirtingerReCoord e b).contDiff +
            s₂ • smulLeftEnd (wirtingerImCoord e b).contDiff) *
          ((2 : ℂ)⁻¹ • (lineDerivEnd (wirtingerReVec e a) +
            s₁ • lineDerivEnd (wirtingerImVec e a))) +
          (if b = a then (2 : ℂ)⁻¹ * (1 + s₁ * s₂) else 0) • 1 := by
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      add_mul, mul_add, smul_add, smul_smul]
    rw [hcomm_re_re a b, hcomm_re_im a b, hcomm_im_re a b, hcomm_im_im a b]
    by_cases hba : b = a
    · simp only [hba, ↓reduceIte, one_smul, smul_add]; module
    · simp only [hba, ↓reduceIte, zero_smul, add_zero]; module
  obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective j
  · rw [wirtingerDOp, finSumFinEquiv.symm_apply_apply, wirtingerXOp,
      finSumFinEquiv.symm_apply_apply]
    dsimp only; rw [sub_eq_add_neg, ← neg_smul, hgen a b (-Complex.I) Complex.I]
    by_cases hab : a = b
    · subst hab; simp; norm_num
    · simp [hab, Ne.symm hab]
  · rw [wirtingerDOp, finSumFinEquiv.symm_apply_apply, wirtingerXOp,
      finSumFinEquiv.symm_apply_apply]
    dsimp only; simp only [sub_eq_add_neg, ← neg_smul, hgen a b (-Complex.I) (-Complex.I)]
    have hne : finSumFinEquiv (Sum.inl a) ≠ finSumFinEquiv (Sum.inr b) :=
      finSumFinEquiv.injective.ne (by simp)
    rw [show (if finSumFinEquiv (Sum.inl a) = finSumFinEquiv (Sum.inr b) then
      (1 : Module.End ℂ 𝓓'((⊤ : TopologicalSpace.Opens E), ℂ)) else 0) = 0 from
      ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]
    simp
  · rw [wirtingerDOp, finSumFinEquiv.symm_apply_apply, wirtingerXOp,
      finSumFinEquiv.symm_apply_apply]
    dsimp only; rw [hgen a b Complex.I Complex.I]
    have hne : finSumFinEquiv (Sum.inr a) ≠ finSumFinEquiv (Sum.inl b) :=
      finSumFinEquiv.injective.ne (by simp)
    rw [show (if finSumFinEquiv (Sum.inr a) = finSumFinEquiv (Sum.inl b) then
      (1 : Module.End ℂ 𝓓'((⊤ : TopologicalSpace.Opens E), ℂ)) else 0) = 0 from
      ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]
    simp
  · rw [wirtingerDOp, finSumFinEquiv.symm_apply_apply, wirtingerXOp,
      finSumFinEquiv.symm_apply_apply]
    dsimp only; rw [sub_eq_add_neg, ← neg_smul, hgen a b Complex.I (-Complex.I)]
    by_cases hab : a = b
    · subst hab; simp; norm_num
    · simp [hab, Ne.symm hab]

/-- The Wirtinger multiplication and differentiation operators form a Weyl pair in
`Module.End ℂ 𝓓'(⊤, ℂ)`. -/
theorem isWeylPair_wirtinger (e : E ≃L[ℝ] (Fin n → ℂ)) :
    IsWeylPair (wirtingerXOp e) (wirtingerDOp e) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · dsimp [wirtingerXOp]
    rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;>
      simp only [add_mul, mul_add, sub_mul, mul_sub, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_add, smul_sub,
        smulLeftEnd_comm (wirtingerReCoord e a).contDiff,
        smulLeftEnd_comm (wirtingerImCoord e a).contDiff] <;> module
  · dsimp [wirtingerDOp]
    rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;>
      simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, add_mul, mul_add, sub_mul,
        mul_sub, smul_add, smul_sub, lineDerivEnd_comm (wirtingerReVec e a),
        lineDerivEnd_comm (wirtingerImVec e a)] <;> module
  · simpa [hij] using isWeylPair_wirtinger_d_mul_x e i j
  · simpa using isWeylPair_wirtinger_d_mul_x e i i

/-- The canonical $\mathbb{C}$-algebra homomorphism from `WeylAlgebra ℂ (Fin (n + n))` to
`Module.End ℂ 𝓓'(⊤, ℂ)` induced by the Wirtinger operators for `e : E ≃L[ℝ] (Fin n → ℂ)`. -/
noncomputable def wirtingerAlgHom (e : E ≃L[ℝ] (Fin n → ℂ)) :
    WeylAlgebra ℂ (Fin (n + n)) →ₐ[ℂ] Module.End ℂ 𝓓'((⊤ : TopologicalSpace.Opens E), ℂ) :=
  WeylAlgebra.lift ℂ ⟨(wirtingerXOp e, wirtingerDOp e), isWeylPair_wirtinger e⟩

/-- Definitional unfolding of `wirtingerAlgHom`. -/
theorem wirtingerAlgHom_def (e : E ≃L[ℝ] (Fin n → ℂ)) : wirtingerAlgHom e =
    WeylAlgebra.lift ℂ ⟨(wirtingerXOp e, wirtingerDOp e), isWeylPair_wirtinger e⟩ := by rfl

@[simp] theorem wirtingerAlgHom_X (e : E ≃L[ℝ] (Fin n → ℂ)) (i : Fin (n + n)) :
    wirtingerAlgHom e (WeylAlgebra.X ℂ i) = wirtingerXOp e i := WeylAlgebra.lift_X _ i

@[simp] theorem wirtingerAlgHom_D (e : E ≃L[ℝ] (Fin n → ℂ)) (i : Fin (n + n)) :
    wirtingerAlgHom e (WeylAlgebra.D ℂ i) = wirtingerDOp e i := WeylAlgebra.lift_D _ i

end WirtingerOperators

/-! ### Transport equivalence, functoriality, support, and $|z_k|^2$ -/

section TransportAndSupport

/-- Complex-linear equivalence transporting distributions along a continuous linear equivalence
`e : E ≃L[ℝ] E'` without Jacobian factor. -/
noncomputable def transportDistEquiv {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (e : E ≃L[ℝ] E') :
    𝓓'((⊤ : TopologicalSpace.Opens E'), ℂ) ≃ₗ[ℂ] 𝓓'((⊤ : TopologicalSpace.Opens E), ℂ) where
  toFun := Distribution.transportCLM e (Set.mapsTo_univ e _)
  invFun := Distribution.transportCLM e.symm (Set.mapsTo_univ e.symm _)
  left_inv := Distribution.transportCLM_symm_transportCLM e (Set.mapsTo_univ e _)
    (Set.mapsTo_univ e.symm _)
  right_inv := Distribution.transportCLM_transportCLM_symm e (Set.mapsTo_univ e _)
    (Set.mapsTo_univ e.symm _)
  map_add' := map_add _
  map_smul' _ _ := by ext φ; simp [Distribution.transportCLM_apply]

/-- Definitional unfolding of `transportDistEquiv`. -/
theorem transportDistEquiv_def {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (e : E ≃L[ℝ] E')
    (T : 𝓓'((⊤ : TopologicalSpace.Opens E'), ℂ)) :
    transportDistEquiv e T = Distribution.transportCLM e (Set.mapsTo_univ e _) T := by rfl

@[simp] theorem transportDistEquiv_apply {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (e : E ≃L[ℝ] E')
    (T : 𝓓'((⊤ : TopologicalSpace.Opens E'), ℂ)) (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) :
    transportDistEquiv e T φ = T (e.transportTestFunction (Set.mapsTo_univ e _) φ) := by
  rw [transportDistEquiv_def, Distribution.transportCLM_apply]

@[simp] theorem transportDistEquiv_symm_apply {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] (e : E ≃L[ℝ] E')
    (T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℂ)) (φ : 𝓓((⊤ : TopologicalSpace.Opens E'), ℝ)) :
    (transportDistEquiv e).symm T φ =
      T (e.symm.transportTestFunction (Set.mapsTo_univ e.symm _) φ) := by
  change Distribution.transportCLM e.symm (Set.mapsTo_univ e.symm _) T φ = _
  rw [Distribution.transportCLM_apply]

/-- Compatibility of `transportDistEquiv` with complex test-function pairing. -/
theorem complexPairing_transportDistEquiv {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] (e : E ≃L[ℝ] E')
    (T : 𝓓'((⊤ : TopologicalSpace.Opens E'), ℂ)) (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℂ)) :
    (transportDistEquiv e T).complexPairing φ =
      T.complexPairing (e.transportTestFunction (Set.mapsTo_univ e _) φ) := by
  rw [transportDistEquiv_def]
  exact Distribution.complexPairing_transportCLM e (Set.mapsTo_univ e _) T φ

private lemma transportDistEquiv_smulLeftCLM {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] (e : E ≃L[ℝ] E')
    {g : E' → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (T : 𝓓'((⊤ : TopologicalSpace.Opens E'), ℂ)) :
    transportDistEquiv e (Distribution.smulLeftCLM hg T) =
      Distribution.smulLeftCLM (hg.comp (e.contDiff : ContDiff ℝ (⊤ : ℕ∞) e))
        (transportDistEquiv e T) := by
  ext φ
  rw [transportDistEquiv_apply, Distribution.smulLeftCLM_apply, Distribution.smulLeftCLM_apply,
    transportDistEquiv_apply]
  congr 1; ext y; simp

private lemma transportDistEquiv_lineDerivOp {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] (e : E ≃L[ℝ] E')
    (v : E) (T : 𝓓'((⊤ : TopologicalSpace.Opens E'), ℂ)) :
    transportDistEquiv e (∂_{e v} T) = ∂_{v} (transportDistEquiv e T) := by
  ext φ
  rw [transportDistEquiv_apply, Distribution.lineDerivOp_apply_apply,
    Distribution.lineDerivOp_apply_apply, transportDistEquiv_apply]
  congr 1; ext y
  have h1 : DifferentiableAt ℝ
      (e.transportTestFunction (Ω := (⊤ : TopologicalSpace.Opens E'))
        (Set.mapsTo_univ e _) φ : E' → ℝ) y :=
    ((e.transportTestFunction (Ω := (⊤ : TopologicalSpace.Opens E'))
      (Set.mapsTo_univ e _) φ).contDiff.differentiable (by simp)) y
  have h2 : DifferentiableAt ℝ (φ : E → ℝ) (e.symm y) :=
    (φ.contDiff.differentiable (by simp)) (e.symm y)
  simp only [FunLike.coe_neg, Pi.neg_apply, TestFunction.lineDerivOp_eq_lineDerivCLM ℝ,
    TestFunction.lineDerivCLM_apply_of_le le_top, h1.lineDeriv_eq_fderiv, h2.lineDeriv_eq_fderiv,
    ContinuousLinearEquiv.fderiv_transportTestFunction, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.transportTestFunction_apply]

/-- Intertwining of `wirtingerAlgHom` with linear transport `transportDistEquiv`. -/
theorem transportDistEquiv_wirtingerAlgHom {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : E ≃L[ℝ] (Fin n → ℂ)) (P : WeylAlgebra ℂ (Fin (n + n)))
    (T : 𝓓'((⊤ : TopologicalSpace.Opens (Fin n → ℂ)), ℂ)) :
    transportDistEquiv e
        (wirtingerAlgHom (ContinuousLinearEquiv.refl ℝ (Fin n → ℂ)) P T) =
      wirtingerAlgHom e P (transportDistEquiv e T) := by
  induction P using WeylAlgebra.induction_on generalizing T with
  | halg r => simp [Algebra.algebraMap_eq_smul_one]
  | hX i =>
    obtain ⟨k | k, rfl⟩ := finSumFinEquiv.surjective i
    · rw [wirtingerAlgHom_X, wirtingerAlgHom_X, finSumFinEquiv_apply_left,
        wirtingerXOp_castAdd_apply, wirtingerXOp_castAdd_apply, map_add, map_smul,
        transportDistEquiv_smulLeftCLM, transportDistEquiv_smulLeftCLM]; rfl
    · rw [wirtingerAlgHom_X, wirtingerAlgHom_X, finSumFinEquiv_apply_right,
        wirtingerXOp_natAdd_apply, wirtingerXOp_natAdd_apply, map_sub, map_smul,
        transportDistEquiv_smulLeftCLM, transportDistEquiv_smulLeftCLM]; rfl
  | hD i =>
    obtain ⟨k | k, rfl⟩ := finSumFinEquiv.surjective i <;>
      have hre : wirtingerReVec (ContinuousLinearEquiv.refl ℝ (Fin n → ℂ)) k =
          e (wirtingerReVec e k) := by simp [wirtingerReVec]
    · have him : wirtingerImVec (ContinuousLinearEquiv.refl ℝ (Fin n → ℂ)) k =
          e (wirtingerImVec e k) := by simp [wirtingerImVec]
      rw [wirtingerAlgHom_D, wirtingerAlgHom_D, finSumFinEquiv_apply_left,
        wirtingerDOp_castAdd_apply, wirtingerDOp_castAdd_apply, map_smul, map_sub, map_smul,
        hre, him, transportDistEquiv_lineDerivOp, transportDistEquiv_lineDerivOp]
    · have him : wirtingerImVec (ContinuousLinearEquiv.refl ℝ (Fin n → ℂ)) k =
          e (wirtingerImVec e k) := by simp [wirtingerImVec]
      rw [wirtingerAlgHom_D, wirtingerAlgHom_D, finSumFinEquiv_apply_right,
        wirtingerDOp_natAdd_apply, wirtingerDOp_natAdd_apply, map_smul, map_add, map_smul,
        hre, him, transportDistEquiv_lineDerivOp, transportDistEquiv_lineDerivOp]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hmul a b ha hb => rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ha, hb]

private lemma dsupport_add_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : TopologicalSpace.Opens E} (T S : 𝓓'(Ω, ℂ)) :
    Distribution.dsupport (T + S) ⊆ Distribution.dsupport T ∪ Distribution.dsupport S := by
  refine Set.compl_subset_compl.mp fun x hx ↦ ?_
  rw [Set.mem_compl_iff, Set.mem_union, not_or, Distribution.notMem_dsupport_iff,
    Distribution.notMem_dsupport_iff] at hx
  obtain ⟨⟨s, hs, hso, hxs⟩, ⟨t, ht, hto, hxt⟩⟩ := hx
  rw [Set.mem_compl_iff, Distribution.notMem_dsupport_iff]
  refine ⟨s ∩ t, fun φ hφ ↦ ?_, hso.inter hto, hxs, hxt⟩
  simp [hs φ (hφ.trans Set.inter_subset_left), ht φ (hφ.trans Set.inter_subset_right)]

private lemma dsupport_smul_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : TopologicalSpace.Opens E} (c : ℂ) (T : 𝓓'(Ω, ℂ)) :
    Distribution.dsupport (c • T) ⊆ Distribution.dsupport T :=
  Distribution.dsupport_subset_dsupport fun _ _ hT φ hφ ↦ by simp [hT φ hφ]

private lemma dsupport_sub_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : TopologicalSpace.Opens E} (T S : 𝓓'(Ω, ℂ)) :
    Distribution.dsupport (T - S) ⊆ Distribution.dsupport T ∪ Distribution.dsupport S := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ S]
  exact (dsupport_add_subset T ((-1 : ℂ) • S)).trans (Set.union_subset Set.subset_union_left
    ((dsupport_smul_subset (-1) S).trans Set.subset_union_right))

/-- Differential operators in the Wirtinger Weyl algebra do not enlarge distributional support. -/
theorem dsupport_wirtingerAlgHom_subset {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : E ≃L[ℝ] (Fin n → ℂ)) (P : WeylAlgebra ℂ (Fin (n + n)))
    (T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℂ)) :
    Distribution.dsupport (wirtingerAlgHom e P T) ⊆ Distribution.dsupport T := by
  induction P using WeylAlgebra.induction_on generalizing T with
  | halg r => simpa [Algebra.algebraMap_eq_smul_one] using dsupport_smul_subset r T
  | hX i =>
    obtain ⟨k | k, rfl⟩ := finSumFinEquiv.surjective i
    · rw [wirtingerAlgHom_X, finSumFinEquiv_apply_left, wirtingerXOp_castAdd_apply]
      exact (dsupport_add_subset _ _).trans (Set.union_subset
        ((Distribution.dsupport_smulLeftCLM_subset_inter _ _).trans Set.inter_subset_right)
        ((dsupport_smul_subset _ _).trans
          ((Distribution.dsupport_smulLeftCLM_subset_inter _ _).trans Set.inter_subset_right)))
    · rw [wirtingerAlgHom_X, finSumFinEquiv_apply_right, wirtingerXOp_natAdd_apply]
      exact (dsupport_sub_subset _ _).trans (Set.union_subset
        ((Distribution.dsupport_smulLeftCLM_subset_inter _ _).trans Set.inter_subset_right)
        ((dsupport_smul_subset _ _).trans
          ((Distribution.dsupport_smulLeftCLM_subset_inter _ _).trans Set.inter_subset_right)))
  | hD i =>
    obtain ⟨k | k, rfl⟩ := finSumFinEquiv.surjective i
    · rw [wirtingerAlgHom_D, finSumFinEquiv_apply_left, wirtingerDOp_castAdd_apply]
      exact (dsupport_smul_subset _ _).trans ((dsupport_sub_subset _ _).trans
        (Set.union_subset (Distribution.dsupport_lineDerivOp_subset _)
          ((dsupport_smul_subset _ _).trans (Distribution.dsupport_lineDerivOp_subset _))))
    · rw [wirtingerAlgHom_D, finSumFinEquiv_apply_right, wirtingerDOp_natAdd_apply]
      exact (dsupport_smul_subset _ _).trans ((dsupport_add_subset _ _).trans
        (Set.union_subset (Distribution.dsupport_lineDerivOp_subset _)
          ((dsupport_smul_subset _ _).trans (Distribution.dsupport_lineDerivOp_subset _))))
  | hadd a b ha hb =>
    simp only [map_add, LinearMap.add_apply]
    exact (dsupport_add_subset _ _).trans (Set.union_subset (ha T) (hb T))
  | hmul a b ha hb =>
    rw [map_mul, mul_apply_eq_comp]; exact (ha (wirtingerAlgHom e b T)).trans (hb T)

/-- Action of $z_k \overline{z_k}$ in the Wirtinger algebra equals smooth multiplication by
$|z_k|^2 = x_k^2 + y_k^2$. -/
theorem wirtinger_mul_conj_smulLeftCLM {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : E ≃L[ℝ] (Fin n → ℂ)) (k : Fin n)
    (T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℂ)) :
    wirtingerAlgHom e (WeylAlgebra.X ℂ (Fin.castAdd n k) * WeylAlgebra.X ℂ (Fin.natAdd n k)) T =
      Distribution.smulLeftCLM
        ((((wirtingerReCoord e k).contDiff :
            ContDiff ℝ (⊤ : ℕ∞) (wirtingerReCoord e k)).pow 2).add
          (((wirtingerImCoord e k).contDiff :
            ContDiff ℝ (⊤ : ℕ∞) (wirtingerImCoord e k)).pow 2))
        T := by
  have hre : ContDiff ℝ (⊤ : ℕ∞) (wirtingerReCoord e k) := (wirtingerReCoord e k).contDiff
  have him : ContDiff ℝ (⊤ : ℕ∞) (wirtingerImCoord e k) := (wirtingerImCoord e k).contDiff
  have hmul :
      wirtingerXOp e (Fin.castAdd n k) * wirtingerXOp e (Fin.natAdd n k) =
        smulLeftEnd hre * smulLeftEnd hre + smulLeftEnd him * smulLeftEnd him := by
    rw [wirtingerXOp, finSumFinEquiv_symm_apply_castAdd,
      wirtingerXOp, finSumFinEquiv_symm_apply_natAdd]
    dsimp only
    simp only [add_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add,
      smul_smul, Complex.I_mul_I, smulLeftEnd_comm hre him]
    module
  rw [map_mul, wirtingerAlgHom_X, wirtingerAlgHom_X, mul_apply_eq_comp]
  change (wirtingerXOp e (Fin.castAdd n k) * wirtingerXOp e (Fin.natAdd n k)) T = _
  rw [hmul, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp]
  simp only [smulLeftEnd_apply]
  rw [Distribution.smulLeftCLM_smulLeftCLM, Distribution.smulLeftCLM_smulLeftCLM,
    ← Distribution.smulLeftCLM_add]
  ext φ; simp only [Distribution.smulLeftCLM_apply]; congr 1; ext x; simp [sq]

end TransportAndSupport

/-! ### Canonical hyperplane Dirac distribution $\delta(z_{m+1}, \overline{z_{m+1}})$ -/

section HyperplaneDelta

/-- Continuous $\mathbb{R}$-linear equivalence splitting off the last coordinate of
`Fin (m + 1) → ℂ`. -/
noncomputable def splitLastCLE (m : ℕ) : (Fin (m + 1) → ℂ) ≃L[ℝ] ((Fin m → ℂ) × ℂ) where
  toFun w := (Fin.init w, w (Fin.last m))
  invFun p := Fin.snoc p.1 p.2
  left_inv w := Fin.snoc_init_self w
  right_inv p := Prod.ext (by ext i; simp [Fin.init]) (by simp)
  map_add' _ _ := by ext i <;> simp [Fin.init]
  map_smul' _ _ := by ext i <;> simp [Fin.init]
  continuous_toFun :=
    Continuous.prodMk (continuous_pi fun _ ↦ continuous_apply _) (continuous_apply _)
  continuous_invFun := by
    refine continuous_pi fun i ↦ ?_
    induction i using Fin.lastCases with
    | last => simpa using continuous_snd
    | cast j => simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp continuous_fst

@[simp] theorem splitLastCLE_apply (m : ℕ) (w : Fin (m + 1) → ℂ) :
    splitLastCLE m w = (Fin.init w, w (Fin.last m)) := by rfl

@[simp] theorem splitLastCLE_symm_apply (m : ℕ) (p : (Fin m → ℂ) × ℂ) :
    (splitLastCLE m).symm p = Fin.snoc p.1 p.2 := by rfl

/-- Canonical hyperplane Dirac distribution $\delta(z_{m+1}, \overline{z_{m+1}}) =
\frac{1}{-2i} (1 \otimes \delta_0)$ on $\mathbb{C}^{m+1}$. -/
noncomputable def wirtingerDeltaBase (m : ℕ) :
    𝓓'((⊤ : TopologicalSpace.Opens (Fin (m + 1) → ℂ)), ℂ) :=
  ((1 : ℂ) / (-2 * Complex.I)) •
    Distribution.transportCLM (splitLastCLE m) (Set.mapsTo_univ _ _)
      ((Distribution.ofFun ⊤ (fun _ ↦ (1 : ℂ)) MeasureTheory.volume ⊤).tensorProduct
        (Distribution.mapCLM Complex.ofRealCLM
          (Distribution.delta (0 : ℂ) : 𝓓'((⊤ : TopologicalSpace.Opens ℂ), ℝ)))
        (V := (⊤ : TopologicalSpace.Opens ((Fin m → ℂ) × ℂ))) Set.univ_prod_univ.ge)

/-- Definitional unfolding of `wirtingerDeltaBase`. -/
theorem wirtingerDeltaBase_def (m : ℕ) : wirtingerDeltaBase m = ((1 : ℂ) / (-2 * Complex.I)) •
    Distribution.transportCLM (splitLastCLE m) (Set.mapsTo_univ _ _)
      ((Distribution.ofFun ⊤ (fun _ ↦ (1 : ℂ)) MeasureTheory.volume ⊤).tensorProduct
        (Distribution.mapCLM Complex.ofRealCLM
          (Distribution.delta (0 : ℂ) : 𝓓'((⊤ : TopologicalSpace.Opens ℂ), ℝ)))
        (V := (⊤ : TopologicalSpace.Opens ((Fin m → ℂ) × ℂ))) Set.univ_prod_univ.ge) := by rfl

/-- Canonical hyperplane Dirac distribution $\delta(z_{m+1}, \overline{z_{m+1}})$ on $E$ along
$e : E \simeq_{\mathbb{R}} \mathbb{C}^{m+1}$. -/
noncomputable def wirtingerDelta {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] (Fin (m + 1) → ℂ)) : 𝓓'((⊤ : TopologicalSpace.Opens E), ℂ) :=
  transportDistEquiv e (wirtingerDeltaBase m)

/-- Definitional unfolding of `wirtingerDelta`. -/
theorem wirtingerDelta_def {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] (Fin (m + 1) → ℂ)) :
    wirtingerDelta e = transportDistEquiv e (wirtingerDeltaBase m) := by rfl

/-- The hyperplane Dirac distribution `wirtingerDelta e` is nonzero. -/
theorem wirtingerDelta_ne_zero {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] (Fin (m + 1) → ℂ)) : wirtingerDelta e ≠ 0 := by
  intro h0
  have hbase : wirtingerDeltaBase m = 0 :=
    (transportDistEquiv e).injective (by simpa [wirtingerDelta_def] using h0)
  rw [wirtingerDeltaBase] at hbase
  have htrans := (smul_eq_zero.mp hbase).resolve_left (by norm_num [Complex.I_ne_zero])
  have htp :
      (Distribution.ofFun ⊤ (fun _ ↦ (1 : ℂ)) MeasureTheory.volume ⊤).tensorProduct
        (Distribution.mapCLM Complex.ofRealCLM
          (Distribution.delta (0 : ℂ) : 𝓓'((⊤ : TopologicalSpace.Opens ℂ), ℝ)))
        (V := (⊤ : TopologicalSpace.Opens ((Fin m → ℂ) × ℂ))) Set.univ_prod_univ.ge = 0 := by
    have hinv := congrArg (Distribution.transportCLM (splitLastCLE m).symm
      (Set.mapsTo_univ (splitLastCLE m).symm (⊤ : TopologicalSpace.Opens ((Fin m → ℂ) × ℂ))))
      htrans
    simpa [Distribution.transportCLM_symm_transportCLM] using hinv
  obtain ⟨φ, -, -, hφint⟩ := TestFunction.exists_nonneg_integral_eq_one (E := Fin m → ℂ)
    (Ω := (⊤ : TopologicalSpace.Opens (Fin m → ℂ))) (n := ⊤)
    (μ := MeasureTheory.volume) isOpen_univ Set.univ_nonempty Set.Subset.rfl
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let ψ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℝ) :=
    ⟨b, b.contDiff, b.hasCompactSupport, Set.subset_univ _⟩
  have hψ0 : ψ 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  have heval := congrArg (fun T : 𝓓'((⊤ : TopologicalSpace.Opens ((Fin m → ℂ) × ℂ)), ℂ) ↦
    T (TestFunction.prodSMulCLM ψ Set.univ_prod_univ.le φ)) htp
  rw [Distribution.tensorProduct_prodSMulCLM, zero_apply] at heval
  have hS : Distribution.ofFun (⊤ : TopologicalSpace.Opens (Fin m → ℂ))
      (fun _ ↦ (1 : ℂ)) MeasureTheory.volume ⊤ φ = 1 := by
    rw [Distribution.ofFun_apply (MeasureTheory.locallyIntegrableOn_const (1 : ℂ))]
    simp [Complex.real_smul, integral_complex_ofReal, hφint]
  have hT : Distribution.mapCLM Complex.ofRealCLM
      (Distribution.delta (0 : ℂ) : 𝓓'((⊤ : TopologicalSpace.Opens ℂ), ℝ)) ψ = 1 := by
    simp [hψ0]
  rw [hS, hT, one_mul] at heval; exact one_ne_zero heval

private lemma smulLeftCLM_smul_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : TopologicalSpace.Opens E} {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (c : ℂ)
    (T : 𝓓'(Ω, ℂ)) :
    Distribution.smulLeftCLM hg (c • T) = c • Distribution.smulLeftCLM hg T := by
  ext φ; simp [Distribution.smulLeftCLM_apply]

private lemma lineDerivOp_smul_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : TopologicalSpace.Opens E} (c : ℂ) (v : E) (T : 𝓓'(Ω, ℂ)) :
    ∂_{v} (c • T) = c • ∂_{v} T := by ext φ; simp [Distribution.lineDerivOp_apply_apply]

private lemma smulLeftCLM_eq_zero_of_last_eq_zero {m : ℕ} {g : (Fin (m + 1) → ℂ) → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hg0 : ∀ w, w (Fin.last m) = 0 → g w = 0) :
    Distribution.smulLeftCLM hg (wirtingerDeltaBase m) = 0 := by
  rw [wirtingerDeltaBase, smulLeftCLM_smul_complex]
  ext φ
  rw [smul_apply, Distribution.smulLeftCLM_apply, Distribution.transportCLM_apply,
    Distribution.tensorProduct_apply]
  have hpart :
      (Distribution.mapCLM Complex.ofRealCLM
          (Distribution.delta (0 : ℂ) : 𝓓'((⊤ : TopologicalSpace.Opens ℂ), ℝ))).partialPairing
        (Ω := (⊤ : TopologicalSpace.Opens (Fin m → ℂ)))
        (V := (⊤ : TopologicalSpace.Opens ((Fin m → ℂ) × ℂ))) Set.univ_prod_univ.ge
        ((splitLastCLE m).transportTestFunction (Set.mapsTo_univ _ _)
          (TestFunction.smulLeftCLM hg φ)) = 0 := by
    ext y
    simp only [Distribution.partialPairing_apply, Distribution.mapCLM_apply,
      Distribution.delta_apply, TestFunction.sliceRight_apply,
      ContinuousLinearEquiv.transportTestFunction_apply, splitLastCLE_symm_apply,
      TestFunction.smulLeftCLM_apply, smul_eq_mul, FunLike.coe_zero, Pi.zero_apply]
    rw [hg0 (Fin.snoc y 0) (Fin.snoc_last _ _), zero_mul, map_zero]
  simp [hpart]

private lemma wirtinger_re_im_last_delta (m : ℕ) :
    Distribution.smulLeftCLM (wirtingerReCoord
      (ContinuousLinearEquiv.refl ℝ (Fin (m + 1) → ℂ)) (Fin.last m)).contDiff
      (wirtingerDeltaBase m) = 0 ∧
    Distribution.smulLeftCLM (wirtingerImCoord
      (ContinuousLinearEquiv.refl ℝ (Fin (m + 1) → ℂ)) (Fin.last m)).contDiff
      (wirtingerDeltaBase m) = 0 :=
  ⟨smulLeftCLM_eq_zero_of_last_eq_zero _ fun _ hw ↦ by simp [hw],
   smulLeftCLM_eq_zero_of_last_eq_zero _ fun _ hw ↦ by simp [hw]⟩

/-- Multiplication by $z_{m+1}$ annihilates `wirtingerDelta e`. -/
theorem wirtinger_X_last_smul_delta {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] (Fin (m + 1) → ℂ)) :
    wirtingerAlgHom e (WeylAlgebra.X ℂ (Fin.castAdd (m + 1) (Fin.last m)))
        (wirtingerDelta e) = 0 := by
  obtain ⟨hre, him⟩ := wirtinger_re_im_last_delta m
  rw [wirtingerDelta_def, ← transportDistEquiv_wirtingerAlgHom, wirtingerAlgHom_X,
    wirtingerXOp_castAdd_apply, hre, him, smul_zero, add_zero, map_zero]

/-- Multiplication by $\overline{z_{m+1}}$ annihilates `wirtingerDelta e`. -/
theorem wirtinger_X_conj_last_smul_delta {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : E ≃L[ℝ] (Fin (m + 1) → ℂ)) :
    wirtingerAlgHom e (WeylAlgebra.X ℂ (Fin.natAdd (m + 1) (Fin.last m)))
        (wirtingerDelta e) = 0 := by
  obtain ⟨hre, him⟩ := wirtinger_re_im_last_delta m
  rw [wirtingerDelta_def, ← transportDistEquiv_wirtingerAlgHom, wirtingerAlgHom_X,
    wirtingerXOp_natAdd_apply, hre, him, smul_zero, sub_zero, map_zero]

private lemma lineDerivOp_wirtingerDeltaBase_eq_zero {m : ℕ} {v : Fin (m + 1) → ℂ}
    (hv : v (Fin.last m) = 0) : ∂_{v} (wirtingerDeltaBase m) = 0 := by
  let S : 𝓓'((⊤ : TopologicalSpace.Opens (Fin m → ℂ)), ℂ) :=
    Distribution.ofFun ⊤ (fun _ ↦ (1 : ℂ)) MeasureTheory.volume ⊤
  let T : 𝓓'((⊤ : TopologicalSpace.Opens ℂ), ℂ) :=
    Distribution.mapCLM Complex.ofRealCLM (Distribution.delta (0 : ℂ))
  have hdelta : wirtingerDeltaBase m = ((1 : ℂ) / (-2 * Complex.I)) •
      transportDistEquiv (splitLastCLE m) (S.tensorProduct T
        (V := (⊤ : TopologicalSpace.Opens ((Fin m → ℂ) × ℂ))) Set.univ_prod_univ.ge) := rfl
  rw [hdelta, lineDerivOp_smul_complex]
  have hv_eq : v = (splitLastCLE m).symm (Fin.init v, 0) := by
    calc v = (splitLastCLE m).symm (splitLastCLE m v) :=
          ((splitLastCLE m).symm_apply_apply v).symm
      _ = (splitLastCLE m).symm (Fin.init v, 0) := by simp [hv]
  have htrans :
      ∂_{v} (transportDistEquiv (splitLastCLE m) (S.tensorProduct T
          (V := (⊤ : TopologicalSpace.Opens ((Fin m → ℂ) × ℂ))) Set.univ_prod_univ.ge)) =
        transportDistEquiv (splitLastCLE m) (∂_{((Fin.init v, (0 : ℂ)) : (Fin m → ℂ) × ℂ)}
          (S.tensorProduct T (V := (⊤ : TopologicalSpace.Opens ((Fin m → ℂ) × ℂ)))
            Set.univ_prod_univ.ge)) := by
    conv_lhs => rw [hv_eq]
    rw [← transportDistEquiv_lineDerivOp (splitLastCLE m)]; simp
  rw [htrans, Distribution.lineDerivOp_tensorProduct]
  have hS : ∂_{Fin.init v} S = 0 :=
    Distribution.lineDerivOp_ofFun_const MeasureTheory.volume (1 : ℂ) (Fin.init v)
  have hT : ∂_{(0 : ℂ)} T = 0 := by ext φ; simp
  have hz1 : (0 : 𝓓'((⊤ : TopologicalSpace.Opens (Fin m → ℂ)), ℂ)).tensorProduct T
      (V := (⊤ : TopologicalSpace.Opens ((Fin m → ℂ) × ℂ))) Set.univ_prod_univ.ge = 0 := by
    ext φ; simp [Distribution.tensorProduct_apply, Distribution.complexPairing_apply]
  have hz2 : S.tensorProduct (0 : 𝓓'((⊤ : TopologicalSpace.Opens ℂ), ℂ))
      (V := (⊤ : TopologicalSpace.Opens ((Fin m → ℂ) × ℂ))) Set.univ_prod_univ.ge = 0 := by
    ext φ; rw [Distribution.tensorProduct_apply]
    have h0 : (0 : 𝓓'((⊤ : TopologicalSpace.Opens ℂ), ℂ)).partialPairing
        (Ω := (⊤ : TopologicalSpace.Opens (Fin m → ℂ)))
        (V := (⊤ : TopologicalSpace.Opens ((Fin m → ℂ) × ℂ))) Set.univ_prod_univ.ge φ = 0 := by
      ext y; simp [Distribution.partialPairing_apply]
    rw [h0, map_zero, zero_apply]
  rw [hS, hT, hz1, hz2, add_zero, map_zero, smul_zero]

private lemma wirtinger_D_re_im_delta (m : ℕ) (j : Fin m) :
    ∂_{wirtingerReVec (ContinuousLinearEquiv.refl ℝ (Fin (m + 1) → ℂ)) j.castSucc}
      (wirtingerDeltaBase m) = 0 ∧
    ∂_{wirtingerImVec (ContinuousLinearEquiv.refl ℝ (Fin (m + 1) → ℂ)) j.castSucc}
      (wirtingerDeltaBase m) = 0 :=
  ⟨lineDerivOp_wirtingerDeltaBase_eq_zero (by simp [wirtingerReVec, Fin.castSucc_ne_last]),
   lineDerivOp_wirtingerDeltaBase_eq_zero (by simp [wirtingerImVec, Fin.castSucc_ne_last])⟩

/-- Holomorphic differentiation $\partial_{z_j}$ ($j < m$) annihilates `wirtingerDelta e`. -/
theorem wirtinger_D_castSucc_smul_delta {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : E ≃L[ℝ] (Fin (m + 1) → ℂ)) (j : Fin m) :
    wirtingerAlgHom e (WeylAlgebra.D ℂ (Fin.castAdd (m + 1) j.castSucc))
        (wirtingerDelta e) = 0 := by
  obtain ⟨hre, him⟩ := wirtinger_D_re_im_delta m j
  rw [wirtingerDelta_def, ← transportDistEquiv_wirtingerAlgHom, wirtingerAlgHom_D,
    wirtingerDOp_castAdd_apply, hre, him, smul_zero, sub_zero, smul_zero, map_zero]

/-- Antiholomorphic differentiation $\partial_{\overline{z_j}}$ ($j < m$) annihilates
`wirtingerDelta e`. -/
theorem wirtinger_D_conj_castSucc_smul_delta {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : E ≃L[ℝ] (Fin (m + 1) → ℂ)) (j : Fin m) :
    wirtingerAlgHom e (WeylAlgebra.D ℂ (Fin.natAdd (m + 1) j.castSucc))
        (wirtingerDelta e) = 0 := by
  obtain ⟨hre, him⟩ := wirtinger_D_re_im_delta m j
  rw [wirtingerDelta_def, ← transportDistEquiv_wirtingerAlgHom, wirtingerAlgHom_D,
    wirtingerDOp_natAdd_apply, hre, him, smul_zero, add_zero, smul_zero, map_zero]

/-- Support of `wirtingerDelta e` lies in the complex hyperplane `{x | e x (Fin.last m) = 0}`. -/
theorem dsupport_wirtingerDelta_subset {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : E ≃L[ℝ] (Fin (m + 1) → ℂ)) :
    Distribution.dsupport (wirtingerDelta e) ⊆ {x : E | e x (Fin.last m) = 0} := by
  have hbase : Distribution.dsupport (wirtingerDeltaBase m) ⊆
      {w : Fin (m + 1) → ℂ | w (Fin.last m) = 0} := by
    rw [wirtingerDeltaBase]
    refine (dsupport_smul_subset _ _).trans
      ((Distribution.dsupport_transportCLM_subset (splitLastCLE m) _ _).trans fun w hw ↦ ?_)
    have htp := Distribution.dsupport_tensorProduct_subset
      (S := Distribution.ofFun (⊤ : TopologicalSpace.Opens (Fin m → ℂ))
        (fun _ ↦ (1 : ℂ)) MeasureTheory.volume ⊤)
      (T := Distribution.mapCLM Complex.ofRealCLM
        (Distribution.delta (0 : ℂ) : 𝓓'((⊤ : TopologicalSpace.Opens ℂ), ℝ)))
      (V := (⊤ : TopologicalSpace.Opens ((Fin m → ℂ) × ℂ))) (hV := Set.univ_prod_univ.ge) hw
    have hmap : Distribution.dsupport (Distribution.mapCLM Complex.ofRealCLM
        (Distribution.delta (0 : ℂ) : 𝓓'((⊤ : TopologicalSpace.Opens ℂ), ℝ))) ⊆ {(0 : ℂ)} := by
      intro z hz; rw [Distribution.mem_dsupport_iff] at hz
      refine hz {0} (fun φ hφ ↦ ?_) isClosed_singleton
      simp [Distribution.mapCLM_apply,
        image_eq_zero_of_notMem_tsupport (Set.subset_compl_singleton_iff.mp hφ)]
    have h2 : (splitLastCLE m w).2 = 0 := by simpa using hmap htp.2
    simpa [splitLastCLE_apply] using h2
  rw [wirtingerDelta_def, transportDistEquiv_def]
  exact (Distribution.dsupport_transportCLM_subset e (Set.mapsTo_univ e _)
    (wirtingerDeltaBase m)).trans fun _ hx ↦ hbase hx

end HyperplaneDelta

/-! ### Abstract $\mathcal{D}$-module solution spaces and $\mathrm{Hom}_{\mathcal{D}}$ -/

section AbstractSolSpace

/-- Helper producing `IsScalarTower ℂ (WeylAlgebra ℂ (Fin m)) F` from a `ℂ`-algebra homomorphism
`φ : WeylAlgebra ℂ (Fin m) →ₐ[ℂ] Module.End ℂ F` without registering an orphan global
instance. -/
theorem instIsScalarTowerComplexWeylOfAlgHom {m : ℕ} {F : Type*} [AddCommGroup F] [Module ℂ F]
    (φ : WeylAlgebra ℂ (Fin m) →ₐ[ℂ] Module.End ℂ F) :
    let _ := Module.compHom F φ.toRingHom
    IsScalarTower ℂ (WeylAlgebra ℂ (Fin m)) F :=
  let _ := Module.compHom F φ.toRingHom
  { smul_assoc := fun c P u ↦ by change φ (c • P) u = c • (φ P u); rw [map_smul]; rfl }

/-- The $\mathbb{C}$-subspace of solutions `{u : F | ∀ P ∈ S, P • u = 0}` in a
`WeylAlgebra ℂ (Fin m)`-module `F`. -/
def solSpace (m : ℕ) (S : Set (WeylAlgebra ℂ (Fin m))) (F : Type*) [AddCommGroup F]
    [Module (WeylAlgebra ℂ (Fin m)) F] [Module ℂ F]
    [IsScalarTower ℂ (WeylAlgebra ℂ (Fin m)) F] : Submodule ℂ F where
  carrier := {u : F | ∀ P ∈ S, P • u = 0}
  zero_mem' P _ := smul_zero P
  add_mem' ha hb P hP := by rw [smul_add, ha P hP, hb P hP, add_zero]
  smul_mem' c {u} hu P hP := by rw [smul_comm P c u, hu P hP, smul_zero]

/-- Membership characterization for `solSpace`. -/
@[simp] theorem mem_solSpace_iff (m : ℕ) (S : Set (WeylAlgebra ℂ (Fin m))) (F : Type*)
    [AddCommGroup F] [Module (WeylAlgebra ℂ (Fin m)) F] [Module ℂ F]
    [IsScalarTower ℂ (WeylAlgebra ℂ (Fin m)) F] (u : F) :
    u ∈ solSpace m S F ↔ ∀ P ∈ S, P • u = 0 := Iff.rfl

/-- Inclusion of differential-operator sets reverses inclusions of solution spaces. -/
theorem solSpace_antitone (m : ℕ) (F : Type*) [AddCommGroup F]
    [Module (WeylAlgebra ℂ (Fin m)) F] [Module ℂ F]
    [IsScalarTower ℂ (WeylAlgebra ℂ (Fin m)) F] {S₁ S₂ : Set (WeylAlgebra ℂ (Fin m))}
    (hS : S₁ ⊆ S₂) : solSpace m S₂ F ≤ solSpace m S₁ F :=
  fun _ hu P hP ↦ hu P (hS hP)

/-- Canonical $\mathbb{C}$-linear isomorphism between $\mathcal{D}$-module homomorphisms
`(WeylAlgebra ℂ (Fin m) ⧸ I) →ₗ[WeylAlgebra ℂ (Fin m)] F` and the solution space
`solSpace m (I : Set _) F`, sending `f ↦ f [1]`. -/
noncomputable def homQuotientEquivSolSpace (m : ℕ)
    (I : Submodule (WeylAlgebra ℂ (Fin m)) (WeylAlgebra ℂ (Fin m))) (F : Type*) [AddCommGroup F]
    [Module (WeylAlgebra ℂ (Fin m)) F] [Module ℂ F]
    [IsScalarTower ℂ (WeylAlgebra ℂ (Fin m)) F] :
    ((WeylAlgebra ℂ (Fin m) ⧸ I) →ₗ[WeylAlgebra ℂ (Fin m)] F) ≃ₗ[ℂ]
      solSpace m (I : Set (WeylAlgebra ℂ (Fin m))) F where
  toFun f := ⟨f (Submodule.Quotient.mk 1), fun P hP ↦ by
    rw [← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      (Submodule.Quotient.mk_eq_zero I).mpr hP, map_zero]⟩
  invFun u :=
    Submodule.liftQ I (LinearMap.toSpanSingleton (WeylAlgebra ℂ (Fin m)) F (u : F))
      fun P hP ↦ by simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]; exact u.2 P hP
  left_inv f := LinearMap.ext fun x ↦ by
    obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective I x
    simp only [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply]
    have hsm : f (P • Submodule.Quotient.mk 1) = P • f (Submodule.Quotient.mk 1) :=
      map_smul f P _
    have hmk : P • (Submodule.Quotient.mk 1 : WeylAlgebra ℂ (Fin m) ⧸ I) =
        Submodule.Quotient.mk P := by rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [← hmk, hsm]
  right_inv _ := by ext; simp
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] theorem homQuotientEquivSolSpace_apply (m : ℕ)
    (I : Submodule (WeylAlgebra ℂ (Fin m)) (WeylAlgebra ℂ (Fin m))) (F : Type*) [AddCommGroup F]
    [Module (WeylAlgebra ℂ (Fin m)) F] [Module ℂ F]
    [IsScalarTower ℂ (WeylAlgebra ℂ (Fin m)) F]
    (f : (WeylAlgebra ℂ (Fin m) ⧸ I) →ₗ[WeylAlgebra ℂ (Fin m)] F) :
    ((homQuotientEquivSolSpace m I F f : solSpace m (I : Set _) F) : F) =
      f (Submodule.Quotient.mk 1) := by rfl

@[simp] theorem homQuotientEquivSolSpace_symm_apply (m : ℕ)
    (I : Submodule (WeylAlgebra ℂ (Fin m)) (WeylAlgebra ℂ (Fin m))) (F : Type*) [AddCommGroup F]
    [Module (WeylAlgebra ℂ (Fin m)) F] [Module ℂ F]
    [IsScalarTower ℂ (WeylAlgebra ℂ (Fin m)) F]
    (u : solSpace m (I : Set (WeylAlgebra ℂ (Fin m))) F) (P : WeylAlgebra ℂ (Fin m)) :
    (homQuotientEquivSolSpace m I F).symm u (Submodule.Quotient.mk P) = P • (u : F) := by rfl

/-- Direct-sum independence of solution spaces when a fixed operator `θ` acts by pairwise
distinct eigenvalues `c l` on each summand `solSpace m (S l) F`. -/
theorem iSupIndep_solSpace_of_eigen {m : ℕ} {F : Type*} [AddCommGroup F]
    [Module (WeylAlgebra ℂ (Fin m)) F] [Module ℂ F]
    [IsScalarTower ℂ (WeylAlgebra ℂ (Fin m)) F]
    (S : ℕ → Set (WeylAlgebra ℂ (Fin m))) (θ : WeylAlgebra ℂ (Fin m))
    (c : ℕ → ℂ) (hc : Function.Injective c)
    (hθ : ∀ l : ℕ, θ - c l • (1 : WeylAlgebra ℂ (Fin m)) ∈ S l) :
    iSupIndep (fun l : ℕ ↦ solSpace m (S l) F) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s
  induction s using Finset.induction_on with
  | empty => intro _ _ _ _ hi; simp at hi
  | @insert a s has ih =>
    intro v hv hsum i hi
    have heig (j : ℕ) (w : F) (hw : w ∈ solSpace m (S j) F) :
        (θ - c a • (1 : WeylAlgebra ℂ (Fin m))) • w = (c j - c a) • w := by
      have hwj : (θ - c j • (1 : WeylAlgebra ℂ (Fin m))) • w = 0 := hw _ (hθ j)
      rw [sub_smul, sub_eq_zero, smul_one_smul] at hwj
      rw [sub_smul, hwj, smul_one_smul, sub_smul]
    have hact : ∑ j ∈ insert a s, (θ - c a • (1 : WeylAlgebra ℂ (Fin m))) • v j = 0 := by
      rw [← Finset.smul_sum, hsum, smul_zero]
    rw [Finset.sum_insert has, heig a (v a) (hv a (Finset.mem_insert_self a s)), sub_self,
      zero_smul, zero_add] at hact
    have hrest : ∑ j ∈ s, (c j - c a) • v j = 0 :=
      (Finset.sum_congr rfl fun j hj ↦
        heig j (v j) (hv j (Finset.mem_insert_of_mem hj))).symm.trans hact
    have hscaled : ∀ j ∈ s, (c j - c a) • v j = 0 := ih (fun j ↦ (c j - c a) • v j)
      (fun j hj ↦ (solSpace m (S j) F).smul_mem (c j - c a)
        (hv j (Finset.mem_insert_of_mem hj))) hrest
    have hs_zero : ∀ j ∈ s, v j = 0 := fun j hj ↦
      (smul_eq_zero.mp (hscaled j hj)).resolve_left
        (sub_ne_zero.mpr (hc.ne (ne_of_mem_of_not_mem hj has)))
    rcases Finset.mem_insert.mp hi with rfl | his
    · rw [Finset.sum_insert has, Finset.sum_eq_zero hs_zero, add_zero] at hsum; exact hsum
    · exact hs_zero i his

/-- Injectivity of `DirectSum.coeLinearMap` on eigenvalue-separated solution spaces. -/
theorem injective_coeLinearMap_solSpace_of_eigen {m : ℕ} {F : Type*} [AddCommGroup F]
    [Module (WeylAlgebra ℂ (Fin m)) F] [Module ℂ F]
    [IsScalarTower ℂ (WeylAlgebra ℂ (Fin m)) F]
    (S : ℕ → Set (WeylAlgebra ℂ (Fin m))) (θ : WeylAlgebra ℂ (Fin m))
    (c : ℕ → ℂ) (hc : Function.Injective c)
    (hθ : ∀ l : ℕ, θ - c l • (1 : WeylAlgebra ℂ (Fin m)) ∈ S l) :
    Function.Injective (DirectSum.coeLinearMap (fun l : ℕ ↦ solSpace m (S l) F)) :=
  (iSupIndep_solSpace_of_eigen S θ c hc hθ).dfinsupp_lsum_injective

end AbstractSolSpace

end Papers.arxiv_2402_17340
