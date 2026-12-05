module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Todor D. Todorov, "Non-Standard Version of
   Egorov Algebra of Generalized Functions", arXiv:2403.07206, https://arxiv.org/abs/2403.07206,
   DOI: https://doi.org/10.1007/978-3-031-48579-4-21. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.SmoothMap
public import PaperLib.ModelTheory.Saturation.InternalSet
public import PaperLib.ModelTheory.Saturation.NonstandardExtension
public import PaperLib.ModelTheory.Saturation.TopologicalMonad
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.Analysis.Distribution.ComplexPairing
public import TauCeti.Analysis.Distribution.Restriction
public import TauCeti.Analysis.Distribution.SmulLeft
public import TauCeti.Analysis.Distribution.Support

/-!
# Section 2: Notations and Set-Theoretical Framework

This module formalizes Section 2 ("Notations and Set-Theoretical Framework") of Todor D. Todorov,
*Non-Standard Version of Egorov Algebra of Generalized Functions* (`arXiv:2403.07206v1`).

## Main declarations

- `Papers.arxiv_2403_07206.EucSpace`: Euclidean space $\mathbb{R}^d$.
- `Papers.arxiv_2403_07206.smoothPartialDeriv`, `Papers.arxiv_2403_07206.smoothMultiDeriv`,
  `Papers.arxiv_2403_07206.distPartialDeriv`, `Papers.arxiv_2403_07206.distMultiDeriv`:
  coordinate and multi-index partial derivatives $\partial_j$, $\partial^\alpha$ on
  $\mathcal{E}(\Omega)$ and $\mathcal{D}'(\Omega)$ (Section 2, bullet 1).
- `Papers.arxiv_2403_07206.schwartzEmbedding`,
  `Papers.arxiv_2403_07206.schwartzEmbeddingSmooth`,
  `Papers.arxiv_2403_07206.schwartzEmbeddingCont`: the Schwartz embedding
  $\mathcal{S}_\Omega : \mathcal{L}_{\mathrm{loc}}(\Omega) \to \mathcal{D}'(\Omega)$ and its
  restrictions to $\mathcal{E}(\Omega)$ and $\mathcal{C}(\Omega)$ (Section 2, bullet 1).
- `Papers.arxiv_2403_07206.polyToSmooth`, `Papers.arxiv_2403_07206.polynomialSubalgebra`:
  the polynomial subalgebra $\mathbb{C}[\Omega] = \mathbb{C}[x_1,\dots,x_d]\upharpoonright\Omega$
  inside $\mathcal{E}(\Omega)$ (Section 2, bullet 1).
- `Papers.arxiv_2403_07206.StarNat`, `Papers.arxiv_2403_07206.StarReal`,
  `Papers.arxiv_2403_07206.StarComplex`, `Papers.arxiv_2403_07206.StarEuc`,
  `Papers.arxiv_2403_07206.StarSmoothMap`, `Papers.arxiv_2403_07206.StarTestFunction`,
  `Papers.arxiv_2403_07206.StarContinuousMap`, `Papers.arxiv_2403_07206.StarDistribution`:
  non-standard ultrapower extensions ${}^*\mathbb{N}$, ${}^*\mathbb{R}$, ${}^*\mathbb{C}$,
  ${}^*\mathbb{R}^d$, ${}^*\mathcal{E}(\Omega)$, ${}^*\mathcal{D}(\Omega)$,
  ${}^*\mathcal{C}(\Omega)$, and ${}^*\mathcal{D}'(\Omega)$ (Section 2, bullet 2).
- `Papers.arxiv_2403_07206.nearstandardSet`: the set $\mu(X)$ of near-standard points of ${}^*X$
  (Section 2, bullet 3).
- `Papers.arxiv_2403_07206.vanishesOnNearstandard_iff_forall_compact`: equivalence between
  $f\upharpoonright\mu(\Omega) = 0$ and $f\upharpoonright{}^*K = 0$ for all $K \Subset \Omega$
  (Section 2, bullet 3).
-/

public noncomputable section

namespace Papers.arxiv_2403_07206

open TopologicalSpace Set Function Filter MeasureTheory
open scoped ContDiff Topology Distributions

universe u

/-! ### Section 2, Bullet 1: Classical Function Spaces, Polynomials, and Schwartz Embedding -/

/-- Standard $d$-dimensional Euclidean space $\mathbb{R}^d$. -/
abbrev EucSpace (d : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d)

variable {I : Type u} (U : Ultrafilter I) {d : ℕ}

/-- The $j$-th coordinate partial derivative $\partial_j$ on $\mathcal{E}(\Omega) =
\mathrm{SmoothMap}\,\Omega\,\mathbb{C}$ as a $\mathbb{C}$-linear endomorphism. -/
def smoothPartialDeriv {Ω : Opens (EucSpace d)} (j : Fin d) :
    SmoothMap Ω ℂ →ₗ[ℂ] SmoothMap Ω ℂ :=
  (SmoothMap.partialDerivCLM ℂ (Ω := Ω) (F := ℂ) j).toLinearMap

theorem smoothPartialDeriv_def {Ω : Opens (EucSpace d)} (j : Fin d) :
    smoothPartialDeriv (Ω := Ω) j =
      (SmoothMap.partialDerivCLM ℂ (Ω := Ω) (F := ℂ) j).toLinearMap := by
  rfl

@[simp]
theorem smoothPartialDeriv_apply {Ω : Opens (EucSpace d)} (j : Fin d)
    (f : SmoothMap Ω ℂ) (x : Ω) :
    smoothPartialDeriv j f x =
      fderivWithin ℝ f.extend Ω x.1 (EuclideanSpace.single j (1 : ℝ)) := by
  rfl

theorem smoothPartialDeriv_apply_eq_fderiv {Ω : Opens (EucSpace d)} (j : Fin d)
    (f : SmoothMap Ω ℂ) (x : Ω) :
    smoothPartialDeriv j f x =
      fderiv ℝ f.extend x.1 (EuclideanSpace.single j (1 : ℝ)) :=
  SmoothMap.lineDerivCLM_apply_eq_fderiv ℂ (EuclideanSpace.single j (1 : ℝ)) f x

theorem smoothPartialDeriv_comm {Ω : Opens (EucSpace d)} (i j : Fin d)
    (f : SmoothMap Ω ℂ) :
    smoothPartialDeriv i (smoothPartialDeriv j f) =
      smoothPartialDeriv j (smoothPartialDeriv i f) :=
  SmoothMap.partialDerivCLM_comm ℂ i j f

theorem smoothPartialDeriv_mul {Ω : Opens (EucSpace d)} (j : Fin d)
    (f g : SmoothMap Ω ℂ) :
    smoothPartialDeriv j (f * g) =
      smoothPartialDeriv j f * g + f * smoothPartialDeriv j g := by
  have hmul : SmoothMap.mulLeftCLM f g = f * g := by
    ext y; simp
  have h := SmoothMap.lineDerivCLM_mulLeftCLM (𝕜 := ℂ) (F := ℂ)
    (EuclideanSpace.single j (1 : ℝ)) f g
  rw [hmul] at h
  ext x
  have hx := congr_arg (fun k : SmoothMap Ω ℂ ↦ k x) h
  simpa [smoothPartialDeriv] using hx

@[simp]
theorem smoothPartialDeriv_const {Ω : Opens (EucSpace d)} (j : Fin d) (c : ℂ) :
    smoothPartialDeriv j (SmoothMap.const c : SmoothMap Ω ℂ) = 0 :=
  SmoothMap.lineDerivCLM_const ℂ (EuclideanSpace.single j (1 : ℝ)) c

@[simp]
theorem smoothPartialDeriv_algebraMap {Ω : Opens (EucSpace d)} (j : Fin d) (c : ℂ) :
    smoothPartialDeriv j (algebraMap ℂ (SmoothMap Ω ℂ) c) = 0 :=
  smoothPartialDeriv_const j c

theorem smoothPartialDeriv_restrict {Ω₁ Ω₂ : Opens (EucSpace d)} (h : Ω₁ ≤ Ω₂)
    (j : Fin d) (f : SmoothMap Ω₂ ℂ) :
    SmoothMap.restrictCLM ℂ h (smoothPartialDeriv j f) =
      smoothPartialDeriv j (SmoothMap.restrictCLM ℂ h f) := by
  have hcomp := (SmoothMap.lineDerivCLM_comp_restrictCLM ℂ (F := ℂ) h
    (EuclideanSpace.single j (1 : ℝ))).symm
  exact congr_arg (fun T : SmoothMap Ω₂ ℂ →L[ℂ] SmoothMap Ω₁ ℂ ↦ T f) hcomp

/-- Multi-index partial derivative $\partial^\alpha = \partial_1^{\alpha_1}\cdots
\partial_d^{\alpha_d}$ on $\mathcal{E}(\Omega)$ for $\alpha \in \mathbb{N}_0^d$. -/
def smoothMultiDeriv {Ω : Opens (EucSpace d)} (α : Fin d → ℕ) :
    SmoothMap Ω ℂ →ₗ[ℂ] SmoothMap Ω ℂ :=
  (List.finRange d).foldr
    (fun j acc ↦ ((smoothPartialDeriv (Ω := Ω) j) ^ (α j)).comp acc)
    LinearMap.id

theorem smoothMultiDeriv_def {Ω : Opens (EucSpace d)} (α : Fin d → ℕ) :
    smoothMultiDeriv (Ω := Ω) α =
      (List.finRange d).foldr
        (fun j acc ↦ ((smoothPartialDeriv (Ω := Ω) j) ^ (α j)).comp acc)
        LinearMap.id := by
  rfl

private theorem list_foldr_pow_zero {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (L : List (Fin d)) (D : Fin d → M →ₗ[R] M) :
    L.foldr (fun j acc ↦ ((D j) ^ 0).comp acc) LinearMap.id = LinearMap.id := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    rw [List.foldr_cons, ih, pow_zero]
    rfl

@[simp]
theorem smoothMultiDeriv_zero {Ω : Opens (EucSpace d)} :
    smoothMultiDeriv (Ω := Ω) (0 : Fin d → ℕ) = LinearMap.id :=
  list_foldr_pow_zero (List.finRange d) (smoothPartialDeriv (Ω := Ω))

theorem smoothMultiDeriv_zero_apply {Ω : Opens (EucSpace d)} (f : SmoothMap Ω ℂ) :
    smoothMultiDeriv (0 : Fin d → ℕ) f = f := by
  simp [smoothMultiDeriv_zero]

private theorem smoothPartialDeriv_pow_comm {Ω : Opens (EucSpace d)} (i j : Fin d) (m n : ℕ) :
    ((smoothPartialDeriv (Ω := Ω) i) ^ m).comp ((smoothPartialDeriv (Ω := Ω) j) ^ n) =
      ((smoothPartialDeriv (Ω := Ω) j) ^ n).comp ((smoothPartialDeriv (Ω := Ω) i) ^ m) := by
  have hcomm : Commute (smoothPartialDeriv (Ω := Ω) i) (smoothPartialDeriv (Ω := Ω) j) := by
    ext f x
    exact congr_arg (fun h : SmoothMap Ω ℂ ↦ h x) (smoothPartialDeriv_comm i j f)
  exact hcomm.pow_pow m n

private theorem foldr_comm_smoothPartialDeriv {Ω : Opens (EucSpace d)}
    (L : List (Fin d)) (j : Fin d) (n : ℕ) (γ : Fin d → ℕ) :
    ((smoothPartialDeriv (Ω := Ω) j) ^ n).comp
      (L.foldr (fun k acc ↦ ((smoothPartialDeriv (Ω := Ω) k) ^ (γ k)).comp acc)
        LinearMap.id) =
    (L.foldr (fun k acc ↦ ((smoothPartialDeriv (Ω := Ω) k) ^ (γ k)).comp acc)
      LinearMap.id).comp ((smoothPartialDeriv (Ω := Ω) j) ^ n) := by
  induction L with
  | nil => rfl
  | cons k L ihL =>
    simp only [List.foldr_cons]
    rw [← LinearMap.comp_assoc, smoothPartialDeriv_pow_comm j k n (γ k),
      LinearMap.comp_assoc, ihL, ← LinearMap.comp_assoc]

private theorem foldr_smoothPartialDeriv_add {Ω : Opens (EucSpace d)}
    (L : List (Fin d)) (α β : Fin d → ℕ) :
    L.foldr (fun j acc ↦ ((smoothPartialDeriv (Ω := Ω) j) ^ (α j + β j)).comp acc) LinearMap.id =
      (L.foldr (fun j acc ↦ ((smoothPartialDeriv (Ω := Ω) j) ^ (α j)).comp acc) LinearMap.id).comp
        (L.foldr (fun j acc ↦ ((smoothPartialDeriv (Ω := Ω) j) ^ (β j)).comp acc)
          LinearMap.id) := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    simp only [List.foldr_cons]
    rw [ih, pow_add, Module.End.mul_eq_comp]
    let A := L.foldr (fun k acc ↦ ((smoothPartialDeriv (Ω := Ω) k) ^ (α k)).comp acc) LinearMap.id
    let B := L.foldr (fun k acc ↦ ((smoothPartialDeriv (Ω := Ω) k) ^ (β k)).comp acc) LinearMap.id
    calc
      (((smoothPartialDeriv (Ω := Ω) j) ^ (α j)).comp
        ((smoothPartialDeriv (Ω := Ω) j) ^ (β j))).comp (A.comp B)
          = ((smoothPartialDeriv (Ω := Ω) j) ^ (α j)).comp
              ((((smoothPartialDeriv (Ω := Ω) j) ^ (β j)).comp A).comp B) := by
                simp only [LinearMap.comp_assoc]
      _ = ((smoothPartialDeriv (Ω := Ω) j) ^ (α j)).comp
            ((A.comp ((smoothPartialDeriv (Ω := Ω) j) ^ (β j))).comp B) := by
              rw [foldr_comm_smoothPartialDeriv L j (β j) α]
      _ = (((smoothPartialDeriv (Ω := Ω) j) ^ (α j)).comp A).comp
            (((smoothPartialDeriv (Ω := Ω) j) ^ (β j)).comp B) := by
              simp only [LinearMap.comp_assoc]

theorem smoothMultiDeriv_add {Ω : Opens (EucSpace d)} (α β : Fin d → ℕ) :
    smoothMultiDeriv (Ω := Ω) (α + β) =
      (smoothMultiDeriv (Ω := Ω) α).comp (smoothMultiDeriv (Ω := Ω) β) :=
  foldr_smoothPartialDeriv_add (List.finRange d) α β

theorem smoothMultiDeriv_add_apply {Ω : Opens (EucSpace d)} (α β : Fin d → ℕ)
    (f : SmoothMap Ω ℂ) :
    smoothMultiDeriv (α + β) f = smoothMultiDeriv α (smoothMultiDeriv β f) := by
  rw [smoothMultiDeriv_add, LinearMap.comp_apply]

/-- Iterated composition of a continuous linear endomorphism. -/
def clmIterate {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (T : E →L[ℝ] E) : ℕ → (E →L[ℝ] E)
  | 0 => ContinuousLinearMap.id ℝ E
  | n + 1 => T.comp (clmIterate T n)

@[simp]
theorem clmIterate_zero {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (T : E →L[ℝ] E) :
    clmIterate T 0 = ContinuousLinearMap.id ℝ E := by
  rfl

@[simp]
theorem clmIterate_succ {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (T : E →L[ℝ] E) (n : ℕ) :
    clmIterate T (n + 1) = T.comp (clmIterate T n) := by
  rfl

/-- The $j$-th coordinate partial derivative $\partial_j$ on distributions
$\mathcal{D}'(\Omega) = \mathcal{D}'(\Omega, \mathbb{C})$. -/
def distPartialDeriv {Ω : Opens (EucSpace d)} (j : Fin d) :
    𝓓'(Ω, ℂ) →L[ℝ] 𝓓'(Ω, ℂ) :=
  Distribution.lineDerivCLM (EuclideanSpace.single j (1 : ℝ))

theorem distPartialDeriv_def {Ω : Opens (EucSpace d)} (j : Fin d) :
    distPartialDeriv (Ω := Ω) j =
      Distribution.lineDerivCLM (EuclideanSpace.single j (1 : ℝ)) := by
  rfl

/-- Multi-index partial derivative $\partial^\alpha$ on distributions $\mathcal{D}'(\Omega)$. -/
def distMultiDeriv {Ω : Opens (EucSpace d)} (α : Fin d → ℕ) :
    𝓓'(Ω, ℂ) →L[ℝ] 𝓓'(Ω, ℂ) :=
  (List.finRange d).foldr
    (fun j acc ↦ (clmIterate (distPartialDeriv (Ω := Ω) j) (α j)).comp acc)
    (ContinuousLinearMap.id ℝ 𝓓'(Ω, ℂ))

theorem distMultiDeriv_def {Ω : Opens (EucSpace d)} (α : Fin d → ℕ) :
    distMultiDeriv (Ω := Ω) α =
      (List.finRange d).foldr
        (fun j acc ↦ (clmIterate (distPartialDeriv (Ω := Ω) j) (α j)).comp acc)
        (ContinuousLinearMap.id ℝ 𝓓'(Ω, ℂ)) := by
  rfl

/-- The Schwartz embedding $\mathcal{S}_\Omega : \mathcal{L}_{\mathrm{loc}}(\Omega) \to
\mathcal{D}'(\Omega)$ defined by $\langle \mathcal{S}_\Omega(f), \varphi \rangle =
\int_\Omega f(x)\varphi(x)\,dx$ (Section 2, bullet 1). -/
def schwartzEmbedding (Ω : Opens (EucSpace d)) (f : EucSpace d → ℂ) : 𝓓'(Ω, ℂ) :=
  Distribution.ofFun Ω f MeasureTheory.volume (⊤ : ℕ∞)

theorem schwartzEmbedding_def (Ω : Opens (EucSpace d)) (f : EucSpace d → ℂ) :
    schwartzEmbedding Ω f = Distribution.ofFun Ω f MeasureTheory.volume (⊤ : ℕ∞) := by
  rfl

@[simp]
theorem schwartzEmbedding_complexPairing {Ω : Opens (EucSpace d)} {f : EucSpace d → ℂ}
    (hf : LocallyIntegrableOn f Ω MeasureTheory.volume) (φ : 𝓓(Ω, ℂ)) :
    (schwartzEmbedding Ω f).complexPairing φ = ∫ x, f x * φ x := by
  rw [schwartzEmbedding, Distribution.complexPairing_ofFun hf φ]
  congr 1
  ext x
  exact mul_comm (φ x) (f x)

/-- The Schwartz embedding applied to a smooth function $f \in \mathcal{E}(\Omega)$. -/
def schwartzEmbeddingSmooth (Ω : Opens (EucSpace d)) (f : SmoothMap Ω ℂ) : 𝓓'(Ω, ℂ) :=
  schwartzEmbedding Ω f.extend

theorem schwartzEmbeddingSmooth_def (Ω : Opens (EucSpace d)) (f : SmoothMap Ω ℂ) :
    schwartzEmbeddingSmooth Ω f = schwartzEmbedding Ω f.extend := by
  rfl

/-- The Schwartz embedding applied to a continuous function $f \in \mathcal{C}(\Omega)$. -/
def schwartzEmbeddingCont (Ω : Opens (EucSpace d)) (f : C(Ω, ℂ)) : 𝓓'(Ω, ℂ) :=
  schwartzEmbedding Ω (Function.extend Subtype.val f 0)

theorem schwartzEmbeddingCont_def (Ω : Opens (EucSpace d)) (f : C(Ω, ℂ)) :
    schwartzEmbeddingCont Ω f = schwartzEmbedding Ω (Function.extend Subtype.val f 0) := by
  rfl

/-- Evaluation of a multivariate polynomial $P \in \mathbb{C}[x_1,\dots,x_d]$ at a point
$x \in \mathbb{R}^d$. -/
def polyEvalFun (P : MvPolynomial (Fin d) ℂ) (x : EucSpace d) : ℂ :=
  MvPolynomial.eval (fun j : Fin d ↦ (x j : ℂ)) P

theorem polyEvalFun_def (P : MvPolynomial (Fin d) ℂ) (x : EucSpace d) :
    polyEvalFun P x = MvPolynomial.eval (fun j : Fin d ↦ (x j : ℂ)) P := by
  rfl

@[simp]
theorem polyEvalFun_C (c : ℂ) (x : EucSpace d) :
    polyEvalFun (MvPolynomial.C c) x = c := by
  simp [polyEvalFun]

@[simp]
theorem polyEvalFun_X (j : Fin d) (x : EucSpace d) :
    polyEvalFun (MvPolynomial.X j) x = (x j : ℂ) := by
  simp [polyEvalFun]

@[simp]
theorem polyEvalFun_add (P Q : MvPolynomial (Fin d) ℂ) (x : EucSpace d) :
    polyEvalFun (P + Q) x = polyEvalFun P x + polyEvalFun Q x := by
  simp [polyEvalFun]

@[simp]
theorem polyEvalFun_mul (P Q : MvPolynomial (Fin d) ℂ) (x : EucSpace d) :
    polyEvalFun (P * Q) x = polyEvalFun P x * polyEvalFun Q x := by
  simp [polyEvalFun]

theorem contDiff_polyEvalFun (P : MvPolynomial (Fin d) ℂ) :
    ContDiff ℝ ∞ (polyEvalFun P) := by
  change ContDiff ℝ ∞ (fun x : EucSpace d ↦ MvPolynomial.eval (fun j : Fin d ↦ (x j : ℂ)) P)
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.eval_C] using (contDiff_const : ContDiff ℝ ∞ fun _ : EucSpace d ↦ a)
  | add p q hp hq =>
    simpa only [map_add] using hp.add hq
  | mul_X p j hp =>
    have hcoord : ContDiff ℝ ∞ (fun x : EucSpace d ↦ (x j : ℂ)) :=
      (Complex.ofRealCLM.comp (EuclideanSpace.proj j : EucSpace d →L[ℝ] ℝ)).contDiff
    simpa only [map_mul, MvPolynomial.eval_X] using hp.mul hcoord

/-- Restriction of polynomials $\mathbb{C}[x_1,\dots,x_d]$ to an open set $\Omega \subseteq
\mathbb{R}^d$ as a $\mathbb{C}$-algebra homomorphism into $\mathcal{E}(\Omega)$. -/
def polyToSmooth (Ω : Opens (EucSpace d)) : MvPolynomial (Fin d) ℂ →ₐ[ℂ] SmoothMap Ω ℂ where
  toFun P := SmoothMap.ofContDiff (polyEvalFun P) (contDiff_polyEvalFun P)
  map_one' := by ext x; simp [SmoothMap.ofContDiff_apply, polyEvalFun]
  map_mul' P Q := by ext x; simp [SmoothMap.ofContDiff_apply, polyEvalFun]
  map_zero' := by ext x; simp [SmoothMap.ofContDiff_apply, polyEvalFun]
  map_add' P Q := by ext x; simp [SmoothMap.ofContDiff_apply, polyEvalFun]
  commutes' c := by
    ext x
    simp [SmoothMap.ofContDiff_apply, polyEvalFun, SmoothMap.algebraMap_apply]

theorem polyToSmooth_def (Ω : Opens (EucSpace d)) (P : MvPolynomial (Fin d) ℂ) :
    polyToSmooth Ω P = SmoothMap.ofContDiff (polyEvalFun P) (contDiff_polyEvalFun P) := by
  rfl

@[simp]
theorem polyToSmooth_apply (Ω : Opens (EucSpace d)) (P : MvPolynomial (Fin d) ℂ) (x : Ω) :
    polyToSmooth Ω P x = polyEvalFun P x.1 := by
  rfl

/-- The subalgebra $\mathbb{C}[\Omega] = \mathbb{C}[x_1,\dots,x_d]\upharpoonright\Omega$ of
polynomial functions on $\Omega$ inside $\mathcal{E}(\Omega)$ (Section 2, bullet 1). -/
def polynomialSubalgebra (Ω : Opens (EucSpace d)) : Subalgebra ℂ (SmoothMap Ω ℂ) :=
  (polyToSmooth Ω).range

theorem polynomialSubalgebra_def (Ω : Opens (EucSpace d)) :
    polynomialSubalgebra Ω = (polyToSmooth Ω).range := by
  rfl

@[simp]
theorem mem_polynomialSubalgebra_iff {Ω : Opens (EucSpace d)} {f : SmoothMap Ω ℂ} :
    f ∈ polynomialSubalgebra Ω ↔ ∃ P : MvPolynomial (Fin d) ℂ, polyToSmooth Ω P = f :=
  Iff.rfl

/-! ### Section 2, Bullets 2–3: Non-Standard Extensions and Near-Standard Points -/

/-- Non-standard natural numbers ${}^*\mathbb{N}$ in the ultrapower over `U`. -/
abbrev StarNat : Type u :=
  Filter.Germ (U : Filter I) ℕ

/-- Non-standard real numbers ${}^*\mathbb{R}$ in the ultrapower over `U`. -/
abbrev StarReal : Type u :=
  Filter.Germ (U : Filter I) ℝ

/-- Non-standard complex numbers ${}^*\mathbb{C}$ in the ultrapower over `U`. -/
abbrev StarComplex : Type u :=
  Filter.Germ (U : Filter I) ℂ

/-- Non-standard Euclidean space ${}^*\mathbb{R}^d$ in the ultrapower over `U`. -/
abbrev StarEuc (d : ℕ) : Type u :=
  Filter.Germ (U : Filter I) (EucSpace d)

/-- Non-standard extension ${}^*\Omega \subseteq {}^*\mathbb{R}^d$ of an open set $\Omega$. -/
def starOpen (Ω : Opens (EucSpace d)) : Set (StarEuc U d) :=
  U.starSet (Ω : Set (EucSpace d))

theorem starOpen_def (Ω : Opens (EucSpace d)) :
    starOpen U Ω = U.starSet (Ω : Set (EucSpace d)) := by
  rfl

@[simp]
theorem mem_starOpen_iff {Ω : Opens (EucSpace d)} {ξ : StarEuc U d} :
    ξ ∈ starOpen U Ω ↔ ξ ∈ U.starSet (Ω : Set (EucSpace d)) :=
  Iff.rfl

/-- Non-standard extension ${}^*\mathcal{E}(\Omega)$ of smooth functions on $\Omega$. -/
abbrev StarSmoothMap (Ω : Opens (EucSpace d)) : Type u :=
  Filter.Germ (U : Filter I) (SmoothMap Ω ℂ)

/-- Non-standard extension ${}^*\mathcal{D}(\Omega)$ of test functions on $\Omega$. -/
abbrev StarTestFunction (Ω : Opens (EucSpace d)) : Type u :=
  Filter.Germ (U : Filter I) 𝓓(Ω, ℂ)

/-- Non-standard extension ${}^*\mathcal{C}(\Omega)$ of continuous functions on $\Omega$. -/
abbrev StarContinuousMap (Ω : Opens (EucSpace d)) : Type u :=
  Filter.Germ (U : Filter I) C(Ω, ℂ)

/-- Non-standard extension ${}^*\mathcal{D}'(\Omega)$ of distributions on $\Omega$. -/
abbrev StarDistribution (Ω : Opens (EucSpace d)) : Type u :=
  Filter.Germ (U : Filter I) 𝓓'(Ω, ℂ)

/-- Non-standard norm $\|\xi\| \in {}^*\mathbb{R}$ of a point $\xi \in {}^*\mathbb{R}^d$. -/
def starNorm (ξ : StarEuc U d) : StarReal U :=
  Filter.Germ.map norm ξ

theorem starNorm_def (ξ : StarEuc U d) :
    starNorm U ξ = Filter.Germ.map norm ξ := by
  rfl

@[simp]
theorem starNorm_coe (x : I → EucSpace d) :
    starNorm U (x : StarEuc U d) = ((fun i ↦ ‖x i‖) : StarReal U) := by
  rfl

@[simp]
theorem starNorm_const (x : EucSpace d) :
    starNorm U (x : StarEuc U d) = (‖x‖ : StarReal U) := by
  rfl

/-- Non-standard absolute value $|z| \in {}^*\mathbb{R}$ of a scalar $z \in {}^*\mathbb{C}$. -/
def starComplexAbs (z : StarComplex U) : StarReal U :=
  Filter.Germ.map norm z

theorem starComplexAbs_def (z : StarComplex U) :
    starComplexAbs U z = Filter.Germ.map norm z := by
  rfl

@[simp]
theorem starComplexAbs_coe (z : I → ℂ) :
    starComplexAbs U (z : StarComplex U) = ((fun i ↦ ‖z i‖) : StarReal U) := by
  rfl

@[simp]
theorem starComplexAbs_const (z : ℂ) :
    starComplexAbs U (z : StarComplex U) = (‖z‖ : StarReal U) := by
  rfl

/-- An element $\varepsilon \in {}^*\mathbb{R}$ is infinitesimal ($\varepsilon \approx 0$) if it
lies in the monad of $0 \in \mathbb{R}$, i.e., $|\varepsilon| < r$ for every real $r > 0$. -/
def IsInfinitesimalReal (ε : StarReal U) : Prop :=
  ε ∈ U.monadSet (0 : ℝ)

theorem isInfinitesimalReal_def (ε : StarReal U) :
    IsInfinitesimalReal U ε = (ε ∈ U.monadSet (0 : ℝ)) := by
  rfl

@[simp]
theorem isInfinitesimalReal_iff (ε : StarReal U) :
    IsInfinitesimalReal U ε ↔ ε ∈ U.monadSet (0 : ℝ) :=
  Iff.rfl

/-- A vector $dx \in {}^*\mathbb{R}^d$ is infinitesimal ($dx \approx 0$) if $\|dx\|$ is an
infinitesimal in ${}^*\mathbb{R}$, equivalently $dx \in \mathrm{mon}(0)$ (Section 2, bullet 3). -/
def IsInfinitesimalVec (dx : StarEuc U d) : Prop :=
  dx ∈ U.monadSet (0 : EucSpace d)

theorem isInfinitesimalVec_def (dx : StarEuc U d) :
    IsInfinitesimalVec U dx = (dx ∈ U.monadSet (0 : EucSpace d)) := by
  rfl

@[simp]
theorem isInfinitesimalVec_iff (dx : StarEuc U d) :
    IsInfinitesimalVec U dx ↔ dx ∈ U.monadSet (0 : EucSpace d) :=
  Iff.rfl

theorem isInfinitesimalVec_iff_isInfinitesimalReal_starNorm (dx : StarEuc U d) :
    IsInfinitesimalVec U dx ↔ IsInfinitesimalReal U (starNorm U dx) := by
  induction dx using Filter.Germ.inductionOn with
  | h f =>
    rw [isInfinitesimalVec_iff, isInfinitesimalReal_iff, starNorm_coe,
      U.coe_mem_monadSet_iff_tendsto_nhds,
      U.coe_mem_monadSet_iff_tendsto_nhds, tendsto_zero_iff_norm_tendsto_zero]

/-- The set $\mu(X) = \{x + dx : x \in X,\, dx \in {}^*\mathbb{R}^d,\, dx \approx 0\}$ of
near-standard points of ${}^*X$ for $X \subseteq \mathbb{R}^d$ (Section 2, bullet 3). -/
def nearstandardSet (X : Set (EucSpace d)) : Set (StarEuc U d) :=
  ⋃ x ∈ X, U.monadSet x

theorem nearstandardSet_def (X : Set (EucSpace d)) :
    nearstandardSet U X = ⋃ x ∈ X, U.monadSet x := by
  rfl

@[simp]
theorem mem_nearstandardSet_iff {X : Set (EucSpace d)} {ξ : StarEuc U d} :
    ξ ∈ nearstandardSet U X ↔ ∃ x ∈ X, ξ ∈ U.monadSet x := by
  simp [nearstandardSet]

theorem mem_monadSet_iff_sub_mem_monadSet_zero (x : EucSpace d) (ξ : StarEuc U d) :
    ξ ∈ U.monadSet x ↔ ξ - (x : StarEuc U d) ∈ U.monadSet (0 : EucSpace d) := by
  induction ξ using Filter.Germ.inductionOn with
  | h f =>
    change (f : StarEuc U d) ∈ U.monadSet x ↔
      ((fun i ↦ f i - x) : StarEuc U d) ∈ U.monadSet (0 : EucSpace d)
    rw [U.coe_mem_monadSet_iff_tendsto_nhds,
      U.coe_mem_monadSet_iff_tendsto_nhds, ← nhds_translation_sub x,
      tendsto_comap_iff]
    rfl

/-- Characterization of $\mu(X)$ matching the paper's formula
$\mu(X) = \{x + dx : x \in X,\, dx \in {}^*\mathbb{R}^d,\, dx \approx 0\}$ (Section 2, bullet 3). -/
theorem mem_nearstandardSet_iff_exists_add_infinitesimal
    {X : Set (EucSpace d)} {ξ : StarEuc U d} :
    ξ ∈ nearstandardSet U X ↔
      ∃ x ∈ X, ∃ dx : StarEuc U d, IsInfinitesimalVec U dx ∧ ξ = (x : StarEuc U d) + dx := by
  rw [mem_nearstandardSet_iff U]
  constructor
  · rintro ⟨x, hx, hmon⟩
    refine ⟨x, hx, ξ - (x : StarEuc U d), ?_, (add_sub_cancel (x : StarEuc U d) ξ).symm⟩
    rwa [isInfinitesimalVec_iff, ← mem_monadSet_iff_sub_mem_monadSet_zero]
  · rintro ⟨x, hx, dx, hdx, rfl⟩
    refine ⟨x, hx, ?_⟩
    rw [mem_monadSet_iff_sub_mem_monadSet_zero, add_sub_cancel_left]
    exact hdx

theorem const_mem_nearstandardSet {X : Set (EucSpace d)} {x : EucSpace d} (hx : x ∈ X) :
    (x : StarEuc U d) ∈ nearstandardSet U X :=
  (mem_nearstandardSet_iff U).mpr ⟨x, hx, U.const_mem_monadSet x⟩

theorem nearstandardSet_mono {X Y : Set (EucSpace d)} (hXY : X ⊆ Y) :
    nearstandardSet U X ⊆ nearstandardSet U Y :=
  biUnion_mono hXY (fun _ _ ↦ Subset.rfl)

theorem nearstandardSet_open_subset_starOpen (Ω : Opens (EucSpace d)) :
    nearstandardSet U (Ω : Set (EucSpace d)) ⊆ starOpen U Ω := by
  rintro ξ hξ
  rcases (mem_nearstandardSet_iff U).mp hξ with ⟨x, hx, hmon⟩
  exact Ω.isOpen.monadSet_subset_starSet U hx hmon

theorem starSet_compact_subset_nearstandardSet {K X : Set (EucSpace d)}
    (hK : IsCompact K) (hKX : K ⊆ X) :
    U.starSet K ⊆ nearstandardSet U X := by
  intro ξ hξ
  rcases hK.forall_mem_starSet_exists_mem_monadSet U ξ hξ with ⟨x, hxK, hmon⟩
  exact (mem_nearstandardSet_iff U).mpr ⟨x, hKX hxK, hmon⟩

/-- Pointwise evaluation of $f \in {}^*\mathcal{E}(\Omega)$ at $\xi \in {}^*\mathbb{R}^d$, defined
via the canonical zero-extension of each representative smooth map. For $\xi \in {}^*\Omega$ (and
in particular $\xi \in \mu(\Omega)$), this coincides with internal evaluation on ${}^*\Omega$. -/
def starSmoothEval {Ω : Opens (EucSpace d)} (f : StarSmoothMap U Ω) (ξ : StarEuc U d) :
    StarComplex U :=
  Filter.Germ.map₂ (fun g x ↦ g.extend x) f ξ

theorem starSmoothEval_def {Ω : Opens (EucSpace d)} (f : StarSmoothMap U Ω) (ξ : StarEuc U d) :
    starSmoothEval U f ξ = Filter.Germ.map₂ (fun g x ↦ g.extend x) f ξ := by
  rfl

@[simp]
theorem starSmoothEval_coe {Ω : Opens (EucSpace d)} (f : I → SmoothMap Ω ℂ) (x : I → EucSpace d) :
    starSmoothEval U (f : StarSmoothMap U Ω) (x : StarEuc U d) =
      ((fun i ↦ (f i).extend (x i)) : StarComplex U) := by
  rfl

@[simp]
theorem starSmoothEval_const {Ω : Opens (EucSpace d)} (f : SmoothMap Ω ℂ) (x : Ω) :
    starSmoothEval U (f : StarSmoothMap U Ω) (x.1 : StarEuc U d) = (f x : StarComplex U) := by
  change ((fun _ : I ↦ f.extend x.1) : StarComplex U) = ((fun _ : I ↦ f x) : StarComplex U)
  congr 1; ext i; exact f.extend_coe x

@[simp]
theorem starSmoothEval_zero {Ω : Opens (EucSpace d)} (ξ : StarEuc U d) :
    starSmoothEval U (0 : StarSmoothMap U Ω) ξ = 0 := by
  induction ξ using Filter.Germ.inductionOn with
  | h x =>
    change ((fun i ↦ (0 : SmoothMap Ω ℂ).extend (x i)) : StarComplex U) =
      ((fun _ : I ↦ (0 : ℂ)) : StarComplex U)
    congr 1; ext i; simp [SmoothMap.extend_zero]

@[simp]
theorem starSmoothEval_one {Ω : Opens (EucSpace d)} {ξ : StarEuc U d} (hξ : ξ ∈ starOpen U Ω) :
    starSmoothEval U (1 : StarSmoothMap U Ω) ξ = 1 := by
  induction ξ using Filter.Germ.inductionOn with
  | h x =>
    have hx : ∀ᶠ i in (U : Filter I), x i ∈ Ω := (U.coe_mem_starSet x).mp hξ
    change ((fun i ↦ (1 : SmoothMap Ω ℂ).extend (x i)) : StarComplex U) =
      ((fun _ : I ↦ (1 : ℂ)) : StarComplex U)
    rw [Filter.Germ.coe_eq]
    filter_upwards [hx] with i hi
    simp [SmoothMap.extend_apply_of_mem _ hi]

@[simp]
theorem starSmoothEval_add {Ω : Opens (EucSpace d)} (f g : StarSmoothMap U Ω) (ξ : StarEuc U d) :
    starSmoothEval U (f + g) ξ = starSmoothEval U f ξ + starSmoothEval U g ξ := by
  induction f using Filter.Germ.inductionOn with
  | h f =>
    induction g using Filter.Germ.inductionOn with
    | h g =>
      induction ξ using Filter.Germ.inductionOn with
      | h x =>
        change ((fun i ↦ (f i + g i).extend (x i)) : StarComplex U) =
          ((fun i ↦ (f i).extend (x i) + (g i).extend (x i)) : StarComplex U)
        congr 1; ext i; simp [SmoothMap.extend_add]

@[simp]
theorem starSmoothEval_neg {Ω : Opens (EucSpace d)} (f : StarSmoothMap U Ω) (ξ : StarEuc U d) :
    starSmoothEval U (-f) ξ = -starSmoothEval U f ξ := by
  induction f using Filter.Germ.inductionOn with
  | h f =>
    induction ξ using Filter.Germ.inductionOn with
    | h x =>
      change ((fun i ↦ (-f i).extend (x i)) : StarComplex U) =
        ((fun i ↦ -(f i).extend (x i)) : StarComplex U)
      congr 1; ext i; simp [SmoothMap.extend_neg]

@[simp]
theorem starSmoothEval_sub {Ω : Opens (EucSpace d)} (f g : StarSmoothMap U Ω) (ξ : StarEuc U d) :
    starSmoothEval U (f - g) ξ = starSmoothEval U f ξ - starSmoothEval U g ξ := by
  rw [sub_eq_add_neg, starSmoothEval_add, starSmoothEval_neg, sub_eq_add_neg]

@[simp]
theorem starSmoothEval_mul {Ω : Opens (EucSpace d)} (f g : StarSmoothMap U Ω) (ξ : StarEuc U d) :
    starSmoothEval U (f * g) ξ = starSmoothEval U f ξ * starSmoothEval U g ξ := by
  induction f using Filter.Germ.inductionOn with
  | h f =>
    induction g using Filter.Germ.inductionOn with
    | h g =>
      induction ξ using Filter.Germ.inductionOn with
      | h x =>
        change ((fun i ↦ (f i * g i).extend (x i)) : StarComplex U) =
          ((fun i ↦ (f i).extend (x i) * (g i).extend (x i)) : StarComplex U)
        congr 1; ext i
        by_cases hx : x i ∈ Ω
        · simp [SmoothMap.extend_apply_of_mem _ hx]
        · simp [SmoothMap.extend_apply_of_notMem _ hx]

/-- Scalar $\mathbb{C}$-algebra structure on ${}^*\mathbb{C}$. -/
scoped instance instAlgebraComplexStarComplex : Algebra ℂ (StarComplex U) where
  algebraMap :=
    { toFun := fun c : ℂ ↦ (c : StarComplex U)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  commutes' _ _ := mul_comm _ _
  smul_def' _ x := by
    induction x using Filter.Germ.inductionOn with
    | h _ => rfl

/-- Scalar algebra structure of ${}^*\mathcal{E}(\Omega)$ over the field ${}^*\mathbb{C}$. -/
scoped instance instAlgebraStarComplexStarSmoothMap (Ω : Opens (EucSpace d)) :
    Algebra (StarComplex U) (StarSmoothMap U Ω) where
  algebraMap :=
    { toFun := Filter.Germ.map (algebraMap ℂ (SmoothMap Ω ℂ))
      map_one' := rfl
      map_mul' := fun x y ↦ by
        induction x using Filter.Germ.inductionOn with
        | h x =>
          induction y using Filter.Germ.inductionOn with
          | h y =>
            change ((fun i ↦ algebraMap ℂ (SmoothMap Ω ℂ) (x i * y i)) : StarSmoothMap U Ω) =
              ((fun i ↦ algebraMap ℂ (SmoothMap Ω ℂ) (x i) *
                algebraMap ℂ (SmoothMap Ω ℂ) (y i)) : StarSmoothMap U Ω)
            congr 1
      map_zero' := rfl
      map_add' := fun x y ↦ by
        induction x using Filter.Germ.inductionOn with
        | h x =>
          induction y using Filter.Germ.inductionOn with
          | h y =>
            change ((fun i ↦ algebraMap ℂ (SmoothMap Ω ℂ) (x i + y i)) : StarSmoothMap U Ω) =
              ((fun i ↦ algebraMap ℂ (SmoothMap Ω ℂ) (x i) +
                algebraMap ℂ (SmoothMap Ω ℂ) (y i)) : StarSmoothMap U Ω)
            congr 1 }
  commutes' _ _ := mul_comm _ _
  smul_def' c f := by
    induction c using Filter.Germ.inductionOn with
    | h c =>
      induction f using Filter.Germ.inductionOn with
      | h f =>
        change ((fun i ↦ c i • f i) : StarSmoothMap U Ω) =
          ((fun i ↦ algebraMap ℂ (SmoothMap Ω ℂ) (c i) * f i) : StarSmoothMap U Ω)
        congr 1

/-- Scalar $\mathbb{C}$-algebra structure on ${}^*\mathcal{E}(\Omega)$. -/
scoped instance instAlgebraComplexStarSmoothMap (Ω : Opens (EucSpace d)) :
    Algebra ℂ (StarSmoothMap U Ω) where
  algebraMap :=
    { toFun := fun c : ℂ ↦ (algebraMap ℂ (SmoothMap Ω ℂ) c : StarSmoothMap U Ω)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  commutes' _ _ := mul_comm _ _
  smul_def' _ f := by
    induction f using Filter.Germ.inductionOn with
    | h _ => rfl

theorem algebraMap_starComplex_starSmoothMap_coe (Ω : Opens (EucSpace d)) (c : I → ℂ) :
    algebraMap (StarComplex U) (StarSmoothMap U Ω) (c : StarComplex U) =
      ((fun i ↦ algebraMap ℂ (SmoothMap Ω ℂ) (c i)) : StarSmoothMap U Ω) := by
  rfl

@[simp]
theorem starSmoothEval_algebraMap {Ω : Opens (EucSpace d)} (c : StarComplex U)
    {ξ : StarEuc U d} (hξ : ξ ∈ starOpen U Ω) :
    starSmoothEval U (algebraMap (StarComplex U) (StarSmoothMap U Ω) c) ξ = c := by
  induction c using Filter.Germ.inductionOn with
  | h c =>
    induction ξ using Filter.Germ.inductionOn with
    | h x =>
      have hx : ∀ᶠ i in (U : Filter I), x i ∈ Ω := (U.coe_mem_starSet x).mp hξ
      rw [algebraMap_starComplex_starSmoothMap_coe, starSmoothEval_coe, Filter.Germ.coe_eq]
      filter_upwards [hx] with i hi
      simp [SmoothMap.extend_apply_of_mem _ hi, SmoothMap.algebraMap_apply]

@[simp]
theorem starSmoothEval_smul {Ω : Opens (EucSpace d)} (c : StarComplex U)
    (f : StarSmoothMap U Ω) (ξ : StarEuc U d) :
    starSmoothEval U (c • f) ξ = c * starSmoothEval U f ξ := by
  induction c using Filter.Germ.inductionOn with
  | h c =>
    induction f using Filter.Germ.inductionOn with
    | h f =>
      induction ξ using Filter.Germ.inductionOn with
      | h x =>
        change starSmoothEval U
            (((fun i ↦ algebraMap ℂ (SmoothMap Ω ℂ) (c i) * f i) : StarSmoothMap U Ω))
            (x : StarEuc U d) = _
        rw [starSmoothEval_coe]
        change ((fun i ↦ (algebraMap ℂ (SmoothMap Ω ℂ) (c i) * f i).extend (x i)) :
            StarComplex U) = ((fun i ↦ c i * (f i).extend (x i)) : StarComplex U)
        congr 1; ext i
        by_cases hx : x i ∈ Ω
        · simp [SmoothMap.extend_apply_of_mem _ hx, SmoothMap.algebraMap_apply]
        · simp [SmoothMap.extend_apply_of_notMem _ hx]

/-- Pointwise vanishing of $f \in {}^*\mathcal{E}(\Omega)$ on ${}^*S$ is equivalent to $U$-almost
every representative $f_i$ vanishing on $S$. -/
theorem forall_starSet_starSmoothEval_eq_zero_iff {Ω : Opens (EucSpace d)}
    (f : I → SmoothMap Ω ℂ) (S : Set (EucSpace d)) :
    (∀ ξ ∈ U.starSet S, starSmoothEval U (f : StarSmoothMap U Ω) ξ = 0) ↔
      (∀ᶠ i in (U : Filter I), ∀ x ∈ S, (f i).extend x = 0) := by
  constructor
  · intro h
    by_contra hnot
    have hev : ∀ᶠ i in (U : Filter I), ∃ x : EucSpace d, x ∈ S ∧ (f i).extend x ≠ 0 := by
      have hcompl : {i : I | ¬ ∀ x ∈ S, (f i).extend x = 0} ∈ (U : Filter I) :=
        (Ultrafilter.mem_or_compl_mem U _).resolve_left hnot
      filter_upwards [hcompl] with i hi
      push Not at hi
      exact hi
    rcases Filter.Eventually.exists hev with ⟨_, x₀, _, _⟩
    have : Nonempty (EucSpace d) := ⟨x₀⟩
    let g : I → EucSpace d := fun i ↦
      Classical.epsilon (fun x : EucSpace d ↦ x ∈ S ∧ (f i).extend x ≠ 0)
    have hgS : (g : StarEuc U d) ∈ U.starSet S := by
      rw [U.coe_mem_starSet]
      filter_upwards [hev] with i hi
      exact (Classical.epsilon_spec hi).1
    have hzero : starSmoothEval U (f : StarSmoothMap U Ω) (g : StarEuc U d) = 0 := h _ hgS
    have hzero_ev : ∀ᶠ i in (U : Filter I), (f i).extend (g i) = 0 :=
      (Filter.Germ.coe_eq.mp hzero)
    have hfalse : ∀ᶠ _ : I in (U : Filter I), False := by
      filter_upwards [hev, hzero_ev] with i hi hzi
      exact (Classical.epsilon_spec hi).2 hzi
    exact absurd (Filter.eventually_false_iff_eq_bot.mp hfalse) U.neBot.ne
  · intro hev ξ hξ
    induction ξ using Filter.Germ.inductionOn with
    | h x =>
      have hxS : ∀ᶠ i in (U : Filter I), x i ∈ S := (U.coe_mem_starSet x).mp hξ
      rw [starSmoothEval_coe]
      change ((fun i ↦ (f i).extend (x i)) : StarComplex U) =
        ((fun _ : I ↦ (0 : ℂ)) : StarComplex U)
      rw [Filter.Germ.coe_eq]
      filter_upwards [hev, hxS] with i hi hxi
      exact hi (x i) hxi

/-- Section 2, Bullet 3 (L175): For $f \in {}^*\mathcal{E}(\Omega)$, the following are equivalent:
(a) $f\upharpoonright\mu(\Omega) = 0$; (b) $f\upharpoonright{}^*K = 0$ for all compact
$K \Subset \Omega$. -/
theorem vanishesOnNearstandard_iff_forall_compact (Ω : Opens (EucSpace d))
    (f : StarSmoothMap U Ω) :
    (∀ ξ ∈ nearstandardSet U (Ω : Set (EucSpace d)), starSmoothEval U f ξ = 0) ↔
      (∀ K : Set (EucSpace d), IsCompact K → K ⊆ Ω →
        ∀ ξ ∈ U.starSet K, starSmoothEval U f ξ = 0) := by
  constructor
  · intro h K hK hKΩ ξ hξ
    exact h ξ (starSet_compact_subset_nearstandardSet U hK hKΩ hξ)
  · intro h ξ hξ
    rcases (mem_nearstandardSet_iff U).mp hξ with ⟨x, hxΩ, hmon⟩
    rcases Metric.isOpen_iff.mp Ω.isOpen x hxΩ with ⟨ε, hε, hball⟩
    have hK_compact : IsCompact (Metric.closedBall x (ε / 2)) :=
      isCompact_closedBall x (ε / 2)
    have hK_sub : Metric.closedBall x (ε / 2) ⊆ Ω :=
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
    have hx_open : x ∈ Metric.ball x (ε / 2) := Metric.mem_ball_self (half_pos hε)
    have hξK : ξ ∈ U.starSet (Metric.closedBall x (ε / 2)) :=
      U.starSet_mono Metric.ball_subset_closedBall
        (Metric.isOpen_ball.monadSet_subset_starSet U hx_open hmon)
    exact h (Metric.closedBall x (ε / 2)) hK_compact hK_sub ξ hξK


end Papers.arxiv_2403_07206
