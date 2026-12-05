module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ognyan Kounchev, Hermann Render, and Tsvetomir Tsachev, "Inequalities for exponential polynomials
with applications to moment sequences", arXiv:2409.18136 (arXiv:2409.18136v1),
https://arxiv.org/abs/2409.18136v1 (DOI: https://doi.org/10.4310/arkiv.2026.v64.n2.a5).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Analytic.IntervalIntegral

/-!
# Exponential Polynomial Operators, Solution Spaces, and Fundamental Functions

Core definitions and structural theory for linear constant-coefficient differential operators
$L_{\Lambda_n} = \prod_{j=0}^n (\frac{d}{dx} - \lambda_j)$, exponential polynomial spaces
$E_{\Lambda_n} = \{ f \in C^\infty(\mathbb{R}, \mathbb{C}) : L_{\Lambda_n} f = 0 \}$, and the
fundamental function $\Phi_{\Lambda_n}$ with its uniqueness, permutation invariance, conjugation
symmetry, and entire real-analyticity.

## Main declarations

- `Papers.arxiv_2409_18136.expDiffStep`, `Papers.arxiv_2409_18136.expDiffOp`:
  first-order factor $\frac{d}{dx} - \mu$ and product differential operator $L_{\Lambda}$.
- `Papers.arxiv_2409_18136.expPolySpace`:
  solution space $E_{\Lambda_n}$ as a `Submodule ℂ (ℝ → ℂ)`.
- `Papers.arxiv_2409_18136.fundamentalFun`:
  fundamental function $\Phi_{\Lambda_n}$ constructed via iterated Volterra integrals.
- `Papers.arxiv_2409_18136.fundamentalFun_unique`,
  `Papers.arxiv_2409_18136.existsUnique_fundamentalFun`,
  `Papers.arxiv_2409_18136.fundamentalFun_perm`,
  `Papers.arxiv_2409_18136.fundamentalFun_conj`,
  `Papers.arxiv_2409_18136.analyticOnNhd_fundamentalFun`,
  `Papers.arxiv_2409_18136.fundamentalFun_zero_params`:
  uniqueness, permutation invariance, conjugation symmetry, entire real-analyticity, and polynomial
  specialization at $\Lambda_n = 0$.

## Source correspondence

- `main.tex` (`arXiv:2409.18136v1`):
  - Section 1, `\eqref{neuLa}` (`expDiffOp`), `\eqref{solutspace}` (`expPolySpace`),
    Cauchy problem for $\Phi_{\Lambda_n}$ (`fundamentalFun`, `fundamentalFun_unique`).

## Formalization Notes

None in this foundational module.
-/

public section

namespace Papers.arxiv_2409_18136

open scoped BigOperators Interval
open MeasureTheory intervalIntegral

/-! ### Differential operators `expDiffStep` and `expDiffOp` -/

section DiffOp

/-- First-order constant-coefficient differential operator $(\frac{d}{dx} - \mu) f$. -/
@[expose] noncomputable def expDiffStep (μ : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  deriv f x - μ * f x

/-- Unfolding identity for `expDiffStep`. -/
theorem expDiffStep_def (μ : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    expDiffStep μ f x = deriv f x - μ * f x := rfl

/-- Constant-coefficient differential operator
$L_{(\lambda_0, \dots, \lambda_{m-1})} = \prod_{j=0}^{m-1} (\frac{d}{dx} - \lambda_j)$. -/
@[expose] noncomputable def expDiffOp : {m : ℕ} → (Fin m → ℂ) → (ℝ → ℂ) → (ℝ → ℂ)
  | 0, _, f => f
  | _ + 1, Λ, f => expDiffOp (Fin.init Λ) (expDiffStep (Λ (Fin.last _)) f)

/-- Unfolding identity for `expDiffOp` at order `0`. -/
@[simp]
theorem expDiffOp_zero (Λ : Fin 0 → ℂ) (f : ℝ → ℂ) : expDiffOp Λ f = f := rfl

/-- Unfolding identity for `expDiffOp` at successor order. -/
@[simp]
theorem expDiffOp_succ {m : ℕ} (Λ : Fin (m + 1) → ℂ) (f : ℝ → ℂ) :
    expDiffOp Λ f = expDiffOp (Fin.init Λ) (expDiffStep (Λ (Fin.last m)) f) := rfl

/-- `expDiffStep` preserves smoothness. -/
theorem contDiff_expDiffStep {μ : ℂ} {f : ℝ → ℂ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (expDiffStep μ f) :=
  hf.deriv'.sub (contDiff_const.mul hf)

private theorem contDiff_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ ⊤ f) (k : ℕ) :
    ContDiff ℝ ⊤ (iteratedDeriv k f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv'

/-- `expDiffOp` preserves smoothness. -/
theorem contDiff_expDiffOp :
    ∀ {m : ℕ} (Λ : Fin m → ℂ) {f : ℝ → ℂ}, ContDiff ℝ ⊤ f → ContDiff ℝ ⊤ (expDiffOp Λ f)
  | 0, _, _, hf => hf
  | _ + 1, Λ, _, hf => contDiff_expDiffOp (Fin.init Λ) (contDiff_expDiffStep hf)

/-- `expDiffStep` preserves entire real-analyticity. -/
theorem analyticOnNhd_expDiffStep {μ : ℂ} {f : ℝ → ℂ} (hf : AnalyticOnNhd ℝ f Set.univ) :
    AnalyticOnNhd ℝ (expDiffStep μ f) Set.univ :=
  (hf.deriv).sub (analyticOnNhd_const.mul hf)

/-- `expDiffStep` commutes with `deriv` on smooth functions. -/
theorem expDiffStep_deriv {μ : ℂ} {f : ℝ → ℂ} (hf : ContDiff ℝ ⊤ f) :
    expDiffStep μ (deriv f) = deriv (expDiffStep μ f) := by
  ext x
  have hd1 : DifferentiableAt ℝ f x := (hf.differentiable (by simp)).differentiableAt
  have hd2 : DifferentiableAt ℝ (deriv f) x :=
    ((hf.deriv' (n := ⊤)).differentiable (by simp)).differentiableAt
  have hsub : deriv (fun t ↦ deriv f t - μ * f t) x = deriv (deriv f) x - μ * deriv f x := by
    rw [deriv_fun_sub hd2 (hd1.const_mul μ), deriv_const_mul μ hd1]
  have hfun : expDiffStep μ f = fun t ↦ deriv f t - μ * f t := rfl
  rw [expDiffStep_def, hfun, hsub]

/-- `expDiffStep` factors commute on smooth functions. -/
theorem expDiffStep_comm {μ ν : ℂ} {f : ℝ → ℂ} (hf : ContDiff ℝ ⊤ f) :
    expDiffStep μ (expDiffStep ν f) = expDiffStep ν (expDiffStep μ f) := by
  ext x
  have hd1 : DifferentiableAt ℝ f x := (hf.differentiable (by simp)).differentiableAt
  have hd2 : DifferentiableAt ℝ (deriv f) x :=
    ((hf.deriv' (n := ⊤)).differentiable (by simp)).differentiableAt
  have h1 : deriv (fun t ↦ deriv f t - ν * f t) x = deriv (deriv f) x - ν * deriv f x := by
    rw [deriv_fun_sub hd2 (hd1.const_mul ν), deriv_const_mul ν hd1]
  have h2 : deriv (fun t ↦ deriv f t - μ * f t) x = deriv (deriv f) x - μ * deriv f x := by
    rw [deriv_fun_sub hd2 (hd1.const_mul μ), deriv_const_mul μ hd1]
  have hfunν : expDiffStep ν f = fun t ↦ deriv f t - ν * f t := rfl
  have hfunμ : expDiffStep μ f = fun t ↦ deriv f t - μ * f t := rfl
  simp only [expDiffStep_def]
  rw [hfunν, hfunμ, h1, h2]
  ring

/-- `expDiffOp` commutes with `deriv` on smooth functions. -/
theorem expDiffOp_deriv :
    ∀ {m : ℕ} (Λ : Fin m → ℂ) {f : ℝ → ℂ},
      ContDiff ℝ ⊤ f → expDiffOp Λ (deriv f) = deriv (expDiffOp Λ f)
  | 0, _, _, _ => rfl
  | _ + 1, Λ, _, hf => by
    simp only [expDiffOp_succ]
    rw [expDiffStep_deriv hf, expDiffOp_deriv (Fin.init Λ) (contDiff_expDiffStep hf)]

/-- `expDiffOp` commutes with `expDiffStep` on smooth functions. -/
theorem expDiffOp_expDiffStep_comm :
    ∀ {m : ℕ} (Λ : Fin m → ℂ) (μ : ℂ) {f : ℝ → ℂ},
      ContDiff ℝ ⊤ f → expDiffOp Λ (expDiffStep μ f) = expDiffStep μ (expDiffOp Λ f)
  | 0, _, _, _, _ => rfl
  | _ + 1, Λ, μ, _, hf => by
    simp only [expDiffOp_succ]
    rw [expDiffStep_comm hf, expDiffOp_expDiffStep_comm (Fin.init Λ) μ (contDiff_expDiffStep hf)]

@[simp]
theorem expDiffStep_zero_fun (μ : ℂ) : expDiffStep μ (0 : ℝ → ℂ) = 0 := by
  ext x; simp [expDiffStep_def]

@[simp]
theorem expDiffOp_zero_fun : ∀ {m : ℕ} (Λ : Fin m → ℂ), expDiffOp Λ (0 : ℝ → ℂ) = 0
  | 0, _ => rfl
  | _ + 1, Λ => by simp [expDiffOp_succ, expDiffOp_zero_fun]

theorem expDiffStep_add {μ : ℂ} {f g : ℝ → ℂ} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) :
    expDiffStep μ (f + g) = expDiffStep μ f + expDiffStep μ g := by
  ext x
  have hdf : DifferentiableAt ℝ f x := (hf.differentiable (by simp)).differentiableAt
  have hdg : DifferentiableAt ℝ g x := (hg.differentiable (by simp)).differentiableAt
  simp only [expDiffStep_def, Pi.add_apply]
  rw [deriv_add hdf hdg]
  ring

theorem expDiffStep_smul {μ c : ℂ} {f : ℝ → ℂ} (hf : ContDiff ℝ ⊤ f) :
    expDiffStep μ (c • f) = c • expDiffStep μ f := by
  ext x
  have hdf : DifferentiableAt ℝ f x := (hf.differentiable (by simp)).differentiableAt
  simp only [expDiffStep_def, Pi.smul_apply, smul_eq_mul]
  rw [show c • f = fun t ↦ c * f t from rfl, deriv_const_mul c hdf]
  ring

theorem expDiffStep_sub {μ : ℂ} {f g : ℝ → ℂ} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) :
    expDiffStep μ (f - g) = expDiffStep μ f - expDiffStep μ g := by
  ext x
  have hdf : DifferentiableAt ℝ f x := (hf.differentiable (by simp)).differentiableAt
  have hdg : DifferentiableAt ℝ g x := (hg.differentiable (by simp)).differentiableAt
  simp only [expDiffStep_def, Pi.sub_apply]
  rw [deriv_sub hdf hdg]
  ring

theorem expDiffOp_add :
    ∀ {m : ℕ} (Λ : Fin m → ℂ) {f g : ℝ → ℂ},
      ContDiff ℝ ⊤ f → ContDiff ℝ ⊤ g → expDiffOp Λ (f + g) = expDiffOp Λ f + expDiffOp Λ g
  | 0, _, _, _, _, _ => rfl
  | _ + 1, Λ, _, _, hf, hg => by
    simp only [expDiffOp_succ]
    rw [expDiffStep_add hf hg]
    exact expDiffOp_add (Fin.init Λ) (contDiff_expDiffStep hf) (contDiff_expDiffStep hg)

theorem expDiffOp_smul :
    ∀ {m : ℕ} (Λ : Fin m → ℂ) (c : ℂ) {f : ℝ → ℂ},
      ContDiff ℝ ⊤ f → expDiffOp Λ (c • f) = c • expDiffOp Λ f
  | 0, _, _, _, _ => rfl
  | _ + 1, Λ, c, _, hf => by
    simp only [expDiffOp_succ]
    rw [expDiffStep_smul hf]
    exact expDiffOp_smul (Fin.init Λ) c (contDiff_expDiffStep hf)

theorem expDiffOp_sub :
    ∀ {m : ℕ} (Λ : Fin m → ℂ) {f g : ℝ → ℂ},
      ContDiff ℝ ⊤ f → ContDiff ℝ ⊤ g → expDiffOp Λ (f - g) = expDiffOp Λ f - expDiffOp Λ g
  | 0, _, _, _, _, _ => rfl
  | _ + 1, Λ, _, _, hf, hg => by
    simp only [expDiffOp_succ]
    rw [expDiffStep_sub hf hg]
    exact expDiffOp_sub (Fin.init Λ) (contDiff_expDiffStep hf) (contDiff_expDiffStep hg)

/-- `expDiffOp` distributes over finite sums of smooth functions. -/
theorem expDiffOp_finset_sum {ι : Type*} (s : Finset ι) {m : ℕ} (Λ : Fin m → ℂ)
    {f : ι → ℝ → ℂ} (hf : ∀ i ∈ s, ContDiff ℝ ⊤ (f i)) :
    expDiffOp Λ (fun x ↦ ∑ i ∈ s, f i x) = fun x ↦ ∑ i ∈ s, expDiffOp Λ (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [show (fun _ : ℝ ↦ (0 : ℂ)) = 0 from rfl]
  | @insert i s hi ih =>
    have hfi : ContDiff ℝ ⊤ (f i) := hf i (Finset.mem_insert_self i s)
    have hfs : ContDiff ℝ ⊤ (fun x ↦ ∑ j ∈ s, f j x) :=
      ContDiff.sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfun : (fun x ↦ ∑ j ∈ insert i s, f j x) = f i + fun x ↦ ∑ j ∈ s, f j x := by
      ext x
      simp [Finset.sum_insert hi]
    rw [hfun, expDiffOp_add Λ hfi hfs, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]
    ext x
    simp [Finset.sum_insert hi]

/-- Factoring out the `k`-th first-order differential operator from `expDiffOp`. -/
theorem expDiffOp_eq_succAbove :
    ∀ {m : ℕ} (Λ : Fin (m + 1) → ℂ) (k : Fin (m + 1)) {f : ℝ → ℂ},
      ContDiff ℝ ⊤ f →
      expDiffOp Λ f = expDiffOp (Λ ∘ k.succAbove) (expDiffStep (Λ k) f)
  | 0, _, k, _, _ => by fin_cases k; rfl
  | m + 1, Λ, k, f, hf => by
    by_cases hk : k = Fin.last (m + 1)
    · subst hk
      have hinit : Fin.init Λ = Λ ∘ (Fin.last (m + 1)).succAbove := by
        ext i; simp [Fin.init, Fin.succAbove_last]
      rw [expDiffOp_succ, hinit]
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hk
      have ih := expDiffOp_eq_succAbove (Fin.init Λ) i
        (contDiff_expDiffStep (μ := Λ (Fin.last (m + 1))) hf)
      have hcomm : expDiffStep (Fin.init Λ i) (expDiffStep (Λ (Fin.last (m + 1))) f) =
          expDiffStep (Λ (Fin.last (m + 1))) (expDiffStep (Λ i.castSucc) f) := by
        simpa [Fin.init] using expDiffStep_comm hf (μ := Λ i.castSucc) (ν := Λ (Fin.last (m + 1)))
      have hinit_eq : Fin.init (Λ ∘ i.castSucc.succAbove) = Fin.init Λ ∘ i.succAbove := by
        ext j
        simp [Fin.init, Fin.castSucc_succAbove_castSucc]
      have hlast_eq : (Λ ∘ i.castSucc.succAbove) (Fin.last m) = Λ (Fin.last (m + 1)) := by
        simp only [Function.comp_apply]
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))]
        rfl
      calc
        expDiffOp Λ f = expDiffOp (Fin.init Λ) (expDiffStep (Λ (Fin.last (m + 1))) f) := rfl
        _ = expDiffOp (Fin.init Λ ∘ i.succAbove)
              (expDiffStep (Fin.init Λ i) (expDiffStep (Λ (Fin.last (m + 1))) f)) := ih
        _ = expDiffOp (Fin.init Λ ∘ i.succAbove)
              (expDiffStep (Λ (Fin.last (m + 1))) (expDiffStep (Λ i.castSucc) f)) := by rw [hcomm]
        _ = expDiffOp (Fin.init (Λ ∘ i.castSucc.succAbove))
              (expDiffStep ((Λ ∘ i.castSucc.succAbove) (Fin.last m))
                (expDiffStep (Λ i.castSucc) f)) := by rw [hinit_eq, hlast_eq]
        _ = expDiffOp (Λ ∘ i.castSucc.succAbove) (expDiffStep (Λ i.castSucc) f) := rfl

/-- `expDiffOp` on smooth functions is invariant under arbitrary permutations of exponents. -/
theorem expDiffOp_perm :
    ∀ {m : ℕ} (Λ : Fin m → ℂ) (σ : Equiv.Perm (Fin m)) {f : ℝ → ℂ},
      ContDiff ℝ ⊤ f → expDiffOp (Λ ∘ σ) f = expDiffOp Λ f
  | 0, _, _, _, _ => rfl
  | m + 1, Λ, σ, f, hf => by
    let k := σ (Fin.last m)
    let eSub : Fin m ≃ {j : Fin (m + 1) // j ≠ k} :=
      Equiv.ofBijective (fun i ↦ ⟨k.succAbove i, k.succAbove_ne i⟩)
        ⟨fun _ _ hab ↦ k.succAbove_right_injective (congrArg Subtype.val hab),
          fun j ↦ by
            obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq j.2
            exact ⟨z, Subtype.ext hz⟩⟩
    let σ'fun : Fin m → Fin m := fun i ↦
      eSub.symm ⟨σ i.castSucc, fun h ↦ (Fin.castSucc_lt_last i).ne (σ.injective h)⟩
    have hσ'inj : Function.Injective σ'fun := by
      intro a b hab
      have h1 : (⟨σ a.castSucc, _⟩ : {j : Fin (m + 1) // j ≠ k}) = ⟨σ b.castSucc, _⟩ :=
        eSub.symm.injective hab
      exact Fin.castSucc_injective _ (σ.injective (congrArg Subtype.val h1))
    let σ' : Equiv.Perm (Fin m) := Equiv.ofBijective σ'fun hσ'inj.bijective_of_finite
    have hcomp : Fin.init (Λ ∘ σ) = (Λ ∘ k.succAbove) ∘ σ' := by
      ext i
      have happ : eSub (σ' i) = ⟨σ i.castSucc, fun h ↦
          (Fin.castSucc_lt_last i).ne (σ.injective h)⟩ := by
        simp only [σ', Equiv.ofBijective_apply, σ'fun, eSub.apply_symm_apply]
      have hval := congrArg Subtype.val happ
      simp only [eSub] at hval
      exact congrArg Λ hval.symm
    rw [expDiffOp_succ, show (Λ ∘ σ) (Fin.last m) = Λ k from rfl, hcomp]
    rw [expDiffOp_perm (Λ ∘ k.succAbove) σ' (contDiff_expDiffStep hf)]
    exact (expDiffOp_eq_succAbove Λ k hf).symm

/-- Conjugation symmetry of `expDiffStep`. -/
theorem star_comp_expDiffStep {μ : ℂ} {f : ℝ → ℂ} (hf : ContDiff ℝ ⊤ f) :
    (star ∘ expDiffStep μ f) = expDiffStep (star μ) (star ∘ f) := by
  ext x
  have hdf : DifferentiableAt ℝ f x := (hf.differentiable (by simp)).differentiableAt
  have hderiv : deriv (fun t ↦ star (f t)) x = star (deriv f x) := by
    exact (hdf.hasDerivAt.star).deriv
  simp only [Function.comp_apply, expDiffStep_def, star_sub, star_mul']
  rw [show (star ∘ f) = fun t ↦ star (f t) from rfl, hderiv]

/-- Conjugation symmetry of `expDiffOp`. -/
theorem star_comp_expDiffOp :
    ∀ {m : ℕ} (Λ : Fin m → ℂ) {f : ℝ → ℂ},
      ContDiff ℝ ⊤ f → (star ∘ expDiffOp Λ f) = expDiffOp (star ∘ Λ) (star ∘ f)
  | 0, _, _, _ => rfl
  | _ + 1, Λ, f, hf => by
    simp only [expDiffOp_succ]
    have hinit : Fin.init (star ∘ Λ) = star ∘ Fin.init Λ := rfl
    have hlast : (star ∘ Λ) (Fin.last _) = star (Λ (Fin.last _)) := rfl
    rw [hinit, hlast, ← star_comp_expDiffStep hf]
    exact star_comp_expDiffOp (Fin.init Λ) (contDiff_expDiffStep hf)

end DiffOp

/-! ### Exponential polynomial solution space `expPolySpace` -/

section ExpPolySpace

/-- The solution space $E_{\Lambda_n} = \{f \in C^\infty(\mathbb{R}, \mathbb{C}) :
L_{\Lambda_n} f = 0\}$ of exponential polynomials with exponents
$\Lambda_n \in \mathbb{C}^{n+1}$. -/
noncomputable def expPolySpace {n : ℕ} (Λ : Fin (n + 1) → ℂ) : Submodule ℂ (ℝ → ℂ) where
  carrier := { f : ℝ → ℂ | ContDiff ℝ ⊤ f ∧ expDiffOp Λ f = 0 }
  zero_mem' := ⟨contDiff_zero_fun, expDiffOp_zero_fun Λ⟩
  add_mem' := fun ⟨hf1, hf2⟩ ⟨hg1, hg2⟩ ↦
    ⟨hf1.add hg1, by rw [expDiffOp_add Λ hf1 hg1, hf2, hg2, add_zero]⟩
  smul_mem' := fun c _ ⟨hf1, hf2⟩ ↦
    ⟨contDiff_const.smul hf1, by rw [expDiffOp_smul Λ c hf1, hf2, smul_zero]⟩

/-- Membership characterization for `expPolySpace`. -/
@[simp]
theorem mem_expPolySpace_iff {n : ℕ} {Λ : Fin (n + 1) → ℂ} {f : ℝ → ℂ} :
    f ∈ expPolySpace Λ ↔ ContDiff ℝ ⊤ f ∧ expDiffOp Λ f = 0 := Iff.rfl

theorem expPolySpace.contDiff {n : ℕ} {Λ : Fin (n + 1) → ℂ} {f : ℝ → ℂ}
    (hf : f ∈ expPolySpace Λ) : ContDiff ℝ ⊤ f := hf.1

theorem expPolySpace.expDiffOp_eq_zero {n : ℕ} {Λ : Fin (n + 1) → ℂ} {f : ℝ → ℂ}
    (hf : f ∈ expPolySpace Λ) : expDiffOp Λ f = 0 := hf.2

/-- Permutation invariance of the solution space $E_{\Lambda_n}$. -/
theorem expPolySpace_perm {n : ℕ} (Λ : Fin (n + 1) → ℂ) (σ : Equiv.Perm (Fin (n + 1))) :
    expPolySpace (Λ ∘ σ) = expPolySpace Λ := by
  ext f
  simp only [mem_expPolySpace_iff]
  exact ⟨fun ⟨hc, ho⟩ ↦ ⟨hc, by rwa [expDiffOp_perm Λ σ hc] at ho⟩,
    fun ⟨hc, ho⟩ ↦ ⟨hc, by rwa [expDiffOp_perm Λ σ hc]⟩⟩

/-- $E_{\Lambda_n}$ is closed under differentiation. -/
theorem deriv_mem_expPolySpace {n : ℕ} {Λ : Fin (n + 1) → ℂ} {f : ℝ → ℂ}
    (hf : f ∈ expPolySpace Λ) : deriv f ∈ expPolySpace Λ :=
  ⟨hf.1.deriv' (n := ⊤), by rw [expDiffOp_deriv Λ hf.1, hf.2]; ext x; simp⟩

/-- $E_{\Lambda_n}$ is closed under iterated differentiation. -/
theorem iteratedDeriv_mem_expPolySpace {n : ℕ} {Λ : Fin (n + 1) → ℂ} {f : ℝ → ℂ}
    (hf : f ∈ expPolySpace Λ) (k : ℕ) : iteratedDeriv k f ∈ expPolySpace Λ := by
  induction k with
  | zero => simpa using hf
  | succ k ih => simpa only [iteratedDeriv_succ] using deriv_mem_expPolySpace ih

/-- If $\Lambda_n$ is permutation-equivalent to $\overline{\Lambda_n}$, then $E_{\Lambda_n}$ is
closed under pointwise complex conjugation. -/
theorem star_comp_mem_expPolySpace {n : ℕ} {Λ : Fin (n + 1) → ℂ}
    (hconj : ∃ σ : Equiv.Perm (Fin (n + 1)), ∀ j, star (Λ j) = Λ (σ j))
    {f : ℝ → ℂ} (hf : f ∈ expPolySpace Λ) : (star ∘ f) ∈ expPolySpace Λ := by
  obtain ⟨σ, hσ⟩ := hconj
  have hΛ : star ∘ Λ = Λ ∘ σ := funext hσ
  have hc : ContDiff ℝ ⊤ (star ∘ f) := Complex.conjCLE.contDiff.comp hf.1
  have ho : expDiffOp Λ (star ∘ f) = 0 := by
    rw [← expDiffOp_perm Λ σ hc, ← hΛ, ← star_comp_expDiffOp Λ hf.1, hf.2]
    ext x; simp
  exact ⟨hc, ho⟩

/-- Every $f \in E_{\Lambda_n}$ with $f^{(j)}(0) = 0$ for all $j \le n$ vanishes identically. -/
theorem eq_zero_of_expDiffOp_eq_zero_of_iteratedDeriv_zero :
    ∀ {m : ℕ} (Λ : Fin m → ℂ) {f : ℝ → ℂ},
      ContDiff ℝ ⊤ f → expDiffOp Λ f = 0 → (∀ j < m, iteratedDeriv j f 0 = 0) → f = 0
  | 0, _, f, _, hf0, _ => hf0
  | m + 1, Λ, f, hfc, hLop, hiz => by
    let μ := Λ (Fin.last m)
    let g := expDiffStep μ f
    have hgc : ContDiff ℝ ⊤ g := contDiff_expDiffStep hfc
    have hgLop : expDiffOp (Fin.init Λ) g = 0 := hLop
    have hgiz : ∀ j < m, iteratedDeriv j g 0 = 0 := by
      intro j hj
      have hcomm : iteratedDeriv j g = expDiffStep μ (iteratedDeriv j f) := by
        induction j with
        | zero => simp [g]
        | succ j ih =>
          rw [iteratedDeriv_succ, ih (by omega),
            ← expDiffStep_deriv (contDiff_iteratedDeriv hfc j), ← iteratedDeriv_succ]
      rw [hcomm, expDiffStep_def, ← iteratedDeriv_succ, hiz (j + 1) (by omega),
        hiz j (by omega), mul_zero, sub_zero]
    have hg0 : g = 0 :=
      eq_zero_of_expDiffOp_eq_zero_of_iteratedDeriv_zero (Fin.init Λ) hgc hgLop hgiz
    have hder0 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.exp (-μ * (t : ℂ)) * f t) 0 x := by
      intro x
      have hdf : HasDerivAt f (deriv f x) x :=
        ((hfc.differentiable (by simp)).differentiableAt).hasDerivAt
      have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-μ * (t : ℂ)))
          (-μ * Complex.exp (-μ * (x : ℂ))) x := by
        have hlin : HasDerivAt (fun t : ℝ ↦ -μ * (t : ℂ)) (-μ) x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-μ)
        simpa [mul_comm] using hlin.cexp
      have hprod := hexp.mul hdf
      have hgx : deriv f x - μ * f x = 0 := by
        simpa [g, expDiffStep_def] using congrFun hg0 x
      convert hprod using 1
      linear_combination -Complex.exp (-μ * (x : ℂ)) * hgx
    have hconst := is_const_of_deriv_eq_zero
      (fun x ↦ (hder0 x).differentiableAt) (fun x ↦ (hder0 x).deriv)
    ext x
    have hx := hconst x 0
    have hf0 : f 0 = 0 := by simpa using hiz 0 (Nat.zero_lt_succ m)
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, hf0, mul_zero] at hx
    exact (mul_eq_zero.mp hx).resolve_left (Complex.exp_ne_zero _)

end ExpPolySpace

/-! ### Fundamental function `fundamentalFun` and its properties -/

section FundamentalFun

/-- Fundamental function $\Phi_{\Lambda_n}$ of $E_{\Lambda_n}$, satisfying
$L_{\Lambda_n} \Phi_{\Lambda_n} = 0$, $\Phi_{\Lambda_n}^{(j)}(0) = 0$ for $j < n$, and
$\Phi_{\Lambda_n}^{(n)}(0) = 1$. Defined recursively via iterated Volterra integrals. -/
@[expose] noncomputable def fundamentalFun : {n : ℕ} → (Fin (n + 1) → ℂ) → ℝ → ℂ
  | 0, Λ, x => Complex.exp (Λ 0 * (x : ℂ))
  | _ + 1, Λ, x =>
    ∫ t in (0 : ℝ)..x,
      Complex.exp (Λ (Fin.last _) * ((x - t : ℝ) : ℂ)) * fundamentalFun (Fin.init Λ) t

@[simp]
theorem fundamentalFun_zero_dim (Λ : Fin 1 → ℂ) (x : ℝ) :
    fundamentalFun Λ x = Complex.exp (Λ 0 * (x : ℂ)) := rfl

theorem fundamentalFun_succ_dim {n : ℕ} (Λ : Fin (n + 2) → ℂ) (x : ℝ) :
    fundamentalFun Λ x =
      ∫ t in (0 : ℝ)..x,
        Complex.exp (Λ (Fin.last (n + 1)) * ((x - t : ℝ) : ℂ)) *
          fundamentalFun (Fin.init Λ) t := rfl

@[simp]
theorem fundamentalFun_succ_dim_zero {n : ℕ} (Λ : Fin (n + 2) → ℂ) :
    fundamentalFun Λ 0 = 0 := by
  simp [fundamentalFun_succ_dim]

private theorem analyticOnNhd_intervalIntegral_zero {f : ℝ → ℂ}
    (hf : AnalyticOnNhd ℝ f Set.univ) :
    AnalyticOnNhd ℝ (fun x ↦ ∫ t in (0 : ℝ)..x, f t) Set.univ := by
  intro c _
  have hcont : Continuous f := hf.continuous
  have hint_eq : ∀ x : ℝ, (∫ t in (0 : ℝ)..x, f t) =
      (∫ t in (0 : ℝ)..c, f t) +
        ((x - c : ℝ) : ℂ) * ∫ s in (0 : ℝ)..1, f (c + s * (x - c)) := fun x ↦ by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 c)
      (hcont.intervalIntegrable (μ := volume) c x)).symm
    rw [hsplit]
    congr 1
    by_cases hxc : x - c = 0
    · have hxc' : x = c := sub_eq_zero.mp hxc
      simp [hxc']
    · have hsub : ∫ s in (0 : ℝ)..1, f (c + s * (x - c)) =
          ∫ s in (0 : ℝ)..1, f ((x - c) * s + c) := by
        congr 1; ext s; ring_nf
      rw [hsub]
      have hcomp := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1) f hxc c
      rw [hcomp]
      simp only [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hxc,
        Complex.ofReal_one, one_mul]
      have h1 : (x - c) * 0 + c = c := by ring
      have h2 : (x - c) * 1 + c = x := by ring
      rw [h1, h2]
  have heq_fun : (fun x ↦ ∫ t in (0 : ℝ)..x, f t) =
      fun x ↦ (∫ t in (0 : ℝ)..c, f t) +
        ((x - c : ℝ) : ℂ) *
          ∫ s in (0 : ℝ)..1, f (c + (s • ContinuousLinearMap.id ℝ ℝ) (x - c)) := by
    ext x
    rw [hint_eq x]
    rfl
  rw [heq_fun]
  have hL : AEStronglyMeasurable (fun s : ℝ ↦ s • ContinuousLinearMap.id ℝ ℝ)
      (volume.restrict (Ι (0 : ℝ) 1)) :=
    (continuous_id.smul continuous_const).aestronglyMeasurable
  have hL1 : ∀ᵐ s, s ∈ Ι (0 : ℝ) 1 → ‖s • ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := by
    refine Filter.Eventually.of_forall fun s hs ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    rw [norm_smul, Real.norm_eq_abs]
    have habs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
    exact (mul_le_of_le_one_right (abs_nonneg s) ContinuousLinearMap.norm_id_le).trans habs
  have han : AnalyticAt ℝ (fun z ↦ ∫ s in (0 : ℝ)..1,
      f (c + (s • ContinuousLinearMap.id ℝ ℝ) (z - c))) c :=
    (hf c (Set.mem_univ c)).intervalIntegral_comp hL hL1
  have hlin : AnalyticAt ℝ (fun x : ℝ ↦ ((x - c : ℝ) : ℂ)) c := by
    simpa [Complex.ofReal_sub] using
      (Complex.ofRealCLM.analyticAt c).fun_sub (analyticAt_const (v := (c : ℂ)))
  exact analyticAt_const.add (hlin.mul han)

/-- `fundamentalFun Λ` is real-analytic on all of $\mathbb{R}$. -/
theorem analyticOnNhd_fundamentalFun :
    ∀ {n : ℕ} (Λ : Fin (n + 1) → ℂ), AnalyticOnNhd ℝ (fundamentalFun Λ) Set.univ
  | 0, Λ => fun x _ ↦
    ((AnalyticAt.restrictScalars analyticAt_cexp).comp
      ((analyticAt_const (v := Λ 0)).fun_mul (Complex.ofRealCLM.analyticAt x)))
  | n + 1, Λ => by
    let μ := Λ (Fin.last (n + 1))
    have ih := analyticOnNhd_fundamentalFun (Fin.init Λ)
    have hexp_an : ∀ w : ℂ, AnalyticAt ℝ Complex.exp w :=
      fun _ ↦ AnalyticAt.restrictScalars analyticAt_cexp
    have hexp_mul : AnalyticOnNhd ℝ (fun t : ℝ ↦ Complex.exp (-μ * (t : ℂ))) Set.univ :=
      fun t _ ↦ (hexp_an _).comp
        ((analyticAt_const (v := -μ)).fun_mul (Complex.ofRealCLM.analyticAt t))
    have hprod : AnalyticOnNhd ℝ
        (fun t : ℝ ↦ Complex.exp (-μ * (t : ℂ)) * fundamentalFun (Fin.init Λ) t) Set.univ :=
      hexp_mul.mul ih
    have hint := analyticOnNhd_intervalIntegral_zero hprod
    have heq : fundamentalFun Λ = fun x : ℝ ↦ Complex.exp (μ * (x : ℂ)) *
        ∫ t in (0 : ℝ)..x, Complex.exp (-μ * (t : ℂ)) * fundamentalFun (Fin.init Λ) t := by
      ext x
      rw [fundamentalFun_succ_dim, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [heq]
    have hexp_mul' : AnalyticOnNhd ℝ (fun x : ℝ ↦ Complex.exp (μ * (x : ℂ))) Set.univ :=
      fun x _ ↦ (hexp_an _).comp
        ((analyticAt_const (v := μ)).fun_mul (Complex.ofRealCLM.analyticAt x))
    exact hexp_mul'.mul hint

/-- `fundamentalFun Λ` is $C^\infty$-smooth on $\mathbb{R}$. -/
theorem contDiff_fundamentalFun {n : ℕ} (Λ : Fin (n + 1) → ℂ) :
    ContDiff ℝ ⊤ (fundamentalFun Λ) :=
  (analyticOnNhd_fundamentalFun Λ).contDiff

/-- First-order recurrence
$(\frac{d}{dx} - \lambda_{n+1}) \Phi_{\Lambda_{n+1}} = \Phi_{\Lambda_n}$. -/
theorem expDiffStep_fundamentalFun {n : ℕ} (Λ : Fin (n + 2) → ℂ) :
    expDiffStep (Λ (Fin.last (n + 1))) (fundamentalFun Λ) = fundamentalFun (Fin.init Λ) := by
  let μ := Λ (Fin.last (n + 1))
  let g : ℝ → ℂ := fun t ↦ Complex.exp (-μ * (t : ℂ)) * fundamentalFun (Fin.init Λ) t
  have hgcont : Continuous g := by
    refine Continuous.mul ?_ (contDiff_fundamentalFun (Fin.init Λ)).continuous
    exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hPhi : fundamentalFun Λ =
      (fun t : ℝ ↦ Complex.exp (μ * (t : ℂ))) * (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, g t) := by
    ext x
    rw [Pi.mul_apply, fundamentalFun_succ_dim, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [g, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  ext x
  rw [expDiffStep_def, hPhi]
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (μ * (t : ℂ)))
      (μ * Complex.exp (μ * (x : ℂ))) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ μ * (t : ℂ)) μ x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul μ
    simpa [mul_comm] using hlin.cexp
  have hint_deriv : HasDerivAt (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, g t) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hgcont.intervalIntegrable (μ := volume) 0 x)
      hgcont.stronglyMeasurable.stronglyMeasurableAtFilter hgcont.continuousAt
  have hprod := hexp.mul hint_deriv
  rw [hprod.deriv, Pi.mul_apply]
  have hcancel : Complex.exp (μ * (x : ℂ)) * g x = fundamentalFun (Fin.init Λ) x := by
    simp only [g, ← mul_assoc, ← Complex.exp_add]
    simp
  linear_combination hcancel

/-- $L_{\Lambda_n} \Phi_{\Lambda_n} = 0$. -/
theorem expDiffOp_fundamentalFun :
    ∀ {n : ℕ} (Λ : Fin (n + 1) → ℂ), expDiffOp Λ (fundamentalFun Λ) = 0
  | 0, Λ => by
    ext x
    rw [expDiffOp_succ, expDiffOp_zero, expDiffStep_def, Pi.zero_apply]
    have hfun : fundamentalFun Λ = fun t : ℝ ↦ Complex.exp (Λ 0 * (t : ℂ)) :=
      funext (fundamentalFun_zero_dim Λ)
    have hder : HasDerivAt (fundamentalFun Λ) (Λ 0 * Complex.exp (Λ 0 * (x : ℂ))) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ Λ 0 * (t : ℂ)) (Λ 0) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Λ 0)
      simpa [hfun, mul_comm] using hlin.cexp
    rw [hder.deriv]
    simp [fundamentalFun_zero_dim]
  | n + 1, Λ => by
    rw [expDiffOp_succ, expDiffStep_fundamentalFun]
    exact expDiffOp_fundamentalFun (Fin.init Λ)

/-- $\Phi_{\Lambda_n} \in E_{\Lambda_n}$. -/
theorem fundamentalFun_mem_expPolySpace {n : ℕ} (Λ : Fin (n + 1) → ℂ) :
    fundamentalFun Λ ∈ expPolySpace Λ :=
  ⟨contDiff_fundamentalFun Λ, expDiffOp_fundamentalFun Λ⟩

/-- Initial condition at $0$: $\Phi_{\Lambda_n}^{(j)}(0) = 0$ for all $j < n$. -/
theorem iteratedDeriv_fundamentalFun_zero_lt :
    ∀ {n : ℕ} (Λ : Fin (n + 1) → ℂ) {j : ℕ}, j < n →
      iteratedDeriv j (fundamentalFun Λ) 0 = 0
  | 0, _, _, hj => (Nat.not_lt_zero _ hj).elim
  | n + 1, Λ, 0, _ => by simp
  | n + 1, Λ, j + 1, hj => by
    have hj' : j < n := Nat.succ_lt_succ_iff.mp hj
    have hstep : deriv (fundamentalFun Λ) =
        fun x ↦ Λ (Fin.last (n + 1)) • fundamentalFun Λ x + fundamentalFun (Fin.init Λ) x := by
      ext x
      have h := congrFun (expDiffStep_fundamentalFun Λ) x
      rw [expDiffStep_def] at h
      simp only [smul_eq_mul]
      linear_combination h
    have hc1 := contDiff_fundamentalFun Λ
    have hc2 := contDiff_fundamentalFun (Fin.init Λ)
    have hadd : iteratedDeriv j (deriv (fundamentalFun Λ)) =
        fun x ↦ Λ (Fin.last (n + 1)) * iteratedDeriv j (fundamentalFun Λ) x +
          iteratedDeriv j (fundamentalFun (Fin.init Λ)) x := by
      ext x
      rw [hstep, iteratedDeriv_fun_add
          ((hc1.const_smul (Λ (Fin.last (n + 1)))).contDiffAt.of_le le_top)
          (hc2.contDiffAt.of_le le_top), iteratedDeriv_fun_const_smul_field]
      simp only [smul_eq_mul]
    rw [iteratedDeriv_succ', hadd]
    dsimp only
    rw [iteratedDeriv_fundamentalFun_zero_lt Λ (Nat.lt_trans hj' (Nat.lt_succ_self n)),
      iteratedDeriv_fundamentalFun_zero_lt (Fin.init Λ) hj', mul_zero, add_zero]

/-- Initial condition at $0$: $\Phi_{\Lambda_n}^{(n)}(0) = 1$. -/
theorem iteratedDeriv_fundamentalFun_zero_self :
    ∀ {n : ℕ} (Λ : Fin (n + 1) → ℂ), iteratedDeriv n (fundamentalFun Λ) 0 = 1
  | 0, Λ => by simp
  | n + 1, Λ => by
    have hstep : deriv (fundamentalFun Λ) =
        fun x ↦ Λ (Fin.last (n + 1)) • fundamentalFun Λ x + fundamentalFun (Fin.init Λ) x := by
      ext x
      have h := congrFun (expDiffStep_fundamentalFun Λ) x
      rw [expDiffStep_def] at h
      simp only [smul_eq_mul]
      linear_combination h
    have hc1 := contDiff_fundamentalFun Λ
    have hc2 := contDiff_fundamentalFun (Fin.init Λ)
    rw [iteratedDeriv_succ', hstep,
      iteratedDeriv_fun_add ((hc1.const_smul (Λ (Fin.last (n + 1)))).contDiffAt.of_le le_top)
        (hc2.contDiffAt.of_le le_top),
      iteratedDeriv_fun_const_smul_field]
    simp only [smul_eq_mul]
    rw [iteratedDeriv_fundamentalFun_zero_lt Λ (Nat.lt_succ_self n),
      iteratedDeriv_fundamentalFun_zero_self (Fin.init Λ), mul_zero, zero_add]

/-- Uniqueness of the Cauchy problem for $\Phi_{\Lambda_n}$. -/
theorem fundamentalFun_unique {n : ℕ} {Λ : Fin (n + 1) → ℂ} {f : ℝ → ℂ}
    (hf : f ∈ expPolySpace Λ) (h0 : ∀ j < n, iteratedDeriv j f 0 = 0)
    (hn : iteratedDeriv n f 0 = 1) : f = fundamentalFun Λ := by
  have hdiff : f - fundamentalFun Λ ∈ expPolySpace Λ :=
    (expPolySpace Λ).sub_mem hf (fundamentalFun_mem_expPolySpace Λ)
  have hiz : ∀ j < n + 1, iteratedDeriv j (f - fundamentalFun Λ) 0 = 0 := by
    intro j hj
    rw [iteratedDeriv_sub (hf.1.contDiffAt.of_le le_top)
      ((contDiff_fundamentalFun Λ).contDiffAt.of_le le_top)]
    rcases lt_trichotomy j n with hlt | rfl | hgt
    · rw [h0 j hlt, iteratedDeriv_fundamentalFun_zero_lt Λ hlt, sub_self]
    · rw [hn, iteratedDeriv_fundamentalFun_zero_self Λ, sub_self]
    · omega
  exact sub_eq_zero.mp
    (eq_zero_of_expDiffOp_eq_zero_of_iteratedDeriv_zero Λ hdiff.1 hdiff.2 hiz)

/-- Existence and uniqueness of the Cauchy problem for $\Phi_{\Lambda_n}$ (`main.tex` lines
190–198). -/
theorem existsUnique_fundamentalFun {n : ℕ} (Λ : Fin (n + 1) → ℂ) :
    ∃! f : ℝ → ℂ, f ∈ expPolySpace Λ ∧
      (∀ j < n, iteratedDeriv j f 0 = 0) ∧ iteratedDeriv n f 0 = 1 :=
  ⟨fundamentalFun Λ,
    ⟨fundamentalFun_mem_expPolySpace Λ,
      fun _ hj ↦ iteratedDeriv_fundamentalFun_zero_lt Λ hj,
      iteratedDeriv_fundamentalFun_zero_self Λ⟩,
    fun _ ⟨hf, h0, hn⟩ ↦ fundamentalFun_unique hf h0 hn⟩

/-- Permutation invariance of the fundamental function $\Phi_{\Lambda_n}$. -/
theorem fundamentalFun_perm {n : ℕ} (Λ : Fin (n + 1) → ℂ) (σ : Equiv.Perm (Fin (n + 1))) :
    fundamentalFun (Λ ∘ σ) = fundamentalFun Λ := by
  refine fundamentalFun_unique ?_
    (fun j hj ↦ iteratedDeriv_fundamentalFun_zero_lt (Λ ∘ σ) hj)
    (iteratedDeriv_fundamentalFun_zero_self (Λ ∘ σ))
  rw [← expPolySpace_perm Λ σ]
  exact fundamentalFun_mem_expPolySpace (Λ ∘ σ)

/-- Conjugation symmetry of the fundamental function $\Phi_{\Lambda_n}$. -/
theorem fundamentalFun_conj {n : ℕ} (Λ : Fin (n + 1) → ℂ) (x : ℝ) :
    fundamentalFun (star ∘ Λ) x = star (fundamentalFun Λ x) := by
  have hmem : (star ∘ fundamentalFun Λ) ∈ expPolySpace (star ∘ Λ) := by
    have hc := Complex.conjCLE.contDiff.comp (contDiff_fundamentalFun Λ)
    have ho : expDiffOp (star ∘ Λ) (star ∘ fundamentalFun Λ) = 0 := by
      rw [← star_comp_expDiffOp Λ (contDiff_fundamentalFun Λ), expDiffOp_fundamentalFun Λ]
      ext t; simp
    exact ⟨hc, ho⟩
  have hderiv_star : ∀ k : ℕ, iteratedDeriv k (star ∘ fundamentalFun Λ) =
      star ∘ iteratedDeriv k (fundamentalFun Λ) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      ext t
      rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
      have hd : DifferentiableAt ℝ (iteratedDeriv k (fundamentalFun Λ)) t :=
        ((contDiff_fundamentalFun Λ).differentiable_iteratedDeriv k (by simp)).differentiableAt
      exact (hd.hasDerivAt.star).deriv
  have hfun : star ∘ fundamentalFun Λ = fundamentalFun (star ∘ Λ) := by
    refine fundamentalFun_unique hmem ?_ ?_
    · intro j hj
      rw [hderiv_star j, Function.comp_apply, iteratedDeriv_fundamentalFun_zero_lt Λ hj, star_zero]
    · rw [hderiv_star n, Function.comp_apply, iteratedDeriv_fundamentalFun_zero_self Λ, star_one]
  exact (congrFun hfun x).symm

/-- For zero exponents $\Lambda_n = 0$, $\Phi_0(x) = x^n / n!$. -/
theorem fundamentalFun_zero_params {n : ℕ} (x : ℝ) :
    fundamentalFun (0 : Fin (n + 1) → ℂ) x = (x : ℂ) ^ n / (Nat.factorial n : ℂ) := by
  let g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ n / (Nat.factorial n : ℂ)
  have hg_eq : g = ((Nat.factorial n : ℂ)⁻¹) • fun t : ℝ ↦ (t : ℂ) ^ n := by
    ext t
    simp [g, div_eq_mul_inv, mul_comm]
  have hc_pow : ∀ d : ℕ, ContDiff ℝ ⊤ (fun t : ℝ ↦ (t : ℂ) ^ d) :=
    fun d ↦ Complex.ofRealCLM.contDiff.pow d
  have hof : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 u :=
    fun u ↦ Complex.ofRealCLM.hasDerivAt (x := u)
  have hgc : ContDiff ℝ ⊤ g := (hc_pow n).div_const (Nat.factorial n : ℂ)
  have hgLop : ∀ {m : ℕ} (k : ℕ), k < m →
      expDiffOp (0 : Fin m → ℂ) (fun t : ℝ ↦ (t : ℂ) ^ k) = 0 := by
    intro m
    induction m with
    | zero => intro k hk; exact (Nat.not_lt_zero _ hk).elim
    | succ m ih =>
      intro k hk
      rw [expDiffOp_succ]
      have hinit : Fin.init (0 : Fin (m + 1) → ℂ) = 0 := rfl
      have hlast : (0 : Fin (m + 1) → ℂ) (Fin.last m) = 0 := rfl
      rw [hinit, hlast]
      have hstep : expDiffStep 0 (fun t : ℝ ↦ (t : ℂ) ^ k) =
          fun t : ℝ ↦ (k : ℂ) * (t : ℂ) ^ (k - 1) := by
        ext t
        rw [expDiffStep_def, zero_mul, sub_zero]
        have hpow : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ k)
            ((k : ℂ) * (t : ℂ) ^ (k - 1)) t := by
          simpa using (hof t).fun_pow k
        exact hpow.deriv
      rw [hstep]
      rcases k with _ | k
      · have h0 : (fun t : ℝ ↦ ((0 : ℕ) : ℂ) * (t : ℂ) ^ (0 - 1)) = (0 : ℝ → ℂ) := by
          ext t; simp
        rw [h0, expDiffOp_zero_fun]
      · have hsmul := expDiffOp_smul (0 : Fin m → ℂ) ((k + 1 : ℕ) : ℂ) (hc_pow k)
        change expDiffOp (0 : Fin m → ℂ) (((k + 1 : ℕ) : ℂ) • fun t : ℝ ↦ (t : ℂ) ^ k) = 0
        rw [hsmul, ih k (Nat.succ_lt_succ_iff.mp hk), smul_zero]
  have hLop : expDiffOp (0 : Fin (n + 1) → ℂ) g = 0 := by
    rw [hg_eq, expDiffOp_smul (0 : Fin (n + 1) → ℂ) _ (hc_pow n),
      hgLop n (Nat.lt_succ_self n), smul_zero]
  have hderiv_mon : ∀ k : ℕ, iteratedDeriv k (fun t : ℝ ↦ (t : ℂ) ^ n) =
      fun t : ℝ ↦ ((Nat.descFactorial n k : ℕ) : ℂ) * (t : ℂ) ^ (n - k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      ext t
      rw [iteratedDeriv_succ, ih]
      have hd : HasDerivAt (fun u : ℝ ↦ ((Nat.descFactorial n k : ℕ) : ℂ) * (u : ℂ) ^ (n - k))
          (((Nat.descFactorial n k : ℕ) : ℂ) *
            (((n - k : ℕ) : ℂ) * (t : ℂ) ^ (n - k - 1))) t := by
        simpa using ((hof t).fun_pow (n - k)).const_mul ((Nat.descFactorial n k : ℕ) : ℂ)
      rw [hd.deriv, Nat.descFactorial_succ, show n - (k + 1) = n - k - 1 from rfl]
      push_cast
      ring
  have hderiv_g : ∀ k : ℕ, iteratedDeriv k g 0 = if k = n then 1 else 0 := by
    intro k
    rw [hg_eq, iteratedDeriv_const_smul_field, hderiv_mon k]
    simp only [smul_eq_mul, Complex.ofReal_zero]
    rcases lt_trichotomy k n with hlt | rfl | hgt
    · have hne : k ≠ n := hlt.ne
      have hpos : 0 < n - k := Nat.sub_pos_of_lt hlt
      simp [hne, zero_pow hpos.ne']
    · simp [Nat.descFactorial_self, Nat.factorial_ne_zero]
    · have hne : k ≠ n := hgt.ne'
      simp [hne, Nat.descFactorial_of_lt hgt]
  have heq : g = fundamentalFun (0 : Fin (n + 1) → ℂ) :=
    fundamentalFun_unique ⟨hgc, hLop⟩
      (fun j hj ↦ by simp [hderiv_g j, hj.ne])
      (by simp [hderiv_g n])
  exact (congrFun heq x).symm

/-- Real-valuedness of $\Phi_{\Lambda_n}$ implies all its derivatives are real-valued. -/
theorem iteratedDeriv_fundamentalFun_im_eq_zero {n : ℕ} {Λ : Fin (n + 1) → ℂ}
    (hreal : ∀ x : ℝ, (fundamentalFun Λ x).im = 0) (k : ℕ) (x : ℝ) :
    (iteratedDeriv k (fundamentalFun Λ) x).im = 0 := by
  induction k generalizing x with
  | zero => simpa using hreal x
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hconst : iteratedDeriv k (fundamentalFun Λ) =
        fun t ↦ ((iteratedDeriv k (fundamentalFun Λ) t).re : ℂ) := by
      ext t
      exact Complex.ext rfl (by simpa using ih t)
    have hdf : DifferentiableAt ℝ (fun t ↦ (iteratedDeriv k (fundamentalFun Λ) t).re) x := by
      have hc := contDiff_iteratedDeriv (contDiff_fundamentalFun Λ) k
      exact ((Complex.reCLM.contDiff.comp hc).differentiable (by simp)).differentiableAt
    have hd : HasDerivAt (fun t : ℝ ↦ ((iteratedDeriv k (fundamentalFun Λ) t).re : ℂ))
        ((deriv (fun t ↦ (iteratedDeriv k (fundamentalFun Λ) t).re) x : ℝ) : ℂ) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hdf.hasDerivAt
    rw [hconst, hd.deriv]
    simp

/-- Real part of iterated derivative equals the iterated derivative of the real part. -/
theorem re_iteratedDeriv_fundamentalFun {n : ℕ} (Λ : Fin (n + 1) → ℂ) (k : ℕ) (x : ℝ) :
    (iteratedDeriv k (fundamentalFun Λ) x).re =
      iteratedDeriv k (fun t ↦ (fundamentalFun Λ t).re) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : (fun t ↦ (iteratedDeriv k (fundamentalFun Λ) t).re) =
        iteratedDeriv k (fun t ↦ (fundamentalFun Λ t).re) := funext fun t ↦ ih t
    rw [← hfun]
    have hd : DifferentiableAt ℝ (iteratedDeriv k (fundamentalFun Λ)) x :=
      ((contDiff_fundamentalFun Λ).differentiable_iteratedDeriv k (by simp)).differentiableAt
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt |>.deriv.symm

end FundamentalFun

end Papers.arxiv_2409_18136
