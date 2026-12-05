module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Morfe, Felix Otto, Christian Wagner,
   "The Gaussian free-field as a stream function: continuum version of the scale-by-scale
   homogenization result", arXiv:2404.00709, https://arxiv.org/abs/2404.00709. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00709.DriverCalculus

/-!
# Proxy SDEs and Proof of the Flux Decomposition Identity

Formalizes Sections 1 and 2 (`\label{sec:r-sde}`) of Morfe–Otto–Wagner:
1. Itô SDE specifications `IsProxyCorrectorSDE` (`\label{wr04}`), `IsGradProxyCorrectorSDE`
   (`\label{wr15}`), `IsProxyFluxCorrectorSDE` (`\label{wr02}`), `IsRotGradProxyFluxCorrectorSDE`
   (`\label{wr17}`), and `IsResiduumSDE` (`\label{wr03}`).
2. Itô product derivation (`\label{wr10}`, `\label{wr16}`) of `d(a (id + ∇φ̃))` in
   `flux_ito_increment`.
3. Derivation of the homogeneous linear SDE `dr = ε r ∇dφ`, `r|_{s=0} = 0` (`\label{wr11}`) for
   `r := a (id + ∇φ̃) - λ̃ id - J∇σ̃ - f` (`\label{wr12}`) in
   `residuum_discrepancy_homogeneous_sde`, and proof of the exact flux decomposition
   `a (id + ∇φ̃) = λ̃ id + J∇σ̃ + f` (`\label{wr07}`) in `proxy_flux_decomposition_ae_eq`.

## Main declarations

* `Papers.«arxiv-2404.00709».IsProxyCorrectorSDE`,
  `Papers.«arxiv-2404.00709».IsGradProxyCorrectorSDE`,
  `Papers.«arxiv-2404.00709».IsProxyFluxCorrectorSDE`,
  `Papers.«arxiv-2404.00709».IsRotGradProxyFluxCorrectorSDE`,
  `Papers.«arxiv-2404.00709».IsResiduumSDE`.
* `Papers.«arxiv-2404.00709».flux_ito_increment`,
  `Papers.«arxiv-2404.00709».residuum_discrepancy_homogeneous_sde`,
  `Papers.«arxiv-2404.00709».proxy_flux_decomposition_ae_eq`.

## Source correspondence

* `7009527.tex`: Section 1 (`\label{wr04}`, `\label{wr02}`,
  `\label{wr07}`, `\label{wr09}`, `\label{wr03}`) and Section 2 (`\label{wr12}`, `\label{wr11}`,
  `\label{wr16}`, `\label{wr15}`, `\label{wr10}`, `\label{wr17}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2404_00709

section ResiduumProof

variable {κ : Type*} [Fintype κ]

/-- Proxy corrector SDE (`\label{wr04}`):
$d\tilde\phi^j = \varepsilon (d\phi^j + \sum_{i=0}^1 \tilde\phi^i \partial_i d\phi^j)$,
$\tilde\phi|_{s=0} = 0$. -/
def IsProxyCorrectorSDE (ε : ℝ)
    (dφ : Fin 2 → κ → ℝ≥0 → ℝ)
    (gradDφ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ)
    (φTil : ℝ≥0 → MultiWienerSpace κ → Fin 2 → ℝ) : Prop :=
  ∀ j : Fin 2, IsMultiLocalItoProcess
    (fun s ω ↦ φTil s ω j) (fun _ ↦ 0) (fun _ _ ↦ 0)
    (fun k s ω ↦ ε * (dφ j k s + ∑ i : Fin 2, φTil s ω i * gradDφ k s i j))

/-- Gradient proxy corrector SDE (`\label{wr15}`):
$d(\nabla\tilde\phi) = \varepsilon (I + \nabla\tilde\phi)\nabla d\phi +
\varepsilon \sum_{i=0}^1 \tilde\phi^i \nabla\partial_i d\phi$, $(\nabla\tilde\phi)|_{s=0} = 0$. -/
def IsGradProxyCorrectorSDE (ε : ℝ)
    (gradDφ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ)
    (gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ)
    (φTil : ℝ≥0 → MultiWienerSpace κ → Fin 2 → ℝ)
    (gradφTil : ℝ≥0 → MultiWienerSpace κ → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ a b : Fin 2, IsMultiLocalItoProcess
    (fun s ω ↦ gradφTil s ω a b) (fun _ ↦ 0) (fun _ _ ↦ 0)
    (fun k s ω ↦ ε * (((1 + gradφTil s ω) * gradDφ k s) a b +
      ∑ i : Fin 2, φTil s ω i * gradPartialDφ i k s a b))

/-- Proxy flux corrector SDE (`\label{wr02}`):
$d\tilde\sigma^j = \varepsilon (d\sigma^j + \sum_{i=0}^1 \tilde\sigma^i \partial_i d\phi^j +
d\psi\,\tilde\phi^j) + (J\tilde\phi)^j \frac{\varepsilon^2}{2\tilde\lambda}\,ds$,
$\tilde\sigma|_{s=0} = 0$. -/
def IsProxyFluxCorrectorSDE (ε : ℝ)
    (dψ : κ → ℝ≥0 → ℝ)
    (gradDφ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ)
    (dσ : Fin 2 → κ → ℝ≥0 → ℝ)
    (φTil σTil : ℝ≥0 → MultiWienerSpace κ → Fin 2 → ℝ) : Prop :=
  ∀ j : Fin 2, IsMultiLocalItoProcess
    (fun s ω ↦ σTil s ω j) (fun _ ↦ 0)
    (fun s ω ↦ (rot90.mulVec (φTil s ω)) j * (ε ^ 2 / (2 * effDiffProxy ε (s : ℝ))))
    (fun k s ω ↦ ε * (dσ j k s + ∑ i : Fin 2, σTil s ω i * gradDφ k s i j +
      dψ k s * φTil s ω j))

/-- Rotated gradient proxy flux corrector SDE (`\label{wr17}`):
$d(J\nabla\tilde\sigma) = \varepsilon (J\nabla d\sigma + J\nabla\tilde\sigma \nabla d\phi +
\sum_i \tilde\sigma^i J\nabla\partial_i d\phi + (J\nabla d\psi)\otimes\tilde\phi +
d\psi\,J\nabla\tilde\phi) - \varepsilon^2 J\nabla\tilde\phi J \frac{ds}{2\tilde\lambda}$,
$(J\nabla\tilde\sigma)|_{s=0} = 0$. -/
def IsRotGradProxyFluxCorrectorSDE (ε : ℝ)
    (dψ : κ → ℝ≥0 → ℝ)
    (gradDψ : Fin 2 → κ → ℝ≥0 → ℝ)
    (gradDφ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ)
    (gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ)
    (gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ)
    (φTil σTil : ℝ≥0 → MultiWienerSpace κ → Fin 2 → ℝ)
    (gradφTil gradσTil : ℝ≥0 → MultiWienerSpace κ → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ a b : Fin 2, IsMultiLocalItoProcess
    (fun s ω ↦ (rot90 * gradσTil s ω) a b) (fun _ ↦ 0)
    (fun s ω ↦ -(ε ^ 2 * (rot90 * gradφTil s ω * rot90) a b / (2 * effDiffProxy ε (s : ℝ))))
    (fun k s ω ↦ ε * ((rot90 * gradDσ k s + rot90 * gradσTil s ω * gradDφ k s +
      (∑ i : Fin 2, σTil s ω i • (rot90 * gradPartialDφ i k s)) +
      Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k s)) (φTil s ω) +
      dψ k s • (rot90 * gradφTil s ω)) a b))

/-- Tensor-valued residuum SDE (`\label{wr03}`):
$df = \varepsilon (f \nabla d\phi +
\sum_{i=0}^1 (\tilde\phi^i a - \tilde\sigma^i J)\nabla\partial_i d\phi -
(J\nabla d\psi) \otimes \tilde\phi)$, $f|_{s=0} = 0$, where $a = I + \varepsilon\psi J$
(`\label{wr09}`). -/
def IsResiduumSDE (ε : ℝ)
    (gradDψ : Fin 2 → κ → ℝ≥0 → ℝ)
    (gradDφ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ)
    (gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ)
    (ψ : ℝ≥0 → MultiWienerSpace κ → ℝ)
    (φTil σTil : ℝ≥0 → MultiWienerSpace κ → Fin 2 → ℝ)
    (f : ℝ≥0 → MultiWienerSpace κ → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ a b : Fin 2, IsMultiLocalItoProcess
    (fun s ω ↦ f s ω a b) (fun _ ↦ 0) (fun _ _ ↦ 0)
    (fun k s ω ↦ ε * ((f s ω * gradDφ k s +
      (∑ i : Fin 2, (φTil s ω i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (ε * ψ s ω) • rot90) - σTil s ω i • rot90) * gradPartialDφ i k s) -
      Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k s)) (φTil s ω)) a b))

/-- **Itô increment of the flux `a (id + ∇φ̃)` (`\label{wr10}`, `\label{wr16}`)**: combining
$a = I + \varepsilon \psi J$ (`\label{wr09}`), `d∇φ̃` (`\label{wr15}`), `[dψ ∇∂_i dφ] = 0`
(`\label{wr13}`), and `[dψ ∇dφ] = -J ds / (2 λ̃)` (`\label{wr14}`), every entry of
$a_s (I + \nabla\tilde\phi_s)$ is an `IsMultiLocalItoProcess` with drift
$\varepsilon^2 (I - J \nabla\tilde\phi_s J) / (2 \tilde\lambda(s))$ and diffusion
$\varepsilon (-\tilde\lambda(s)\nabla d\phi + J\nabla d\sigma)(I + \nabla\tilde\phi_s) +
\varepsilon a_s ((I + \nabla\tilde\phi_s)\nabla d\phi +
\sum_i \tilde\phi^i \nabla\partial_i d\phi)$. -/
theorem flux_ito_increment {ε : ℝ}
    {dψ : κ → ℝ≥0 → ℝ}
    {gradDψ dφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {hessDψ gradDφ lapGradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : IsHelmholtzDriver ε dψ hessDψ gradDφ lapGradDφ gradDσ)
    (hIso : IsStationaryIsotropicDriver dψ gradDψ dφ gradDφ gradPartialDφ dσ)
    {ψ : ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hψ : IsMultiLocalItoProcess ψ (fun _ ↦ 0) (fun _ _ ↦ 0) (fun k s _ ↦ dψ k s))
    {φTil : ℝ≥0 → MultiWienerSpace κ → Fin 2 → ℝ}
    {gradφTil : ℝ≥0 → MultiWienerSpace κ → Matrix (Fin 2) (Fin 2) ℝ}
    (hgradφ : IsGradProxyCorrectorSDE ε gradDφ gradPartialDφ φTil gradφTil)
    (a b : Fin 2) :
    IsMultiLocalItoProcess
      (fun s ω ↦ (((1 : Matrix (Fin 2) (Fin 2) ℝ) + (ε * ψ s ω) • rot90) *
        (1 + gradφTil s ω)) a b)
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) a b)
      (fun s ω ↦ ε ^ 2 * ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
        rot90 * gradφTil s ω * rot90) a b / (2 * effDiffProxy ε (s : ℝ)))
      (fun k s ω ↦ ε * (((-(effDiffProxy ε (s : ℝ)) • gradDφ k s + rot90 * gradDσ k s) *
        (1 + gradφTil s ω) +
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (ε * ψ s ω) • rot90) *
          ((1 + gradφTil s ω) * gradDφ k s +
            ∑ i : Fin 2, φTil s ω i • gradPartialDφ i k s)) a b)) := by
  let ℱ := multiWienerFiltration κ
  let coeffMat (s : ℝ≥0) (ω : MultiWienerSpace κ) : Matrix (Fin 2) (Fin 2) ℝ :=
    1 + (ε * ψ s ω) • rot90
  have h1_ito (i j : Fin 2) : IsMultiLocalItoProcess
      (fun (_ : ℝ≥0) (_ : MultiWienerSpace κ) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) :=
    .of_isBoundedMultiItoProcess (isBoundedMultiItoProcess_const _)
  have hid_plus (i j : Fin 2) := (h1_ito i j).add (hgradφ i j)
  have hprod (c d : Fin 2) := isMultiLocalItoProcess_mul hψ (hid_plus c d)
  -- Identify Itô covariation drift of `ψ * (1 + ∇φ̃) c d` using `\label{wr13}` & `\label{wr14}`.
  have hcov_id (c d : Fin 2) (s : ℝ≥0) (ω : MultiWienerSpace κ) :
      (∑ k : κ, dψ k s * (0 + ε * (((1 + gradφTil s ω) * gradDφ k s) c d +
        ∑ i : Fin 2, φTil s ω i * gradPartialDφ i k s c d))) =
      ε * (-(1 / (2 * effDiffProxy ε (s : ℝ)))) * ((1 + gradφTil s ω) * rot90) c d := by
    obtain ⟨_, hpar13, _, _, _, _, _⟩ := hIso s
    have hwr14 := covRate_dψ_gradDφ_eq hH hIso s
    have hsplit : (∑ k : κ, dψ k s * (0 + ε * (((1 + gradφTil s ω) * gradDφ k s) c d +
        ∑ i : Fin 2, φTil s ω i * gradPartialDφ i k s c d))) =
        ε * (((1 + gradφTil s ω) c 0) * covRate dψ (fun k u ↦ gradDφ k u 0 d) s +
          ((1 + gradφTil s ω) c 1) * covRate dψ (fun k u ↦ gradDφ k u 1 d) s +
          ∑ i : Fin 2, φTil s ω i * covRate dψ (fun k u ↦ gradPartialDφ i k u c d) s) := by
      simp only [zero_add, Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two, covRate_apply,
        Finset.mul_sum]
      simp only [← Finset.sum_add_distrib]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit]
    simp only [hpar13, mul_zero, Finset.sum_const_zero, add_zero]
    have hB0 : covRate dψ (fun k u ↦ gradDφ k u 0 d) s =
        (-(1 / (2 * effDiffProxy ε (s : ℝ)))) * rot90 0 d := by
      have := congrFun (congrFun hwr14 0) d
      simpa only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] using this
    have hB1 : covRate dψ (fun k u ↦ gradDφ k u 1 d) s =
        (-(1 / (2 * effDiffProxy ε (s : ℝ)))) * rot90 1 d := by
      have := congrFun (congrFun hwr14 1) d
      simpa only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] using this
    rw [hB0, hB1]
    simp only [Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two]
    ring
  -- Combine `1 * (1 + ∇φ̃) a b` and `(ε * ψ * rot90) * (1 + ∇φ̃) a b`.
  have hcomb := (hid_plus a b).add
    (((hprod 0 b).smul (ε * rot90 a 0)).add ((hprod 1 b).smul (ε * rot90 a 1)))
  have hpred_x : IsStronglyPredictable ℱ
      (fun s ω ↦ (coeffMat s ω * (1 + gradφTil s ω)) a b) := by
    change StronglyMeasurable[ℱ.predictable] _
    have hψ_p := hψ.isStronglyPredictable_X
    have hg0 := (hid_plus 0 b).isStronglyPredictable_X
    have hg1 := (hid_plus 1 b).isStronglyPredictable_X
    have heq_x : Function.uncurry (fun s ω ↦ (coeffMat s ω * (1 + gradφTil s ω)) a b) =
        fun p ↦ ((1 : Matrix (Fin 2) (Fin 2) ℝ) a 0 + ε * ψ p.1 p.2 * rot90 a 0) *
            (((fun (_ : ℝ≥0) (_ : MultiWienerSpace κ) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 b) +
              fun s ω ↦ gradφTil s ω 0 b) p.1 p.2) +
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) a 1 + ε * ψ p.1 p.2 * rot90 a 1) *
            (((fun (_ : ℝ≥0) (_ : MultiWienerSpace κ) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 b) +
              fun s ω ↦ gradφTil s ω 1 b) p.1 p.2) := by
      ext ⟨s, ω⟩
      dsimp only [Function.uncurry, coeffMat, Pi.add_apply]
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_two]
    rw [heq_x]
    exact (((stronglyMeasurable_const.add ((hψ_p.const_mul ε).mul_const (rot90 a 0))).mul hg0).add
      ((stronglyMeasurable_const.add ((hψ_p.const_mul ε).mul_const (rot90 a 1))).mul hg1))
  have hpred_drift : IsStronglyPredictable ℱ
      (fun s ω ↦ ε ^ 2 * ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
        rot90 * gradφTil s ω * rot90) a b / (2 * effDiffProxy ε (s : ℝ))) := by
    change StronglyMeasurable[ℱ.predictable] _
    have hcont : Continuous (fun s : ℝ≥0 ↦ ε ^ 2 / (2 * effDiffProxy ε (s : ℝ))) := by
      refine continuous_const.div (continuous_const.mul ?_) fun s ↦
        mul_ne_zero two_ne_zero (effDiffProxy_ne_zero s.coe_nonneg)
      exact Real.continuous_sqrt.comp
        (continuous_const.add (continuous_const.mul NNReal.continuous_coe))
    have hdet : IsStronglyPredictable ℱ
        (fun (s : ℝ≥0) (_ : MultiWienerSpace κ) ↦ ε ^ 2 / (2 * effDiffProxy ε (s : ℝ))) :=
      StronglyAdapted.isStronglyPredictable_of_continuous
        (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ hcont)
    have hg00 := (hgradφ 0 0).isStronglyPredictable_X
    have hg01 := (hgradφ 0 1).isStronglyPredictable_X
    have hg10 := (hgradφ 1 0).isStronglyPredictable_X
    have hg11 := (hgradφ 1 1).isStronglyPredictable_X
    have heq : Function.uncurry (fun s ω ↦ ε ^ 2 * ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
        rot90 * gradφTil s ω * rot90) a b / (2 * effDiffProxy ε (s : ℝ))) =
        fun p ↦ (ε ^ 2 / (2 * effDiffProxy ε (p.1 : ℝ))) *
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) a b -
            ((rot90 a 0 * gradφTil p.1 p.2 0 0 +
                rot90 a 1 * gradφTil p.1 p.2 1 0) * rot90 0 b +
             (rot90 a 0 * gradφTil p.1 p.2 0 1 +
                rot90 a 1 * gradφTil p.1 p.2 1 1) * rot90 1 b)) := by
      ext ⟨s, ω⟩
      dsimp only [Function.uncurry]
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [heq]
    refine StronglyMeasurable.mul hdet (stronglyMeasurable_const.sub ?_)
    exact ((((hg00.const_mul (rot90 a 0)).add
      (hg10.const_mul (rot90 a 1))).mul_const (rot90 0 b)).add
      (((hg01.const_mul (rot90 a 0)).add
      (hg11.const_mul (rot90 a 1))).mul_const (rot90 1 b)))
  have hpred_diff (k : κ) : IsStronglyPredictable ℱ
      (fun s ω ↦ ε * (((-(effDiffProxy ε (s : ℝ)) • gradDφ k s + rot90 * gradDσ k s) *
        (1 + gradφTil s ω) +
        coeffMat s ω * ((1 + gradφTil s ω) * gradDφ k s +
          ∑ i : Fin 2, φTil s ω i • gradPartialDφ i k s)) a b)) := by
    change StronglyMeasurable[ℱ.predictable] _
    have heq_diff : Function.uncurry (fun (s : ℝ≥0) (ω : MultiWienerSpace κ) ↦
        ε * (((-(effDiffProxy ε (s : ℝ)) • gradDφ k s +
          rot90 * gradDσ k s) * (1 + gradφTil s ω) +
          coeffMat s ω * ((1 + gradφTil s ω) * gradDφ k s +
            ∑ i : Fin 2, φTil s ω i • gradPartialDφ i k s)) a b)) =
        Function.uncurry (fun (s : ℝ≥0) (ω : MultiWienerSpace κ) ↦
          (0 + ε * (((1 + gradφTil s ω) * gradDφ k s) a b +
            ∑ i : Fin 2, φTil s ω i * gradPartialDφ i k s a b)) +
          ((ε * rot90 a 0) * (ψ s ω * (0 + ε * (((1 + gradφTil s ω) * gradDφ k s) 0 b +
            ∑ i : Fin 2, φTil s ω i * gradPartialDφ i k s 0 b)) +
            (((fun (_ : ℝ≥0) (_ : MultiWienerSpace κ) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 b) +
              fun s ω ↦ gradφTil s ω 0 b) s ω) * dψ k s) +
          (ε * rot90 a 1) * (ψ s ω * (0 + ε * (((1 + gradφTil s ω) * gradDφ k s) 1 b +
            ∑ i : Fin 2, φTil s ω i * gradPartialDφ i k s 1 b)) +
            (((fun (_ : ℝ≥0) (_ : MultiWienerSpace κ) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 b) +
              fun s ω ↦ gradφTil s ω 1 b) s ω) * dψ k s))) := by
      ext ⟨s, ω⟩
      have hhelm := (hH k s).1
      have hrot_eq : -(effDiffProxy ε (s : ℝ)) • gradDφ k s + rot90 * gradDσ k s =
          dψ k s • rot90 := by
        calc -(effDiffProxy ε (s : ℝ)) • gradDφ k s + rot90 * gradDσ k s
            = -(effDiffProxy ε (s : ℝ) • gradDφ k s) +
                (effDiffProxy ε (s : ℝ) • gradDφ k s + dψ k s • rot90) := by
              rw [← hhelm, neg_smul]
          _ = dψ k s • rot90 := by abel
      dsimp only [Function.uncurry, coeffMat, Pi.add_apply]
      rw [hrot_eq]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fin.sum_univ_two]
      fin_cases a <;> fin_cases b <;> simp <;> ring
    rw [heq_diff]
    exact ((hid_plus a b).locallyBrownianIntegrable_diff k).isStronglyPredictable.add
      ((((hprod 0 b).locallyBrownianIntegrable_diff k).isStronglyPredictable.const_mul
        (ε * rot90 a 0)).add
      (((hprod 1 b).locallyBrownianIntegrable_diff k).isStronglyPredictable.const_mul
        (ε * rot90 a 1)))
  refine hcomb.congr_ae hpred_x hpred_drift hpred_diff
    (.of_forall fun _ _ ↦ by
      dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coeffMat]
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fin.sum_univ_two]
      fin_cases a <;> fin_cases b <;> simp <;> ring)
    (.of_forall fun _ ↦ by
      dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [Matrix.one_apply]
      fin_cases a <;> fin_cases b <;> simp)
    (fun _ ↦ .of_forall fun ω ↦ .of_forall fun s ↦ by
      dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hcov_id 0 b s ω, hcov_id 1 b s ω]
      simp only [zero_add, add_zero, mul_zero]
      have hJ2 : (rot90 * (1 + gradφTil s ω) * rot90) a b =
          (-(1 : Matrix (Fin 2) (Fin 2) ℝ) + rot90 * gradφTil s ω * rot90) a b := by
        have hm : rot90 * (1 + gradφTil s ω) * rot90 =
            -1 + rot90 * gradφTil s ω * rot90 := by
          rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, rot90_mul_rot90]
        rw [hm]
      have hlhs : (ε * rot90 a 0) * ((1 + gradφTil s ω) * rot90) 0 b +
          (ε * rot90 a 1) * ((1 + gradφTil s ω) * rot90) 1 b =
          ε * (rot90 * (1 + gradφTil s ω) * rot90) a b := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
      calc (ε * rot90 a 0) * (ε * (-(1 / (2 * effDiffProxy ε (s : ℝ)))) *
              ((1 + gradφTil s ω) * rot90) 0 b) +
            (ε * rot90 a 1) * (ε * (-(1 / (2 * effDiffProxy ε (s : ℝ)))) *
              ((1 + gradφTil s ω) * rot90) 1 b)
          = -(1 / (2 * effDiffProxy ε (s : ℝ))) *
              (ε * ((ε * rot90 a 0) * ((1 + gradφTil s ω) * rot90) 0 b +
                    (ε * rot90 a 1) * ((1 + gradφTil s ω) * rot90) 1 b)) := by ring
        _ = -(1 / (2 * effDiffProxy ε (s : ℝ))) *
              (ε * (ε * (rot90 * (1 + gradφTil s ω) * rot90) a b)) := by rw [hlhs]
        _ = -(1 / (2 * effDiffProxy ε (s : ℝ))) *
              (ε * (ε * (-(1 : Matrix (Fin 2) (Fin 2) ℝ) +
                rot90 * gradφTil s ω * rot90) a b)) := by rw [hJ2]
        _ = ε ^ 2 * ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
              rot90 * gradφTil s ω * rot90) a b / (2 * effDiffProxy ε (s : ℝ)) := by
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply]; ring)
    (fun k _ ↦ .of_forall fun ω ↦ .of_forall fun s ↦ by
      have hhelm := (hH k s).1
      have hrot_eq : -(effDiffProxy ε (s : ℝ)) • gradDφ k s + rot90 * gradDσ k s =
          dψ k s • rot90 := by
        calc -(effDiffProxy ε (s : ℝ)) • gradDφ k s + rot90 * gradDσ k s
            = -(effDiffProxy ε (s : ℝ) • gradDφ k s) +
                (effDiffProxy ε (s : ℝ) • gradDφ k s + dψ k s • rot90) := by
              rw [← hhelm, neg_smul]
          _ = dψ k s • rot90 := by abel
      dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coeffMat]
      rw [hrot_eq]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fin.sum_univ_two]
      fin_cases a <;> fin_cases b <;> simp <;> ring)

/-- **Homogeneous SDE for the decomposition discrepancy (`\label{wr11}`)**:
defining $r := a (I + \nabla\tilde\phi) - \tilde\lambda I - J\nabla\tilde\sigma - f$
(`\label{wr12}`), $r$ satisfies $dr = \varepsilon r \nabla d\phi$ with $r|_{s=0} = 0$. -/
theorem residuum_discrepancy_homogeneous_sde {ε : ℝ}
    {dψ : κ → ℝ≥0 → ℝ}
    {gradDψ dφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {hessDψ gradDφ lapGradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : IsHelmholtzDriver ε dψ hessDψ gradDφ lapGradDφ gradDσ)
    (hIso : IsStationaryIsotropicDriver dψ gradDψ dφ gradDφ gradPartialDφ dσ)
    (hgradDφ_cont : ∀ k : κ, ∀ i j : Fin 2, Continuous (fun s : ℝ≥0 ↦ gradDφ k s i j))
    {ψ : ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hψ : IsMultiLocalItoProcess ψ (fun _ ↦ 0) (fun _ _ ↦ 0) (fun k s _ ↦ dψ k s))
    {φTil σTil : ℝ≥0 → MultiWienerSpace κ → Fin 2 → ℝ}
    {gradφTil gradσTil f : ℝ≥0 → MultiWienerSpace κ → Matrix (Fin 2) (Fin 2) ℝ}
    (hgradφ : IsGradProxyCorrectorSDE ε gradDφ gradPartialDφ φTil gradφTil)
    (hrotσ : IsRotGradProxyFluxCorrectorSDE ε dψ gradDψ gradDφ gradPartialDφ gradDσ
      φTil σTil gradφTil gradσTil)
    (hf : IsResiduumSDE ε gradDψ gradDφ gradPartialDφ ψ φTil σTil f)
    (a b : Fin 2) :
    let r (s : ℝ≥0) (ω : MultiWienerSpace κ) : Matrix (Fin 2) (Fin 2) ℝ :=
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (ε * ψ s ω) • rot90) * (1 + gradφTil s ω) -
        effDiffProxy ε (s : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        rot90 * gradσTil s ω - f s ω
    IsMultiLocalItoProcess (fun s ω ↦ r s ω a b) (fun _ ↦ 0) (fun _ _ ↦ 0)
      (fun k s ω ↦ ε * (r s ω * gradDφ k s) a b) := by
  intro r
  let ℱ := multiWienerFiltration κ
  let id_ab : ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ) a b
  have hflux := flux_ito_increment hH hIso hψ hgradφ a b
  -- Construct `C¹` extension of `u ↦ effDiffProxy ε u * id_ab` to all of `ℝ`.
  let g (u : ℝ) : ℝ :=
    (if 0 ≤ u then effDiffProxy ε u else 1 + (ε ^ 2 / 2) * u) * id_ab
  let g' (u : ℝ) : ℝ :=
    (if 0 ≤ u then ε ^ 2 / (2 * effDiffProxy ε u) else ε ^ 2 / 2) * id_ab
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (g' u) u := by
    intro u
    rcases lt_trichotomy u 0 with hu | rfl | hu
    · have hev : g =ᶠ[𝓝 u] fun t : ℝ ↦ (1 + (ε ^ 2 / 2) * t) * id_ab := by
        filter_upwards [Iio_mem_nhds hu] with t ht
        simp [g, not_le.mpr ht]
      have hd : HasDerivAt (fun t : ℝ ↦ (1 + (ε ^ 2 / 2) * t) * id_ab)
          ((ε ^ 2 / 2) * id_ab) u := by
        simpa only [id_eq, mul_one] using
          ((((hasDerivAt_id u).const_mul (ε ^ 2 / 2)).const_add (1 : ℝ)).mul_const id_ab)
      have hres := hd.congr_of_eventuallyEq hev
      have hg'u : g' u = (ε ^ 2 / 2) * id_ab := by simp [g', not_le.mpr hu]
      rwa [hg'u]
    · have hright : HasDerivWithinAt g (g' 0) (Ici 0) 0 := by
        have heq : EqOn g (fun t : ℝ ↦ effDiffProxy ε t * id_ab) (Ici 0) := fun t ht ↦ by
          simp [g, show 0 ≤ t from ht]
        have hd : HasDerivWithinAt (fun t : ℝ ↦ effDiffProxy ε t * id_ab)
            ((ε ^ 2 / (2 * effDiffProxy ε 0)) * id_ab) (Ici 0) 0 :=
          ((hasDerivAt_effDiffProxy ε le_rfl).mul_const id_ab).hasDerivWithinAt
        have hg'0 : g' 0 = (ε ^ 2 / (2 * effDiffProxy ε 0)) * id_ab := by simp [g']
        rw [hg'0]
        exact hd.congr_of_eventuallyEq (eventuallyEq_nhdsWithin_of_eqOn heq) (by simp [g])
      have hleft : HasDerivWithinAt g (g' 0) (Iic 0) 0 := by
        have heq : EqOn g (fun t : ℝ ↦ (1 + (ε ^ 2 / 2) * t) * id_ab) (Iic 0) := fun t ht ↦ by
          rcases lt_or_eq_of_le ht with hlt | rfl
          · simp [g, not_le.mpr hlt]
          · simp [g]
        have hd0 : HasDerivAt (fun t : ℝ ↦ (1 + (ε ^ 2 / 2) * t) * id_ab)
            ((ε ^ 2 / 2) * id_ab) 0 := by
          simpa only [id_eq, mul_one] using
            ((((hasDerivAt_id (0 : ℝ)).const_mul (ε ^ 2 / 2)).const_add (1 : ℝ)).mul_const id_ab)
        have hg'0 : g' 0 = (ε ^ 2 / 2) * id_ab := by simp [g']
        rw [hg'0]
        exact hd0.hasDerivWithinAt.congr_of_eventuallyEq
          (eventuallyEq_nhdsWithin_of_eqOn heq) (by simp [g])
      exact hasDerivWithinAt_univ.mp ((hleft.union hright).congr_set (by rw [Iic_union_Ici]))
    · have hev : g =ᶠ[𝓝 u] fun t : ℝ ↦ effDiffProxy ε t * id_ab := by
        filter_upwards [Ioi_mem_nhds hu] with t ht
        simp [g, ht.le]
      have hd := ((hasDerivAt_effDiffProxy ε hu.le).mul_const id_ab).congr_of_eventuallyEq hev
      have hg'u : g' u = (ε ^ 2 / (2 * effDiffProxy ε u)) * id_ab := by simp [g', hu.le]
      rwa [hg'u]
  have hg'_cont : Continuous g' := by
    have hp : ContinuousOn g' (Ici 0) := by
      have hp0 : ContinuousOn (fun u : ℝ ↦ (ε ^ 2 / (2 * effDiffProxy ε u)) * id_ab) (Ici 0) := by
        intro u hu
        refine ((continuousAt_const.div (continuousAt_const.mul ?_)
          (mul_ne_zero two_ne_zero (effDiffProxy_ne_zero hu))).mul
            continuousAt_const).continuousWithinAt
        exact Real.continuous_sqrt.continuousAt.comp
          (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      exact hp0.congr fun u hu ↦ by simp [g', show 0 ≤ u from hu]
    have hn : ContinuousOn g' (Iic 0) := by
      have hn0 : ContinuousOn (fun _ : ℝ ↦ (ε ^ 2 / 2) * id_ab) (Iic 0) := continuousOn_const
      exact hn0.congr fun u hu ↦ by
        rcases lt_or_eq_of_le hu with hlt | rfl
        · simp [g', not_le.mpr hlt]
        · simp [g']
    have hunion := hp.union_of_isClosed hn isClosed_Ici isClosed_Iic
    rw [Ici_union_Iic] at hunion
    exact continuousOn_univ.mp hunion
  have hlam : IsMultiLocalItoProcess
      (fun (s : ℝ≥0) (_ : MultiWienerSpace κ) ↦
        (effDiffProxy ε (s : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) a b)
      (fun _ ↦ id_ab)
      (fun (s : ℝ≥0) (_ : MultiWienerSpace κ) ↦
        (ε ^ 2 / (2 * effDiffProxy ε (s : ℝ))) * id_ab)
      (fun _ _ _ ↦ 0) := by
    have hdet := isBoundedMultiItoProcess_deterministic (κ := κ) g g' hg_deriv hg'_cont
    refine (IsMultiLocalItoProcess.of_isBoundedMultiItoProcess (κ := κ) hdet).congr_ae
      (StronglyAdapted.isStronglyPredictable_of_continuous
        (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ ?_))
      (StronglyAdapted.isStronglyPredictable_of_continuous
        (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ ?_))
      (fun _ ↦ StronglyAdapted.isStronglyPredictable_of_continuous
        (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const))
      (.of_forall fun _ _ ↦ by
        simp [g, id_ab, Matrix.smul_apply, smul_eq_mul])
      (.of_forall fun _ ↦ by simp [g])
      (fun _ ↦ .of_forall fun _ ↦ .of_forall fun (s : ℝ≥0) ↦ by
        dsimp only [g']
        rw [ite_eq_left s.coe_nonneg])
      (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ rfl)
    · exact ((Real.continuous_sqrt.comp (continuous_const.add
        (continuous_const.mul NNReal.continuous_coe))).mul continuous_const)
    · exact ((continuous_const.div (continuous_const.mul
        (Real.continuous_sqrt.comp (continuous_const.add
          (continuous_const.mul NNReal.continuous_coe)))) fun (s : ℝ≥0) ↦
        mul_ne_zero two_ne_zero (effDiffProxy_ne_zero s.coe_nonneg)).mul continuous_const)
  have hsub := ((hflux.sub hlam).sub (hrotσ a b)).sub (hf a b)
  have hpred_r : IsStronglyPredictable ℱ (fun s ω ↦ r s ω a b) :=
    ((hflux.isStronglyPredictable_X.sub hlam.isStronglyPredictable_X).sub
      (hrotσ a b).isStronglyPredictable_X).sub (hf a b).isStronglyPredictable_X
  have hpred_diff (k : κ) : IsStronglyPredictable ℱ
      (fun s ω ↦ ε * (r s ω * gradDφ k s) a b) := by
    change StronglyMeasurable[ℱ.predictable] _
    have hfl0 := (flux_ito_increment hH hIso hψ hgradφ a 0).isStronglyPredictable_X
    have hfl1 := (flux_ito_increment hH hIso hψ hgradφ a 1).isStronglyPredictable_X
    have hro0 := (hrotσ a 0).isStronglyPredictable_X
    have hro1 := (hrotσ a 1).isStronglyPredictable_X
    have hf0 := (hf a 0).isStronglyPredictable_X
    have hf1 := (hf a 1).isStronglyPredictable_X
    have hlam0 : IsStronglyPredictable ℱ
        (fun (s : ℝ≥0) (_ : MultiWienerSpace κ) ↦
          (effDiffProxy ε (s : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) a 0) :=
      StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ (Real.continuous_sqrt.comp (continuous_const.add
          (continuous_const.mul NNReal.continuous_coe))).mul continuous_const)
    have hlam1 : IsStronglyPredictable ℱ
        (fun (s : ℝ≥0) (_ : MultiWienerSpace κ) ↦
          (effDiffProxy ε (s : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) a 1) :=
      StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ (Real.continuous_sqrt.comp (continuous_const.add
          (continuous_const.mul NNReal.continuous_coe))).mul continuous_const)
    have hc0 : IsStronglyPredictable ℱ
        (fun (s : ℝ≥0) (_ : MultiWienerSpace κ) ↦ gradDφ k s 0 b) :=
      StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ hgradDφ_cont k 0 b)
    have hc1 : IsStronglyPredictable ℱ
        (fun (s : ℝ≥0) (_ : MultiWienerSpace κ) ↦ gradDφ k s 1 b) :=
      StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ hgradDφ_cont k 1 b)
    have heq : Function.uncurry (fun s ω ↦ ε * (r s ω * gradDφ k s) a b) =
        fun p ↦ ε * (r p.1 p.2 a 0 * gradDφ k p.1 0 b + r p.1 p.2 a 1 * gradDφ k p.1 1 b) := by
      ext ⟨s, ω⟩; dsimp only [Function.uncurry]; simp only [Matrix.mul_apply, Fin.sum_univ_two]
    rw [heq]
    exact (((((hfl0.sub hlam0).sub hro0).sub hf0).mul hc0).add
      ((((hfl1.sub hlam1).sub hro1).sub hf1).mul hc1)).const_mul ε
  refine hsub.congr_ae hpred_r stronglyMeasurable_const hpred_diff
    (.of_forall fun _ _ ↦ rfl)
    (.of_forall fun _ ↦ by dsimp only [Pi.sub_apply, id_ab]; ring)
    (fun _ ↦ .of_forall fun ω ↦ .of_forall fun s ↦ by
      dsimp only [Pi.sub_apply, id_ab]
      simp only [Matrix.sub_apply]
      have hne : (2 : ℝ) * effDiffProxy ε (s : ℝ) ≠ 0 :=
        mul_ne_zero two_ne_zero (effDiffProxy_ne_zero s.coe_nonneg)
      field_simp [hne]
      ring)
    (fun k _ ↦ .of_forall fun ω ↦ .of_forall fun s ↦ by
      dsimp only [Pi.sub_apply, r]
      have hhelm := (hH k s).1
      have hrot_eq : -(effDiffProxy ε (s : ℝ) • gradDφ k s) + rot90 * gradDσ k s =
          dψ k s • rot90 := by
        calc -(effDiffProxy ε (s : ℝ) • gradDφ k s) + rot90 * gradDσ k s
            = -(effDiffProxy ε (s : ℝ) • gradDφ k s) +
                (effDiffProxy ε (s : ℝ) • gradDφ k s + dψ k s • rot90) := by
              rw [← hhelm]
          _ = dψ k s • rot90 := by abel
      have hrot_cancel :
          (-(effDiffProxy ε (s : ℝ) • gradDφ k s) + rot90 * gradDσ k s) * gradφTil s ω -
            dψ k s • (rot90 * gradφTil s ω) = 0 := by
        rw [hrot_eq, smul_mul_assoc, sub_self]
      have hsplit_lhs :
          ((-(effDiffProxy ε (s : ℝ) • gradDφ k s) + rot90 * gradDσ k s) * (1 + gradφTil s ω) +
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (ε * ψ s ω) • rot90) *
              ((1 + gradφTil s ω) * gradDφ k s +
                ∑ i : Fin 2, φTil s ω i • gradPartialDφ i k s)) -
          (rot90 * gradDσ k s + rot90 * gradσTil s ω * gradDφ k s +
            (∑ i : Fin 2, σTil s ω i • (rot90 * gradPartialDφ i k s)) +
            Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k s)) (φTil s ω) +
            dψ k s • (rot90 * gradφTil s ω)) -
          (f s ω * gradDφ k s +
            (∑ i : Fin 2, (φTil s ω i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
              (ε * ψ s ω) • rot90) - σTil s ω i • rot90) * gradPartialDφ i k s) -
            Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k s)) (φTil s ω)) =
          ((-(effDiffProxy ε (s : ℝ) • gradDφ k s) + rot90 * gradDσ k s) * 1 +
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (ε * ψ s ω) • rot90) *
              ((1 + gradφTil s ω) * gradDφ k s +
                ∑ i : Fin 2, φTil s ω i • gradPartialDφ i k s)) -
          (rot90 * gradDσ k s + rot90 * gradσTil s ω * gradDφ k s +
            (∑ i : Fin 2, σTil s ω i • (rot90 * gradPartialDφ i k s)) +
            Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k s)) (φTil s ω)) -
          (f s ω * gradDφ k s +
            (∑ i : Fin 2, (φTil s ω i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
              (ε * ψ s ω) • rot90) - σTil s ω i • rot90) * gradPartialDφ i k s) -
            Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k s)) (φTil s ω)) := by
        ext i j
        have hcij := congrFun (congrFun hrot_cancel i) j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
          Matrix.zero_apply, smul_eq_mul, Fin.sum_univ_two] at hcij ⊢
        linarith [hcij]
      have halg :
          ((-(effDiffProxy ε (s : ℝ) • gradDφ k s) + rot90 * gradDσ k s) * 1 +
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (ε * ψ s ω) • rot90) *
              ((1 + gradφTil s ω) * gradDφ k s +
                ∑ i : Fin 2, φTil s ω i • gradPartialDφ i k s)) -
          (rot90 * gradDσ k s + rot90 * gradσTil s ω * gradDφ k s +
            (∑ i : Fin 2, σTil s ω i • (rot90 * gradPartialDφ i k s)) +
            Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k s)) (φTil s ω)) -
          (f s ω * gradDφ k s +
            (∑ i : Fin 2, (φTil s ω i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
              (ε * ψ s ω) • rot90) - σTil s ω i • rot90) * gradPartialDφ i k s) -
            Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k s)) (φTil s ω)) =
          (((1 : Matrix (Fin 2) (Fin 2) ℝ) + (ε * ψ s ω) • rot90) * (1 + gradφTil s ω) -
            effDiffProxy ε (s : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
            rot90 * gradσTil s ω - f s ω) * gradDφ k s := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp <;> ring
      have htot := hsplit_lhs.trans halg
      have htot_ab := congrFun (congrFun htot a) b
      have hmul := congrArg (ε * ·) htot_ab
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply,
        Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two] at hmul ⊢
      linarith [hmul])

/-- **Flux decomposition identity (`\label{wr07}`)**: under the Helmholtz and stationarity/isotropy
driver conditions (`\label{wr01}`, `\label{wr31}`, `\label{wr13}`, `\label{cw14}`), the proxy
corrector (`\label{wr04}`), proxy flux corrector (`\label{wr02}`), and residuum (`\label{wr03}`)
satisfy
$$a_s (I + \nabla\tilde\phi_s) = \tilde\lambda(s) I + J\nabla\tilde\sigma_s + f_s$$
almost surely at every scale $s \ge 0$. -/
theorem proxy_flux_decomposition_ae_eq {ε : ℝ}
    {dψ : κ → ℝ≥0 → ℝ}
    {gradDψ dφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {hessDψ gradDφ lapGradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : IsHelmholtzDriver ε dψ hessDψ gradDφ lapGradDφ gradDσ)
    (hIso : IsStationaryIsotropicDriver dψ gradDψ dφ gradDφ gradPartialDφ dσ)
    (hgradDφ_cont : ∀ k : κ, ∀ i j : Fin 2, Continuous (fun s : ℝ≥0 ↦ gradDφ k s i j))
    {ψ : ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hψ : IsMultiLocalItoProcess ψ (fun _ ↦ 0) (fun _ _ ↦ 0) (fun k s _ ↦ dψ k s))
    {φTil σTil : ℝ≥0 → MultiWienerSpace κ → Fin 2 → ℝ}
    {gradφTil gradσTil f : ℝ≥0 → MultiWienerSpace κ → Matrix (Fin 2) (Fin 2) ℝ}
    (hgradφ : IsGradProxyCorrectorSDE ε gradDφ gradPartialDφ φTil gradφTil)
    (hrotσ : IsRotGradProxyFluxCorrectorSDE ε dψ gradDψ gradDφ gradPartialDφ gradDσ
      φTil σTil gradφTil gradσTil)
    (hf : IsResiduumSDE ε gradDψ gradDφ gradPartialDφ ψ φTil σTil f)
    (hr_l2 : ∀ a b : Fin 2,
      let r (s : ℝ≥0) (ω : MultiWienerSpace κ) : Matrix (Fin 2) (Fin 2) ℝ :=
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (ε * ψ s ω) • rot90) * (1 + gradφTil s ω) -
          effDiffProxy ε (s : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
          rot90 * gradσTil s ω - f s ω
      (∀ s : ℝ≥0, MemLp (fun ω ↦ r s ω a b) 2 (multiWienerMeasure κ)) ∧
      (∀ k : κ, BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
        (fun s ω ↦ ε * (r s ω * gradDφ k s) a b)))
    (s : ℝ≥0) :
    (fun ω ↦ ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (ε * ψ s ω) • rot90) * (1 + gradφTil s ω))
      =ᵐ[multiWienerMeasure κ]
    (fun ω ↦ effDiffProxy ε (s : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      rot90 * gradσTil s ω + f s ω) := by
  have hgradDφ_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, 0 ≤ M ∧
      ∀ k : κ, ∀ s ≤ T, ∀ i j : Fin 2, |gradDφ k s i j| ≤ M := by
    intro T
    by_cases hκ : Nonempty κ
    · have hbd (k : κ) (i j : Fin 2) : ∃ M : ℝ, ∀ s ∈ Set.Icc (0 : ℝ≥0) T,
          |gradDφ k s i j| ≤ M :=
        isCompact_Icc.exists_bound_of_continuousOn (hgradDφ_cont k i j).continuousOn
      choose Mk hMk using hbd
      refine ⟨max 0 (Finset.sup' Finset.univ Finset.univ_nonempty fun k ↦
        ∑ i : Fin 2, ∑ j : Fin 2, max 0 (Mk k i j)), le_max_left _ _, fun k s hs i j ↦ ?_⟩
      have h1 : |gradDφ k s i j| ≤ max 0 (Mk k i j) :=
        (hMk k i j s ⟨by simp, hs⟩).trans (le_max_right _ _)
      have h2 : max 0 (Mk k i j) ≤ ∑ a : Fin 2, ∑ b : Fin 2, max 0 (Mk k a b) := by
        refine (Finset.single_le_sum (fun b _ ↦ le_max_left 0 (Mk k i b))
          (Finset.mem_univ j)).trans ?_
        exact Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ le_max_left 0 (Mk k a b))
          (Finset.mem_univ i)
      exact (h1.trans h2).trans ((Finset.le_sup' (fun k' ↦
        ∑ a : Fin 2, ∑ b : Fin 2, max 0 (Mk k' a b)) (Finset.mem_univ k)).trans
        (le_max_right _ _))
    · exact ⟨0, le_rfl, fun k ↦ False.elim (hκ ⟨k⟩)⟩
  let r (u : ℝ≥0) (ω : MultiWienerSpace κ) : Matrix (Fin 2) (Fin 2) ℝ :=
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (ε * ψ u ω) • rot90) * (1 + gradφTil u ω) -
      effDiffProxy ε (u : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      rot90 * gradσTil u ω - f u ω
  have hr_ito (a b : Fin 2) :
      IsMultiItoProcess (multiWienerFiltration κ) (multiWienerCoord (κ := κ))
        (multiWienerMeasure κ) (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k)
        (fun u ω ↦ r u ω a b) (fun _ ↦ 0) (fun _ _ ↦ 0)
        (fun k u ω ↦ ε * (r u ω * gradDφ k u) a b) := by
    refine isMultiLocalItoProcess_to_isMultiItoProcess
      (residuum_discrepancy_homogeneous_sde hH hIso hgradDφ_cont hψ hgradφ hrotσ hf a b)
      stronglyMeasurable_const (memLp_const 0) (hr_l2 a b).1
      ((brownianIntegrable_const_iff (P := multiWienerMeasure κ)).mpr
        ⟨stronglyMeasurable_const, memLp_const 0⟩)
      (hr_l2 a b).2
  have hr0 := indist_zero_matrix_of_linear_sde hgradDφ_bdd hr_ito s
  filter_upwards [hr0] with ω hω
  dsimp only [r] at hω
  ext i j
  have hωij := congrFun (congrFun hω i) j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply] at hωij ⊢
  linarith [hωij]

end ResiduumProof

end Papers.arxiv_2404_00709
