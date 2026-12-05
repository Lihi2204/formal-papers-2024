module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. S. Basilio, V. G. Kupriyanov, M. A.
   Kurkov, "Charged Particle in Lie-Poisson Electrodynamics", arXiv:2412.10247 (v1),
   https://arxiv.org/abs/2412.10247. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2412_10247.MinkowskiPoisson

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lie-Poisson Gauge-Invariant Mechanics

Formalization of Sections 1b, 2a, and 2b of `arXiv:2412.10247v1` (`MQ_01d++.tex`):

- The Maurer–Cartan equation for the inverse matrix `γ̄` derived from the first master equation.
- Darboux coordinates `(X^μ, P_ν)` and verification of the canonical Poisson bracket relations.
- Infinitesimal Lie-Poisson gauge transformations `δ_f A_μ`, `δ_f x^μ`, `δ_f p_μ`, closure of the
  Poisson gauge algebra `[δ_f, δ_g] x^μ = δ_{Θ(∂f,∂g)} x^μ`, and the transformation law of
  `A_σ(x(τ))` along a particle worldline.
- Gauge-invariant momenta `π_μ(p, A)` solving `γ^ν_σ(A) ∂^σ_A π_μ + γ^ν_σ(p) ∂^σ_p π_μ = 0`, the
  deformed Hamiltonian `H = η^{μν} π_μ π_ν - m^2`, the first-order action `S_particle`, the exact
  gauge variation `δ_f L` of its Lagrangian, and interval-integral gauge invariance up to
  boundary terms.

## Main declarations

- `Papers.arxiv_2412_10247.maurerCartan_of_firstMasterEq`
- `Papers.arxiv_2412_10247.darbouxX`
- `Papers.arxiv_2412_10247.darbouxP`
- `Papers.arxiv_2412_10247.darboux_poisson_brackets`
- `Papers.arxiv_2412_10247.gaugeVarField`
- `Papers.arxiv_2412_10247.gaugeVarPos`
- `Papers.arxiv_2412_10247.gaugeVarMom`
- `Papers.arxiv_2412_10247.gaugeVarPos_commutator`
- `Papers.arxiv_2412_10247.gaugeVarField_along_worldline`
- `Papers.arxiv_2412_10247.SatisfiesMomentumGaugePDE`
- `Papers.arxiv_2412_10247.momentum_gauge_invariant`
- `Papers.arxiv_2412_10247.deformedHamiltonian`
- `Papers.arxiv_2412_10247.deformedHamiltonian_gauge_invariant`
- `Papers.arxiv_2412_10247.liePoissonLagrangian`
- `Papers.arxiv_2412_10247.liePoissonLagrangian_gauge_variation`
- `Papers.arxiv_2412_10247.liePoissonLagrangian_gauge_variation_of_firstMasterEq`
- `Papers.arxiv_2412_10247.liePoissonAction_gauge_invariant`

## Source correspondence

- `MQ_01d++.tex`:
  - Eq. `\eqref{pga}` (line 486): Poisson gauge algebra `[δ_f, δ_g] = δ_{{f, g}}`.
  - Eqs. `\eqref{gaugenc}`, `\eqref{picondi}` (lines 613–615, 658): infinitesimal gauge
    transformations and worldline transformation law of `A_σ(x(τ))`.
  - Eqs. `\eqref{mepi1}`, `\eqref{Hdefo}`–`\eqref{dLa}`, (2.25) (lines 685–765): gauge-invariant
    momenta, deformed Hamiltonian, Darboux coordinates, Maurer–Cartan equation for `γ̄`, and
    gauge invariance of the first-order action.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_10247

open scoped Matrix

/-! ### Sum-reindexing, Kronecker-contraction, and calculus helpers -/

private lemma sum_kronecker_left {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hAB : A * B = 1) (i : Fin n) (g : Fin n → ℝ) :
    (∑ j : Fin n, ∑ k : Fin n, A i k * B k j * g j) = g i := by
  classical
  have hrow : ∀ j : Fin n, (∑ k : Fin n, A i k * B k j) = if i = j then 1 else 0 := fun j ↦ by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hAB i) j
  have hfac : (∑ j : Fin n, ∑ k : Fin n, A i k * B k j * g j) =
      ∑ j : Fin n, (∑ k : Fin n, A i k * B k j) * g j :=
    Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hfac]; simp [hrow]

private lemma sum_kronecker_right {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hAB : A * B = 1) (j : Fin n) (g : Fin n → ℝ) :
    (∑ i : Fin n, ∑ k : Fin n, A i k * B k j * g i) = g j := by
  classical
  have hcol : ∀ i : Fin n, (∑ k : Fin n, A i k * B k j) = if i = j then 1 else 0 := fun i ↦ by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hAB i) j
  have hfac : (∑ i : Fin n, ∑ k : Fin n, A i k * B k j * g i) =
      ∑ i : Fin n, (∑ k : Fin n, A i k * B k j) * g i :=
    Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hfac]; simp [hcol]

private lemma sum3_equiv {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : α × β × γ ≃ α × β × γ) (f g : α → β → γ → ℝ)
    (h : ∀ a b c, f a b c = g (e (a, b, c)).1 (e (a, b, c)).2.1 (e (a, b, c)).2.2) :
    (∑ a : α, ∑ b : β, ∑ c : γ, f a b c) = ∑ a : α, ∑ b : β, ∑ c : γ, g a b c := by
  simp_rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun ⟨a, b, c⟩ ↦ h a b c

private lemma sum4_equiv {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (e : α × β × γ × δ ≃ α × β × γ × δ) (f g : α → β → γ → δ → ℝ)
    (h : ∀ a b c d, f a b c d =
      g (e (a, b, c, d)).1 (e (a, b, c, d)).2.1
        (e (a, b, c, d)).2.2.1 (e (a, b, c, d)).2.2.2) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d) =
      ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, g a b c d := by
  simp_rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun ⟨a, b, c, d⟩ ↦ h a b c d

private lemma sum5_equiv {α β γ δ ε : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
    (e : α × β × γ × δ × ε ≃ α × β × γ × δ × ε) (f g : α → β → γ → δ → ε → ℝ)
    (h : ∀ a b c d i, f a b c d i =
      g (e (a, b, c, d, i)).1 (e (a, b, c, d, i)).2.1 (e (a, b, c, d, i)).2.2.1
        (e (a, b, c, d, i)).2.2.2.1 (e (a, b, c, d, i)).2.2.2.2) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, ∑ i : ε, f a b c d i) =
      ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, ∑ i : ε, g a b c d i := by
  simp_rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun ⟨a, b, c, d, i⟩ ↦ h a b c d i

private lemma partialCoord_fun_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin n → ℝ) → ℝ) (μ : Fin n) (x : Fin n → ℝ)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    partialCoord μ (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, partialCoord μ (f i) x := by
  rw [partialCoord_def, fderiv_fun_sum hf, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialCoord_def]

private lemma deriv_comp_pi {n : ℕ} {g : (Fin n → ℝ) → ℝ} {x : ℝ → Fin n → ℝ} {τ : ℝ}
    (hg : DifferentiableAt ℝ g (x τ)) (hx : DifferentiableAt ℝ x τ) :
    deriv (fun t ↦ g (x t)) τ =
      ∑ σ : Fin n, partialCoord σ g (x τ) * deriv (fun t ↦ x t σ) τ := by
  change deriv (g ∘ x) τ = _
  rw [(hg.hasFDerivAt.comp_hasDerivAt τ hx.hasDerivAt).deriv]
  have hv : deriv x τ = ∑ σ : Fin n, (deriv x τ σ) • Pi.single σ (1 : ℝ) := by
    ext μ; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, partialCoord_def]
  congr 1
  have hproj : (fun t ↦ x t σ) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) σ) ∘ x := rfl
  rw [hproj]
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) σ).hasFDerivAt.comp_hasDerivAt
    τ hx.hasDerivAt).deriv.symm

private lemma partialCoord_symm {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (α β : Fin n) :
    partialCoord α (partialCoord β f) x = partialCoord β (partialCoord α f) x := by
  have hsymm : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)
  have hstep : ∀ (i j : Fin n),
      fderiv ℝ (fun y ↦ fderiv ℝ f y (Pi.single j 1)) x (Pi.single i 1) =
        fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := fun i j ↦ by
    rw [(hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single j (1 : ℝ)) x)).fderiv]; simp
  have hpc : ∀ j, partialCoord j f = fun y ↦ fderiv ℝ f y (Pi.single j 1) :=
    fun j ↦ funext fun y ↦ partialCoord_def j f y
  rw [partialCoord_def, partialCoord_def, hpc β, hpc α, hstep α β, hstep β α]
  exact hsymm.eq (Pi.single α 1) (Pi.single β 1)

private lemma partialCoord_differentiableAt {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (β : Fin n) :
    DifferentiableAt ℝ (partialCoord β f) x :=
  ((hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
    (by norm_num)).clm_apply (differentiableAt_const _)

private lemma partialCoord_inv_apply {n : ℕ}
    {M MInv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
    (hM : ∀ α β, DifferentiableAt ℝ (fun q ↦ M q α β) p)
    (hMInv : ∀ α β, DifferentiableAt ℝ (fun q ↦ MInv q α β) p)
    (hleft : ∀ q, MInv q * M q = 1) (hright : ∀ q, M q * MInv q = 1)
    (ν α μ : Fin n) :
    partialCoord ν (fun q ↦ MInv q α μ) p =
      -(∑ σ : Fin n, ∑ β : Fin n,
        MInv p α σ * partialCoord ν (fun q ↦ M q σ β) p * MInv p β μ) := by
  have hleib : ∀ β : Fin n,
      (∑ σ : Fin n, partialCoord ν (fun q ↦ MInv q α σ) p * M p σ β) +
      (∑ σ : Fin n, MInv p α σ * partialCoord ν (fun q ↦ M q σ β) p) = 0 := by
    intro β
    have hconst : (fun q ↦ ∑ σ : Fin n, MInv q α σ * M q σ β) =
        fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) α β := by
      ext q; simpa [Matrix.mul_apply] using congr_fun (congr_fun (hleft q) α) β
    have hsum := partialCoord_fun_sum Finset.univ
      (fun σ q ↦ MInv q α σ * M q σ β) ν p fun σ _ ↦ (hMInv α σ).mul (hM σ β)
    rw [hconst, partialCoord_const] at hsum
    simp only [fun σ ↦ partialCoord_mul ν (hMInv α σ) (hM σ β), Finset.sum_add_distrib] at hsum
    exact hsum.symm
  have hmul_sum :
      ∑ β : Fin n,
        ((∑ σ : Fin n, partialCoord ν (fun q ↦ MInv q α σ) p * M p σ β) +
         (∑ σ : Fin n, MInv p α σ * partialCoord ν (fun q ↦ M q σ β) p)) * MInv p β μ = 0 := by
    simp [hleib]
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul] at hmul_sum
  have hcol :
      (∑ β : Fin n, ∑ σ : Fin n, partialCoord ν (fun q ↦ MInv q α σ) p * M p σ β * MInv p β μ) =
      partialCoord ν (fun q ↦ MInv q α μ) p := by
    have hr :
        (∑ β : Fin n, ∑ σ : Fin n, partialCoord ν (fun q ↦ MInv q α σ) p * M p σ β * MInv p β μ) =
        ∑ σ : Fin n, ∑ β : Fin n, M p σ β * MInv p β μ * partialCoord ν (fun q ↦ MInv q α σ) p := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
    rw [hr]
    exact sum_kronecker_right (hright p) μ (fun σ ↦ partialCoord ν (fun q ↦ MInv q α σ) p)
  rw [hcol, Finset.sum_comm] at hmul_sum
  linarith

/-! ### 1. Maurer–Cartan equation for the inverse matrix `γ̄` -/

/-- Maurer–Cartan equation (Eq. `\eqref{gammabar}`, line 728): if `γ` satisfies the first master
equation and `γInv` is its smooth pointwise matrix inverse, then
`∂^ν_p γ̄^α_μ - ∂^α_p γ̄^ν_μ + γ̄^ν_ξ γ̄^α_ε C^{ξε}_μ = 0`. -/
theorem maurerCartan_of_firstMasterEq {n : ℕ} {C : LieStructureConstants n}
    {γ γInv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
    (hmaster : SatisfiesFirstMasterEq C γ)
    (hγ : ∀ α β, DifferentiableAt ℝ (fun q ↦ γ q α β) p)
    (hγInv : ∀ α β, DifferentiableAt ℝ (fun q ↦ γInv q α β) p)
    (hleft : ∀ q, γInv q * γ q = 1) (hright : ∀ q, γ q * γInv q = 1)
    (ν α μ : Fin n) :
    partialCoord ν (fun q ↦ γInv q α μ) p - partialCoord α (fun q ↦ γInv q ν μ) p +
      ∑ ξ : Fin n, ∑ ε : Fin n, γInv p ν ξ * γInv p α ε * C.c ξ ε μ = 0 := by
  have h1 := partialCoord_inv_apply hγ hγInv hleft hright ν α μ
  have h2 := partialCoord_inv_apply hγ hγInv hleft hright α ν μ
  have hmc :
      ∑ ξ : Fin n, ∑ ε : Fin n, ∑ β : Fin n,
        γInv p ν ξ * γInv p α ε *
          ((∑ σ : Fin n, (γ p ξ σ * partialCoord σ (fun q ↦ γ q ε β) p -
              γ p ε σ * partialCoord σ (fun q ↦ γ q ξ β) p)) -
           (∑ σ : Fin n, γ p σ β * C.c ξ ε σ)) * γInv p β μ = 0 := by
    simp_rw [hmaster p]; simp
  have htermA :
      (∑ ξ : Fin n, ∑ ε : Fin n, ∑ β : Fin n,
        γInv p ν ξ * γInv p α ε *
          (∑ σ : Fin n, γ p ξ σ * partialCoord σ (fun q ↦ γ q ε β) p) * γInv p β μ) =
      ∑ ε : Fin n, ∑ β : Fin n,
        γInv p α ε * partialCoord ν (fun q ↦ γ q ε β) p * γInv p β μ := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    have hreidx :
        (∑ ξ : Fin n, ∑ ε : Fin n, ∑ β : Fin n, ∑ σ : Fin n,
          γInv p ν ξ * γInv p α ε * (γ p ξ σ * partialCoord σ (fun q ↦ γ q ε β) p) * γInv p β μ) =
        ∑ ε : Fin n, ∑ β : Fin n, ∑ σ : Fin n, ∑ ξ : Fin n,
          γInv p ν ξ * γInv p α ε * (γ p ξ σ * partialCoord σ (fun q ↦ γ q ε β) p) * γInv p β μ :=
      sum4_equiv ⟨fun z ↦ (z.2.1, z.2.2.1, z.2.2.2, z.1),
        fun z ↦ (z.2.2.2, z.1, z.2.1, z.2.2.1), fun ⟨_, _, _, _⟩ ↦ rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩ _ _
        fun _ _ _ _ ↦ rfl
    rw [hreidx]
    refine Finset.sum_congr rfl fun ε _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    have hr : (∑ σ : Fin n, ∑ ξ : Fin n,
        γInv p ν ξ * γInv p α ε * (γ p ξ σ * partialCoord σ (fun q ↦ γ q ε β) p) * γInv p β μ) =
        ∑ σ : Fin n, ∑ ξ : Fin n,
          γInv p ν ξ * γ p ξ σ * (γInv p α ε * partialCoord σ (fun q ↦ γ q ε β) p * γInv p β μ) :=
      Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun ξ _ ↦ by ring
    rw [hr]
    exact sum_kronecker_left (hleft p) ν
      (fun σ ↦ γInv p α ε * partialCoord σ (fun q ↦ γ q ε β) p * γInv p β μ)
  have htermB :
      (∑ ξ : Fin n, ∑ ε : Fin n, ∑ β : Fin n,
        γInv p ν ξ * γInv p α ε *
          (∑ σ : Fin n, γ p ε σ * partialCoord σ (fun q ↦ γ q ξ β) p) * γInv p β μ) =
      ∑ ξ : Fin n, ∑ β : Fin n,
        γInv p ν ξ * partialCoord α (fun q ↦ γ q ξ β) p * γInv p β μ := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    have hreidx :
        (∑ ε : Fin n, ∑ β : Fin n, ∑ σ : Fin n,
          γInv p ν ξ * γInv p α ε * (γ p ε σ * partialCoord σ (fun q ↦ γ q ξ β) p) * γInv p β μ) =
        ∑ β : Fin n, ∑ σ : Fin n, ∑ ε : Fin n,
          γInv p ν ξ * γInv p α ε * (γ p ε σ * partialCoord σ (fun q ↦ γ q ξ β) p) * γInv p β μ :=
      sum3_equiv ⟨fun z ↦ (z.2.1, z.2.2, z.1), fun z ↦ (z.2.2, z.1, z.2.1),
        fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩ _ _ fun _ _ _ ↦ rfl
    rw [hreidx]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hr : (∑ σ : Fin n, ∑ ε : Fin n,
        γInv p ν ξ * γInv p α ε * (γ p ε σ * partialCoord σ (fun q ↦ γ q ξ β) p) * γInv p β μ) =
        ∑ σ : Fin n, ∑ ε : Fin n,
          γInv p α ε * γ p ε σ * (γInv p ν ξ * partialCoord σ (fun q ↦ γ q ξ β) p * γInv p β μ) :=
      Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun ε _ ↦ by ring
    rw [hr]
    exact sum_kronecker_left (hleft p) α
      (fun σ ↦ γInv p ν ξ * partialCoord σ (fun q ↦ γ q ξ β) p * γInv p β μ)
  have htermC :
      (∑ ξ : Fin n, ∑ ε : Fin n, ∑ β : Fin n,
        γInv p ν ξ * γInv p α ε * (∑ σ : Fin n, γ p σ β * C.c ξ ε σ) * γInv p β μ) =
      ∑ ξ : Fin n, ∑ ε : Fin n, γInv p ν ξ * γInv p α ε * C.c ξ ε μ := by
    refine Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_congr rfl fun ε _ ↦ ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hr : (∑ σ : Fin n, ∑ β : Fin n,
        γInv p ν ξ * γInv p α ε * (γ p σ β * C.c ξ ε σ) * γInv p β μ) =
        ∑ σ : Fin n, ∑ β : Fin n,
          γ p σ β * γInv p β μ * (γInv p ν ξ * γInv p α ε * C.c ξ ε σ) :=
      Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
    rw [hr]
    exact sum_kronecker_right (hright p) μ (fun σ ↦ γInv p ν ξ * γInv p α ε * C.c ξ ε σ)
  simp only [Finset.sum_sub_distrib, sub_mul, mul_sub] at hmc
  rw [htermA, htermB, htermC] at hmc
  linarith

/-! ### 2. Darboux coordinates and canonical Poisson brackets -/

/-- Darboux position coordinate `X^μ(x, p) = ∑_ν x^ν γ̄^μ_ν(p)` (Eq. `\eqref{Darb}`, line 722). -/
def darbouxX {n : ℕ} (γInv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x p : Fin n → ℝ) (μ : Fin n) : ℝ :=
  ∑ ν : Fin n, x ν * γInv p μ ν

@[simp]
theorem darbouxX_apply {n : ℕ} (γInv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x p : Fin n → ℝ) (μ : Fin n) :
    darbouxX γInv x p μ = ∑ ν : Fin n, x ν * γInv p μ ν := rfl

/-- Darboux momentum coordinate `P_μ(x, p) = p_μ` (Eq. `\eqref{Darb}`, line 722). -/
def darbouxP {n : ℕ} (_x p : Fin n → ℝ) (μ : Fin n) : ℝ :=
  p μ

@[simp]
theorem darbouxP_apply {n : ℕ} (x p : Fin n → ℝ) (μ : Fin n) :
    darbouxP x p μ = p μ := rfl

private lemma partialCoord_darbouxX_fst {n : ℕ}
    (γInv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x p : Fin n → ℝ) (σ μ : Fin n) :
    partialCoord σ (fun y ↦ darbouxX γInv y p μ) x = γInv p μ σ := by
  classical
  have hdiff : ∀ ν ∈ (Finset.univ : Finset (Fin n)),
      DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ y ν * γInv p μ ν) x := fun ν _ ↦
    ((differentiableAt_pi.mp differentiableAt_id) ν).mul (differentiableAt_const _)
  simp only [darbouxX]
  rw [partialCoord_fun_sum Finset.univ _ σ x hdiff]
  have hterm : ∀ ν : Fin n,
      partialCoord σ (fun y : Fin n → ℝ ↦ y ν * γInv p μ ν) x =
        if ν = σ then γInv p μ σ else 0 := fun ν ↦ by
    rw [partialCoord_mul σ ((differentiableAt_pi.mp differentiableAt_id) ν)
      (differentiableAt_const _), partialCoord_proj, partialCoord_const]
    split_ifs with hν <;> simp [hν]
  simp [hterm]

private lemma partialCoord_darbouxX_snd {n : ℕ}
    {γInv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
    (hγInv : ∀ α β, DifferentiableAt ℝ (fun q ↦ γInv q α β) p)
    (x : Fin n → ℝ) (τ μ : Fin n) :
    partialCoord τ (fun q ↦ darbouxX γInv x q μ) p =
      ∑ α : Fin n, x α * partialCoord τ (fun q ↦ γInv q μ α) p := by
  have hdiff : ∀ α ∈ (Finset.univ : Finset (Fin n)),
      DifferentiableAt ℝ (fun q : Fin n → ℝ ↦ x α * γInv q μ α) p := fun α _ ↦
    (differentiableAt_const _).mul (hγInv μ α)
  simp only [darbouxX]
  rw [partialCoord_fun_sum Finset.univ _ τ p hdiff]
  exact Finset.sum_congr rfl fun α _ ↦ partialCoord_smul τ (x α) (hγInv μ α)

/-- Canonical Darboux Poisson bracket relations (Eq. `\eqref{commutatorsDarRel}`, line 718):
`{X^μ, X^ν} = 0`, `{X^μ, P_ν} = δ^μ_ν`, and `{P_μ, P_ν} = 0`. -/
theorem darboux_poisson_brackets {n : ℕ}
    {C : LieStructureConstants n}
    {γ γInv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x p : Fin n → ℝ}
    (hmaster : SatisfiesFirstMasterEq C γ)
    (hγ : ∀ α β, DifferentiableAt ℝ (fun q ↦ γ q α β) p)
    (hγInv : ∀ α β, DifferentiableAt ℝ (fun q ↦ γInv q α β) p)
    (hleft : ∀ q, γInv q * γ q = 1) (hright : ∀ q, γ q * γInv q = 1) :
    (∀ μ ν : Fin n,
      liePoissonBracket C γ
        (fun z ↦ darbouxX γInv z.1 z.2 μ) (fun z ↦ darbouxX γInv z.1 z.2 ν) x p = 0) ∧
    (∀ μ ν : Fin n,
      liePoissonBracket C γ
        (fun z ↦ darbouxX γInv z.1 z.2 μ) (fun z ↦ darbouxP z.1 z.2 ν) x p =
        if μ = ν then 1 else 0) ∧
    (∀ μ ν : Fin n,
      liePoissonBracket C γ
        (fun z ↦ darbouxP z.1 z.2 μ) (fun z ↦ darbouxP z.1 z.2 ν) x p = 0) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro μ ν
    rw [liePoissonBracket_def]
    simp only [partialCoord_darbouxX_fst, partialCoord_darbouxX_snd hγInv]
    have h1 :
        (∑ σ : Fin n, ∑ τ : Fin n,
          C.poissonBivector x σ τ * γInv p μ σ * γInv p ν τ) =
        ∑ α : Fin n, x α *
          (∑ σ : Fin n, ∑ τ : Fin n, γInv p μ σ * γInv p ν τ * C.c σ τ α) := by
      have hpb :
          (∑ σ : Fin n, ∑ τ : Fin n,
            C.poissonBivector x σ τ * γInv p μ σ * γInv p ν τ) =
          ∑ σ : Fin n, ∑ τ : Fin n, ∑ α : Fin n,
            C.c σ τ α * x α * γInv p μ σ * γInv p ν τ := by
        refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [LieStructureConstants.poissonBivector_def, Finset.sum_mul, Finset.sum_mul]
      rw [hpb]
      simp only [Finset.mul_sum]
      exact sum3_equiv ⟨fun z ↦ (z.2.2, z.1, z.2.1), fun z ↦ (z.2.1, z.2.2, z.1),
        fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩ _ _ fun σ τ α ↦ by dsimp; ring
    have hcollapse : ∀ (idx : Fin n) (fn : Fin n → Fin n → ℝ),
        (∑ σ : Fin n, ∑ τ : Fin n,
          γ p σ τ * (γInv p idx σ * ∑ α : Fin n, x α * fn τ α)) =
        ∑ α : Fin n, x α * fn idx α := by
      intro idx fn
      rw [Finset.sum_comm]
      have hr : (∑ τ : Fin n, ∑ σ : Fin n, γ p σ τ * (γInv p idx σ * ∑ α : Fin n, x α * fn τ α)) =
          ∑ τ : Fin n, ∑ σ : Fin n, γInv p idx σ * γ p σ τ * (∑ α : Fin n, x α * fn τ α) :=
        Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun σ _ ↦ by ring
      rw [hr]
      exact sum_kronecker_left (hleft p) idx (fun τ ↦ ∑ α : Fin n, x α * fn τ α)
    simp only [mul_sub, Finset.sum_sub_distrib,
      hcollapse μ (fun τ α ↦ partialCoord τ (fun q ↦ γInv q ν α) p),
      hcollapse ν (fun τ α ↦ partialCoord τ (fun q ↦ γInv q μ α) p)]
    have hsub :
        (∑ α : Fin n, x α * partialCoord μ (fun q ↦ γInv q ν α) p) -
        (∑ α : Fin n, x α * partialCoord ν (fun q ↦ γInv q μ α) p) =
        ∑ α : Fin n, (x α * partialCoord μ (fun q ↦ γInv q ν α) p -
          x α * partialCoord ν (fun q ↦ γInv q μ α) p) := by
      rw [Finset.sum_sub_distrib]
    have htot :
        (∑ σ : Fin n, ∑ τ : Fin n,
          C.poissonBivector x σ τ * γInv p μ σ * γInv p ν τ) +
        ((∑ α : Fin n, x α * partialCoord μ (fun q ↦ γInv q ν α) p) -
         (∑ α : Fin n, x α * partialCoord ν (fun q ↦ γInv q μ α) p)) =
        ∑ α : Fin n,
          (x α * partialCoord μ (fun q ↦ γInv q ν α) p -
           x α * partialCoord ν (fun q ↦ γInv q μ α) p +
           x α * ∑ σ : Fin n, ∑ τ : Fin n, γInv p μ σ * γInv p ν τ * C.c σ τ α) := by
      rw [h1, hsub, add_comm, Finset.sum_add_distrib]
    rw [htot]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hmc := maurerCartan_of_firstMasterEq hmaster hγ hγInv hleft hright μ ν α
    calc
      x α * partialCoord μ (fun q ↦ γInv q ν α) p -
          x α * partialCoord ν (fun q ↦ γInv q μ α) p +
          x α * ∑ σ : Fin n, ∑ τ : Fin n, γInv p μ σ * γInv p ν τ * C.c σ τ α
        = x α * (partialCoord μ (fun q ↦ γInv q ν α) p -
            partialCoord ν (fun q ↦ γInv q μ α) p +
            ∑ σ : Fin n, ∑ τ : Fin n, γInv p μ σ * γInv p ν τ * C.c σ τ α) := by ring
      _ = 0 := by rw [hmc, mul_zero]
  · intro μ ν
    rw [liePoissonBracket_def]
    simp only [darbouxP, partialCoord_darbouxX_fst, partialCoord_const, partialCoord_proj,
      mul_zero, zero_mul, sub_zero, Finset.sum_const_zero, zero_add]
    have hr :
        (∑ σ : Fin n, ∑ τ : Fin n, γ p σ τ * (γInv p μ σ * if ν = τ then 1 else 0)) =
        ∑ τ : Fin n, ∑ σ : Fin n, γInv p μ σ * γ p σ τ * (if ν = τ then 1 else 0) :=
      (Finset.sum_comm).trans
        (Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun σ _ ↦ by ring)
    rw [hr]
    exact (sum_kronecker_left (hleft p) μ (fun τ ↦ if ν = τ then 1 else 0)).trans
      (by by_cases h : μ = ν <;> simp [h, eq_comm])
  · intro μ ν
    rw [liePoissonBracket_def]
    simp [darbouxP]

/-! ### 3. Infinitesimal Lie-Poisson gauge transformations and algebra closure -/

/-- Infinitesimal Lie-Poisson gauge variation of the vector potential `A_μ(x)`
(Eq. `\eqref{gaugenc}`, line 613):
`δ_f A_μ(x) = ∑_ν γ^ν_μ(A(x)) ∂_ν f(x) + {A_μ(x), f(x)}`. -/
noncomputable def gaugeVarField {n : ℕ} (C : LieStructureConstants n)
    (γ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (A : (Fin n → ℝ) → Fin n → ℝ) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (μ : Fin n) : ℝ :=
  (∑ ν : Fin n, γ (A x) ν μ * partialCoord ν f x) +
  ∑ α : Fin n, ∑ β : Fin n,
    C.poissonBivector x α β * partialCoord α (fun y ↦ A y μ) x * partialCoord β f x

theorem gaugeVarField_def {n : ℕ} (C : LieStructureConstants n)
    (γ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (A : (Fin n → ℝ) → Fin n → ℝ) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (μ : Fin n) :
    gaugeVarField C γ A f x μ =
      (∑ ν : Fin n, γ (A x) ν μ * partialCoord ν f x) +
      ∑ α : Fin n, ∑ β : Fin n,
        C.poissonBivector x α β * partialCoord α (fun y ↦ A y μ) x * partialCoord β f x := rfl

/-- Infinitesimal Lie-Poisson gauge variation of the particle position `x^μ`
(Eq. `\eqref{gaugenc}`, line 614):
`δ_f x^μ = {f(x), x^μ} = -∑_{ν,α} C^{μν}_α x^α ∂_ν f(x)`. -/
noncomputable def gaugeVarPos {n : ℕ} (C : LieStructureConstants n)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (μ : Fin n) : ℝ :=
  -∑ ν : Fin n, ∑ α : Fin n, C.c μ ν α * x α * partialCoord ν f x

theorem gaugeVarPos_def {n : ℕ} (C : LieStructureConstants n)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (μ : Fin n) :
    gaugeVarPos C f x μ =
      -∑ ν : Fin n, ∑ α : Fin n, C.c μ ν α * x α * partialCoord ν f x := rfl

theorem gaugeVarPos_eq_bivector {n : ℕ} (C : LieStructureConstants n)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (μ : Fin n) :
    gaugeVarPos C f x μ = -∑ ν : Fin n, C.poissonBivector x μ ν * partialCoord ν f x := by
  rw [gaugeVarPos_def]
  congr 1
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [LieStructureConstants.poissonBivector_def, Finset.sum_mul]

/-- Infinitesimal Lie-Poisson gauge variation of the canonical momentum `p_μ`
(Eq. `\eqref{gaugenc}`, line 615):
`δ_f p_μ = {f(x), p_μ} = ∑_ν γ^ν_μ(p) ∂_ν f(x)`. -/
noncomputable def gaugeVarMom {n : ℕ}
    (γ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ) (x p : Fin n → ℝ) (μ : Fin n) : ℝ :=
  ∑ ν : Fin n, γ p ν μ * partialCoord ν f x

private lemma partialCoord_gaugeVarPos {n : ℕ} (C : LieStructureConstants n)
    {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hf : ContDiffAt ℝ 2 f x) (α μ : Fin n) :
    partialCoord α (fun y ↦ gaugeVarPos C f y μ) x =
      -(∑ β : Fin n, C.c μ β α * partialCoord β f x) -
      (∑ β : Fin n, ∑ σ : Fin n,
        C.c μ β σ * x σ * partialCoord α (partialCoord β f) x) := by
  classical
  have hid : ∀ σ : Fin n, DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ y σ) x := fun σ ↦
    (differentiableAt_pi.mp differentiableAt_id) σ
  have hpdf := partialCoord_differentiableAt hf
  have hfun : (fun y ↦ gaugeVarPos C f y μ) =
      fun y ↦ -(∑ β : Fin n, ∑ σ : Fin n, C.c μ β σ * y σ * partialCoord β f y) := by
    ext y; rfl
  rw [hfun, partialCoord_neg, partialCoord_fun_sum Finset.univ
    (fun β y ↦ ∑ σ : Fin n, C.c μ β σ * y σ * partialCoord β f y) α x fun β _ ↦
    DifferentiableAt.fun_sum fun σ _ ↦ ((differentiableAt_const _).mul (hid σ)).mul (hpdf β)]
  have hinner : ∀ β : Fin n,
      partialCoord α (fun y ↦ ∑ σ : Fin n, C.c μ β σ * y σ * partialCoord β f y) x =
        C.c μ β α * partialCoord β f x +
        ∑ σ : Fin n, C.c μ β σ * x σ * partialCoord α (partialCoord β f) x := fun β ↦ by
    rw [partialCoord_fun_sum Finset.univ
      (fun σ y ↦ C.c μ β σ * y σ * partialCoord β f y) α x fun σ _ ↦
      ((differentiableAt_const _).mul (hid σ)).mul (hpdf β)]
    have hmul_term : ∀ σ : Fin n,
        partialCoord α (fun y ↦ C.c μ β σ * y σ * partialCoord β f y) x =
          (if σ = α then C.c μ β σ * partialCoord β f x else 0) +
          C.c μ β σ * x σ * partialCoord α (partialCoord β f) x := fun σ ↦ by
      have h1 : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ C.c μ β σ * y σ) x :=
        (differentiableAt_const _).mul (hid σ)
      rw [partialCoord_mul α h1 (hpdf β), partialCoord_smul α (C.c μ β σ) (hid σ),
        partialCoord_proj]
      split_ifs with hσ <;> ring
    simp only [hmul_term, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [hinner, Finset.sum_add_distrib]; ring

private lemma partialCoord_bivector_pair {n : ℕ} (C : LieStructureConstants n)
    {g1 g2 : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hg1 : ContDiffAt ℝ 2 g1 x) (hg2 : ContDiffAt ℝ 2 g2 x) (α : Fin n) :
    partialCoord α (fun y ↦ ∑ p : Fin n, ∑ q : Fin n,
      C.poissonBivector y p q * partialCoord p g1 y * partialCoord q g2 y) x =
    (∑ p : Fin n, ∑ q : Fin n, C.c p q α * partialCoord p g1 x * partialCoord q g2 x) +
    (∑ p : Fin n, ∑ q : Fin n, C.poissonBivector x p q *
      (partialCoord α (partialCoord p g1) x * partialCoord q g2 x +
       partialCoord p g1 x * partialCoord α (partialCoord q g2) x)) := by
  classical
  have hid : ∀ σ : Fin n, DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ y σ) x := fun σ ↦
    (differentiableAt_pi.mp differentiableAt_id) σ
  have h1 := partialCoord_differentiableAt hg1
  have h2 := partialCoord_differentiableAt hg2
  have hd : ∀ p q σ : Fin n, DifferentiableAt ℝ
      (fun y : Fin n → ℝ ↦ C.c p q σ * y σ * partialCoord p g1 y * partialCoord q g2 y) x :=
    fun p q σ ↦ (((differentiableAt_const _).mul (hid σ)).mul (h1 p)).mul (h2 q)
  have hrew :
      (fun y : Fin n → ℝ ↦ ∑ p : Fin n, ∑ q : Fin n,
        C.poissonBivector y p q * partialCoord p g1 y * partialCoord q g2 y) =
      fun y ↦ ∑ p : Fin n, ∑ q : Fin n, ∑ σ : Fin n,
        C.c p q σ * y σ * partialCoord p g1 y * partialCoord q g2 y := by
    ext y; refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [LieStructureConstants.poissonBivector_def, Finset.sum_mul, Finset.sum_mul]
  rw [hrew, partialCoord_fun_sum Finset.univ
    (fun p y ↦ ∑ q : Fin n, ∑ σ : Fin n,
      C.c p q σ * y σ * partialCoord p g1 y * partialCoord q g2 y) α x fun p _ ↦
    DifferentiableAt.fun_sum fun q _ ↦ DifferentiableAt.fun_sum fun σ _ ↦ hd p q σ]
  have hstep :
      (∑ p : Fin n, partialCoord α
        (fun y ↦ ∑ q : Fin n, ∑ σ : Fin n,
          C.c p q σ * y σ * partialCoord p g1 y * partialCoord q g2 y) x) =
      ∑ p : Fin n, ∑ q : Fin n, ∑ σ : Fin n,
        ((if σ = α then C.c p q σ * partialCoord p g1 x * partialCoord q g2 x else 0) +
         C.c p q σ * x σ *
           (partialCoord α (partialCoord p g1) x * partialCoord q g2 x +
            partialCoord p g1 x * partialCoord α (partialCoord q g2) x)) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [partialCoord_fun_sum Finset.univ
      (fun q y ↦ ∑ σ : Fin n, C.c p q σ * y σ * partialCoord p g1 y * partialCoord q g2 y) α x
      fun q _ ↦ DifferentiableAt.fun_sum fun σ _ ↦ hd p q σ]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [partialCoord_fun_sum Finset.univ
      (fun σ y ↦ C.c p q σ * y σ * partialCoord p g1 y * partialCoord q g2 y) α x
      fun σ _ ↦ hd p q σ]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hd1 : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ C.c p q σ * y σ) x :=
      (differentiableAt_const _).mul (hid σ)
    have hprod :
        (fun y : Fin n → ℝ ↦ C.c p q σ * y σ * partialCoord p g1 y * partialCoord q g2 y) =
        fun y ↦ ((fun z : Fin n → ℝ ↦ C.c p q σ * z σ) * partialCoord p g1) y *
          partialCoord q g2 y := rfl
    have hprod1 :
        ((fun z : Fin n → ℝ ↦ C.c p q σ * z σ) * partialCoord p g1) =
        fun y ↦ (C.c p q σ * y σ) * partialCoord p g1 y := rfl
    rw [hprod, partialCoord_mul α (hd1.mul (h1 p)) (h2 q), hprod1,
      partialCoord_mul α hd1 (h1 p), partialCoord_smul α (C.c p q σ) (hid σ), partialCoord_proj]
    split_ifs with hσ <;> ring
  rw [hstep]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [LieStructureConstants.poissonBivector_def, Finset.sum_mul]

/-- Closure of the Poisson gauge algebra on particle coordinates
`[δ_f, δ_g] x^μ = δ_{{f, g}} x^μ` (Eq. `\eqref{pga}`, line 486). -/
theorem gaugeVarPos_commutator {n : ℕ} (C : LieStructureConstants n)
    {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (μ : Fin n) :
    (∑ α : Fin n, gaugeVarPos C f x α * partialCoord α (fun y ↦ gaugeVarPos C g y μ) x) -
    (∑ α : Fin n, gaugeVarPos C g x α * partialCoord α (fun y ↦ gaugeVarPos C f y μ) x) =
      gaugeVarPos C
        (fun y ↦ ∑ α : Fin n, ∑ β : Fin n,
          C.poissonBivector y α β * partialCoord α f y * partialCoord β g y) x μ := by
  let df := fun i ↦ partialCoord i f x
  let dg := fun i ↦ partialCoord i g x
  let d2f := fun i j ↦ partialCoord i (partialCoord j f) x
  let d2g := fun i j ↦ partialCoord i (partialCoord j g) x
  simp only [partialCoord_gaugeVarPos C hf, partialCoord_gaugeVarPos C hg]
  simp only [gaugeVarPos, partialCoord_bivector_pair C hf hg]
  change (∑ α, (-(∑ ν, ∑ ρ, C.c α ν ρ * x ρ * df ν)) *
      (-(∑ β, C.c μ β α * dg β) - ∑ β, ∑ σ, C.c μ β σ * x σ * d2g α β)) -
    (∑ α, (-(∑ ν, ∑ ρ, C.c α ν ρ * x ρ * dg ν)) *
      (-(∑ β, C.c μ β α * df β) - ∑ β, ∑ σ, C.c μ β σ * x σ * d2f α β)) =
    -∑ ν, ∑ ρ, C.c μ ν ρ * x ρ *
      ((∑ α, ∑ β, C.c α β ν * df α * dg β) +
       ∑ α, ∑ β, C.poissonBivector x α β * (d2f ν α * dg β + df α * d2g ν β))
  have hsecond_f :
      (∑ α, (-(∑ ν, ∑ ρ, C.c α ν ρ * x ρ * df ν)) * (-(∑ β, ∑ σ, C.c μ β σ * x σ * d2g α β))) =
      -(∑ ν, ∑ ρ, ∑ α, ∑ β, ∑ σ, C.c μ ν ρ * C.c α β σ * x ρ * x σ * (df α * d2g ν β)) := by
    simp only [neg_mul_neg, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact sum5_equiv ⟨fun z ↦ (z.2.1, z.2.2.1, z.2.2.2.1, z.1, z.2.2.2.2),
      fun z ↦ (z.2.2.2.1, z.1, z.2.1, z.2.2.1, z.2.2.2.2),
      fun ⟨_, _, _, _, _⟩ ↦ rfl, fun ⟨_, _, _, _, _⟩ ↦ rfl⟩ _ _ fun α β σ ν ρ ↦ by
      have hsym_g : d2g α β = d2g β α := partialCoord_symm hg α β
      dsimp; rw [C.antisymm α ν ρ, hsym_g]; ring
  have hsecond_g :
      (∑ α, (-(∑ ν, ∑ ρ, C.c α ν ρ * x ρ * dg ν)) * (-(∑ β, ∑ σ, C.c μ β σ * x σ * d2f α β))) =
      ∑ ν, ∑ ρ, ∑ α, ∑ β, ∑ σ, C.c μ ν ρ * C.c α β σ * x ρ * x σ * (d2f ν α * dg β) := by
    simp only [neg_mul_neg, Finset.sum_mul, Finset.mul_sum]
    exact sum5_equiv ⟨fun z ↦ (z.2.1, z.2.2.1, z.1, z.2.2.2.1, z.2.2.2.2),
      fun z ↦ (z.2.2.1, z.1, z.2.1, z.2.2.2.1, z.2.2.2.2),
      fun ⟨_, _, _, _, _⟩ ↦ rfl, fun ⟨_, _, _, _, _⟩ ↦ rfl⟩ _ _ fun α β σ ν ρ ↦ by
      have hsym_f : d2f α β = d2f β α := partialCoord_symm hf α β
      dsimp; rw [hsym_f]; ring
  have hjacobi :
      (∑ α, (-(∑ ν, ∑ ρ, C.c α ν ρ * x ρ * df ν)) * (-(∑ β, C.c μ β α * dg β))) -
      (∑ α, (-(∑ ν, ∑ ρ, C.c α ν ρ * x ρ * dg ν)) * (-(∑ β, C.c μ β α * df β))) =
      -(∑ ν, ∑ ρ, ∑ α, ∑ β, C.c μ ν ρ * x ρ * (C.c α β ν * df α * dg β)) := by
    simp only [neg_mul_neg, Finset.sum_mul, Finset.mul_sum]
    have hp1 : (∑ α, ∑ β, ∑ ν, ∑ ρ, C.c α ν ρ * x ρ * df ν * (C.c μ β α * dg β)) =
        ∑ ρ, ∑ σ, ∑ β, ∑ α, C.c α σ ρ * C.c μ β α * x ρ * df σ * dg β :=
      sum4_equiv ⟨fun z ↦ (z.2.2.2, z.2.2.1, z.2.1, z.1),
        fun z ↦ (z.2.2.2, z.2.2.1, z.2.1, z.1),
        fun ⟨_, _, _, _⟩ ↦ rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩ _ _ fun _ _ _ _ ↦ by dsimp; ring
    have hp2 : (∑ α, ∑ β, ∑ ν, ∑ ρ, C.c α ν ρ * x ρ * dg ν * (C.c μ β α * df β)) =
        ∑ ρ, ∑ σ, ∑ β, ∑ α, C.c α β ρ * C.c μ σ α * x ρ * df σ * dg β :=
      sum4_equiv ⟨fun z ↦ (z.2.2.2, z.2.1, z.2.2.1, z.1),
        fun z ↦ (z.2.2.2, z.2.1, z.2.2.1, z.1),
        fun ⟨_, _, _, _⟩ ↦ rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩ _ _ fun _ _ _ _ ↦ by dsimp; ring
    have hp3 : -(∑ ν, ∑ ρ, ∑ α, ∑ β, C.c μ ν ρ * x ρ * (C.c α β ν * df α * dg β)) =
        ∑ ρ, ∑ σ, ∑ β, ∑ α, -(C.c μ α ρ * C.c σ β α * x ρ * df σ * dg β) := by
      simp only [← Finset.sum_neg_distrib]
      exact sum4_equiv ⟨fun z ↦ (z.2.1, z.2.2.1, z.2.2.2, z.1),
        fun z ↦ (z.2.2.2, z.1, z.2.1, z.2.2.1),
        fun ⟨_, _, _, _⟩ ↦ rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩ _ _ fun _ _ _ _ ↦ by dsimp; ring
    rw [hp1, hp2, hp3, ← sub_eq_zero]
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun ρ _ ↦ Finset.sum_eq_zero fun σ _ ↦
      Finset.sum_eq_zero fun β _ ↦ ?_
    have hj := C.jacobi μ σ β ρ
    have hfac :
        (∑ α, (C.c α σ ρ * C.c μ β α * x ρ * df σ * dg β -
          C.c α β ρ * C.c μ σ α * x ρ * df σ * dg β -
          -(C.c μ α ρ * C.c σ β α * x ρ * df σ * dg β))) =
        -(∑ α, (C.c μ σ α * C.c α β ρ + C.c σ β α * C.c α μ ρ + C.c β μ α * C.c α σ ρ)) *
          (x ρ * df σ * dg β) := by
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [C.antisymm μ β α, C.antisymm μ α ρ]
      ring
    rw [hfac, hj, neg_zero, zero_mul]
  have hrhs :
      -∑ ν, ∑ ρ, C.c μ ν ρ * x ρ *
        ((∑ α, ∑ β, C.c α β ν * df α * dg β) +
         ∑ α, ∑ β, C.poissonBivector x α β * (d2f ν α * dg β + df α * d2g ν β)) =
      -(∑ ν, ∑ ρ, ∑ α, ∑ β, C.c μ ν ρ * x ρ * (C.c α β ν * df α * dg β)) -
      (∑ ν, ∑ ρ, ∑ α, ∑ β, ∑ σ, C.c μ ν ρ * C.c α β σ * x ρ * x σ * (d2f ν α * dg β)) -
      (∑ ν, ∑ ρ, ∑ α, ∑ β, ∑ σ, C.c μ ν ρ * C.c α β σ * x ρ * x σ * (df α * d2g ν β)) := by
    have hpb : ∀ ν : Fin n,
        (∑ α, ∑ β, C.poissonBivector x α β * (d2f ν α * dg β + df α * d2g ν β)) =
        ∑ α, ∑ β, ∑ σ, C.c α β σ * x σ * (d2f ν α * dg β + df α * d2g ν β) := fun ν ↦ by
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      rw [LieStructureConstants.poissonBivector_def, Finset.sum_mul]
    simp_rw [hpb]
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, neg_add, ← sub_eq_add_neg,
      ← add_sub_assoc]
    refine congrArg₂ (· - ·) (congrArg₂ (· - ·) rfl ?_) ?_
    · refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun ρ _ ↦
        Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
        Finset.sum_congr rfl fun σ _ ↦ by ring
    · refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun ρ _ ↦
        Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
        Finset.sum_congr rfl fun σ _ ↦ by ring
  rw [hrhs, ← hjacobi, ← hsecond_g]
  simp only [sub_eq_add_neg, ← hsecond_f, mul_add, Finset.sum_add_distrib]; ring

/-- Gauge variation of the vector potential evaluated along the particle's worldline
`δ_f(A_σ(x(τ))) = ∑_ν γ^ν_σ(A(x(τ))) ∂_ν f(x(τ))` (Eq. `\eqref{picondi}`, line 658). -/
theorem gaugeVarField_along_worldline {n : ℕ} (C : LieStructureConstants n)
    (γ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (A : (Fin n → ℝ) → Fin n → ℝ) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (σ : Fin n) :
    gaugeVarField C γ A f x σ +
      ∑ α : Fin n, partialCoord α (fun y ↦ A y σ) x * gaugeVarPos C f x α =
    ∑ ν : Fin n, γ (A x) ν σ * partialCoord ν f x := by
  simp only [gaugeVarField, gaugeVarPos_eq_bivector, mul_neg, Finset.sum_neg_distrib]
  have hcancel :
      (∑ α : Fin n, ∑ β : Fin n,
        C.poissonBivector x α β * partialCoord α (fun y ↦ A y σ) x * partialCoord β f x) =
      ∑ α : Fin n, partialCoord α (fun y ↦ A y σ) x *
        ∑ β : Fin n, C.poissonBivector x α β * partialCoord β f x :=
    Finset.sum_congr rfl fun α _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by ring
  rw [hcancel]; ring

/-! ### 4. Gauge-invariant momenta, deformed Hamiltonian, and first-order action -/

/-- Partial differential equation for the deformed gauge-invariant momentum `π_μ(p, A)`
(Eq. `\eqref{mepi1}`, line 685):
`∑_σ γ^ν_σ(A) ∂^σ_A π_μ + ∑_σ γ^ν_σ(p) ∂^σ_p π_μ = 0`. -/
def SatisfiesMomentumGaugePDE {n : ℕ}
    (γ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (π : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  ∀ (p A : Fin n → ℝ) (μ ν : Fin n),
    (∑ σ : Fin n, γ A ν σ * partialCoord σ (fun B ↦ π p B μ) A) +
    (∑ σ : Fin n, γ p ν σ * partialCoord σ (fun q ↦ π q A μ) p) = 0

/-- Gauge invariance `δ_f π_μ(p(τ), A(x(τ))) = 0` of any solution to `SatisfiesMomentumGaugePDE`
(Eq. `\eqref{pinv}`, line 675). -/
theorem momentum_gauge_invariant {n : ℕ} (C : LieStructureConstants n)
    {γ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {π : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    (hpde : SatisfiesMomentumGaugePDE γ π)
    (A : (Fin n → ℝ) → Fin n → ℝ) (f : (Fin n → ℝ) → ℝ)
    (x p : Fin n → ℝ) (μ : Fin n) :
    (∑ σ : Fin n, partialCoord σ (fun B ↦ π p B μ) (A x) *
      (gaugeVarField C γ A f x σ +
        ∑ α : Fin n, partialCoord α (fun y ↦ A y σ) x * gaugeVarPos C f x α)) +
    (∑ σ : Fin n, partialCoord σ (fun q ↦ π q (A x) μ) p *
      gaugeVarMom γ f x p σ) = 0 := by
  simp_rw [gaugeVarField_along_worldline]
  simp only [gaugeVarMom, Finset.mul_sum]
  have hs1 : (∑ σ : Fin n, ∑ ν : Fin n,
      partialCoord σ (fun B ↦ π p B μ) (A x) * (γ (A x) ν σ * partialCoord ν f x)) =
      ∑ ν : Fin n, (∑ σ : Fin n, γ (A x) ν σ * partialCoord σ (fun B ↦ π p B μ) (A x)) *
        partialCoord ν f x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun σ _ ↦ by ring
  have hs2 : (∑ σ : Fin n, ∑ ν : Fin n,
      partialCoord σ (fun q ↦ π q (A x) μ) p * (γ p ν σ * partialCoord ν f x)) =
      ∑ ν : Fin n, (∑ σ : Fin n, γ p ν σ * partialCoord σ (fun q ↦ π q (A x) μ) p) *
        partialCoord ν f x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun σ _ ↦ by ring
  rw [hs1, hs2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun ν _ ↦ ?_
  rw [← add_mul, hpde p (A x) μ ν, zero_mul]

/-- Deformed relativistic mass-shell Hamiltonian `H(x, p) = η^{μν} π_μ π_ν - m^2`
(Eq. `\eqref{Hdefo}`, line 708). -/
def deformedHamiltonian {n : ℕ}
    (π : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (A : (Fin n → ℝ) → Fin n → ℝ) (m : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  minkowskiInner (π z.2 (A z.1)) (π z.2 (A z.1)) - m ^ 2

theorem deformedHamiltonian_def {n : ℕ}
    (π : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (A : (Fin n → ℝ) → Fin n → ℝ) (m : ℝ)
    (x p : Fin n → ℝ) :
    deformedHamiltonian π A m (x, p) =
      (∑ μ : Fin n, minkowskiDiag μ * (π p (A x) μ) ^ 2) - m ^ 2 := by
  simp [deformedHamiltonian, minkowskiInner_self_eq_sum]

/-- Gauge invariance `δ_f H(x(τ), p(τ)) = 0` of the deformed Hamiltonian (line 750). -/
theorem deformedHamiltonian_gauge_invariant {n : ℕ} (C : LieStructureConstants n)
    {γ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {π : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    (hpde : SatisfiesMomentumGaugePDE γ π)
    (A : (Fin n → ℝ) → Fin n → ℝ) (f : (Fin n → ℝ) → ℝ)
    (x p : Fin n → ℝ) :
    ∑ μ : Fin n, 2 * minkowskiDiag μ * π p (A x) μ *
      ((∑ σ : Fin n, partialCoord σ (fun B ↦ π p B μ) (A x) *
        (gaugeVarField C γ A f x σ +
          ∑ α : Fin n, partialCoord α (fun y ↦ A y σ) x * gaugeVarPos C f x α)) +
       (∑ σ : Fin n, partialCoord σ (fun q ↦ π q (A x) μ) p *
        gaugeVarMom γ f x p σ)) = 0 :=
  Finset.sum_eq_zero fun μ _ ↦ by rw [momentum_gauge_invariant C hpde A f x p μ, mul_zero]

/-- First-order Lie-Poisson particle Lagrangian
`L(x, p, Λ) = -∑_{ν,α} ṗ_ν γ̄^ν_α(p) x^α - Λ H(x, p)` (Eq. `\eqref{Sginv}`, line 752). -/
noncomputable def liePoissonLagrangian {n : ℕ}
    (γInv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (H : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (x p : ℝ → Fin n → ℝ) (lam : ℝ → ℝ) (τ : ℝ) : ℝ :=
  -(∑ ν : Fin n, ∑ α : Fin n, deriv (fun t ↦ p t ν) τ * γInv (p τ) ν α * x τ α) -
    lam τ * H (x τ, p τ)

private lemma lagrangian_var_term1 {n : ℕ}
    {γ γInv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {f : (Fin n → ℝ) → ℝ} {x p : ℝ → Fin n → ℝ} {τ : ℝ}
    (hf : ContDiffAt ℝ 2 f (x τ)) (hx : DifferentiableAt ℝ x τ) (hp : DifferentiableAt ℝ p τ)
    (hγ : ∀ α β, DifferentiableAt ℝ (fun q ↦ γ q α β) (p τ))
    (hγInv : ∀ α β, DifferentiableAt ℝ (fun q ↦ γInv q α β) (p τ))
    (hleft : ∀ q, γInv q * γ q = 1) (hright : ∀ q, γ q * γInv q = 1) :
    -(∑ ν : Fin n, ∑ α : Fin n,
        deriv (fun t ↦ gaugeVarMom γ f (x t) (p t) ν) τ * γInv (p τ) ν α * x τ α) =
      -(∑ β : Fin n, x τ β * deriv (fun t ↦ partialCoord β f (x t)) τ) +
      ∑ ν : Fin n, ∑ α : Fin n, ∑ μ : Fin n, ∑ β : Fin n,
        deriv (fun t ↦ p t ν) τ * γ (p τ) β α * x τ μ * partialCoord β f (x τ) *
          partialCoord ν (fun q ↦ γInv q α μ) (p τ) := by
  have hpdf := partialCoord_differentiableAt hf
  have hderiv_mom : ∀ ν : Fin n,
      deriv (fun t ↦ gaugeVarMom γ f (x t) (p t) ν) τ =
        ∑ β : Fin n,
          ((∑ σ : Fin n, partialCoord σ (fun q ↦ γ q β ν) (p τ) * deriv (fun t ↦ p t σ) τ) *
            partialCoord β f (x τ) +
           γ (p τ) β ν * deriv (fun t ↦ partialCoord β f (x t)) τ) := fun ν ↦ by
    have hterm_diff : ∀ β ∈ (Finset.univ : Finset (Fin n)),
        DifferentiableAt ℝ (fun t ↦ γ (p t) β ν * partialCoord β f (x t)) τ := fun β _ ↦
      ((hγ β ν).comp τ hp).mul ((hpdf β).comp τ hx)
    simp only [gaugeVarMom]
    rw [deriv_fun_sum hterm_diff]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    change deriv (((fun q ↦ γ q β ν) ∘ p) * ((partialCoord β f) ∘ x)) τ = _
    rw [deriv_mul ((hγ β ν).comp τ hp) ((hpdf β).comp τ hx)]
    change deriv (fun t ↦ γ (p t) β ν) τ * partialCoord β f (x τ) +
      γ (p τ) β ν * deriv (fun t ↦ partialCoord β f (x t)) τ = _
    rw [deriv_comp_pi (hγ β ν) hp]
  simp only [hderiv_mom]
  have hsplit :
      -(∑ ν : Fin n, ∑ α : Fin n,
        (∑ β : Fin n,
          ((∑ σ : Fin n, partialCoord σ (fun q ↦ γ q β ν) (p τ) * deriv (fun t ↦ p t σ) τ) *
              partialCoord β f (x τ) +
           γ (p τ) β ν * deriv (fun t ↦ partialCoord β f (x t)) τ)) * γInv (p τ) ν α * x τ α) =
      -(∑ ν : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        (∑ σ : Fin n, partialCoord σ (fun q ↦ γ q β ν) (p τ) * deriv (fun t ↦ p t σ) τ) *
          partialCoord β f (x τ) * γInv (p τ) ν α * x τ α) -
      (∑ ν : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        γ (p τ) β ν * deriv (fun t ↦ partialCoord β f (x t)) τ * γInv (p τ) ν α * x τ α) := by
    simp only [add_mul, Finset.sum_mul, Finset.sum_add_distrib]; ring
  rw [hsplit]
  have hT1b :
      (∑ ν : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        γ (p τ) β ν * deriv (fun t ↦ partialCoord β f (x t)) τ * γInv (p τ) ν α * x τ α) =
      ∑ β : Fin n, x τ β * deriv (fun t ↦ partialCoord β f (x t)) τ := by
    have hreidx :
        (∑ ν : Fin n, ∑ α : Fin n, ∑ β : Fin n,
          γ (p τ) β ν * deriv (fun t ↦ partialCoord β f (x t)) τ * γInv (p τ) ν α * x τ α) =
        ∑ α : Fin n, ∑ β : Fin n, ∑ ν : Fin n,
          γ (p τ) β ν * deriv (fun t ↦ partialCoord β f (x t)) τ * γInv (p τ) ν α * x τ α :=
      sum3_equiv ⟨fun z ↦ (z.2.1, z.2.2, z.1), fun z ↦ (z.2.2, z.1, z.2.1),
        fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩ _ _ fun _ _ _ ↦ rfl
    rw [hreidx]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hr : (∑ β : Fin n, ∑ ν : Fin n,
        γ (p τ) β ν * deriv (fun t ↦ partialCoord β f (x t)) τ * γInv (p τ) ν α * x τ α) =
        ∑ β : Fin n, ∑ ν : Fin n,
          γ (p τ) β ν * γInv (p τ) ν α * (x τ α * deriv (fun t ↦ partialCoord β f (x t)) τ) :=
      Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun ν _ ↦ by ring
    rw [hr]
    exact sum_kronecker_right (hright (p τ)) α
      (fun β ↦ x τ α * deriv (fun t ↦ partialCoord β f (x t)) τ)
  have hT1a :
      -(∑ ν : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        (∑ σ : Fin n, partialCoord σ (fun q ↦ γ q β ν) (p τ) * deriv (fun t ↦ p t σ) τ) *
          partialCoord β f (x τ) * γInv (p τ) ν α * x τ α) =
      ∑ ν : Fin n, ∑ α : Fin n, ∑ μ : Fin n, ∑ β : Fin n,
        deriv (fun t ↦ p t ν) τ * γ (p τ) β α * x τ μ * partialCoord β f (x τ) *
          partialCoord ν (fun q ↦ γInv q α μ) (p τ) := by
    simp_rw [partialCoord_inv_apply hγ hγInv hleft hright]
    simp only [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    have hlhs_r :
        (∑ ν : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ σ : Fin n,
          partialCoord σ (fun q ↦ γ q β ν) (p τ) * deriv (fun t ↦ p t σ) τ *
            partialCoord β f (x τ) * γInv (p τ) ν α * x τ α) =
        ∑ σ : Fin n, ∑ μ : Fin n, ∑ β : Fin n, ∑ ν' : Fin n,
          partialCoord σ (fun q ↦ γ q β ν') (p τ) * deriv (fun t ↦ p t σ) τ *
            partialCoord β f (x τ) * γInv (p τ) ν' μ * x τ μ :=
      sum4_equiv ⟨fun z ↦ (z.2.2.2, z.2.1, z.2.2.1, z.1),
        fun z ↦ (z.2.2.2, z.2.1, z.2.2.1, z.1),
        fun ⟨_, _, _, _⟩ ↦ rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩ _ _ fun _ _ _ _ ↦ rfl
    rw [hlhs_r]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    have hreidx :
        (∑ μ : Fin n, ∑ β : Fin n, ∑ ν' : Fin n,
          partialCoord ν (fun q ↦ γ q β ν') (p τ) * deriv (fun t ↦ p t ν) τ *
            partialCoord β f (x τ) * γInv (p τ) ν' μ * x τ μ) =
        ∑ β : Fin n, ∑ μ : Fin n, ∑ ν' : Fin n,
          partialCoord ν (fun q ↦ γ q β ν') (p τ) * deriv (fun t ↦ p t ν) τ *
            partialCoord β f (x τ) * γInv (p τ) ν' μ * x τ μ :=
      sum3_equiv ⟨fun z ↦ (z.2.1, z.1, z.2.2), fun z ↦ (z.2.1, z.1, z.2.2),
        fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩ _ _ fun _ _ _ ↦ rfl
    have hrhs_swap :
        (∑ α : Fin n, ∑ μ : Fin n, ∑ β : Fin n, ∑ σ : Fin n, ∑ β' : Fin n,
          deriv (fun t ↦ p t ν) τ * γ (p τ) β α * x τ μ * partialCoord β f (x τ) *
            (γInv (p τ) α σ * partialCoord ν (fun q ↦ γ q σ β') (p τ) * γInv (p τ) β' μ)) =
        ∑ β : Fin n, ∑ μ : Fin n, ∑ α : Fin n, ∑ σ : Fin n, ∑ β' : Fin n,
          deriv (fun t ↦ p t ν) τ * γ (p τ) β α * x τ μ * partialCoord β f (x τ) *
            (γInv (p τ) α σ * partialCoord ν (fun q ↦ γ q σ β') (p τ) * γInv (p τ) β' μ) := by
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
      exact Finset.sum_comm
    rw [hreidx, hrhs_swap]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
    have hrhs_r :
        (∑ α : Fin n, ∑ σ : Fin n, ∑ β' : Fin n,
          deriv (fun t ↦ p t ν) τ * γ (p τ) β α * x τ μ * partialCoord β f (x τ) *
            (γInv (p τ) α σ * partialCoord ν (fun q ↦ γ q σ β') (p τ) * γInv (p τ) β' μ)) =
        ∑ β' : Fin n, ∑ σ : Fin n, ∑ α : Fin n,
          γ (p τ) β α * γInv (p τ) α σ *
            (partialCoord ν (fun q ↦ γ q σ β') (p τ) * deriv (fun t ↦ p t ν) τ *
              partialCoord β f (x τ) * γInv (p τ) β' μ * x τ μ) := by
      have hswap1 :
          (∑ α : Fin n, ∑ σ : Fin n, ∑ β' : Fin n,
            deriv (fun t ↦ p t ν) τ * γ (p τ) β α * x τ μ * partialCoord β f (x τ) *
              (γInv (p τ) α σ * partialCoord ν (fun q ↦ γ q σ β') (p τ) * γInv (p τ) β' μ)) =
          ∑ β' : Fin n, ∑ σ : Fin n, ∑ α : Fin n,
            deriv (fun t ↦ p t ν) τ * γ (p τ) β α * x τ μ * partialCoord β f (x τ) *
              (γInv (p τ) α σ * partialCoord ν (fun q ↦ γ q σ β') (p τ) * γInv (p τ) β' μ) := by
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun σ _ ↦ Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
      rw [hswap1]
      refine Finset.sum_congr rfl fun β' _ ↦ Finset.sum_congr rfl fun σ _ ↦
        Finset.sum_congr rfl fun α _ ↦ by ring
    have hrhs_col :
        (∑ α : Fin n, ∑ σ : Fin n, ∑ β' : Fin n,
          deriv (fun t ↦ p t ν) τ * γ (p τ) β α * x τ μ * partialCoord β f (x τ) *
            (γInv (p τ) α σ * partialCoord ν (fun q ↦ γ q σ β') (p τ) * γInv (p τ) β' μ)) =
        ∑ β' : Fin n,
          partialCoord ν (fun q ↦ γ q β β') (p τ) * deriv (fun t ↦ p t ν) τ *
            partialCoord β f (x τ) * γInv (p τ) β' μ * x τ μ :=
      hrhs_r.trans (Finset.sum_congr rfl fun β' _ ↦
        sum_kronecker_left (hright (p τ)) β
          (fun σ ↦ partialCoord ν (fun q ↦ γ q σ β') (p τ) * deriv (fun t ↦ p t ν) τ *
            partialCoord β f (x τ) * γInv (p τ) β' μ * x τ μ))
    exact hrhs_col.symm
  rw [hT1a, hT1b]; ring

private lemma lagrangian_var_term2 {n : ℕ}
    (γ γInv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ) (x p : ℝ → Fin n → ℝ) (τ : ℝ) :
    -(∑ ν : Fin n, ∑ α : Fin n,
        deriv (fun t ↦ p t ν) τ *
          (∑ σ : Fin n, partialCoord σ (fun q ↦ γInv q ν α) (p τ) *
            gaugeVarMom γ f (x τ) (p τ) σ) * x τ α) =
      -(∑ ν : Fin n, ∑ α : Fin n, ∑ μ : Fin n, ∑ β : Fin n,
        deriv (fun t ↦ p t ν) τ * γ (p τ) β α * x τ μ * partialCoord β f (x τ) *
          partialCoord α (fun q ↦ γInv q ν μ) (p τ)) := by
  simp only [gaugeVarMom, Finset.mul_sum, Finset.sum_mul]
  congr 1
  exact sum4_equiv ⟨fun z ↦ (z.1, z.2.2.1, z.2.1, z.2.2.2),
    fun z ↦ (z.1, z.2.2.1, z.2.1, z.2.2.2),
    fun ⟨_, _, _, _⟩ ↦ rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩ _ _ fun _ _ _ _ ↦ by dsimp; ring

private lemma lagrangian_var_term3 {n : ℕ} (C : LieStructureConstants n)
    {γ γInv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (f : (Fin n → ℝ) → ℝ) (x p : ℝ → Fin n → ℝ) (τ : ℝ)
    (hright : ∀ q, γ q * γInv q = 1) :
    -(∑ ν : Fin n, ∑ α : Fin n,
        deriv (fun t ↦ p t ν) τ * γInv (p τ) ν α * gaugeVarPos C f (x τ) α) =
      ∑ ν : Fin n, ∑ α : Fin n, ∑ μ : Fin n, ∑ β : Fin n,
        deriv (fun t ↦ p t ν) τ * γ (p τ) β α * x τ μ * partialCoord β f (x τ) *
          (∑ ξ : Fin n, ∑ ε : Fin n, γInv (p τ) ν ξ * γInv (p τ) α ε * C.c ξ ε μ) := by
  simp only [gaugeVarPos, mul_neg, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum]
  have hlhs_r :
      (∑ ν : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ μ : Fin n,
        deriv (fun t ↦ p t ν) τ * γInv (p τ) ν α *
          (C.c α β μ * x τ μ * partialCoord β f (x τ))) =
      ∑ ν : Fin n, ∑ ξ : Fin n, ∑ μ : Fin n, ∑ β : Fin n,
        deriv (fun t ↦ p t ν) τ * γInv (p τ) ν ξ *
          (C.c ξ β μ * x τ μ * partialCoord β f (x τ)) :=
    sum4_equiv ⟨fun z ↦ (z.1, z.2.1, z.2.2.2, z.2.2.1),
      fun z ↦ (z.1, z.2.1, z.2.2.2, z.2.2.1),
      fun ⟨_, _, _, _⟩ ↦ rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩ _ _ fun _ _ _ _ ↦ rfl
  have hrhs_r :
      (∑ ν : Fin n, ∑ α : Fin n, ∑ μ : Fin n, ∑ β : Fin n, ∑ ξ : Fin n, ∑ ε : Fin n,
        deriv (fun t ↦ p t ν) τ * γ (p τ) β α * x τ μ * partialCoord β f (x τ) *
          (γInv (p τ) ν ξ * γInv (p τ) α ε * C.c ξ ε μ)) =
      ∑ ν : Fin n, ∑ ξ : Fin n, ∑ μ : Fin n, ∑ β : Fin n, ∑ ε : Fin n, ∑ α : Fin n,
        γ (p τ) β α * γInv (p τ) α ε *
          (deriv (fun t ↦ p t ν) τ * γInv (p τ) ν ξ *
            (C.c ξ ε μ * x τ μ * partialCoord β f (x τ))) :=
    Finset.sum_congr rfl fun ν _ ↦
      sum5_equiv ⟨fun z ↦ (z.2.2.2.1, z.2.1, z.2.2.1, z.2.2.2.2, z.1),
        fun z ↦ (z.2.2.2.2, z.2.1, z.2.2.1, z.1, z.2.2.2.1),
        fun ⟨_, _, _, _, _⟩ ↦ rfl, fun ⟨_, _, _, _, _⟩ ↦ rfl⟩ _ _ fun _ _ _ _ _ ↦ by dsimp; ring
  rw [hlhs_r, hrhs_r]
  refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun ξ _ ↦
    Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  exact (sum_kronecker_left (hright (p τ)) β
    (fun ε ↦ deriv (fun t ↦ p t ν) τ * γInv (p τ) ν ξ *
      (C.c ξ ε μ * x τ μ * partialCoord β f (x τ)))).symm

/-- Exact gauge variation `δ_f L` of the first-order Lagrangian (Eq. `\eqref{dLa}`,
lines 756–760), separating the total-derivative term `d/dτ [f(x) - x^β ∂_β f(x)]` from the
Maurer–Cartan expression for `γ̄`. -/
theorem liePoissonLagrangian_gauge_variation {n : ℕ} (C : LieStructureConstants n)
    {γ γInv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {f : (Fin n → ℝ) → ℝ} {x p : ℝ → Fin n → ℝ} {τ : ℝ}
    (hf : ContDiffAt ℝ 2 f (x τ))
    (hx : DifferentiableAt ℝ x τ)
    (hp : DifferentiableAt ℝ p τ)
    (hγ : ∀ α β, DifferentiableAt ℝ (fun q ↦ γ q α β) (p τ))
    (hγInv : ∀ α β, DifferentiableAt ℝ (fun q ↦ γInv q α β) (p τ))
    (hleft : ∀ q, γInv q * γ q = 1) (hright : ∀ q, γ q * γInv q = 1) :
    -(∑ ν : Fin n, ∑ α : Fin n,
        deriv (fun t ↦ gaugeVarMom γ f (x t) (p t) ν) τ * γInv (p τ) ν α * x τ α) -
    (∑ ν : Fin n, ∑ α : Fin n,
        deriv (fun t ↦ p t ν) τ *
          (∑ σ : Fin n, partialCoord σ (fun q ↦ γInv q ν α) (p τ) *
            gaugeVarMom γ f (x τ) (p τ) σ) * x τ α) -
    (∑ ν : Fin n, ∑ α : Fin n,
        deriv (fun t ↦ p t ν) τ * γInv (p τ) ν α * gaugeVarPos C f (x τ) α) =
    deriv (fun t ↦ f (x t) - ∑ β : Fin n, x t β * partialCoord β f (x t)) τ +
    ∑ ν : Fin n, ∑ α : Fin n, ∑ μ : Fin n, ∑ β : Fin n,
      deriv (fun t ↦ p t ν) τ * γ (p τ) β α * x τ μ * partialCoord β f (x τ) *
        (partialCoord ν (fun q ↦ γInv q α μ) (p τ) -
         partialCoord α (fun q ↦ γInv q ν μ) (p τ) +
         ∑ ξ : Fin n, ∑ ε : Fin n, γInv (p τ) ν ξ * γInv (p τ) α ε * C.c ξ ε μ) := by
  have hx_comp : ∀ β : Fin n, DifferentiableAt ℝ (fun t ↦ x t β) τ := fun β ↦
    (differentiableAt_pi.mp hx) β
  have hpdf := partialCoord_differentiableAt hf
  have hboundary :
      deriv (fun t ↦ f (x t) - ∑ β : Fin n, x t β * partialCoord β f (x t)) τ =
        -(∑ β : Fin n, x τ β * deriv (fun t ↦ partialCoord β f (x t)) τ) := by
    have hfx : DifferentiableAt ℝ (fun t ↦ f (x t)) τ :=
      (hf.differentiableAt (by norm_num)).comp τ hx
    have hprod_diff : ∀ β ∈ (Finset.univ : Finset (Fin n)),
        DifferentiableAt ℝ (fun t ↦ x t β * partialCoord β f (x t)) τ := fun β _ ↦
      (hx_comp β).mul ((hpdf β).comp τ hx)
    change deriv ((fun t ↦ f (x t)) - (fun t ↦ ∑ β : Fin n, x t β * partialCoord β f (x t))) τ = _
    rw [deriv_sub hfx (DifferentiableAt.fun_sum hprod_diff),
      deriv_comp_pi (hf.differentiableAt (by norm_num)) hx, deriv_fun_sum hprod_diff]
    have hterm : ∀ β : Fin n,
        deriv (fun t ↦ x t β * partialCoord β f (x t)) τ =
          deriv (fun t ↦ x t β) τ * partialCoord β f (x τ) +
          x τ β * deriv (fun t ↦ partialCoord β f (x t)) τ := fun β ↦ by
      change deriv ((fun t ↦ x t β) * (fun t ↦ partialCoord β f (x t))) τ = _
      exact deriv_mul (hx_comp β) ((hpdf β).comp τ hx)
    simp only [hterm, Finset.sum_add_distrib]
    have hcomm : (∑ β : Fin n, partialCoord β f (x τ) * deriv (fun t ↦ x t β) τ) =
        ∑ β : Fin n, deriv (fun t ↦ x t β) τ * partialCoord β f (x τ) :=
      Finset.sum_congr rfl fun β _ ↦ mul_comm _ _
    rw [hcomm]; ring
  have hlhs :
      -(∑ ν : Fin n, ∑ α : Fin n,
          deriv (fun t ↦ gaugeVarMom γ f (x t) (p t) ν) τ * γInv (p τ) ν α * x τ α) -
      (∑ ν : Fin n, ∑ α : Fin n,
          deriv (fun t ↦ p t ν) τ *
            (∑ σ : Fin n, partialCoord σ (fun q ↦ γInv q ν α) (p τ) *
              gaugeVarMom γ f (x τ) (p τ) σ) * x τ α) -
      (∑ ν : Fin n, ∑ α : Fin n,
          deriv (fun t ↦ p t ν) τ * γInv (p τ) ν α * gaugeVarPos C f (x τ) α) =
      (-(∑ β : Fin n, x τ β * deriv (fun t ↦ partialCoord β f (x t)) τ) +
        ∑ ν : Fin n, ∑ α : Fin n, ∑ μ : Fin n, ∑ β : Fin n,
          deriv (fun t ↦ p t ν) τ * γ (p τ) β α * x τ μ * partialCoord β f (x τ) *
            partialCoord ν (fun q ↦ γInv q α μ) (p τ)) +
      -(∑ ν : Fin n, ∑ α : Fin n, ∑ μ : Fin n, ∑ β : Fin n,
        deriv (fun t ↦ p t ν) τ * γ (p τ) β α * x τ μ * partialCoord β f (x τ) *
          partialCoord α (fun q ↦ γInv q ν μ) (p τ)) +
      ∑ ν : Fin n, ∑ α : Fin n, ∑ μ : Fin n, ∑ β : Fin n,
        deriv (fun t ↦ p t ν) τ * γ (p τ) β α * x τ μ * partialCoord β f (x τ) *
          (∑ ξ : Fin n, ∑ ε : Fin n, γInv (p τ) ν ξ * γInv (p τ) α ε * C.c ξ ε μ) := by
    simp only [sub_eq_add_neg]
    exact congrArg₂ (· + ·)
      (congrArg₂ (· + ·)
        (lagrangian_var_term1 hf hx hp hγ hγInv hleft hright)
        (lagrangian_var_term2 γ γInv f x p τ))
      (lagrangian_var_term3 C f x p τ hright)
  rw [hlhs, hboundary]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring

/-- When `γ` satisfies the first master equation, the Maurer–Cartan term in
`liePoissonLagrangian_gauge_variation` vanishes identically and `δ_f L` reduces to the total
derivative `d/dτ [f(x(τ)) - ∑_β x^β(τ) ∂_β f(x(τ))]` (line 762). -/
theorem liePoissonLagrangian_gauge_variation_of_firstMasterEq {n : ℕ}
    {C : LieStructureConstants n}
    {γ γInv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {f : (Fin n → ℝ) → ℝ} {x p : ℝ → Fin n → ℝ} {τ : ℝ}
    (hmaster : SatisfiesFirstMasterEq C γ)
    (hf : ContDiffAt ℝ 2 f (x τ))
    (hx : DifferentiableAt ℝ x τ)
    (hp : DifferentiableAt ℝ p τ)
    (hγ : ∀ α β, DifferentiableAt ℝ (fun q ↦ γ q α β) (p τ))
    (hγInv : ∀ α β, DifferentiableAt ℝ (fun q ↦ γInv q α β) (p τ))
    (hleft : ∀ q, γInv q * γ q = 1) (hright : ∀ q, γ q * γInv q = 1) :
    -(∑ ν : Fin n, ∑ α : Fin n,
        deriv (fun t ↦ gaugeVarMom γ f (x t) (p t) ν) τ * γInv (p τ) ν α * x τ α) -
    (∑ ν : Fin n, ∑ α : Fin n,
        deriv (fun t ↦ p t ν) τ *
          (∑ σ : Fin n, partialCoord σ (fun q ↦ γInv q ν α) (p τ) *
            gaugeVarMom γ f (x τ) (p τ) σ) * x τ α) -
    (∑ ν : Fin n, ∑ α : Fin n,
        deriv (fun t ↦ p t ν) τ * γInv (p τ) ν α * gaugeVarPos C f (x τ) α) =
    deriv (fun t ↦ f (x t) - ∑ β : Fin n, x t β * partialCoord β f (x t)) τ := by
  rw [liePoissonLagrangian_gauge_variation C hf hx hp hγ hγInv hleft hright]
  have hzero :
      (∑ ν : Fin n, ∑ α : Fin n, ∑ μ : Fin n, ∑ β : Fin n,
        deriv (fun t ↦ p t ν) τ * γ (p τ) β α * x τ μ * partialCoord β f (x τ) *
          (partialCoord ν (fun q ↦ γInv q α μ) (p τ) -
           partialCoord α (fun q ↦ γInv q ν μ) (p τ) +
           ∑ ξ : Fin n, ∑ ε : Fin n, γInv (p τ) ν ξ * γInv (p τ) α ε * C.c ξ ε μ)) = 0 :=
    Finset.sum_eq_zero fun ν _ ↦ Finset.sum_eq_zero fun α _ ↦
      Finset.sum_eq_zero fun μ _ ↦ Finset.sum_eq_zero fun β _ ↦ by
        rw [maurerCartan_of_firstMasterEq hmaster hγ hγInv hleft hright ν α μ, mul_zero]
  rw [hzero, add_zero]

/-- Interval-integral gauge invariance of the first-order action (Eq. (2.25), line 764):
the integral of the gauge variation of the Lagrangian over `[a, b]` reduces to the boundary
difference `[f(x(τ)) - ∑_β x^β(τ) ∂_β f(x(τ))]_a^b`, which vanishes whenever the boundary
values coincide. -/
theorem liePoissonAction_gauge_invariant {n : ℕ}
    {C : LieStructureConstants n}
    {γ γInv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {f : (Fin n → ℝ) → ℝ} {x p : ℝ → Fin n → ℝ} {a b : ℝ}
    (hmaster : SatisfiesFirstMasterEq C γ)
    (hf : ContDiff ℝ 2 f)
    (hx : Differentiable ℝ x)
    (hp : Differentiable ℝ p)
    (hγ : ∀ q α β, DifferentiableAt ℝ (fun r ↦ γ r α β) q)
    (hγInv : ∀ q α β, DifferentiableAt ℝ (fun r ↦ γInv r α β) q)
    (hleft : ∀ q, γInv q * γ q = 1) (hright : ∀ q, γ q * γInv q = 1)
    (hint : IntervalIntegrable
      (fun τ ↦ deriv (fun t ↦ f (x t) - ∑ β : Fin n, x t β * partialCoord β f (x t)) τ)
      MeasureTheory.volume a b) :
    (∫ τ in a..b,
      (-(∑ ν : Fin n, ∑ α : Fin n,
          deriv (fun t ↦ gaugeVarMom γ f (x t) (p t) ν) τ * γInv (p τ) ν α * x τ α) -
       (∑ ν : Fin n, ∑ α : Fin n,
          deriv (fun t ↦ p t ν) τ *
            (∑ σ : Fin n, partialCoord σ (fun q ↦ γInv q ν α) (p τ) *
              gaugeVarMom γ f (x τ) (p τ) σ) * x τ α) -
       (∑ ν : Fin n, ∑ α : Fin n,
          deriv (fun t ↦ p t ν) τ * γInv (p τ) ν α * gaugeVarPos C f (x τ) α))) =
    (f (x b) - ∑ β : Fin n, x b β * partialCoord β f (x b)) -
    (f (x a) - ∑ β : Fin n, x a β * partialCoord β f (x a)) := by
  have hcongr :
      (∫ τ in a..b,
        (-(∑ ν : Fin n, ∑ α : Fin n,
            deriv (fun t ↦ gaugeVarMom γ f (x t) (p t) ν) τ * γInv (p τ) ν α * x τ α) -
         (∑ ν : Fin n, ∑ α : Fin n,
            deriv (fun t ↦ p t ν) τ *
              (∑ σ : Fin n, partialCoord σ (fun q ↦ γInv q ν α) (p τ) *
                gaugeVarMom γ f (x τ) (p τ) σ) * x τ α) -
         (∑ ν : Fin n, ∑ α : Fin n,
            deriv (fun t ↦ p t ν) τ * γInv (p τ) ν α * gaugeVarPos C f (x τ) α))) =
      ∫ τ in a..b,
        deriv (fun t ↦ f (x t) - ∑ β : Fin n, x t β * partialCoord β f (x t)) τ :=
    intervalIntegral.integral_congr fun τ _ ↦
      liePoissonLagrangian_gauge_variation_of_firstMasterEq hmaster
        hf.contDiffAt (hx τ) (hp τ) (hγ (p τ)) (hγInv (p τ)) hleft hright
  rw [hcongr]
  have hdiff_pot :
      Differentiable ℝ (fun t ↦ f (x t) - ∑ β : Fin n, x t β * partialCoord β f (x t)) := fun τ ↦
    ((hf.differentiable (by norm_num) (x τ)).comp τ (hx τ)).sub
      (DifferentiableAt.fun_sum fun β _ ↦ ((differentiableAt_pi.mp (hx τ)) β).mul
        ((partialCoord_differentiableAt hf.contDiffAt β).comp τ (hx τ)))
  exact intervalIntegral.integral_deriv_eq_sub (fun τ _ ↦ hdiff_pot τ) hint

end Papers.arxiv_2412_10247
