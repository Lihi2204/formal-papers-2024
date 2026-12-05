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

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2412_10247.MinkowskiPoisson
public import Papers.arxiv_2412_10247.GaugeInvariantMechanics

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lie-Poisson Gauge-Invariant Field Strength and Coordinates

Formalization of Sections 2a, 2b, and 2d of `arXiv:2412.10247v1` (`MQ_01d++.tex`):

- The deformed field-strength tensor `F_{μν}`, its Poisson gauge covariance
  `δ_f F_{μν} = {F_{μν}, f}` under the first and second master equations, and its gauge
  invariance along particle worldlines `δ_f(F_{μν}(x(τ))) = 0`.
- The universal form factor `G(s) = s / 2 + (s / 2) coth(s / 2)` and its functional identities.
- Gauge-invariant coordinates `ξ^μ(x, A(x)) = Δ^μ_ν(A(x)) x^ν`, the PDE satisfied by `Δ = ρ̄ γ̄`,
  and the universal matrix exponential formula `ξ^μ(x, A(x)) = [exp(-Â(x))]^μ_ν x^ν`.

## Main declarations

- `Papers.arxiv_2412_10247.deformedFieldStrength`
- `Papers.arxiv_2412_10247.deformedFieldStrength_antisymm`
- `Papers.arxiv_2412_10247.gaugeVarFieldStrength`
- `Papers.arxiv_2412_10247.deformedFieldStrength_gauge_covariant`
- `Papers.arxiv_2412_10247.deformedFieldStrength_gauge_invariant_along_worldline`
- `Papers.arxiv_2412_10247.universalFormFactor`
- `Papers.arxiv_2412_10247.gaugeInvCoord`
- `Papers.arxiv_2412_10247.SatisfiesCoordGaugePDE`
- `Papers.arxiv_2412_10247.coordTransformOfInv`
- `Papers.arxiv_2412_10247.coordTransformOfInv_satisfiesCoordGaugePDE`
- `Papers.arxiv_2412_10247.gaugeInvCoord_invariant`
- `Papers.arxiv_2412_10247.universalCoordTransform`
- `Papers.arxiv_2412_10247.universalGaugeInvCoord`

## Source correspondence

- `MQ_01d++.tex`:
  - Eqs. `\eqref{firsuniv}`–`\eqref{picondi}` (lines 624–662): universal form factor `G(s)`,
    deformed field strength `F_{μν}`, Poisson gauge covariance `δ_f F_{μν} = {F_{μν}, f}`, and
    worldline invariance `δ_f(F_{μν}(x(τ))) = 0`.
  - Eqs. `\eqref{invcoord}`–(2.40) (lines 830–861): gauge-invariant coordinates `ξ^μ`, PDE for
    `Δ`, solution `Δ = ρ̄ γ̄`, and universal exponential formula `exp(-Â(x)) x`.

## Formalization Notes

- In `MQ_01d++.tex` (`arXiv:2412.10247v1`, Eq. (2.35), line 839),
  the first term of the PDE for `Δ^μ_ν` is printed with a `+` sign (`+ C^{αβ}_ν Δ^μ_α`);
  compatibility with Eq. `\eqref{invcoord}` (`δ_f ξ^μ = 0`) and Eq. `\eqref{DeltaSol}`
  (`Δ = ρ̄ γ̄`) requires `- C^{αβ}_ν Δ^μ_α + γ^β_α ∂^α_p Δ^μ_ν = 0`, formalized in
  `SatisfiesCoordGaugePDE`.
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

private lemma partialCoord_comp {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    {A : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ} (α : Fin n)
    (hg : DifferentiableAt ℝ g (A x)) (hA : DifferentiableAt ℝ A x) :
    partialCoord α (fun y ↦ g (A y)) x =
      ∑ σ : Fin n, partialCoord σ g (A x) * partialCoord α (fun y ↦ A y σ) x := by
  change partialCoord α (g ∘ A) x = _
  rw [partialCoord_def, fderiv_comp x hg hA, ContinuousLinearMap.comp_apply]
  have hv : fderiv ℝ A x (Pi.single α 1) =
      ∑ σ : Fin n, (fderiv ℝ A x (Pi.single α 1) σ) • Pi.single σ (1 : ℝ) := by
    ext τ; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, partialCoord_def]
  congr 1
  have hproj : (fun y : Fin n → ℝ ↦ A y σ) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) σ) ∘ A := rfl
  rw [partialCoord_def, hproj, fderiv_comp x (ContinuousLinearMap.differentiableAt _) hA]; simp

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
    rw [partialCoord_mul α (hd1.fun_mul (h1 p)) (h2 q), partialCoord_mul α hd1 (h1 p),
      partialCoord_smul α (C.c p q σ) (hid σ), partialCoord_proj]
    split_ifs with hσ <;> ring
  rw [hstep]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    LieStructureConstants.poissonBivector_def, Finset.sum_mul]

/-! ### 5. Deformed field-strength tensor and Poisson gauge covariance -/

/-- Uncontracted Lie-Poisson field-strength core
`γ^ξ_σ(A) ∂_ξ A_λ - γ^ξ_λ(A) ∂_ξ A_σ + {A_σ, A_λ}` before contraction with `ρ^σ_μ ρ^λ_ν`. -/
noncomputable def fieldStrengthCore {n : ℕ}
    (C : LieStructureConstants n)
    (γ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (A : (Fin n → ℝ) → Fin n → ℝ)
    (x : Fin n → ℝ) (σ lam : Fin n) : ℝ :=
  (∑ ξ : Fin n, γ (A x) ξ σ * partialCoord ξ (fun y ↦ A y lam) x) -
  (∑ ξ : Fin n, γ (A x) ξ lam * partialCoord ξ (fun y ↦ A y σ) x) +
  (∑ α : Fin n, ∑ β : Fin n,
    C.poissonBivector x α β *
      partialCoord α (fun y ↦ A y σ) x * partialCoord β (fun y ↦ A y lam) x)

/-- Deformed Lie-Poisson field-strength tensor `F_{μν}(x)` (Eq. (2.18), line 639):
`F_{μν} = ρ^σ_μ(A) ρ^λ_ν(A) (γ^ξ_σ(A) ∂_ξ A_λ - γ^ξ_λ(A) ∂_ξ A_σ + {A_σ, A_λ})`. -/
noncomputable def deformedFieldStrength {n : ℕ}
    (C : LieStructureConstants n)
    (γ ρ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (A : (Fin n → ℝ) → Fin n → ℝ)
    (x : Fin n → ℝ) (μ ν : Fin n) : ℝ :=
  ∑ σ : Fin n, ∑ lam : Fin n,
    ρ (A x) σ μ * ρ (A x) lam ν * fieldStrengthCore C γ A x σ lam

/-- Skew-symmetry `F_{μν}(x) = -F_{νμ}(x)` of the deformed field strength. -/
theorem deformedFieldStrength_antisymm {n : ℕ}
    (C : LieStructureConstants n)
    (γ ρ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (A : (Fin n → ℝ) → Fin n → ℝ)
    (x : Fin n → ℝ) (μ ν : Fin n) :
    deformedFieldStrength C γ ρ A x μ ν = -deformedFieldStrength C γ ρ A x ν μ := by
  have hcore : ∀ σ lam : Fin n,
      fieldStrengthCore C γ A x σ lam = -fieldStrengthCore C γ A x lam σ := fun σ lam ↦ by
    dsimp only [fieldStrengthCore]
    have hbiv :
        (∑ α : Fin n, ∑ β : Fin n,
          C.poissonBivector x α β *
            partialCoord α (fun y ↦ A y σ) x * partialCoord β (fun y ↦ A y lam) x) =
        -(∑ α : Fin n, ∑ β : Fin n,
          C.poissonBivector x α β *
            partialCoord α (fun y ↦ A y lam) x * partialCoord β (fun y ↦ A y σ) x) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun β _ ↦ by rw [C.poissonBivector_antisymm x β α]; ring
    rw [hbiv]; ring
  dsimp only [deformedFieldStrength]
  calc
    (∑ σ : Fin n, ∑ lam : Fin n,
        ρ (A x) σ μ * ρ (A x) lam ν * fieldStrengthCore C γ A x σ lam) =
      ∑ σ : Fin n, ∑ lam : Fin n,
        ρ (A x) σ μ * ρ (A x) lam ν * (-fieldStrengthCore C γ A x lam σ) :=
      Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun lam _ ↦ by rw [hcore σ lam]
    _ = -(∑ σ : Fin n, ∑ lam : Fin n,
        ρ (A x) σ ν * ρ (A x) lam μ * fieldStrengthCore C γ A x σ lam) := by
      simp only [← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun lam _ ↦ by ring

/-- Infinitesimal gauge variation of `fieldStrengthCore` induced by `δ_f A`. -/
noncomputable def fieldStrengthCoreVar {n : ℕ}
    (C : LieStructureConstants n)
    (γ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (A : (Fin n → ℝ) → Fin n → ℝ) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (σ lam : Fin n) : ℝ :=
  (∑ ξ : Fin n,
    ((∑ τ : Fin n, partialCoord τ (fun q ↦ γ q ξ σ) (A x) * gaugeVarField C γ A f x τ) *
        partialCoord ξ (fun y ↦ A y lam) x +
     γ (A x) ξ σ * partialCoord ξ (fun y ↦ gaugeVarField C γ A f y lam) x)) -
  (∑ ξ : Fin n,
    ((∑ τ : Fin n, partialCoord τ (fun q ↦ γ q ξ lam) (A x) * gaugeVarField C γ A f x τ) *
        partialCoord ξ (fun y ↦ A y σ) x +
     γ (A x) ξ lam * partialCoord ξ (fun y ↦ gaugeVarField C γ A f y σ) x)) +
  (∑ α : Fin n, ∑ β : Fin n,
    C.poissonBivector x α β *
      (partialCoord α (fun y ↦ gaugeVarField C γ A f y σ) x * partialCoord β (fun y ↦ A y lam) x +
       partialCoord α (fun y ↦ A y σ) x * partialCoord β (fun y ↦ gaugeVarField C γ A f y lam) x))

/-- Infinitesimal gauge variation `δ_f F_{μν}(x)` induced by
`δ_f A_α(x) = gaugeVarField C γ A f x α` and
`δ_f (∂_ξ A_α(x)) = ∂_ξ (gaugeVarField C γ A f · α)(x)`. -/
noncomputable def gaugeVarFieldStrength {n : ℕ}
    (C : LieStructureConstants n)
    (γ ρ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (A : (Fin n → ℝ) → Fin n → ℝ) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (μ ν : Fin n) : ℝ :=
  ∑ σ : Fin n, ∑ lam : Fin n,
    ((∑ τ : Fin n, partialCoord τ (fun q ↦ ρ q σ μ) (A x) * gaugeVarField C γ A f x τ) *
        ρ (A x) lam ν * fieldStrengthCore C γ A x σ lam +
     ρ (A x) σ μ *
        (∑ τ : Fin n, partialCoord τ (fun q ↦ ρ q lam ν) (A x) * gaugeVarField C γ A f x τ) *
        fieldStrengthCore C γ A x σ lam +
     ρ (A x) σ μ * ρ (A x) lam ν * fieldStrengthCoreVar C γ A f x σ lam)

private lemma poissonBivector_jacobi {n : ℕ} (C : LieStructureConstants n)
    {u v f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (hf : ContDiffAt ℝ 2 f x) :
    (∑ α : Fin n, ∑ β : Fin n,
      C.poissonBivector x α β *
        partialCoord α (fun y ↦ ∑ p : Fin n, ∑ q : Fin n,
          C.poissonBivector y p q * partialCoord p u y * partialCoord q f y) x *
        partialCoord β v x) +
    (∑ α : Fin n, ∑ β : Fin n,
      C.poissonBivector x α β *
        partialCoord α u x *
        partialCoord β (fun y ↦ ∑ p : Fin n, ∑ q : Fin n,
          C.poissonBivector y p q * partialCoord p v y * partialCoord q f y) x) =
    ∑ α : Fin n, ∑ β : Fin n,
      C.poissonBivector x α β *
        partialCoord α (fun y ↦ ∑ p : Fin n, ∑ q : Fin n,
          C.poissonBivector y p q * partialCoord p u y * partialCoord q v y) x *
        partialCoord β f x := by
  let du := fun i ↦ partialCoord i u x
  let dv := fun i ↦ partialCoord i v x
  let df := fun i ↦ partialCoord i f x
  let d2u := fun i j ↦ partialCoord i (partialCoord j u) x
  let d2v := fun i j ↦ partialCoord i (partialCoord j v) x
  let d2f := fun i j ↦ partialCoord i (partialCoord j f) x
  let Θ := C.poissonBivector x
  simp_rw [partialCoord_bivector_pair C hu hf, partialCoord_bivector_pair C hv hf,
    partialCoord_bivector_pair C hu hv]
  change (∑ α, ∑ β, Θ α β * ((∑ p, ∑ q, C.c p q α * du p * df q) +
      ∑ p, ∑ q, Θ p q * (d2u α p * df q + du p * d2f α q)) * dv β) +
    (∑ α, ∑ β, Θ α β * du α * ((∑ p, ∑ q, C.c p q β * dv p * df q) +
      ∑ p, ∑ q, Θ p q * (d2v β p * df q + dv p * d2f β q))) =
    ∑ α, ∑ β, Θ α β * ((∑ p, ∑ q, C.c p q α * du p * dv q) +
      ∑ p, ∑ q, Θ p q * (d2u α p * dv q + du p * d2v α q)) * df β
  have hj_part :
      (∑ α, ∑ β, Θ α β * (∑ p, ∑ q, C.c p q α * du p * df q) * dv β) +
      (∑ α, ∑ β, Θ α β * du α * (∑ p, ∑ q, C.c p q β * dv p * df q)) -
      (∑ α, ∑ β, Θ α β * (∑ p, ∑ q, C.c p q α * du p * dv q) * df β) = 0 := by
    have hΘ : ∀ a b, Θ a b = ∑ σ : Fin n, C.c a b σ * x σ := fun a b ↦
      LieStructureConstants.poissonBivector_def C x a b
    simp only [hΘ, Finset.sum_mul, Finset.mul_sum]
    have hp1 : (∑ α, ∑ β, ∑ p, ∑ q, ∑ σ, C.c α β σ * x σ * (C.c p q α * du p * df q) * dv β) =
        ∑ p, ∑ q, ∑ β, ∑ σ, ∑ α, C.c p q α * C.c α β σ * x σ * du p * dv β * df q :=
      sum5_equiv ⟨fun z ↦ (z.2.2.1, z.2.2.2.1, z.2.1, z.2.2.2.2, z.1),
        fun z ↦ (z.2.2.2.2, z.2.2.1, z.1, z.2.1, z.2.2.2.1),
        fun ⟨_, _, _, _, _⟩ ↦ rfl, fun ⟨_, _, _, _, _⟩ ↦ rfl⟩ _ _ fun _ _ _ _ _ ↦ by dsimp; ring
    have hp2 : (∑ α, ∑ β, ∑ p, ∑ q, ∑ σ, C.c α β σ * x σ * du α * (C.c p q β * dv p * df q)) =
        ∑ p, ∑ q, ∑ β, ∑ σ, ∑ α, C.c q β α * C.c α p σ * x σ * du p * dv β * df q :=
      sum5_equiv ⟨fun z ↦ (z.1, z.2.2.2.1, z.2.2.1, z.2.2.2.2, z.2.1),
        fun z ↦ (z.1, z.2.2.2.2, z.2.2.1, z.2.1, z.2.2.2.1),
        fun ⟨_, _, _, _, _⟩ ↦ rfl, fun ⟨_, _, _, _, _⟩ ↦ rfl⟩ _ _ fun p β α q σ ↦ by
        dsimp; rw [C.antisymm p β σ, C.antisymm α q β]; ring
    have hp3 : (∑ α, ∑ β, ∑ p, ∑ q, ∑ σ, C.c α β σ * x σ * (C.c p q α * du p * dv q) * df β) =
        ∑ p, ∑ q, ∑ β, ∑ σ, ∑ α, -(C.c β p α * C.c α q σ * x σ * du p * dv β * df q) :=
      sum5_equiv ⟨fun z ↦ (z.2.2.1, z.2.1, z.2.2.2.1, z.2.2.2.2, z.1),
        fun z ↦ (z.2.2.2.2, z.2.1, z.1, z.2.2.1, z.2.2.2.1),
        fun ⟨_, _, _, _, _⟩ ↦ rfl, fun ⟨_, _, _, _, _⟩ ↦ rfl⟩ _ _ fun α q p β σ ↦ by
        dsimp; rw [C.antisymm p β α]; ring
    rw [hp1, hp2, hp3]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦
      Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun σ _ ↦ ?_
    have hj := C.jacobi p q β σ
    have hfac :
        (∑ α, (C.c p q α * C.c α β σ * x σ * du p * dv β * df q +
          C.c q β α * C.c α p σ * x σ * du p * dv β * df q -
          -(C.c β p α * C.c α q σ * x σ * du p * dv β * df q))) =
        (∑ α, (C.c p q α * C.c α β σ + C.c q β α * C.c α p σ + C.c β p α * C.c α q σ)) *
          (x σ * du p * dv β * df q) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ ↦ by ring
    rw [hfac, hj, zero_mul]
  have hsnd_part :
      (∑ α, ∑ β, Θ α β * (∑ p, ∑ q, Θ p q * (d2u α p * df q + du p * d2f α q)) * dv β) +
      (∑ α, ∑ β, Θ α β * du α * (∑ p, ∑ q, Θ p q * (d2v β p * df q + dv p * d2f β q))) -
      (∑ α, ∑ β, Θ α β * (∑ p, ∑ q, Θ p q * (d2u α p * dv q + du p * d2v α q)) * df β) = 0 := by
    simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    have hc1 : (∑ α, ∑ β, ∑ p, ∑ q, Θ α β * (Θ p q * (d2u α p * df q)) * dv β) =
        ∑ α, ∑ β, ∑ p, ∑ q, Θ α β * (Θ p q * (d2u α p * dv q)) * df β :=
      sum4_equiv ⟨fun z ↦ (z.2.2.1, z.2.2.2, z.1, z.2.1),
        fun z ↦ (z.2.2.1, z.2.2.2, z.1, z.2.1),
        fun ⟨_, _, _, _⟩ ↦ rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩ _ _ fun α β p q ↦ by
        dsimp [d2u]; rw [partialCoord_symm hu α p]; ring
    have hc2 : (∑ α, ∑ β, ∑ p, ∑ q, Θ α β * du α * (Θ p q * (d2v β p * df q))) =
        ∑ α, ∑ β, ∑ p, ∑ q, Θ α β * (Θ p q * (du p * d2v α q)) * df β :=
      sum4_equiv ⟨fun z ↦ (z.2.2.1, z.2.2.2, z.1, z.2.1),
        fun z ↦ (z.2.2.1, z.2.2.2, z.1, z.2.1),
        fun ⟨_, _, _, _⟩ ↦ rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩ _ _ fun α β p q ↦ by
        dsimp [d2v]; rw [partialCoord_symm hv β p]; ring
    have hc3 : (∑ α, ∑ β, ∑ p, ∑ q, Θ α β * (Θ p q * (du p * d2f α q)) * dv β) =
        -(∑ α, ∑ β, ∑ p, ∑ q, Θ α β * du α * (Θ p q * (dv p * d2f β q))) := by
      simp only [← Finset.sum_neg_distrib]
      exact sum4_equiv ⟨fun z ↦ (z.2.2.1, z.2.2.2, z.2.1, z.1),
        fun z ↦ (z.2.2.2, z.2.2.1, z.1, z.2.1),
        fun ⟨_, _, _, _⟩ ↦ rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩ _ _ fun α β p q ↦ by
        dsimp [Θ, d2f]; rw [C.poissonBivector_antisymm x β α, partialCoord_symm hf α q]; ring
    rw [hc1, hc2, hc3]; ring
  simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
    Finset.mul_sum] at hj_part hsnd_part ⊢
  linarith

private lemma fieldStrengthCore_deriv {n : ℕ}
    (C : LieStructureConstants n)
    {γ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {A : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hγ : ∀ α β, ContDiffAt ℝ 1 (fun q ↦ γ q α β) (A x))
    (hA : ∀ α, ContDiffAt ℝ 2 (fun y ↦ A y α) x)
    (α σ lam : Fin n) :
    partialCoord α (fun y ↦ fieldStrengthCore C γ A y σ lam) x =
      (∑ ξ : Fin n,
        ((∑ τ : Fin n, partialCoord τ (fun q ↦ γ q ξ σ) (A x) *
            partialCoord α (fun y ↦ A y τ) x) * partialCoord ξ (fun y ↦ A y lam) x +
         γ (A x) ξ σ * partialCoord α (partialCoord ξ (fun y ↦ A y lam)) x)) -
      (∑ ξ : Fin n,
        ((∑ τ : Fin n, partialCoord τ (fun q ↦ γ q ξ lam) (A x) *
            partialCoord α (fun y ↦ A y τ) x) * partialCoord ξ (fun y ↦ A y σ) x +
         γ (A x) ξ lam * partialCoord α (partialCoord ξ (fun y ↦ A y σ)) x)) +
      partialCoord α (fun y ↦ ∑ p : Fin n, ∑ q : Fin n,
        C.poissonBivector y p q *
          partialCoord p (fun z ↦ A z σ) y * partialCoord q (fun z ↦ A z lam) y) x := by
  have hid : ∀ τ : Fin n, DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ y τ) x := fun τ ↦
    (differentiableAt_pi.mp differentiableAt_id) τ
  have hAdiff : DifferentiableAt ℝ A x := differentiableAt_pi.mpr fun τ ↦
    (hA τ).differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hpdA : ∀ i j : Fin n, DifferentiableAt ℝ (partialCoord i (fun y ↦ A y j)) x := fun i j ↦
    partialCoord_differentiableAt (hA j) i
  have hγ_diff : ∀ i j, DifferentiableAt ℝ (fun q ↦ γ q i j) (A x) := fun i j ↦
    (hγ i j).differentiableAt one_ne_zero
  have hd1 : DifferentiableAt ℝ
      (fun y ↦ ∑ ξ : Fin n, γ (A y) ξ σ * partialCoord ξ (fun z ↦ A z lam) y) x :=
    DifferentiableAt.fun_sum fun ξ _ ↦ ((hγ_diff ξ σ).comp x hAdiff).mul (hpdA ξ lam)
  have hd2 : DifferentiableAt ℝ
      (fun y ↦ ∑ ξ : Fin n, γ (A y) ξ lam * partialCoord ξ (fun z ↦ A z σ) y) x :=
    DifferentiableAt.fun_sum fun ξ _ ↦ ((hγ_diff ξ lam).comp x hAdiff).mul (hpdA ξ σ)
  have hd3 : DifferentiableAt ℝ
      (fun y ↦ ∑ p : Fin n, ∑ q : Fin n,
        C.poissonBivector y p q *
          partialCoord p (fun z ↦ A z σ) y * partialCoord q (fun z ↦ A z lam) y) x :=
    DifferentiableAt.fun_sum fun p _ ↦ DifferentiableAt.fun_sum fun q _ ↦
      ((DifferentiableAt.fun_sum fun η _ ↦
        (differentiableAt_const _).mul (hid η)).mul (hpdA p σ)).mul (hpdA q lam)
  change partialCoord α
    (fun y ↦ ((∑ ξ, γ (A y) ξ σ * partialCoord ξ (fun z ↦ A z lam) y) -
      (∑ ξ, γ (A y) ξ lam * partialCoord ξ (fun z ↦ A z σ) y)) +
     (∑ p, ∑ q, C.poissonBivector y p q *
       partialCoord p (fun z ↦ A z σ) y * partialCoord q (fun z ↦ A z lam) y)) x = _
  rw [partialCoord_add α (hd1.fun_sub hd2) hd3, partialCoord_sub α hd1 hd2,
    partialCoord_fun_sum Finset.univ
      (fun ξ y ↦ γ (A y) ξ σ * partialCoord ξ (fun z ↦ A z lam) y) α x fun ξ _ ↦
      ((hγ_diff ξ σ).comp x hAdiff).mul (hpdA ξ lam),
    partialCoord_fun_sum Finset.univ
      (fun ξ y ↦ γ (A y) ξ lam * partialCoord ξ (fun z ↦ A z σ) y) α x fun ξ _ ↦
      ((hγ_diff ξ lam).comp x hAdiff).mul (hpdA ξ σ)]
  have ht1 : ∀ ξ : Fin n,
      partialCoord α (fun y ↦ γ (A y) ξ σ * partialCoord ξ (fun z ↦ A z lam) y) x =
        (∑ τ : Fin n, partialCoord τ (fun q ↦ γ q ξ σ) (A x) *
          partialCoord α (fun y ↦ A y τ) x) * partialCoord ξ (fun y ↦ A y lam) x +
        γ (A x) ξ σ * partialCoord α (partialCoord ξ (fun y ↦ A y lam)) x := fun ξ ↦ by
    have hgσ : DifferentiableAt ℝ (fun y ↦ γ (A y) ξ σ) x := (hγ_diff ξ σ).comp x hAdiff
    rw [partialCoord_mul α hgσ (hpdA ξ lam),
      partialCoord_comp (g := fun q ↦ γ q ξ σ) α (hγ_diff ξ σ) hAdiff]
  have ht2 : ∀ ξ : Fin n,
      partialCoord α (fun y ↦ γ (A y) ξ lam * partialCoord ξ (fun z ↦ A z σ) y) x =
        (∑ τ : Fin n, partialCoord τ (fun q ↦ γ q ξ lam) (A x) *
          partialCoord α (fun y ↦ A y τ) x) * partialCoord ξ (fun y ↦ A y σ) x +
        γ (A x) ξ lam * partialCoord α (partialCoord ξ (fun y ↦ A y σ)) x := fun ξ ↦ by
    have hglam : DifferentiableAt ℝ (fun y ↦ γ (A y) ξ lam) x := (hγ_diff ξ lam).comp x hAdiff
    rw [partialCoord_mul α hglam (hpdA ξ σ),
      partialCoord_comp (g := fun q ↦ γ q ξ lam) α (hγ_diff ξ lam) hAdiff]
  simp only [ht1, ht2]

private lemma fieldStrength_hom_var_zero {n : ℕ}
    {C : LieStructureConstants n}
    {γ ρ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {A : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hfirst : SatisfiesFirstMasterEq C γ)
    (hsecond : SatisfiesSecondMasterEq γ ρ)
    (μ ν β : Fin n) :
    (∑ σ : Fin n, ∑ lam : Fin n,
      ((∑ τ : Fin n, partialCoord τ (fun q ↦ ρ q σ μ) (A x) * γ (A x) β τ) *
          ρ (A x) lam ν * fieldStrengthCore C γ A x σ lam +
       ρ (A x) σ μ *
          (∑ τ : Fin n, partialCoord τ (fun q ↦ ρ q lam ν) (A x) * γ (A x) β τ) *
          fieldStrengthCore C γ A x σ lam +
       ρ (A x) σ μ * ρ (A x) lam ν *
         ((∑ ξ : Fin n,
            ((∑ τ : Fin n, partialCoord τ (fun q ↦ γ q ξ σ) (A x) * γ (A x) β τ) *
                partialCoord ξ (fun y ↦ A y lam) x +
             γ (A x) ξ σ *
               ((∑ η : Fin n, partialCoord η (fun q ↦ γ q β lam) (A x) *
                   partialCoord ξ (fun y ↦ A y η) x) +
                ∑ α : Fin n, C.c α β ξ * partialCoord α (fun y ↦ A y lam) x))) -
          (∑ ξ : Fin n,
            ((∑ τ : Fin n, partialCoord τ (fun q ↦ γ q ξ lam) (A x) * γ (A x) β τ) *
                partialCoord ξ (fun y ↦ A y σ) x +
             γ (A x) ξ lam *
               ((∑ η : Fin n, partialCoord η (fun q ↦ γ q β σ) (A x) *
                   partialCoord ξ (fun y ↦ A y η) x) +
                ∑ α : Fin n, C.c α β ξ * partialCoord α (fun y ↦ A y σ) x))) +
          (∑ p : Fin n, ∑ q : Fin n,
            C.poissonBivector x p q *
              ((∑ τ : Fin n, partialCoord τ (fun q ↦ γ q β σ) (A x) *
                  partialCoord p (fun y ↦ A y τ) x) * partialCoord q (fun y ↦ A y lam) x +
               partialCoord p (fun y ↦ A y σ) x *
                 (∑ τ : Fin n, partialCoord τ (fun q ↦ γ q β lam) (A x) *
                   partialCoord q (fun y ↦ A y τ) x)))))) = 0 := by
  let g := γ (A x)
  let r := ρ (A x)
  let dρ := fun τ i j ↦ partialCoord τ (fun q ↦ ρ q i j) (A x)
  let dγ := fun τ i j ↦ partialCoord τ (fun q ↦ γ q i j) (A x)
  let dA := fun i j ↦ partialCoord i (fun y ↦ A y j) x
  let K := fieldStrengthCore C γ A x
  let Θ := C.poissonBivector x
  change (∑ σ, ∑ lam,
    ((∑ τ, dρ τ σ μ * g β τ) * r lam ν * K σ lam +
     r σ μ * (∑ τ, dρ τ lam ν * g β τ) * K σ lam +
     r σ μ * r lam ν *
       ((∑ ξ, ((∑ τ, dγ τ ξ σ * g β τ) * dA ξ lam +
          g ξ σ * ((∑ η, dγ η β lam * dA ξ η) + ∑ α, C.c α β ξ * dA α lam))) -
        (∑ ξ, ((∑ τ, dγ τ ξ lam * g β τ) * dA ξ σ +
          g ξ lam * ((∑ η, dγ η β σ * dA ξ η) + ∑ α, C.c α β ξ * dA α σ))) +
        (∑ p, ∑ q, Θ p q *
          ((∑ τ, dγ τ β σ * dA p τ) * dA q lam + dA p σ * (∑ τ, dγ τ β lam * dA q τ)))))) = 0
  have hsm1 :
      (∑ σ, ∑ lam, (∑ τ, dρ τ σ μ * g β τ) * r lam ν * K σ lam) =
      -(∑ σ, ∑ lam, ∑ τ, r σ μ * r lam ν * dγ τ β σ * K τ lam) := by
    have hsec : ∀ σ, (∑ τ, dρ τ σ μ * g β τ) = -(∑ τ, r τ μ * dγ σ β τ) := fun σ ↦ by
      have hs := hsecond (A x) β σ μ
      have hc : (∑ τ, dρ τ σ μ * g β τ) = ∑ τ, g β τ * dρ τ σ μ :=
        Finset.sum_congr rfl fun τ _ ↦ mul_comm _ _
      linarith
    simp_rw [hsec]
    simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
    congr 1
    exact sum3_equiv ⟨fun z ↦ (z.2.2, z.2.1, z.1), fun z ↦ (z.2.2, z.2.1, z.1),
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩ _ _ fun _ _ _ ↦ by dsimp; ring
  have hsm2 :
      (∑ σ, ∑ lam, r σ μ * (∑ τ, dρ τ lam ν * g β τ) * K σ lam) =
      -(∑ σ, ∑ lam, ∑ τ, r σ μ * r lam ν * dγ τ β lam * K σ τ) := by
    have hsec : ∀ lam, (∑ τ, dρ τ lam ν * g β τ) = -(∑ τ, r τ ν * dγ lam β τ) := fun lam ↦ by
      have hs := hsecond (A x) β lam ν
      have hc : (∑ τ, dρ τ lam ν * g β τ) = ∑ τ, g β τ * dρ τ lam ν :=
        Finset.sum_congr rfl fun τ _ ↦ mul_comm _ _
      linarith
    simp_rw [hsec]
    simp only [mul_neg, neg_mul, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr rfl fun τ _ ↦ by ring
  simp only [Finset.sum_add_distrib]
  rw [hsm1, hsm2, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun lam _ ↦ ?_
  have hf_id : ∀ (idx ξ : Fin n),
      (∑ τ, dγ τ ξ idx * g β τ) - (∑ τ, dγ τ β idx * g ξ τ) - (∑ τ, g τ idx * C.c β ξ τ) = 0 := by
    intro idx ξ
    have hm : (∑ τ, (g β τ * dγ τ ξ idx - g ξ τ * dγ τ β idx)) - (∑ τ, g τ idx * C.c β ξ τ) = 0 :=
      hfirst (A x) β ξ idx
    rw [Finset.sum_sub_distrib] at hm
    have h1 : (∑ τ, dγ τ ξ idx * g β τ) = ∑ τ, g β τ * dγ τ ξ idx :=
      Finset.sum_congr rfl fun τ _ ↦ mul_comm _ _
    have h2 : (∑ τ, dγ τ β idx * g ξ τ) = ∑ τ, g ξ τ * dγ τ β idx :=
      Finset.sum_congr rfl fun τ _ ↦ mul_comm _ _
    linarith
  have hc_rew : ∀ (idx other : Fin n),
      (∑ ξ, g ξ idx * ∑ α, C.c α β ξ * dA α other) =
      -(∑ ξ, (∑ τ, g τ idx * C.c β ξ τ) * dA ξ other) := fun idx other ↦ by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun τ _ ↦ by rw [C.antisymm ξ β τ]; ring
  have hswap1 : ∀ (idx other : Fin n),
      (∑ τ, dγ τ β idx * ∑ ξ, g ξ other * dA ξ τ) =
      ∑ ξ, g ξ other * ∑ η, dγ η β idx * dA ξ η := fun idx other ↦ by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by ring
  have hswap2 : ∀ (idx other : Fin n),
      (∑ τ, dγ τ β idx * ∑ ξ, g ξ τ * dA ξ other) =
      ∑ ξ, (∑ τ, dγ τ β idx * g ξ τ) * dA ξ other := fun idx other ↦ by
    simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by ring
  have hpb1 :
      (∑ τ, dγ τ β σ * ∑ a, ∑ b, Θ a b * dA a τ * dA b lam) =
      ∑ p, ∑ q, Θ p q * (∑ τ, dγ τ β σ * dA p τ) * dA q lam := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact sum3_equiv ⟨fun z ↦ (z.2.1, z.2.2, z.1), fun z ↦ (z.2.2, z.1, z.2.1),
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩ _ _ fun _ _ _ ↦ by dsimp; ring
  have hpb2 :
      (∑ τ, dγ τ β lam * ∑ a, ∑ b, Θ a b * dA a σ * dA b τ) =
      ∑ p, ∑ q, Θ p q * dA p σ * (∑ τ, dγ τ β lam * dA q τ) := by
    simp only [Finset.mul_sum]
    exact sum3_equiv ⟨fun z ↦ (z.2.1, z.2.2, z.1), fun z ↦ (z.2.2, z.1, z.2.1),
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩ _ _ fun _ _ _ ↦ by dsimp; ring
  have hm_pair : ∀ (idx other : Fin n),
      (∑ ξ, (∑ τ, dγ τ ξ idx * g β τ) * dA ξ other) -
      (∑ ξ, (∑ τ, dγ τ β idx * g ξ τ) * dA ξ other) -
      (∑ ξ, (∑ τ, g τ idx * C.c β ξ τ) * dA ξ other) = 0 := fun idx other ↦ by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun ξ _ ↦ ?_
    have h0 := hf_id idx ξ
    calc
      _ = ((∑ τ, dγ τ ξ idx * g β τ) - (∑ τ, dγ τ β idx * g ξ τ) -
           (∑ τ, g τ idx * C.c β ξ τ)) * dA ξ other := by ring
      _ = 0 := by rw [h0, zero_mul]
  have hK_eq : ∀ u v : Fin n, K u v =
      (∑ ξ, g ξ u * dA ξ v) - (∑ ξ, g ξ v * dA ξ u) + (∑ a, ∑ b, Θ a b * dA a u * dA b v) :=
    fun _ _ ↦ rfl
  simp_rw [hK_eq]
  have hinner :
      (-(∑ τ, dγ τ β σ *
          ((∑ ξ, g ξ τ * dA ξ lam) - (∑ ξ, g ξ lam * dA ξ τ) +
           (∑ a, ∑ b, Θ a b * dA a τ * dA b lam))) +
       -(∑ τ, dγ τ β lam *
          ((∑ ξ, g ξ σ * dA ξ τ) - (∑ ξ, g ξ τ * dA ξ σ) +
           (∑ a, ∑ b, Θ a b * dA a σ * dA b τ))) +
       ((∑ ξ, ((∑ τ, dγ τ ξ σ * g β τ) * dA ξ lam +
           g ξ σ * ((∑ η, dγ η β lam * dA ξ η) + ∑ α, C.c α β ξ * dA α lam))) -
        (∑ ξ, ((∑ τ, dγ τ ξ lam * g β τ) * dA ξ σ +
           g ξ lam * ((∑ η, dγ η β σ * dA ξ η) + ∑ α, C.c α β ξ * dA α σ))) +
        (∑ p, ∑ q, Θ p q *
          ((∑ τ, dγ τ β σ * dA p τ) * dA q lam + dA p σ * (∑ τ, dγ τ β lam * dA q τ))))) = 0 := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hpb1, hpb2]
    simp only [mul_assoc, hswap1, hswap2, hc_rew]
    have hm_σ := hm_pair σ lam
    have hm_lam := hm_pair lam σ
    linarith
  have hmul_inner :
      r σ μ * r lam ν *
        (-(∑ τ, dγ τ β σ *
            ((∑ ξ, g ξ τ * dA ξ lam) - (∑ ξ, g ξ lam * dA ξ τ) +
             (∑ a, ∑ b, Θ a b * dA a τ * dA b lam))) +
         -(∑ τ, dγ τ β lam *
            ((∑ ξ, g ξ σ * dA ξ τ) - (∑ ξ, g ξ τ * dA ξ σ) +
             (∑ a, ∑ b, Θ a b * dA a σ * dA b τ))) +
         ((∑ ξ, ((∑ τ, dγ τ ξ σ * g β τ) * dA ξ lam +
             g ξ σ * ((∑ η, dγ η β lam * dA ξ η) + ∑ α, C.c α β ξ * dA α lam))) -
          (∑ ξ, ((∑ τ, dγ τ ξ lam * g β τ) * dA ξ σ +
             g ξ lam * ((∑ η, dγ η β σ * dA ξ η) + ∑ α, C.c α β ξ * dA α σ))) +
          (∑ p, ∑ q, Θ p q *
            ((∑ τ, dγ τ β σ * dA p τ) * dA q lam + dA p σ * (∑ τ, dγ τ β lam * dA q τ))))) = 0 := by
    rw [hinner, mul_zero]
  simp only [mul_add, mul_neg, mul_assoc, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul] at hmul_inner ⊢
  linarith

private lemma fieldStrength_gauge_covariant_expand {n : ℕ}
    (C : LieStructureConstants n)
    (γ ρ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (A : (Fin n → ℝ) → Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hγ : ∀ α β, ContDiffAt ℝ 1 (fun q ↦ γ q α β) (A x))
    (hA : ∀ α, ContDiffAt ℝ 2 (fun y ↦ A y α) x)
    (hf : ContDiffAt ℝ 2 f x)
    (μ ν : Fin n) :
    (∑ σ : Fin n, ∑ lam : Fin n,
      (((∑ τ : Fin n, partialCoord τ (fun q ↦ ρ q σ μ) (A x) * gaugeVarField C γ A f x τ) *
          ρ (A x) lam ν * fieldStrengthCore C γ A x σ lam +
        ρ (A x) σ μ *
          (∑ τ : Fin n, partialCoord τ (fun q ↦ ρ q lam ν) (A x) * gaugeVarField C γ A f x τ) *
          fieldStrengthCore C γ A x σ lam +
        ρ (A x) σ μ * ρ (A x) lam ν *
          ((∑ ξ : Fin n,
            ((∑ τ : Fin n, partialCoord τ (fun q ↦ γ q ξ σ) (A x) * gaugeVarField C γ A f x τ) *
                partialCoord ξ (fun y ↦ A y lam) x +
             γ (A x) ξ σ * partialCoord ξ (fun y ↦ gaugeVarField C γ A f y lam) x)) -
           (∑ ξ : Fin n,
            ((∑ τ : Fin n, partialCoord τ (fun q ↦ γ q ξ lam) (A x) * gaugeVarField C γ A f x τ) *
                partialCoord ξ (fun y ↦ A y σ) x +
             γ (A x) ξ lam * partialCoord ξ (fun y ↦ gaugeVarField C γ A f y σ) x)) +
           (∑ α : Fin n, ∑ β : Fin n,
            C.poissonBivector x α β *
              (partialCoord α (fun y ↦ gaugeVarField C γ A f y σ) x *
                partialCoord β (fun y ↦ A y lam) x +
               partialCoord α (fun y ↦ A y σ) x *
                partialCoord β (fun y ↦ gaugeVarField C γ A f y lam) x)))) -
       ∑ α : Fin n, ∑ β : Fin n, C.poissonBivector x α β *
         ((∑ τ : Fin n, partialCoord τ (fun q ↦ ρ q σ μ) (A x) *
            partialCoord α (fun y ↦ A y τ) x) * ρ (A x) lam ν * fieldStrengthCore C γ A x σ lam +
          ρ (A x) σ μ * (∑ τ : Fin n, partialCoord τ (fun q ↦ ρ q lam ν) (A x) *
            partialCoord α (fun y ↦ A y τ) x) * fieldStrengthCore C γ A x σ lam +
          ρ (A x) σ μ * ρ (A x) lam ν *
            ((∑ ξ : Fin n,
              ((∑ τ : Fin n, partialCoord τ (fun q ↦ γ q ξ σ) (A x) *
                  partialCoord α (fun y ↦ A y τ) x) * partialCoord ξ (fun y ↦ A y lam) x +
               γ (A x) ξ σ * partialCoord α (partialCoord ξ (fun y ↦ A y lam)) x)) -
             (∑ ξ : Fin n,
              ((∑ τ : Fin n, partialCoord τ (fun q ↦ γ q ξ lam) (A x) *
                  partialCoord α (fun y ↦ A y τ) x) * partialCoord ξ (fun y ↦ A y σ) x +
               γ (A x) ξ lam * partialCoord α (partialCoord ξ (fun y ↦ A y σ)) x)) +
             partialCoord α (fun y ↦ ∑ p : Fin n, ∑ q : Fin n, C.poissonBivector y p q *
               partialCoord p (fun z ↦ A z σ) y * partialCoord q (fun z ↦ A z lam) y) x)) *
         partialCoord β f x)) =
    ∑ β : Fin n,
      (∑ σ : Fin n, ∑ lam : Fin n,
        ((∑ τ : Fin n, partialCoord τ (fun q ↦ ρ q σ μ) (A x) * γ (A x) β τ) *
            ρ (A x) lam ν * fieldStrengthCore C γ A x σ lam +
         ρ (A x) σ μ *
            (∑ τ : Fin n, partialCoord τ (fun q ↦ ρ q lam ν) (A x) * γ (A x) β τ) *
            fieldStrengthCore C γ A x σ lam +
         ρ (A x) σ μ * ρ (A x) lam ν *
           ((∑ ξ : Fin n,
              ((∑ τ : Fin n, partialCoord τ (fun q ↦ γ q ξ σ) (A x) * γ (A x) β τ) *
                  partialCoord ξ (fun y ↦ A y lam) x +
               γ (A x) ξ σ *
                 ((∑ η : Fin n, partialCoord η (fun q ↦ γ q β lam) (A x) *
                     partialCoord ξ (fun y ↦ A y η) x) +
                  ∑ α : Fin n, C.c α β ξ * partialCoord α (fun y ↦ A y lam) x))) -
            (∑ ξ : Fin n,
              ((∑ τ : Fin n, partialCoord τ (fun q ↦ γ q ξ lam) (A x) * γ (A x) β τ) *
                  partialCoord ξ (fun y ↦ A y σ) x +
               γ (A x) ξ lam *
                 ((∑ η : Fin n, partialCoord η (fun q ↦ γ q β σ) (A x) *
                     partialCoord ξ (fun y ↦ A y η) x) +
                  ∑ α : Fin n, C.c α β ξ * partialCoord α (fun y ↦ A y σ) x))) +
            (∑ p : Fin n, ∑ q : Fin n,
              C.poissonBivector x p q *
                ((∑ τ : Fin n, partialCoord τ (fun q ↦ γ q β σ) (A x) *
                    partialCoord p (fun y ↦ A y τ) x) * partialCoord q (fun y ↦ A y lam) x +
                 partialCoord p (fun y ↦ A y σ) x *
                   (∑ τ : Fin n, partialCoord τ (fun q ↦ γ q β lam) (A x) *
                     partialCoord q (fun y ↦ A y τ) x)))))) *
      partialCoord β f x := by
  have hid : ∀ σ : Fin n, DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ y σ) x := fun σ ↦
    (differentiableAt_pi.mp differentiableAt_id) σ
  have hAdiff : DifferentiableAt ℝ A x := differentiableAt_pi.mpr fun α ↦
    (hA α).differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hpdf := partialCoord_differentiableAt hf
  have hpdA : ∀ α σ : Fin n, DifferentiableAt ℝ (partialCoord α (fun y ↦ A y σ)) x := fun α σ ↦
    partialCoord_differentiableAt (hA σ) α
  have hγ_diff : ∀ α β, DifferentiableAt ℝ (fun q ↦ γ q α β) (A x) := fun α β ↦
    (hγ α β).differentiableAt one_ne_zero
  let homA : (Fin n → ℝ) → Fin n → ℝ := fun y τ ↦ ∑ β, γ (A y) β τ * partialCoord β f y
  let pbA : (Fin n → ℝ) → Fin n → ℝ := fun y τ ↦
    ∑ α, ∑ β, C.poissonBivector y α β * partialCoord α (fun z ↦ A z τ) y * partialCoord β f y
  have hδA_split : ∀ ξ τ : Fin n,
      partialCoord ξ (fun y ↦ gaugeVarField C γ A f y τ) x =
        partialCoord ξ (fun y ↦ homA y τ) x + partialCoord ξ (fun y ↦ pbA y τ) x := fun ξ τ ↦ by
    have hfun : (fun y ↦ gaugeVarField C γ A f y τ) = fun y ↦ homA y τ + pbA y τ := by ext y; rfl
    rw [hfun]
    exact partialCoord_add (f := fun y ↦ homA y τ) (g := fun y ↦ pbA y τ) ξ
      (DifferentiableAt.fun_sum fun β _ ↦ ((hγ_diff β τ).comp x hAdiff).mul (hpdf β))
      (DifferentiableAt.fun_sum fun α _ ↦ DifferentiableAt.fun_sum fun β _ ↦
        ((DifferentiableAt.fun_sum fun η _ ↦
          (differentiableAt_const _).mul (hid η)).mul (hpdA α τ)).mul (hpdf β))
  have hhom_deriv : ∀ ξ τ : Fin n,
      partialCoord ξ (fun y ↦ homA y τ) x =
        ∑ β : Fin n,
          ((∑ η : Fin n, partialCoord η (fun q ↦ γ q β τ) (A x) *
              partialCoord ξ (fun y ↦ A y η) x) * partialCoord β f x +
           γ (A x) β τ * partialCoord ξ (partialCoord β f) x) := fun ξ τ ↦ by
    dsimp only [homA]
    rw [partialCoord_fun_sum Finset.univ
      (fun β y ↦ γ (A y) β τ * partialCoord β f y) ξ x fun β _ ↦
      ((hγ_diff β τ).comp x hAdiff).mul (hpdf β)]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hgβτ : DifferentiableAt ℝ (fun y ↦ γ (A y) β τ) x := (hγ_diff β τ).comp x hAdiff
    rw [partialCoord_mul ξ hgβτ (hpdf β),
      partialCoord_comp (g := fun q ↦ γ q β τ) ξ (hγ_diff β τ) hAdiff]
  have hpj_use : ∀ σ lam : Fin n,
      (∑ α, ∑ β, C.poissonBivector x α β *
        (partialCoord α (fun y ↦ pbA y σ) x * partialCoord β (fun y ↦ A y lam) x +
         partialCoord α (fun y ↦ A y σ) x * partialCoord β (fun y ↦ pbA y lam) x)) =
      ∑ α, ∑ β, C.poissonBivector x α β *
        partialCoord α (fun y ↦ ∑ p, ∑ q, C.poissonBivector y p q *
          partialCoord p (fun z ↦ A z σ) y * partialCoord q (fun z ↦ A z lam) y) x *
        partialCoord β f x := fun σ lam ↦ by
    dsimp only [pbA]; simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc]
    exact poissonBivector_jacobi C (hA σ) (hA lam) hf
  have hpb_deriv : ∀ ξ τ : Fin n,
      partialCoord ξ (fun y ↦ pbA y τ) x =
        (∑ α, ∑ β, C.c α β ξ * partialCoord α (fun y ↦ A y τ) x * partialCoord β f x) +
        (∑ α, ∑ β, C.poissonBivector x α β *
          (partialCoord ξ (partialCoord α (fun y ↦ A y τ)) x * partialCoord β f x +
           partialCoord α (fun y ↦ A y τ) x * partialCoord ξ (partialCoord β f) x)) :=
    fun ξ τ ↦ partialCoord_bivector_pair C (hA τ) hf ξ
  let g := γ (A x)
  let r := ρ (A x)
  let dρ := fun τ i j ↦ partialCoord τ (fun q ↦ ρ q i j) (A x)
  let dγ := fun τ i j ↦ partialCoord τ (fun q ↦ γ q i j) (A x)
  let dA := fun i j ↦ partialCoord i (fun y ↦ A y j) x
  let d2A := fun i j k ↦ partialCoord i (partialCoord j (fun y ↦ A y k)) x
  let df := fun i ↦ partialCoord i f x
  let d2f := fun i j ↦ partialCoord i (partialCoord j f) x
  let K := fieldStrengthCore C γ A x
  let Θ := C.poissonBivector x
  simp only [Finset.sum_mul]
  have hgf : ∀ τ, gaugeVarField C γ A f x τ =
      (∑ β : Fin n, γ (A x) β τ * partialCoord β f x) +
      ∑ α : Fin n, ∑ β : Fin n,
        C.poissonBivector x α β * partialCoord α (fun y ↦ A y τ) x * partialCoord β f x :=
    fun τ ↦ gaugeVarField_def C γ A f x τ
  simp_rw [hδA_split]
  simp only [hgf]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2; ext σ; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun lam _ ↦ ?_
  have hbiv_split :
      (∑ α, ∑ β, Θ α β *
        ((partialCoord α (fun y ↦ homA y σ) x + partialCoord α (fun y ↦ pbA y σ) x) * dA β lam +
         dA α σ *
           (partialCoord β (fun y ↦ homA y lam) x + partialCoord β (fun y ↦ pbA y lam) x))) =
      (∑ α, ∑ β, Θ α β *
        (partialCoord α (fun y ↦ homA y σ) x * dA β lam +
         dA α σ * partialCoord β (fun y ↦ homA y lam) x)) +
      (∑ α, ∑ β, Θ α β *
        partialCoord α (fun y ↦ ∑ p, ∑ q, C.poissonBivector y p q *
          partialCoord p (fun z ↦ A z σ) y * partialCoord q (fun z ↦ A z lam) y) x * df β) := by
    rw [← hpj_use σ lam, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun β _ ↦ by ring
  dsimp only [dA, df, Θ, homA, pbA] at hbiv_split ⊢
  rw [hbiv_split]
  have hhom_d := hhom_deriv
  have hpb_d := hpb_deriv
  dsimp only [homA] at hhom_d
  dsimp only [pbA] at hpb_d
  simp_rw [hhom_d, hpb_d]
  simp only [mul_add, add_mul, sub_mul, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  have hs1 : (∑ ξ, ∑ α, ∑ β, r σ μ * r lam ν * (g ξ σ * (Θ α β * (d2A ξ α lam * df β)))) =
      ∑ α, ∑ β, ∑ ξ, Θ α β * (r σ μ * r lam ν * (g ξ σ * d2A α ξ lam)) * df β :=
    sum3_equiv ⟨fun z ↦ (z.2.1, z.2.2, z.1), fun z ↦ (z.2.2, z.1, z.2.1),
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩ _ _ fun ξ α β ↦ by
      dsimp [d2A]; rw [partialCoord_symm (hA lam) ξ α]; ring
  have hs2 : (∑ ξ, ∑ α, ∑ β, r σ μ * r lam ν * (g ξ lam * (Θ α β * (d2A ξ α σ * df β)))) =
      ∑ α, ∑ β, ∑ ξ, Θ α β * (r σ μ * r lam ν * (g ξ lam * d2A α ξ σ)) * df β :=
    sum3_equiv ⟨fun z ↦ (z.2.1, z.2.2, z.1), fun z ↦ (z.2.2, z.1, z.2.1),
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩ _ _ fun ξ α β ↦ by
      dsimp [d2A]; rw [partialCoord_symm (hA σ) ξ α]; ring
  have hs3 : (∑ ξ, ∑ β, r σ μ * r lam ν * (g ξ σ * (g β lam * d2f ξ β))) =
      ∑ ξ, ∑ β, r σ μ * r lam ν * (g ξ lam * (g β σ * d2f ξ β)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_congr rfl fun β _ ↦ by
      dsimp [d2f]; rw [partialCoord_symm hf β ξ]; ring
  have hs4 : (∑ a, ∑ b, ∑ i, r σ μ * r lam ν * (Θ a b * (g i σ * d2f a i * dA b lam))) =
      -(∑ a, ∑ b, ∑ i, r σ μ * r lam ν * (g a σ * (Θ b i * (dA b lam * d2f a i)))) := by
    simp only [← Finset.sum_neg_distrib]
    exact sum3_equiv ⟨fun z ↦ (z.2.2, z.2.1, z.1), fun z ↦ (z.2.2, z.2.1, z.1),
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩ _ _ fun a b i ↦ by
      dsimp [Θ, d2f]; rw [C.poissonBivector_antisymm x b a, partialCoord_symm hf a i]; ring
  have hs5 : (∑ a, ∑ b, ∑ i, r σ μ * r lam ν * (Θ a b * (dA a σ * (g i lam * d2f b i)))) =
      ∑ a, ∑ b, ∑ i, r σ μ * r lam ν * (g a lam * (Θ b i * (dA b σ * d2f a i))) :=
    sum3_equiv ⟨fun z ↦ (z.2.2, z.1, z.2.1), fun z ↦ (z.2.1, z.2.2, z.1),
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩ _ _ fun a b i ↦ by
      dsimp [d2f]; rw [partialCoord_symm hf b i]; ring
  have hs6 : (∑ a, ∑ b, ∑ c, ∑ i,
        r σ μ * r lam ν * (Θ a b * (dγ i c σ * dA a i * df c * dA b lam))) =
      ∑ c, ∑ a, ∑ b, ∑ i,
        r σ μ * r lam ν * (Θ a b * (dγ i c σ * dA a i * dA b lam)) * df c :=
    sum4_equiv ⟨fun z ↦ (z.2.2.1, z.1, z.2.1, z.2.2.2),
      fun z ↦ (z.2.1, z.2.2.1, z.1, z.2.2.2),
      fun ⟨_, _, _, _⟩ ↦ rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩ _ _ fun _ _ _ _ ↦ by dsimp; ring
  have hs7 : (∑ a, ∑ b, ∑ c, ∑ i,
        r σ μ * r lam ν * (Θ a b * (dA a σ * (dγ i c lam * dA b i * df c)))) =
      ∑ c, ∑ a, ∑ b, ∑ i,
        r σ μ * r lam ν * (Θ a b * (dA a σ * (dγ i c lam * dA b i))) * df c :=
    sum4_equiv ⟨fun z ↦ (z.2.2.1, z.1, z.2.1, z.2.2.2),
      fun z ↦ (z.2.1, z.2.2.1, z.1, z.2.2.2),
      fun ⟨_, _, _, _⟩ ↦ rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩ _ _ fun _ _ _ _ ↦ by dsimp; ring
  have h4a : (∑ a, ∑ b, ∑ c, ∑ i,
        r σ μ * r lam ν * (dγ b a σ * (Θ c i * dA c b * df i) * dA a lam)) =
      ∑ c, ∑ i, ∑ a, ∑ b,
        r σ μ * r lam ν * (dγ b a σ * (Θ c i * dA c b * df i) * dA a lam) :=
    sum4_equiv ⟨fun z ↦ (z.2.2.1, z.2.2.2, z.1, z.2.1),
      fun z ↦ (z.2.2.1, z.2.2.2, z.1, z.2.1),
      fun ⟨_, _, _, _⟩ ↦ rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩ _ _ fun _ _ _ _ ↦ rfl
  have h4b : (∑ a, ∑ b, ∑ c, ∑ i,
        r σ μ * r lam ν * (dγ b a lam * (Θ c i * dA c b * df i) * dA a σ)) =
      ∑ c, ∑ i, ∑ a, ∑ b,
        r σ μ * r lam ν * (dγ b a lam * (Θ c i * dA c b * df i) * dA a σ) :=
    sum4_equiv ⟨fun z ↦ (z.2.2.1, z.2.2.2, z.1, z.2.1),
      fun z ↦ (z.2.2.1, z.2.2.2, z.1, z.2.1),
      fun ⟨_, _, _, _⟩ ↦ rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩ _ _ fun _ _ _ _ ↦ rfl
  rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, h4a, h4b]
  have ha_swap : ∀ (F : Fin n → Fin n → Fin n → ℝ),
      (∑ a, ∑ b, ∑ c, F a b c) = ∑ c, ∑ a, ∑ b, F a b c := fun F ↦
    sum3_equiv ⟨fun z ↦ (z.2.2, z.1, z.2.1), fun z ↦ (z.2.1, z.2.2, z.1),
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩ _ _ fun _ _ _ ↦ rfl
  have ha_swap_inv : ∀ (F : Fin n → Fin n → Fin n → ℝ),
      (∑ a, ∑ b, ∑ c, F a b c) = ∑ b, ∑ c, ∑ a, F a b c := fun F ↦
    sum3_equiv ⟨fun z ↦ (z.2.1, z.2.2, z.1), fun z ↦ (z.2.2, z.1, z.2.1),
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩ _ _ fun _ _ _ ↦ rfl
  have hb_swap : ∀ (F : Fin n → Fin n → Fin n → ℝ),
      (∑ a, ∑ b, ∑ c, F a b c) = ∑ b, ∑ a, ∑ c, F a b c := fun _ ↦ Finset.sum_comm
  have hb2_swap : ∀ (F : Fin n → Fin n → ℝ),
      (∑ a, ∑ b, F a b) = ∑ b, ∑ a, F a b := fun _ ↦ Finset.sum_comm
  rw [hb2_swap (fun a i ↦ dρ a σ μ * (g i a * df i) * r lam ν * K σ lam),
    hb2_swap (fun a i ↦ r σ μ * (dρ a lam ν * (g i a * df i)) * K σ lam),
    ha_swap_inv (fun a b i ↦ dρ a σ μ * (Θ b i * dA b a * df i) * r lam ν * K σ lam),
    ha_swap_inv (fun a b i ↦ r σ μ * (dρ a lam ν * (Θ b i * dA b a * df i)) * K σ lam),
    ha_swap (fun a b i ↦ r σ μ * r lam ν * (dγ b a σ * (g i b * df i) * dA a lam)),
    ha_swap (fun a b i ↦ r σ μ * r lam ν * (dγ b a lam * (g i b * df i) * dA a σ)),
    hb_swap (fun a b i ↦ r σ μ * r lam ν * (g a σ * (dγ i b lam * dA a i * df b))),
    hb_swap (fun a b i ↦ r σ μ * r lam ν * (g a lam * (dγ i b σ * dA a i * df b))),
    ha_swap (fun a b i ↦ r σ μ * r lam ν * (g a σ * (C.c b i a * dA b lam * df i))),
    ha_swap (fun a b i ↦ r σ μ * r lam ν * (g a lam * (C.c b i a * dA b σ * df i)))]
  dsimp only [g, r, dρ, dγ, dA, d2A, df, d2f, K, Θ]
  simp only [mul_assoc, mul_comm, mul_left_comm]
  ring

/-- Poisson gauge covariance of the deformed field strength (Eq. `\eqref{Ftras}`, line 635):
`δ_f F_{μν}(x) = {F_{μν}(x), f(x)}`. -/
theorem deformedFieldStrength_gauge_covariant {n : ℕ}
    {C : LieStructureConstants n}
    {γ ρ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {A : (Fin n → ℝ) → Fin n → ℝ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hfirst : SatisfiesFirstMasterEq C γ)
    (hsecond : SatisfiesSecondMasterEq γ ρ)
    (hγ : ∀ α β, ContDiffAt ℝ 1 (fun q ↦ γ q α β) (A x))
    (hρ : ∀ α β, ContDiffAt ℝ 1 (fun q ↦ ρ q α β) (A x))
    (hA : ∀ α, ContDiffAt ℝ 2 (fun y ↦ A y α) x)
    (hf : ContDiffAt ℝ 2 f x)
    (μ ν : Fin n) :
    gaugeVarFieldStrength C γ ρ A f x μ ν =
      ∑ α : Fin n, ∑ β : Fin n,
        C.poissonBivector x α β *
          partialCoord α (fun y ↦ deformedFieldStrength C γ ρ A y μ ν) x *
          partialCoord β f x := by
  have hid : ∀ σ : Fin n, DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ y σ) x := fun σ ↦
    (differentiableAt_pi.mp differentiableAt_id) σ
  have hAdiff : DifferentiableAt ℝ A x := differentiableAt_pi.mpr fun α ↦
    (hA α).differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hpdA : ∀ α σ : Fin n, DifferentiableAt ℝ (partialCoord α (fun y ↦ A y σ)) x := fun α σ ↦
    partialCoord_differentiableAt (hA σ) α
  have hγ_diff : ∀ α β, DifferentiableAt ℝ (fun q ↦ γ q α β) (A x) := fun α β ↦
    (hγ α β).differentiableAt one_ne_zero
  have hρ_diff : ∀ α β, DifferentiableAt ℝ (fun q ↦ ρ q α β) (A x) := fun α β ↦
    (hρ α β).differentiableAt one_ne_zero
  have hrhs_deriv : ∀ α : Fin n,
      partialCoord α (fun y ↦ deformedFieldStrength C γ ρ A y μ ν) x =
      ∑ σ : Fin n, ∑ lam : Fin n,
        ((∑ τ : Fin n, partialCoord τ (fun q ↦ ρ q σ μ) (A x) *
            partialCoord α (fun y ↦ A y τ) x) * ρ (A x) lam ν *
            fieldStrengthCore C γ A x σ lam +
         ρ (A x) σ μ * (∑ τ : Fin n, partialCoord τ (fun q ↦ ρ q lam ν) (A x) *
            partialCoord α (fun y ↦ A y τ) x) * fieldStrengthCore C γ A x σ lam +
         ρ (A x) σ μ * ρ (A x) lam ν *
            partialCoord α (fun y ↦ fieldStrengthCore C γ A y σ lam) x) := fun α ↦ by
    have hK_diff : ∀ σ lam : Fin n,
        DifferentiableAt ℝ (fun y ↦ fieldStrengthCore C γ A y σ lam) x := fun σ lam ↦
      ((DifferentiableAt.fun_sum fun ξ _ ↦
        ((hγ_diff ξ σ).comp x hAdiff).mul (hpdA ξ lam)).sub
        (DifferentiableAt.fun_sum fun ξ _ ↦
          ((hγ_diff ξ lam).comp x hAdiff).mul (hpdA ξ σ))).add
        (DifferentiableAt.fun_sum fun p _ ↦ DifferentiableAt.fun_sum fun q _ ↦
          ((DifferentiableAt.fun_sum fun η _ ↦
            (differentiableAt_const _).mul (hid η)).mul (hpdA p σ)).mul (hpdA q lam))
    dsimp only [deformedFieldStrength]
    rw [partialCoord_fun_sum Finset.univ
      (fun σ y ↦ ∑ lam : Fin n, ρ (A y) σ μ * ρ (A y) lam ν * fieldStrengthCore C γ A y σ lam)
      α x fun σ _ ↦ DifferentiableAt.fun_sum fun lam _ ↦
        (((hρ_diff σ μ).comp x hAdiff).mul ((hρ_diff lam ν).comp x hAdiff)).mul (hK_diff σ lam)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [partialCoord_fun_sum Finset.univ
      (fun lam y ↦ ρ (A y) σ μ * ρ (A y) lam ν * fieldStrengthCore C γ A y σ lam)
      α x fun lam _ ↦
        (((hρ_diff σ μ).comp x hAdiff).mul ((hρ_diff lam ν).comp x hAdiff)).mul (hK_diff σ lam)]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    have hρ1 : DifferentiableAt ℝ (fun y ↦ ρ (A y) σ μ) x := (hρ_diff σ μ).comp x hAdiff
    have hρ2 : DifferentiableAt ℝ (fun y ↦ ρ (A y) lam ν) x := (hρ_diff lam ν).comp x hAdiff
    have hρ12 : DifferentiableAt ℝ (fun y ↦ ρ (A y) σ μ * ρ (A y) lam ν) x := hρ1.mul hρ2
    rw [partialCoord_mul α hρ12 (hK_diff σ lam)]
    congr 1
    rw [partialCoord_mul α hρ1 hρ2,
      partialCoord_comp (g := fun q ↦ ρ q σ μ) α (hρ_diff σ μ) hAdiff,
      partialCoord_comp (g := fun q ↦ ρ q lam ν) α (hρ_diff lam ν) hAdiff,
      add_mul]
  rw [← sub_eq_zero]
  dsimp only [gaugeVarFieldStrength, fieldStrengthCoreVar]
  simp only [hrhs_deriv, fieldStrengthCore_deriv C hγ hA, Finset.mul_sum, Finset.sum_mul]
  have hsum4_rot : ∀ (F : Fin n → Fin n → Fin n → Fin n → ℝ),
      (∑ α, ∑ β, ∑ σ, ∑ lam, F α β σ lam) = ∑ σ, ∑ lam, ∑ α, ∑ β, F α β σ lam := fun F ↦
    sum4_equiv ⟨fun z ↦ (z.2.2.1, z.2.2.2, z.1, z.2.1),
      fun z ↦ (z.2.2.1, z.2.2.2, z.1, z.2.1),
      fun ⟨_, _, _, _⟩ ↦ rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩ _ _ fun _ _ _ _ ↦ rfl
  rw [hsum4_rot]
  simp only [← Finset.sum_sub_distrib]
  have hfull_norm := fieldStrength_gauge_covariant_expand C γ ρ A f x hγ hA hf μ ν
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib] at hfull_norm
  refine Eq.trans hfull_norm ?_
  refine Finset.sum_eq_zero fun β _ ↦ ?_
  have hzero := fieldStrength_hom_var_zero (A := A) (x := x) hfirst hsecond μ ν β
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib] at hzero
  have hzero' := mul_eq_zero_of_left hzero (partialCoord β f x)
  simp only [Finset.sum_mul] at hzero'
  exact hzero'

/-- Gauge invariance of the deformed field-strength tensor evaluated along a particle's
worldline `δ_f(F_{μν}(x(τ))) = 0` (Eq. (2.26), line 662). -/
theorem deformedFieldStrength_gauge_invariant_along_worldline {n : ℕ}
    {C : LieStructureConstants n}
    {γ ρ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {A : (Fin n → ℝ) → Fin n → ℝ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hfirst : SatisfiesFirstMasterEq C γ)
    (hsecond : SatisfiesSecondMasterEq γ ρ)
    (hγ : ∀ α β, ContDiffAt ℝ 1 (fun q ↦ γ q α β) (A x))
    (hρ : ∀ α β, ContDiffAt ℝ 1 (fun q ↦ ρ q α β) (A x))
    (hA : ∀ α, ContDiffAt ℝ 2 (fun y ↦ A y α) x)
    (hf : ContDiffAt ℝ 2 f x)
    (μ ν : Fin n) :
    gaugeVarFieldStrength C γ ρ A f x μ ν +
      ∑ α : Fin n,
        partialCoord α (fun y ↦ deformedFieldStrength C γ ρ A y μ ν) x *
          gaugeVarPos C f x α = 0 := by
  rw [deformedFieldStrength_gauge_covariant hfirst hsecond hγ hρ hA hf μ ν]
  simp only [gaugeVarPos_eq_bivector, mul_neg, Finset.sum_neg_distrib]
  have hcancel :
      (∑ α : Fin n, ∑ β : Fin n,
        C.poissonBivector x α β *
          partialCoord α (fun y ↦ deformedFieldStrength C γ ρ A y μ ν) x *
          partialCoord β f x) =
      ∑ α : Fin n,
        partialCoord α (fun y ↦ deformedFieldStrength C γ ρ A y μ ν) x *
          ∑ β : Fin n, C.poissonBivector x α β * partialCoord β f x :=
    Finset.sum_congr rfl fun α _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by ring
  rw [hcancel]; ring

/-! ### 6. Universal form factor `G(s)` -/

/-- Universal form factor `G(s) = s / 2 + (s / 2) coth(s / 2)` (Eq. (2.16), line 627),
totalized by its removable-singularity value `G(0) = 1` at `s = 0`. -/
noncomputable def universalFormFactor (s : ℝ) : ℝ :=
  if s = 0 then 1 else s / 2 + (s / 2) * Real.coth (s / 2)

@[simp]
theorem universalFormFactor_zero : universalFormFactor 0 = 1 := by
  simp [universalFormFactor]

theorem universalFormFactor_of_ne_zero {s : ℝ} (hs : s ≠ 0) :
    universalFormFactor s = s / 2 + (s / 2) * Real.coth (s / 2) := by
  simp [universalFormFactor, hs]

theorem universalFormFactor_eq_half_add_mulCoth (s : ℝ) :
    universalFormFactor s = s / 2 + Real.mulCoth (s / 2) := by
  by_cases hs : s = 0
  · subst hs; simp
  · rw [universalFormFactor_of_ne_zero hs, Real.mulCoth_of_ne_zero (div_ne_zero hs two_ne_zero)]

/-- Functional identity `G(s) - s = G(-s)` (line 651). -/
theorem universalFormFactor_sub_self (s : ℝ) :
    universalFormFactor s - s = universalFormFactor (-s) := by
  simp only [universalFormFactor_eq_half_add_mulCoth, neg_div, Real.mulCoth_neg]; ring

/-- Exponential reflection identity `G(-s) = G(s) exp(-s)` (Eq. (2.39), line 857). -/
theorem universalFormFactor_neg_eq_mul_exp_neg (s : ℝ) :
    universalFormFactor (-s) = universalFormFactor s * Real.exp (-s) := by
  by_cases hs : s = 0
  · subst hs; simp
  · have hns : -s ≠ 0 := neg_ne_zero.mpr hs
    have hsh : Real.sinh (s / 2) ≠ 0 := Real.sinh_ne_zero.mpr (div_ne_zero hs two_ne_zero)
    have hsh_neg : Real.sinh (-s / 2) ≠ 0 := Real.sinh_ne_zero.mpr (div_ne_zero hns two_ne_zero)
    have hsub1 : Real.exp (s / 2) - Real.exp (-(s / 2)) ≠ 0 := fun h0 ↦
      hsh (by rw [Real.sinh_eq]; linarith)
    have hsub2 : Real.exp (-(s / 2)) - Real.exp (s / 2) ≠ 0 := by
      have h1 : -s / 2 = -(s / 2) := by ring
      intro h0; exact hsh_neg (by rw [Real.sinh_eq, h1]; simp; linarith)
    have hexp_half : Real.exp (s / 2) * Real.exp (-s) = Real.exp (-(s / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [universalFormFactor_of_ne_zero hns, universalFormFactor_of_ne_zero hs,
      Real.coth_def, Real.coth_def, Real.sinh_eq, Real.cosh_eq, Real.sinh_eq, Real.cosh_eq]
    field_simp [hsub1, hsub2]
    linear_combination (2 * Real.exp (s / 2) - 2 * Real.exp (-(s / 2))) * hexp_half

/-! ### 7. Gauge-invariant coordinates and universal matrix exponential formula -/

/-- Gauge-invariant coordinates `ξ^μ(x, A(x)) = ∑_ν Δ^μ_ν(A(x)) x^ν`
(Eq. `\eqref{ginvcoordsGen}`, line 834). -/
def gaugeInvCoord {n : ℕ} (Δ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (A : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) (μ : Fin n) : ℝ :=
  ∑ ν : Fin n, Δ (A x) μ ν * x ν

@[simp]
theorem gaugeInvCoord_apply {n : ℕ} (Δ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (A : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) (μ : Fin n) :
    gaugeInvCoord Δ A x μ = ∑ ν : Fin n, Δ (A x) μ ν * x ν := rfl

/-- Partial differential equation for the coordinate transformation matrix `Δ^μ_ν(p)`
(repaired Eq. (2.35), line 839):
`-∑_α C^{αβ}_ν Δ^μ_α(p) + ∑_α γ^β_α(p) ∂^α_p Δ^μ_ν(p) = 0`. -/
def SatisfiesCoordGaugePDE {n : ℕ} (C : LieStructureConstants n)
    (γ Δ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (p : Fin n → ℝ) (μ ν β : Fin n),
    -(∑ α : Fin n, C.c α β ν * Δ p μ α) +
      ∑ α : Fin n, γ p β α * partialCoord α (fun q ↦ Δ q μ ν) p = 0

/-- Matrix product solution `Δ(p) = ρ̄(p) γ̄(p)` constructed from the pointwise inverses
`γInv` and `ρInv` (Eq. `\eqref{DeltaSol}`, line 843). -/
def coordTransformOfInv {n : ℕ}
    (γInv ρInv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ρInv p * γInv p

/-- Proof that `Δ = ρ̄ γ̄` solves `SatisfiesCoordGaugePDE` when `γ` satisfies the first master
equation and `ρ` satisfies the second master equation (Eq. `\eqref{DeltaSol}`, line 843). -/
theorem coordTransformOfInv_satisfiesCoordGaugePDE {n : ℕ}
    {C : LieStructureConstants n}
    {γ γInv ρ ρInv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hfirst : SatisfiesFirstMasterEq C γ)
    (hsecond : SatisfiesSecondMasterEq γ ρ)
    (hγ : ∀ q α β, DifferentiableAt ℝ (fun r ↦ γ r α β) q)
    (hγInv : ∀ q α β, DifferentiableAt ℝ (fun r ↦ γInv r α β) q)
    (hρ : ∀ q α β, DifferentiableAt ℝ (fun r ↦ ρ r α β) q)
    (hρInv : ∀ q α β, DifferentiableAt ℝ (fun r ↦ ρInv r α β) q)
    (hγ_left : ∀ q, γInv q * γ q = 1) (hγ_right : ∀ q, γ q * γInv q = 1)
    (hρ_left : ∀ q, ρInv q * ρ q = 1) (hρ_right : ∀ q, ρ q * ρInv q = 1) :
    SatisfiesCoordGaugePDE C γ (coordTransformOfInv γInv ρInv) := by
  intro p μ ν β
  have hΔ_deriv : ∀ α : Fin n,
      partialCoord α (fun q ↦ coordTransformOfInv γInv ρInv q μ ν) p =
        ∑ σ : Fin n,
          (partialCoord α (fun q ↦ ρInv q μ σ) p * γInv p σ ν +
           ρInv p μ σ * partialCoord α (fun q ↦ γInv q σ ν) p) := fun α ↦ by
    have hmul : (fun q ↦ coordTransformOfInv γInv ρInv q μ ν) =
        fun q ↦ ∑ σ : Fin n, ρInv q μ σ * γInv q σ ν := by
      ext q; simp [coordTransformOfInv, Matrix.mul_apply]
    rw [hmul, partialCoord_fun_sum Finset.univ
      (fun σ q ↦ ρInv q μ σ * γInv q σ ν) α p fun σ _ ↦ (hρInv p μ σ).mul (hγInv p σ ν)]
    exact Finset.sum_congr rfl fun σ _ ↦ partialCoord_mul α (hρInv p μ σ) (hγInv p σ ν)
  simp_rw [hΔ_deriv, partialCoord_inv_apply (hρ p) (hρInv p) hρ_left hρ_right]
  have hρ_term :
      (∑ α : Fin n, γ p β α *
        ∑ σ : Fin n,
          (-(∑ τ : Fin n, ∑ ε : Fin n,
              ρInv p μ τ * partialCoord α (fun q ↦ ρ q τ ε) p * ρInv p ε σ)) * γInv p σ ν) =
      -(∑ α : Fin n, ∑ σ : Fin n,
        ρInv p μ σ * γ p β α * partialCoord σ (fun q ↦ γInv q α ν) p) := by
    have hsm :
        (∑ α, ∑ σ, ∑ τ, ∑ ε,
          γ p β α * (ρInv p μ τ * partialCoord α (fun q ↦ ρ q τ ε) p * ρInv p ε σ * γInv p σ ν)) =
        -(∑ τ, ∑ σ, ∑ ε,
          (∑ α, ρ p α ε * partialCoord τ (fun q ↦ γ q β α) p) *
            ρInv p μ τ * ρInv p ε σ * γInv p σ ν) := by
      rw [← Finset.sum_neg_distrib]
      have hreidx :
          (∑ α, ∑ σ, ∑ τ, ∑ ε,
            γ p β α * (ρInv p μ τ * partialCoord α (fun q ↦ ρ q τ ε) p * ρInv p ε σ * γInv p σ ν)) =
          ∑ τ, ∑ σ, ∑ ε, ∑ α,
            γ p β α * (ρInv p μ τ * partialCoord α (fun q ↦ ρ q τ ε) p * ρInv p ε σ * γInv p σ ν) :=
        sum4_equiv ⟨fun z ↦ (z.2.2.1, z.2.1, z.2.2.2, z.1),
          fun z ↦ (z.2.2.2, z.2.1, z.1, z.2.2.1),
          fun ⟨_, _, _, _⟩ ↦ rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩ _ _ fun _ _ _ _ ↦ rfl
      rw [hreidx]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun ε _ ↦ ?_
      have hsec := hsecond p β τ ε
      have hfac :
          (∑ α, γ p β α * (ρInv p μ τ * partialCoord α (fun q ↦ ρ q τ ε) p *
            ρInv p ε σ * γInv p σ ν)) =
          (∑ α, γ p β α * partialCoord α (fun q ↦ ρ q τ ε) p) *
            (ρInv p μ τ * ρInv p ε σ * γInv p σ ν) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun α _ ↦ by ring
      rw [hfac]
      have hlin : (∑ α, γ p β α * partialCoord α (fun q ↦ ρ q τ ε) p) =
          -(∑ α, ρ p α ε * partialCoord τ (fun q ↦ γ q β α) p) := by linarith
      rw [hlin]; ring
    have hexp :
        (∑ α, γ p β α * ∑ σ, (-(∑ τ, ∑ ε,
            ρInv p μ τ * partialCoord α (fun q ↦ ρ q τ ε) p * ρInv p ε σ)) * γInv p σ ν) =
        -(∑ α, ∑ σ, ∑ τ, ∑ ε,
          γ p β α * (ρInv p μ τ * partialCoord α (fun q ↦ ρ q τ ε) p *
            ρInv p ε σ * γInv p σ ν)) := by
      simp only [mul_neg, neg_mul, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
    have hcomm_rhs :
        (∑ α : Fin n, ∑ σ : Fin n,
          ρInv p μ σ * γ p β α * partialCoord σ (fun q ↦ γInv q α ν) p) =
        ∑ σ : Fin n, ∑ α : Fin n,
          ρInv p μ σ * γ p β α * partialCoord σ (fun q ↦ γInv q α ν) p :=
      Finset.sum_comm
    rw [hexp, hsm, neg_neg, hcomm_rhs, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp_rw [partialCoord_inv_apply (hγ p) (hγInv p) hγ_left hγ_right]
    simp only [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    have hleft_simp :
        (∑ σ, ∑ ε, ∑ α, ρ p α ε * partialCoord τ (fun q ↦ γ q β α) p *
          ρInv p μ τ * ρInv p ε σ * γInv p σ ν) =
        ∑ α, partialCoord τ (fun q ↦ γ q β α) p * ρInv p μ τ * γInv p α ν := by
      have hreidx :
          (∑ σ, ∑ ε, ∑ α, ρ p α ε * partialCoord τ (fun q ↦ γ q β α) p *
            ρInv p μ τ * ρInv p ε σ * γInv p σ ν) =
          ∑ α, ∑ σ, ∑ ε, ρ p α ε * partialCoord τ (fun q ↦ γ q β α) p *
            ρInv p μ τ * ρInv p ε σ * γInv p σ ν :=
        sum3_equiv ⟨fun z ↦ (z.2.2, z.1, z.2.1), fun z ↦ (z.2.1, z.2.2, z.1),
          fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩ _ _ fun _ _ _ ↦ rfl
      rw [hreidx]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hr : (∑ σ, ∑ ε, ρ p α ε * partialCoord τ (fun q ↦ γ q β α) p *
            ρInv p μ τ * ρInv p ε σ * γInv p σ ν) =
          ∑ σ, ∑ ε, ρ p α ε * ρInv p ε σ *
            (partialCoord τ (fun q ↦ γ q β α) p * ρInv p μ τ * γInv p σ ν) :=
        Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun ε _ ↦ by ring
      rw [hr]
      exact sum_kronecker_left (hρ_right p) α
        (fun σ ↦ partialCoord τ (fun q ↦ γ q β α) p * ρInv p μ τ * γInv p σ ν)
    have hright_simp :
        -(∑ α, ∑ η, ∑ ξ, ρInv p μ τ * γ p β α *
          (γInv p α η * partialCoord τ (fun q ↦ γ q η ξ) p * γInv p ξ ν)) =
        -(∑ ξ, partialCoord τ (fun q ↦ γ q β ξ) p * ρInv p μ τ * γInv p ξ ν) := by
      congr 1
      have hreidx :
          (∑ α, ∑ η, ∑ ξ, ρInv p μ τ * γ p β α *
            (γInv p α η * partialCoord τ (fun q ↦ γ q η ξ) p * γInv p ξ ν)) =
          ∑ η, ∑ ξ, ∑ α, ρInv p μ τ * γ p β α *
            (γInv p α η * partialCoord τ (fun q ↦ γ q η ξ) p * γInv p ξ ν) :=
        sum3_equiv ⟨fun z ↦ (z.2.1, z.2.2, z.1), fun z ↦ (z.2.2, z.1, z.2.1),
          fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩ _ _ fun _ _ _ ↦ rfl
      rw [hreidx]
      have hr : (∑ η, ∑ ξ, ∑ α, ρInv p μ τ * γ p β α *
            (γInv p α η * partialCoord τ (fun q ↦ γ q η ξ) p * γInv p ξ ν)) =
          ∑ η, ∑ α, γ p β α * γInv p α η *
            (∑ ξ, partialCoord τ (fun q ↦ γ q η ξ) p * ρInv p μ τ * γInv p ξ ν) := by
        refine Finset.sum_congr rfl fun η _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ξ _ ↦ by ring
      rw [hr]
      exact sum_kronecker_left (hγ_right p) β
        (fun η ↦ ∑ ξ, partialCoord τ (fun q ↦ γ q η ξ) p * ρInv p μ τ * γInv p ξ ν)
    simp only [Finset.sum_mul, neg_neg]
    rw [hleft_simp]
    exact (neg_inj.mp hright_simp).symm
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum] at hρ_term ⊢
  rw [hρ_term]
  have hmc_step :
      -(∑ α, ∑ σ, ρInv p μ σ * γ p β α * partialCoord σ (fun q ↦ γInv q α ν) p) +
      (∑ α, ∑ σ, γ p β α * (ρInv p μ σ * partialCoord α (fun q ↦ γInv q σ ν) p)) =
      -(∑ σ, ∑ ε, ρInv p μ σ * γInv p σ ε * C.c β ε ν) := by
    have hdiff_sum :
        -(∑ α, ∑ σ, ρInv p μ σ * γ p β α * partialCoord σ (fun q ↦ γInv q α ν) p) +
        (∑ α, ∑ σ, γ p β α * (ρInv p μ σ * partialCoord α (fun q ↦ γInv q σ ν) p)) =
        ∑ α, ∑ σ, ρInv p μ σ * γ p β α *
          (partialCoord α (fun q ↦ γInv q σ ν) p - partialCoord σ (fun q ↦ γInv q α ν) p) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun σ _ ↦ by ring
    rw [hdiff_sum]
    have hmc_sub : ∀ α σ : Fin n,
        partialCoord α (fun q ↦ γInv q σ ν) p - partialCoord σ (fun q ↦ γInv q α ν) p =
          -(∑ ξ, ∑ ε, γInv p α ξ * γInv p σ ε * C.c ξ ε ν) := fun α σ ↦ by
      have hm := maurerCartan_of_firstMasterEq hfirst (hγ p) (hγInv p) hγ_left hγ_right α σ ν
      linarith
    simp_rw [hmc_sub]
    simp only [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    congr 1
    have hcyc :
        (∑ α, ∑ σ, ∑ ξ, ∑ ε, ρInv p μ σ * γ p β α * (γInv p α ξ * γInv p σ ε * C.c ξ ε ν)) =
        ∑ ξ, ∑ α, γ p β α * γInv p α ξ *
          (∑ σ, ∑ ε, ρInv p μ σ * γInv p σ ε * C.c ξ ε ν) := by
      have hreidx1 :
          (∑ α, ∑ σ, ∑ ξ, ∑ ε, ρInv p μ σ * γ p β α * (γInv p α ξ * γInv p σ ε * C.c ξ ε ν)) =
          ∑ ξ, ∑ ε, ∑ α, ∑ σ, ρInv p μ σ * γ p β α * (γInv p α ξ * γInv p σ ε * C.c ξ ε ν) :=
        sum4_equiv ⟨fun z ↦ (z.2.2.1, z.2.2.2, z.1, z.2.1),
          fun z ↦ (z.2.2.1, z.2.2.2, z.1, z.2.1),
          fun ⟨_, _, _, _⟩ ↦ rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩ _ _ fun _ _ _ _ ↦ rfl
      rw [hreidx1]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      have hreidx2 :
          (∑ ε, ∑ α, ∑ σ, ρInv p μ σ * γ p β α * (γInv p α ξ * γInv p σ ε * C.c ξ ε ν)) =
          ∑ α, ∑ σ, ∑ ε, ρInv p μ σ * γ p β α * (γInv p α ξ * γInv p σ ε * C.c ξ ε ν) :=
        sum3_equiv ⟨fun z ↦ (z.2.1, z.2.2, z.1), fun z ↦ (z.2.2, z.1, z.2.1),
          fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩ _ _ fun _ _ _ ↦ rfl
      rw [hreidx2]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ε _ ↦ by ring
    rw [hcyc]
    exact sum_kronecker_left (hγ_right p) β
      (fun ξ ↦ ∑ σ, ∑ ε, ρInv p μ σ * γInv p σ ε * C.c ξ ε ν)
  rw [hmc_step]
  simp only [coordTransformOfInv, Matrix.mul_apply, Finset.mul_sum]
  have hcomm2 :
      -(∑ σ : Fin n, ∑ ε : Fin n, ρInv p μ σ * γInv p σ ε * C.c β ε ν) =
      ∑ ε : Fin n, -(∑ σ : Fin n, ρInv p μ σ * γInv p σ ε * C.c β ε ν) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  rw [hcomm2, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun ε _ ↦ ?_
  simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [C.antisymm ε β ν]; ring

/-- Gauge invariance of the deformed coordinates `δ_f ξ^μ(x, A(x)) = 0` for any solution `Δ` of
`SatisfiesCoordGaugePDE` (Eq. `\eqref{invcoord}`, line 830). -/
theorem gaugeInvCoord_invariant {n : ℕ} {C : LieStructureConstants n}
    {γ Δ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hpde : SatisfiesCoordGaugePDE C γ Δ)
    (A : (Fin n → ℝ) → Fin n → ℝ) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (μ : Fin n) :
    (∑ ν : Fin n,
      (∑ α : Fin n, partialCoord α (fun q ↦ Δ q μ ν) (A x) *
        (gaugeVarField C γ A f x α +
          ∑ β : Fin n, partialCoord β (fun y ↦ A y α) x * gaugeVarPos C f x β)) * x ν) +
    (∑ ν : Fin n, Δ (A x) μ ν * gaugeVarPos C f x ν) = 0 := by
  have hgp : ∀ α, gaugeVarPos C f x α =
      -∑ ν : Fin n, ∑ β : Fin n, C.c α ν β * x β * partialCoord ν f x := fun α ↦
    gaugeVarPos_def C f x α
  simp_rw [gaugeVarField_along_worldline]
  simp only [hgp, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
  have h1 :
      (∑ ν, ∑ α, ∑ β, partialCoord α (fun q ↦ Δ q μ ν) (A x) *
        (γ (A x) β α * partialCoord β f x) * x ν) =
      ∑ ν, ∑ β, (∑ α, γ (A x) β α * partialCoord α (fun q ↦ Δ q μ ν) (A x)) *
        x ν * partialCoord β f x := by
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  have h2 :
      -(∑ α, ∑ β, ∑ ν, Δ (A x) μ α * (C.c α β ν * x ν * partialCoord β f x)) =
      ∑ ν, ∑ β, (-(∑ α, C.c α β ν * Δ (A x) μ α)) * x ν * partialCoord β f x := by
    simp only [← Finset.sum_neg_distrib, Finset.sum_mul]
    exact sum3_equiv (α := Fin n) (β := Fin n) (γ := Fin n)
      ⟨fun z ↦ (z.2.2, z.2.1, z.1), fun z ↦ (z.2.2, z.2.1, z.1),
        fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩ _ _ fun _ _ _ ↦ by dsimp; ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun ν _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun β _ ↦ ?_
  have hp := hpde (A x) μ ν β
  calc
    (∑ α, γ (A x) β α * partialCoord α (fun q ↦ Δ q μ ν) (A x)) * x ν * partialCoord β f x +
      (-(∑ α, C.c α β ν * Δ (A x) μ α)) * x ν * partialCoord β f x
      = (-(∑ α, C.c α β ν * Δ (A x) μ α) +
          ∑ α, γ (A x) β α * partialCoord α (fun q ↦ Δ q μ ν) (A x)) *
        x ν * partialCoord β f x := by ring
    _ = 0 := by rw [hp, zero_mul, zero_mul]

/-- Universal coordinate transformation matrix `Δ_u(p) = exp(-p̂)` (Eq. (2.38), line 853). -/
noncomputable def universalCoordTransform {n : ℕ} [DecidableEq (Fin n)]
    (C : LieStructureConstants n) (p : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  NormedSpace.exp (-C.adMatrix p)

@[simp]
theorem universalCoordTransform_zero {n : ℕ} [DecidableEq (Fin n)]
    (C : LieStructureConstants n) :
    universalCoordTransform C 0 = 1 := by
  simp [universalCoordTransform]

@[simp]
theorem universalCoordTransform_zero_structure {n : ℕ} [DecidableEq (Fin n)]
    (p : Fin n → ℝ) :
    universalCoordTransform (LieStructureConstants.zero n) p = 1 := by
  simp [universalCoordTransform]

/-- Multiplicative inverse property `exp(-p̂) * exp(p̂) = 1` of the universal coordinate
transformation matrix. -/
theorem universalCoordTransform_mul_neg {n : ℕ} [DecidableEq (Fin n)]
    (C : LieStructureConstants n) (p : Fin n → ℝ) :
    universalCoordTransform C p * universalCoordTransform C (-p) = 1 := by
  have had_neg : C.adMatrix (-p) = -C.adMatrix p := by
    ext μ ν
    rw [Matrix.neg_apply, LieStructureConstants.adMatrix_apply,
      LieStructureConstants.adMatrix_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Pi.neg_apply]
    ring
  simp only [universalCoordTransform, had_neg, neg_neg]
  rw [← Matrix.exp_add_of_commute (A := -C.adMatrix p) (B := C.adMatrix p)
    (Commute.neg_left (Commute.refl _)), neg_add_cancel, NormedSpace.exp_zero]

/-- Universal gauge-invariant coordinates `ξ^μ(x, A(x)) = [exp(-Â(x))]^μ_ν x^ν`
(Eq. (2.40), line 861). -/
noncomputable def universalGaugeInvCoord {n : ℕ} [DecidableEq (Fin n)]
    (C : LieStructureConstants n) (A : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  universalCoordTransform C (A x) *ᵥ x

theorem universalGaugeInvCoord_apply {n : ℕ} [DecidableEq (Fin n)]
    (C : LieStructureConstants n) (A : (Fin n → ℝ) → Fin n → ℝ)
    (x : Fin n → ℝ) (μ : Fin n) :
    universalGaugeInvCoord C A x μ = gaugeInvCoord (universalCoordTransform C) A x μ := rfl

@[simp]
theorem universalGaugeInvCoord_zero_structure {n : ℕ} [DecidableEq (Fin n)]
    (A : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) :
    universalGaugeInvCoord (LieStructureConstants.zero n) A x = x := by
  simp [universalGaugeInvCoord]

end Papers.arxiv_2412_10247
