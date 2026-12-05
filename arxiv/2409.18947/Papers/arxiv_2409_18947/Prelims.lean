module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Rubiano, Armando Reyes, "Smooth
   geometry of skew PBW extensions over commutative polynomial rings I", arXiv:2409.18947,
   https://arxiv.org/abs/2409.18947v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.OreExtension.SkewPBW
public import PaperLib.RingTheory.Noncommutative.DifferentialSmoothness

/-!
# Section 2 Preliminaries Recall: Skew PBW Extensions and Differential Smoothness

Provides transparent 1-to-1 recalls inside `namespace Papers.arxiv_2409_18947` of all Section 2
definitions and propositions of Andrés Rubiano and Armando Reyes, *Smooth geometry of skew PBW
extensions over commutative polynomial rings I* (`arXiv:2409.18947v1`), backed by their
paper-independent formalizations in `PaperLib`:

- **Definition 2.1** (`main.tex:130–149`):
  `spbwMonomial`, `IsSPBWExtension`, `spbwExp`, `spbwDeg`, `spbwSigma`, `spbwDelta`.
- **Definition 2.2** (`main.tex:157–172`):
  `IsSPBWQuasiCommutative`, `IsSPBWBijective`, `IsSPBWDerivationType`,
  `IsSPBWEndomorphismType`, `IsSPBWSemiCommutative`.
- **Definition 2.4** (`main.tex:252–260`): `IsDGAlgebra`, `IsDifferentialCalculus`,
  `IsConnectedCalculus`, `HasCalculusDimension`, `IsVolumeForm`, `piVolumeForm`, `nuVolumeEquiv`.
- **Definition 2.5** (`main.tex:288–293`, `\label{BrzezinskiSitarz2017(2.4)}` & `L307`):
  `IntegralForm`, `Divergence`, `higherDivergence`, `higherDivergence_leibniz`.
- **Definition 2.6** (`main.tex:312–317`):
  `divergenceCurvature`, `IsFlatDivergence`, `higherDivergence_comp_eq_zero`.
- **Definition 2.7** (`main.tex:325–336`): `IsIntegrableCalculus`.
- **Proposition 2.8** (`main.tex:342–367`):
  `integrableCalculus_tfae`.
- **Proposition 2.9** (`main.tex:455–469`):
  `rightDegreePiece_projective_of_dualFormPair`, `rightDegreePiece_finite_of_dualFormPair`,
  `integrable_of_dualFormPairs`, `leftDegreePiece_projective_of_dualFormPair`,
  `leftDegreePiece_finite_of_dualFormPair`.
- **Definition 2.10** (`main.tex:480–482`):
  `IsDifferentiallySmooth`.
-/

public section

namespace Papers.arxiv_2409_18947

universe u v w

/-! ### Section 2.1: Skew PBW Extensions (Definitions 2.1–2.2) -/

/-- Ordered PBW monomial `x_0^{α_0} ⋯ x_{n-1}^{α_{n-1}}` (Definition 2.1, `main.tex:135`). -/
public abbrev spbwMonomial {A : Type*} [Monoid A] {n : ℕ} (x : Fin n → A)
    (α : Fin n →₀ ℕ) : A :=
  SkewPBW.monomial x α

/-- Skew PBW extension `A = σ(R)⟨x₁, …, x_n⟩` over `R` (Definition 2.1,
`main.tex:130–149`). -/
public abbrev IsSPBWExtension {R A : Type*} [Ring R] [Ring A] (ι : R →+* A)
    (n : ℕ) (x : Fin n → A) : Prop :=
  SkewPBW.IsSkewPBWExtension ι n x

/-- Leading exponent `exp(f)` of `f : A` (`main.tex:153`). -/
public noncomputable abbrev spbwExp {R A : Type*} [Ring R] [Ring A] {ι : R →+* A}
    {n : ℕ} {x : Fin n → A} (h : IsSPBWExtension ι n x) (a : A) : Fin n →₀ ℕ :=
  h.exp a

/-- Total degree `deg(f)` of `f : A` (`main.tex:153`). -/
public noncomputable abbrev spbwDeg {R A : Type*} [Ring R] [Ring A] {ι : R →+* A}
    {n : ℕ} {x : Fin n → A} (h : IsSPBWExtension ι n x) (a : A) : ℕ :=
  h.deg a

/-- Injective twisting endomorphism `σ_i : R →+* R` (`main.tex:155`). -/
public noncomputable abbrev spbwSigma {R A : Type*} [Ring R] [Ring A] {ι : R →+* A}
    {n : ℕ} {x : Fin n → A} (h : IsSPBWExtension ι n x) (i : Fin n) : R →+* R :=
  h.sigma i

/-- Twisting `σ_i`-derivation `δ_i : R →+ R` (`main.tex:155`). -/
public noncomputable abbrev spbwDelta {R A : Type*} [Ring R] [Ring A] {ι : R →+* A}
    {n : ℕ} {x : Fin n → A} (h : IsSPBWExtension ι n x) (i : Fin n) : R →+ R :=
  h.delta i

/-- Quasi-commutative skew PBW extension (Definition 2.2(i), `main.tex:160–165`). -/
public abbrev IsSPBWQuasiCommutative {R A : Type*} [Ring R] [Ring A] {ι : R →+* A}
    {n : ℕ} {x : Fin n → A} (h : IsSPBWExtension ι n x) : Prop :=
  h.IsQuasiCommutative

/-- Bijective skew PBW extension (Definition 2.2(ii), `main.tex:167`). -/
public abbrev IsSPBWBijective {R A : Type*} [Ring R] [Ring A] {ι : R →+* A}
    {n : ℕ} {x : Fin n → A} (h : IsSPBWExtension ι n x) : Prop :=
  h.IsBijective

/-- Skew PBW extension of derivation type (Definition 2.2(iii), `main.tex:169`). -/
public abbrev IsSPBWDerivationType {R A : Type*} [Ring R] [Ring A] {ι : R →+* A}
    {n : ℕ} {x : Fin n → A} (h : IsSPBWExtension ι n x) : Prop :=
  h.IsDerivationType

/-- Skew PBW extension of endomorphism type (Definition 2.2(iii), `main.tex:169`). -/
public abbrev IsSPBWEndomorphismType {R A : Type*} [Ring R] [Ring A] {ι : R →+* A}
    {n : ℕ} {x : Fin n → A} (h : IsSPBWExtension ι n x) : Prop :=
  h.IsEndomorphismType

/-- Semi-commutative skew PBW extension (Definition 2.2(iv), `main.tex:170`). -/
public abbrev IsSPBWSemiCommutative {R A : Type*} [Ring R] [Ring A] {ι : R →+* A}
    {n : ℕ} {x : Fin n → A} (h : IsSPBWExtension ι n x) : Prop :=
  h.IsSemiCommutative

/-! ### Section 2.2: Differential and Integral Calculi (Definitions 2.4–2.10, Props 2.8–2.9) -/

/-- Differential graded `k`-algebra `(Ω, d)` (Definition 2.4(i), `main.tex:254`). -/
public abbrev IsDGAlgebra {k : Type u} [CommRing k] {Ω : Type w} [Ring Ω] [Algebra k Ω]
    (𝒜 : ℤ → Submodule k Ω) [GradedAlgebra 𝒜] (d : Ω →ₗ[k] Ω) : Prop :=
  TauCeti.IsDGAlgebra 𝒜 d

/-- Differential calculus `(Ω A, d)` over a `k`-algebra `A` (Definition 2.4(ii), `main.tex:256`). -/
public abbrev IsDifferentialCalculus {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
    {Ω : Type w} [Ring Ω] [Algebra k Ω] (ι : A →ₐ[k] Ω) (𝒜 : ℤ → Submodule k Ω)
    [GradedAlgebra 𝒜] (d : Ω →ₗ[k] Ω) : Prop :=
  DifferentialCalculus.IsDifferentialCalculus ι 𝒜 d

/-- Connectedness `ker(d|_{Ω^0 A}) = k` of a differential calculus (Definition 2.4(ii),
`main.tex:256`). -/
public abbrev IsConnectedCalculus {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
    {Ω : Type w} [Ring Ω] [Algebra k Ω] (ι : A →ₐ[k] Ω) (d : Ω →ₗ[k] Ω) : Prop :=
  DifferentialCalculus.IsConnected ι d

/-- Dimension `n` of a differential calculus (Definition 2.4(iii), `main.tex:258`). -/
public abbrev HasCalculusDimension {k : Type u} [CommRing k] {Ω : Type w} [Ring Ω] [Algebra k Ω]
    (𝒜 : ℤ → Submodule k Ω) (n : ℕ) : Prop :=
  DifferentialCalculus.HasDimension 𝒜 n

/-- Volume form `ω ∈ Ω^n A` (Definition 2.4(iii), `main.tex:258–262`). -/
public abbrev IsVolumeForm {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
    {Ω : Type w} [Ring Ω] [Algebra k Ω] (ι : A →ₐ[k] Ω) (𝒜 : ℤ → Submodule k Ω)
    (n : ℕ) (ω : Ω) : Prop :=
  DifferentialCalculus.IsVolumeForm ι 𝒜 n ω

/-- Right `A`-linear trivialization `π_ω : Ω^n A → A` (`main.tex:264–267`). -/
public noncomputable abbrev piVolumeForm {k : Type u} [CommRing k] {A : Type v} [Ring A]
    [Algebra k A] {Ω : Type w} [Ring Ω] [Algebra k Ω] {ι : A →ₐ[k] Ω}
    {𝒜 : ℤ → Submodule k Ω} {n : ℕ} {ω : Ω} (hω : IsVolumeForm ι 𝒜 n ω)
    (η : 𝒜 n) : A :=
  DifferentialCalculus.piVolume hω η

/-- Nakayama/twisting automorphism `ν_ω : A ≃ₐ[k] A` associated to a volume form `ω`
(`main.tex:269–274`). -/
public noncomputable abbrev nuVolumeEquiv {k : Type u} [CommRing k] {A : Type v} [Ring A]
    [Algebra k A] {Ω : Type w} [Ring Ω] [Algebra k Ω] {ι : A →ₐ[k] Ω}
    {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω}
    (hc : IsDifferentialCalculus ι 𝒜 d) {n : ℕ} {ω : Ω}
    (hω : IsVolumeForm ι 𝒜 n ω) : A ≃ₐ[k] A :=
  DifferentialCalculus.nuVolume hc hω

/-- Space of integral `m`-forms `ℐ_m A = Hom_A(Ω^m A, A)` (`main.tex:278–286`). -/
public abbrev IntegralForm {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
    {Ω : Type w} [Ring Ω] [Algebra k Ω] (ι : A →ₐ[k] Ω) (𝒜 : ℤ → Submodule k Ω)
    [GradedAlgebra 𝒜] (m : ℕ) : Type _ :=
  DifferentialCalculus.IntegralForm ι 𝒜 m

/-- Divergence (hom-connection) `∇ : ℐ_1 A → A` (Definition 2.5, `main.tex:288–293`). -/
public abbrev Divergence {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
    {Ω : Type w} [Ring Ω] [Algebra k Ω] {ι : A →ₐ[k] Ω} (𝒜 : ℤ → Submodule k Ω)
    [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d) : Type _ :=
  DifferentialCalculus.Divergence hc

/-- Higher-degree divergence operator `∇_n : ℐ_{n+1} A → ℐ_n A` (`main.tex:295–303`). -/
public abbrev higherDivergence {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
    {Ω : Type w} [Ring Ω] [Algebra k Ω] {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω}
    [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω} {hc : IsDifferentialCalculus ι 𝒜 d}
    (nab : Divergence 𝒜 hc) (n : ℕ) :
    IntegralForm ι 𝒜 (n + 1) →ₗ[k] IntegralForm ι 𝒜 n :=
  DifferentialCalculus.Divergence.higherDivergence nab n

/-- Brzeziński (2008, Lemma 3.2) Leibniz rule for higher divergences (`main.tex:305–310`). -/
public theorem higherDivergence_leibniz {k : Type u} [CommRing k] {A : Type v} [Ring A]
    [Algebra k A] {Ω : Type w} [Ring Ω] [Algebra k Ω] {ι : A →ₐ[k] Ω}
    {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω}
    {hc : IsDifferentialCalculus ι 𝒜 d} (nab : Divergence 𝒜 hc) {r m n : ℕ}
    (hr : m + (n + 1) = r) (φ : IntegralForm ι 𝒜 r) (ω : 𝒜 m) :
    higherDivergence nab n (DifferentialCalculus.IntegralForm.wedgeAct hr φ ω) =
      DifferentialCalculus.IntegralForm.wedgeAct (rfl : m + n = m + n)
        (higherDivergence nab (m + n)
          (DifferentialCalculus.IntegralForm.castEquiv (by omega : r = (m + n) + 1) φ)) ω +
        ((m + n : ℤ).negOnePow : ℤ) •
          DifferentialCalculus.IntegralForm.wedgeAct (by omega : (m + 1) + n = r) φ
            ⟨d ω.1, by simpa [Nat.cast_add] using hc.toIsDGAlgebra.map_mem ω.2⟩ :=
  DifferentialCalculus.Divergence.higherDivergence_wedgeAct nab hr φ ω

/-- Curvature `F = ∇ ∘ ∇_1 : ℐ_2 A → A` of a divergence (Definition 2.6, `main.tex:312–317`). -/
public noncomputable abbrev divergenceCurvature {k : Type u} [CommRing k] {A : Type v} [Ring A]
    [Algebra k A] {Ω : Type w} [Ring Ω] [Algebra k Ω] {ι : A →ₐ[k] Ω}
    {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω}
    {hc : IsDifferentialCalculus ι 𝒜 d} (nab : Divergence 𝒜 hc) :
    IntegralForm ι 𝒜 2 →ₗ[k] A :=
  DifferentialCalculus.Divergence.curvature nab

/-- Flatness `F = 0` of a divergence (Definition 2.6, `main.tex:316`). -/
public abbrev IsFlatDivergence {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
    {Ω : Type w} [Ring Ω] [Algebra k Ω] {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω}
    [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω} {hc : IsDifferentialCalculus ι 𝒜 d}
    (nab : Divergence 𝒜 hc) : Prop :=
  DifferentialCalculus.Divergence.IsFlat nab

/-- Flatness implies `∇_n ∘ ∇_{n+1} = 0` for all `n ∈ ℕ` (Definition 2.6, `main.tex:316`). -/
public theorem higherDivergence_comp_eq_zero {k : Type u} [CommRing k] {A : Type v} [Ring A]
    [Algebra k A] {Ω : Type w} [Ring Ω] [Algebra k Ω] {ι : A →ₐ[k] Ω}
    {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω}
    {hc : IsDifferentialCalculus ι 𝒜 d} {nab : Divergence 𝒜 hc}
    (hflat : IsFlatDivergence nab) (n : ℕ) :
    higherDivergence nab n ∘ₗ higherDivergence nab (n + 1) = 0 :=
  DifferentialCalculus.Divergence.higherDivergence_comp_eq_zero hflat n

/-- Integrability of an `n`-dimensional differential calculus (Definition 2.7,
`main.tex:325–336`). -/
public abbrev IsIntegrableCalculus {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
    {Ω : Type w} [Ring Ω] [Algebra k Ω] {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω}
    [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d) (n : ℕ) : Prop :=
  DifferentialCalculus.IsIntegrable hc n

/-- Characterization of integrable differential calculi (Proposition 2.8, `main.tex:342–367`). -/
public theorem integrableCalculus_tfae {k : Type u} [CommRing k] {A : Type v} [Ring A]
    [Algebra k A] {Ω : Type w} [Ring Ω] [Algebra k Ω] {ι : A →ₐ[k] Ω}
    {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω}
    (hc : IsDifferentialCalculus ι 𝒜 d) {n : ℕ} (hn : HasCalculusDimension 𝒜 n) :
    List.TFAE
      [ IsIntegrableCalculus hc n,
        ∃ (ν : A ≃ₐ[k] A) (Θ : ∀ m : ℕ, m ≤ n → (𝒜 m ≃ₗ[k] IntegralForm ι 𝒜 (n - m))),
          (∀ (m : ℕ) (hm : m ≤ n), DifferentialCalculus.IsTwistedBimoduleEquiv hc ν (Θ m hm)) ∧
          (∀ (p q : ℕ) (hpq : p + q ≤ n) (ω' : 𝒜 p) (ω'' : 𝒜 q),
            Θ (p + q) hpq ⟨ω'.1 * ω''.1, by
              rw [Nat.cast_add]; exact SetLike.mul_mem_graded ω'.2 ω''.2⟩ =
              ((((n : ℤ) - 1) * (q : ℤ)).negOnePow : ℤ) •
                DifferentialCalculus.IntegralForm.wedgeAct (by omega : q + (n - (p + q)) = n - p)
                  (Θ p (by omega) ω') ω''),
        ∃ (ν : A ≃ₐ[k] A) (ϑ : IntegralForm ι 𝒜 n),
          (∀ (a : A) (x : 𝒜 n), ϑ ⟨ι a * x.1, by
              simpa only [zero_add] using
                SetLike.mul_mem_graded (DifferentialCalculus.ι_mem_degZero hc a) x.2⟩ =
              ν a * ϑ x) ∧
          (∀ (m : ℕ) (_hm : m ≤ n), Function.Bijective (fun ω' : 𝒜 m ↦
            DifferentialCalculus.IntegralForm.wedgeAct (by omega : m + (n - m) = n) ϑ ω')),
        ∃ (ω : Ω) (hω : IsVolumeForm ι 𝒜 n ω),
          ∀ (m : ℕ) (_hm : m < n), Function.Bijective (fun ω' : 𝒜 m ↦
            DifferentialCalculus.IntegralForm.wedgeAct (by omega : m + (n - m) = n)
              (DifferentialCalculus.piVolumeIntegralForm hc hω) ω') ] :=
  DifferentialCalculus.isIntegrable_tfae hc hn

/-- Projectivity of `Ω^m A` as a right `A`-module from a finite dual-form pair
(Proposition 2.9(1), `main.tex:457–460`). -/
public theorem rightDegreePiece_projective_of_dualFormPair {k : Type u} [CommRing k]
    {A : Type v} [Ring A] [Algebra k A] {Ω : Type w} [Ring Ω] [Algebra k Ω]
    {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω}
    (hc : IsDifferentialCalculus ι 𝒜 d) {n m : ℕ} (hm : m ≤ n) {ω : Ω}
    (hω : IsVolumeForm ι 𝒜 n ω) {N : ℕ} (ωs : Fin N → 𝒜 m) (ωbars : Fin N → 𝒜 ↑(n - m))
    (hsum : ∀ (x : 𝒜 m),
      (∑ i : Fin N, (ωs i).1 * ι (piVolumeForm hω ⟨(ωbars i).1 * x.1, by
        have hdeg : (↑n : ℤ) = ↑(n - m) + ↑m := by zify [hm]; ring
        rw [hdeg]; exact SetLike.mul_mem_graded (ωbars i).2 x.2⟩)) = x.1) :
    Module.Projective Aᵐᵒᵖ (DifferentialCalculus.RightDegreePiece hc m) :=
  DifferentialCalculus.projective_of_dualFormPair hc hm hω ωs ωbars hsum

/-- Finite generation of `Ω^m A` as a right `A`-module from a finite dual-form pair
(Proposition 2.9(1), `main.tex:457–460`). -/
public theorem rightDegreePiece_finite_of_dualFormPair {k : Type u} [CommRing k]
    {A : Type v} [Ring A] [Algebra k A] {Ω : Type w} [Ring Ω] [Algebra k Ω]
    {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω}
    (hc : IsDifferentialCalculus ι 𝒜 d) {n m : ℕ} (hm : m ≤ n) {ω : Ω}
    (hω : IsVolumeForm ι 𝒜 n ω) {N : ℕ} (ωs : Fin N → 𝒜 m) (ωbars : Fin N → 𝒜 ↑(n - m))
    (hsum : ∀ (x : 𝒜 m),
      (∑ i : Fin N, (ωs i).1 * ι (piVolumeForm hω ⟨(ωbars i).1 * x.1, by
        have hdeg : (↑n : ℤ) = ↑(n - m) + ↑m := by zify [hm]; ring
        rw [hdeg]; exact SetLike.mul_mem_graded (ωbars i).2 x.2⟩)) = x.1) :
    Module.Finite Aᵐᵒᵖ (DifferentialCalculus.RightDegreePiece hc m) :=
  DifferentialCalculus.finite_of_dualFormPair hc hm hω ωs ωbars hsum

/-- Projectivity of `Ω^m A` as a left `A`-module from a finite dual-form pair
(Proposition 2.9(2), `main.tex:462–468`). -/
public theorem leftDegreePiece_projective_of_dualFormPair {k : Type u} [CommRing k]
    {A : Type v} [Ring A] [Algebra k A] {Ω : Type w} [Ring Ω] [Algebra k Ω]
    {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω}
    (hc : IsDifferentialCalculus ι 𝒜 d) {n m : ℕ} (hm : m ≤ n) {ω : Ω}
    (hω : IsVolumeForm ι 𝒜 n ω) {N : ℕ} (ωs : Fin N → 𝒜 ↑(n - m)) (ωbars : Fin N → 𝒜 m)
    (hsum : ∀ (x : 𝒜 m),
      (∑ i : Fin N, ι ((nuVolumeEquiv hc hω).symm (piVolumeForm hω ⟨x.1 * (ωs i).1, by
        have hdeg : (↑n : ℤ) = ↑m + ↑(n - m) := by zify [hm]; ring
        rw [hdeg]; exact SetLike.mul_mem_graded x.2 (ωs i).2⟩)) * (ωbars i).1) = x.1) :
    Module.Projective A (DifferentialCalculus.LeftDegreePiece hc m) :=
  DifferentialCalculus.projective_left_of_dualFormPair hc hm hω ωs ωbars hsum

/-- Finite generation of `Ω^m A` as a left `A`-module from a finite dual-form pair
(Proposition 2.9(2), `main.tex:462–468`). -/
public theorem leftDegreePiece_finite_of_dualFormPair {k : Type u} [CommRing k]
    {A : Type v} [Ring A] [Algebra k A] {Ω : Type w} [Ring Ω] [Algebra k Ω]
    {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω}
    (hc : IsDifferentialCalculus ι 𝒜 d) {n m : ℕ} (hm : m ≤ n) {ω : Ω}
    (hω : IsVolumeForm ι 𝒜 n ω) {N : ℕ} (ωs : Fin N → 𝒜 ↑(n - m)) (ωbars : Fin N → 𝒜 m)
    (hsum : ∀ (x : 𝒜 m),
      (∑ i : Fin N, ι ((nuVolumeEquiv hc hω).symm (piVolumeForm hω ⟨x.1 * (ωs i).1, by
        have hdeg : (↑n : ℤ) = ↑m + ↑(n - m) := by zify [hm]; ring
        rw [hdeg]; exact SetLike.mul_mem_graded x.2 (ωs i).2⟩)) * (ωbars i).1) = x.1) :
    Module.Finite A (DifferentialCalculus.LeftDegreePiece hc m) :=
  DifferentialCalculus.finite_left_of_dualFormPair hc hm hω ωs ωbars hsum

/-- Integrability and two-sided finite projectiveness of all homogeneous degree pieces from finite
dual-form decompositions (Proposition 2.9(2), `main.tex:462–468`). -/
public theorem integrable_of_dualFormPairs {k : Type u} [CommRing k] {A : Type v} [Ring A]
    [Algebra k A] {Ω : Type w} [Ring Ω] [Algebra k Ω] {ι : A →ₐ[k] Ω}
    {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω}
    (hc : IsDifferentialCalculus ι 𝒜 d) {n : ℕ} (hn : HasCalculusDimension 𝒜 n)
    {ω : Ω} (hω : IsVolumeForm ι 𝒜 n ω) {N : ℕ}
    (ωs : ∀ m : ℕ, Fin N → 𝒜 m) (ωbars : ∀ m : ℕ, Fin N → 𝒜 m)
    (hsum1 : ∀ (m : ℕ), 1 ≤ m → ∀ (_hmn : m < n), ∀ (x : 𝒜 m),
      (∑ i : Fin N, (ωs m i).1 * ι (piVolumeForm hω ⟨(ωbars (n - m) i).1 * x.1, by
        have hdeg : (↑n : ℤ) = ↑(n - m) + ↑m := by omega
        rw [hdeg]; exact SetLike.mul_mem_graded (ωbars (n - m) i).2 x.2⟩)) = x.1)
    (hsum2 : ∀ (m : ℕ), 1 ≤ m → ∀ (_hmn : m < n), ∀ (x : 𝒜 m),
      (∑ i : Fin N, ι ((nuVolumeEquiv hc hω).symm (piVolumeForm hω ⟨x.1 * (ωs (n - m) i).1, by
        have hdeg : (↑n : ℤ) = ↑m + ↑(n - m) := by omega
        rw [hdeg]; exact SetLike.mul_mem_graded x.2 (ωs (n - m) i).2⟩)) *
          (ωbars m i).1) = x.1) :
    IsIntegrableCalculus hc n ∧ ∀ m : ℕ,
      Module.Finite Aᵐᵒᵖ (DifferentialCalculus.RightDegreePiece hc m) ∧
      Module.Projective Aᵐᵒᵖ (DifferentialCalculus.RightDegreePiece hc m) ∧
      Module.Finite A (DifferentialCalculus.LeftDegreePiece hc m) ∧
      Module.Projective A (DifferentialCalculus.LeftDegreePiece hc m) :=
  DifferentialCalculus.integrable_of_dualFormPairs hc hn hω ωs ωbars hsum1 hsum2

/-- Differential smoothness of an affine `k`-algebra (Definition 2.10, `main.tex:480–482`). -/
public abbrev IsDifferentiallySmooth (k : Type u) (A : Type v) [Field k] [Ring A]
    [Algebra k A] : Prop :=
  DifferentialCalculus.IsDifferentiallySmooth k A

end Papers.arxiv_2409_18947
