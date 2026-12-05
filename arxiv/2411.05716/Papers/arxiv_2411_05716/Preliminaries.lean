module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basdouri Imed, Bouzid Mosbahi,
   "Classification of ($\rho,\tau,\sigma$)-derivations of two-dimensional left-symmetric
   dialgebras", arXiv:2411.05716, https://arxiv.org/abs/2411.05716. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Dialgebra.LeftSymmetric
public import PaperLib.Algebra.Dialgebra.GeneralizedDerivation
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Preliminaries on Left-Symmetric Dialgebras and $(\rho, \tau, \sigma)$-Derivations

Formalization of Sections 2 and 3 of Basdouri Imed and Bouzid Mosbahi,
*Classification of $(\rho,\tau,\sigma)$-derivations of two-dimensional left-symmetric dialgebras*
(`arXiv:2411.05716v1`), instantiated on the canonical dialgebra carriers from
`PaperLib.Algebra.Dialgebra.{Basic,LeftSymmetric,GeneralizedDerivation}` and Mathlib's
`MvPolynomial (Fin 2) K`.

## Main declarations

- `Papers.arxiv_2411_05716.diassociative_is_leftSymmetric`
- `Papers.arxiv_2411_05716.dialgebraEquiv_of_bijective`
- `Papers.arxiv_2411_05716.preLie_is_leftSymmetricDialgebra`,
  `Papers.arxiv_2411_05716.assocAlgebra_is_leftSymmetricDialgebra`
- `Papers.arxiv_2411_05716.BivariatePolyDialgebra`,
  `Papers.arxiv_2411_05716.BivariatePolyDialgebra.instDiassociativeRing`,
  `Papers.arxiv_2411_05716.BivariatePolyDialgebra.instLeftSymmetricDialgebraRing`
- `Papers.arxiv_2411_05716.RhoTauSigmaDer`,
  `Papers.arxiv_2411_05716.rhoTauSigmaDer_eq_one_div_of_ne_zero`,
  `Papers.arxiv_2411_05716.rhoTauSigmaDer_zero_eq_zero_one_div`,
  `Papers.arxiv_2411_05716.rhoTauSigmaDer_zero_zero_eq_zero_zero_one`,
  `Papers.arxiv_2411_05716.rhoTauSigmaDer_zero_zero_zero_eq_top`
- `Papers.arxiv_2411_05716.commutator_mem_rhoTauSigmaDer`,
  `Papers.arxiv_2411_05716.finrank_rhoTauSigmaDer_eq_of_equiv`,
  `Papers.arxiv_2411_05716.mem_rhoTauSigmaDer_iff_basis`

## Source correspondence

- `main.tex` (`arXiv:2411.05716v1`):
  - Section 2, Definition 2.1–2.2 (lines 139–162) — `diassociative_is_leftSymmetric`
  - Section 2, Definition 2.3 & Remark 2.4 (lines 166–176) — `dialgebraEquiv_of_bijective`
  - Section 2, Example 2.5 (lines 178–184) — `preLie_is_leftSymmetricDialgebra`,
    `assocAlgebra_is_leftSymmetricDialgebra`
  - Section 2, Example 2.6 (lines 185–198) — `BivariatePolyDialgebra`
  - Section 2, Definition 2.7–2.8 (lines 201–211) — `mem_rhoTauSigmaDer_one_one_one`,
    `DialgebraModule.IsCharacteristicallyNilpotent`
  - Section 3, Definition 3.1 (lines 216–229) — `RhoTauSigmaDer`
  - Section 3, Proposition 3.2 (lines 230–273) — `rhoTauSigmaDer_eq_one_div_of_ne_zero`,
    `rhoTauSigmaDer_zero_eq_zero_one_div`, `rhoTauSigmaDer_zero_zero_eq_zero_zero_one`,
    `rhoTauSigmaDer_zero_zero_zero_eq_top`, and the 8 normalized family characterizations
  - Section 3, Proposition 3.3 (lines 275–327) — `commutator_mem_rhoTauSigmaDer`
  - Section 3, Remark 3.4 (lines 329–332) — `finrank_rhoTauSigmaDer_eq_of_equiv`
  - Section 4, structure-constant system (lines 337–349) — `mem_rhoTauSigmaDer_iff_basis`

## Formalization Notes

- Example 2.6 (`main.tex:190–194`) exhibits a typographical self-reference in the formulas for
  $\dashv$ and $\vdash$ on $\mathbb{K}[p, q]$; `BivariatePolyDialgebra` formalizes the standard
  diagonal-evaluation products $\phi(p,q)\psi(q,q)$ and $\phi(q,q)\psi(p,q)$ over any commutative
  ring `K`.
- Proposition 3.2 (`main.tex:237, 240, 256`) omits a minus sign in the $(0, 1, 1)$ and
  $(0, 1, \delta)$ characterizations and omits dividing $\sigma$ by $\rho$ in line 256; the true
  identities are formalized here (see `README.md#formalization-notes` for counterexamples).
-/

public section

namespace Papers.arxiv_2411_05716

open DialgebraModule DialgebraRing LeftSymmetricDialgebraRing

universe u v w

/-! ### 1. Section 2: Diassociative and left-symmetric dialgebras, morphisms, and examples -/

/-- Every diassociative ring is canonically a left-symmetric dialgebra ring (Section 2,
Definitions 2.1 and 2.2). -/
@[instance_reducible]
def diassociative_is_leftSymmetric (S : Type v) [DiassociativeRing S] :
    LeftSymmetricDialgebraRing S :=
  DiassociativeRing.toLeftSymmetricDialgebraRing S

/-- A bijective dialgebra homomorphism over a commutative ring `R` promotes canonically to a
dialgebra isomorphism `DialgebraEquiv R S S'` (Section 2, Definition 2.3 and Remark 2.4). -/
noncomputable def dialgebraEquiv_of_bijective {R : Type u} {S : Type v} {S' : Type w}
    [CommRing R] [DialgebraRing S] [DialgebraModule R S]
    [DialgebraRing S'] [DialgebraModule R S']
    (π : DialgebraHom R S S') (hbij : Function.Bijective π) :
    DialgebraEquiv R S S' where
  toLinearEquiv := LinearEquiv.ofBijective (π : S →ₗ[R] S') hbij
  map_dashv' x y := π.map_dashv x y
  map_vdash' x y := π.map_vdash x y

/-- Every left pre-Lie ring defines a left-symmetric dialgebra via `x ⊣ y = x * y`
and `x ⊢ y = x * y` (Section 2, Example 2.5). -/
@[instance_reducible]
def preLie_is_leftSymmetricDialgebra (S : Type v) [LeftPreLieRing S] :
    LeftSymmetricDialgebraRing (PreLieAsDialgebra S) :=
  LeftPreLieRing.toLeftSymmetricDialgebraRing S

/-- Every associative ring defines a diassociative (hence left-symmetric) dialgebra
via `x ⊣ y = x * y` and `x ⊢ y = x * y` (Section 2, Example 2.5). -/
@[instance_reducible]
def assocAlgebra_is_leftSymmetricDialgebra (S : Type v) [Ring S] :
    LeftSymmetricDialgebraRing (AssocAsDialgebra S) :=
  @DiassociativeRing.toLeftSymmetricDialgebraRing (AssocAsDialgebra S)
    (NonUnitalRing.toDiassociativeRing S)

/-- Wrapper carrying the left-symmetric dialgebra structure on bivariate polynomials `K[p, q]`
(`MvPolynomial (Fin 2) K`) with left product `φ ⊣ ψ = φ(p, q) * ψ(q, q)` and right product
`φ ⊢ ψ = φ(q, q) * ψ(p, q)` (Section 2, Example 2.6). -/
@[ext]
structure BivariatePolyDialgebra (K : Type u) [CommRing K] : Type u where
  /-- Underlying bivariate polynomial in `MvPolynomial (Fin 2) K`. -/
  toPoly : MvPolynomial (Fin 2) K

namespace BivariatePolyDialgebra

variable {K : Type u} [CommRing K]

/-- Embed a bivariate polynomial into `BivariatePolyDialgebra K`. -/
def of (φ : MvPolynomial (Fin 2) K) : BivariatePolyDialgebra K := ⟨φ⟩

@[simp]
theorem toPoly_of (φ : MvPolynomial (Fin 2) K) : (of φ).toPoly = φ := by rfl

@[simp]
theorem of_toPoly (φ : BivariatePolyDialgebra K) : of φ.toPoly = φ := by rfl

noncomputable instance instAddCommGroup : AddCommGroup (BivariatePolyDialgebra K) where
  add a b := ⟨a.toPoly + b.toPoly⟩
  add_assoc a b c := BivariatePolyDialgebra.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add a := BivariatePolyDialgebra.ext (zero_add _)
  add_zero a := BivariatePolyDialgebra.ext (add_zero _)
  nsmul n a := ⟨n • a.toPoly⟩
  nsmul_zero a := BivariatePolyDialgebra.ext (zero_nsmul _)
  nsmul_succ n a := BivariatePolyDialgebra.ext (succ_nsmul _ _)
  neg a := ⟨-a.toPoly⟩
  zsmul z a := ⟨z • a.toPoly⟩
  zsmul_zero' a := BivariatePolyDialgebra.ext (zero_zsmul _)
  zsmul_succ' n a := BivariatePolyDialgebra.ext (SubNegMonoid.zsmul_succ' n a.toPoly)
  zsmul_neg' n a := BivariatePolyDialgebra.ext (SubNegMonoid.zsmul_neg' n a.toPoly)
  neg_add_cancel a := BivariatePolyDialgebra.ext (neg_add_cancel _)
  add_comm a b := BivariatePolyDialgebra.ext (add_comm _ _)

@[simp] theorem toPoly_zero : (0 : BivariatePolyDialgebra K).toPoly = 0 := by rfl
@[simp] theorem toPoly_add (a b : BivariatePolyDialgebra K) :
    (a + b).toPoly = a.toPoly + b.toPoly := by rfl
@[simp] theorem toPoly_neg (a : BivariatePolyDialgebra K) : (-a).toPoly = -a.toPoly := by rfl
@[simp] theorem toPoly_sub (a b : BivariatePolyDialgebra K) :
    (a - b).toPoly = a.toPoly - b.toPoly := by
  rw [sub_eq_add_neg, toPoly_add, toPoly_neg, ← sub_eq_add_neg]

noncomputable instance instModule : Module K (BivariatePolyDialgebra K) where
  smul r a := ⟨r • a.toPoly⟩
  one_smul _ := BivariatePolyDialgebra.ext (one_smul _ _)
  mul_smul _ _ _ := BivariatePolyDialgebra.ext (mul_smul _ _ _)
  smul_zero _ := BivariatePolyDialgebra.ext (smul_zero _)
  smul_add _ _ _ := BivariatePolyDialgebra.ext (smul_add _ _ _)
  add_smul _ _ _ := BivariatePolyDialgebra.ext (add_smul _ _ _)
  zero_smul _ := BivariatePolyDialgebra.ext (zero_smul _ _)

@[simp] theorem toPoly_smul (r : K) (a : BivariatePolyDialgebra K) :
    (r • a).toPoly = r • a.toPoly := by rfl

/-- Diagonal evaluation `φ(p, q) ↦ φ(q, q)` sending both variables `0, 1 : Fin 2` to `X 1`. -/
noncomputable def evalDiag : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  MvPolynomial.aeval (fun _ : Fin 2 ↦ MvPolynomial.X 1)

@[simp]
theorem evalDiag_evalDiag (φ : MvPolynomial (Fin 2) K) :
    evalDiag (evalDiag φ) = evalDiag φ := by
  have h : evalDiag.comp evalDiag = evalDiag (K := K) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [evalDiag]
  exact AlgHom.congr_fun h φ

/-- Dialgebra ring structure on `BivariatePolyDialgebra K` given by
`φ ⊣ ψ = φ(p, q) * ψ(q, q)` and `φ ⊢ ψ = φ(q, q) * ψ(p, q)`. -/
noncomputable instance instDialgebraRing : DialgebraRing (BivariatePolyDialgebra K) where
  dashv φ ψ := ⟨φ.toPoly * evalDiag ψ.toPoly⟩
  vdash φ ψ := ⟨evalDiag φ.toPoly * ψ.toPoly⟩
  add_dashv _ _ _ := BivariatePolyDialgebra.ext (add_mul _ _ _)
  dashv_add _ _ _ := BivariatePolyDialgebra.ext (by simp [mul_add])
  add_vdash _ _ _ := BivariatePolyDialgebra.ext (by simp [add_mul])
  vdash_add _ _ _ := BivariatePolyDialgebra.ext (mul_add _ _ _)

@[simp]
theorem toPoly_dashv (φ ψ : BivariatePolyDialgebra K) :
    (DialgebraRing.dashv φ ψ).toPoly = φ.toPoly * evalDiag ψ.toPoly := by rfl

@[simp]
theorem toPoly_vdash (φ ψ : BivariatePolyDialgebra K) :
    (DialgebraRing.vdash φ ψ).toPoly = evalDiag φ.toPoly * ψ.toPoly := by rfl

/-- `K`-dialgebra module structure on `BivariatePolyDialgebra K`. -/
noncomputable instance instDialgebraModule : DialgebraModule K (BivariatePolyDialgebra K) where
  smul_dashv _ _ _ := BivariatePolyDialgebra.ext (smul_mul_assoc _ _ _)
  dashv_smul _ _ _ := BivariatePolyDialgebra.ext (by simp)
  smul_vdash _ _ _ := BivariatePolyDialgebra.ext (by simp)
  vdash_smul _ _ _ := BivariatePolyDialgebra.ext (mul_smul_comm _ _ _)

/-- `BivariatePolyDialgebra K` is a diassociative ring. -/
noncomputable instance instDiassociativeRing : DiassociativeRing (BivariatePolyDialgebra K) where
  dashv_assoc _ _ _ := BivariatePolyDialgebra.ext (by simp [mul_assoc])
  dashv_dashv_eq_dashv_vdash' _ _ _ := BivariatePolyDialgebra.ext (by simp)
  vdash_dashv _ _ _ := BivariatePolyDialgebra.ext (by simp [mul_assoc])
  vdash_vdash_eq_dashv_vdash' _ _ _ := BivariatePolyDialgebra.ext (by simp)
  vdash_assoc _ _ _ := BivariatePolyDialgebra.ext (by simp [mul_assoc])

/-- Consequently `BivariatePolyDialgebra K` is a left-symmetric dialgebra ring. -/
noncomputable instance instLeftSymmetricDialgebraRing :
    LeftSymmetricDialgebraRing (BivariatePolyDialgebra K) :=
  DiassociativeRing.toLeftSymmetricDialgebraRing (BivariatePolyDialgebra K)

end BivariatePolyDialgebra

/-! ### 2. Section 3: $(\rho, \tau, \sigma)$-derivations of left-symmetric dialgebras -/

section RhoTauSigma

variable (K : Type u) (S : Type v) [CommRing K] [DialgebraRing S] [DialgebraModule K S]

/-- The `K`-submodule $\mathrm{Der}_{(\rho,\tau,\sigma)}(S) \subseteq \mathrm{End}_K(S)$ of
$(\rho,\tau,\sigma)$-derivations of a left-symmetric dialgebra `S` (Section 3, Definition 3.1). -/
def RhoTauSigmaDer (ρ τ σ : K) : Submodule K (Module.End K S) :=
  rhoTauSigmaDerivationSubmodule K S ρ τ σ

variable {K S}

/-- Membership characterization for `RhoTauSigmaDer`. -/
@[simp, grind =]
theorem mem_rhoTauSigmaDer_iff {ρ τ σ : K} {d : Module.End K S} :
    d ∈ RhoTauSigmaDer K S ρ τ σ ↔
      (∀ x y : S,
        ρ • d (DialgebraRing.dashv x y) =
          τ • DialgebraRing.dashv (d x) y + σ • DialgebraRing.dashv x (d y)) ∧
      (∀ x y : S,
        ρ • d (DialgebraRing.vdash x y) =
          τ • DialgebraRing.vdash (d x) y + σ • DialgebraRing.vdash x (d y)) :=
  mem_rhoTauSigmaDerivationSubmodule_iff.trans isRhoTauSigmaDerivation_iff

/-- Characterization of `(1, 1, 1)`-derivations (ordinary derivations) of `S` (Section 3,
Proposition 3.2(1)). -/
theorem mem_rhoTauSigmaDer_one_one_one {d : Module.End K S} :
    d ∈ RhoTauSigmaDer K S 1 1 1 ↔
      (∀ x y : S,
        d (DialgebraRing.dashv x y) =
          DialgebraRing.dashv (d x) y + DialgebraRing.dashv x (d y)) ∧
      (∀ x y : S,
        d (DialgebraRing.vdash x y) =
          DialgebraRing.vdash (d x) y + DialgebraRing.vdash x (d y)) :=
  mem_rhoTauSigmaDerivationSubmodule_one_one_one

/-- Characterization of `(1, 1, 0)`-derivations of `S` (Section 3, Proposition 3.2(2)). -/
theorem mem_rhoTauSigmaDer_one_one_zero {d : Module.End K S} :
    d ∈ RhoTauSigmaDer K S 1 1 0 ↔
      (∀ x y : S, d (DialgebraRing.dashv x y) = DialgebraRing.dashv (d x) y) ∧
      (∀ x y : S, d (DialgebraRing.vdash x y) = DialgebraRing.vdash (d x) y) :=
  mem_rhoTauSigmaDerivationSubmodule_one_one_zero

/-- Characterization of `(1, 0, 1)`-derivations of `S` (Section 3, Proposition 3.2(3)). -/
theorem mem_rhoTauSigmaDer_one_zero_one {d : Module.End K S} :
    d ∈ RhoTauSigmaDer K S 1 0 1 ↔
      (∀ x y : S, d (DialgebraRing.dashv x y) = DialgebraRing.dashv x (d y)) ∧
      (∀ x y : S, d (DialgebraRing.vdash x y) = DialgebraRing.vdash x (d y)) :=
  mem_rhoTauSigmaDerivationSubmodule_one_zero_one

/-- Characterization of `(1, 0, 0)`-derivations of `S` (Section 3, Proposition 3.2(4)). -/
theorem mem_rhoTauSigmaDer_one_zero_zero {d : Module.End K S} :
    d ∈ RhoTauSigmaDer K S 1 0 0 ↔
      (∀ x y : S, d (DialgebraRing.dashv x y) = 0) ∧
      (∀ x y : S, d (DialgebraRing.vdash x y) = 0) :=
  mem_rhoTauSigmaDerivationSubmodule_one_zero_zero

/-- Characterization of `(0, 1, 1)`-derivations of `S`: `d x ⊣ y + x ⊣ d y = 0` and
`d x ⊢ y + x ⊢ d y = 0` (Section 3, Proposition 3.2(5)). -/
theorem mem_rhoTauSigmaDer_zero_one_one {d : Module.End K S} :
    d ∈ RhoTauSigmaDer K S 0 1 1 ↔
      (∀ x y : S, DialgebraRing.dashv (d x) y + DialgebraRing.dashv x (d y) = 0) ∧
      (∀ x y : S, DialgebraRing.vdash (d x) y + DialgebraRing.vdash x (d y) = 0) :=
  mem_rhoTauSigmaDerivationSubmodule_zero_one_one

/-- Characterization of `(0, 0, 1)`-derivations of `S` (Section 3, Proposition 3.2(6)). -/
theorem mem_rhoTauSigmaDer_zero_zero_one {d : Module.End K S} :
    d ∈ RhoTauSigmaDer K S 0 0 1 ↔
      (∀ x y : S, DialgebraRing.dashv x (d y) = 0) ∧
      (∀ x y : S, DialgebraRing.vdash x (d y) = 0) :=
  mem_rhoTauSigmaDerivationSubmodule_zero_zero_one

/-- Characterization of `(0, 1, 0)`-derivations of `S` (Section 3, Proposition 3.2(7)). -/
theorem mem_rhoTauSigmaDer_zero_one_zero {d : Module.End K S} :
    d ∈ RhoTauSigmaDer K S 0 1 0 ↔
      (∀ x y : S, DialgebraRing.dashv (d x) y = 0) ∧
      (∀ x y : S, DialgebraRing.vdash (d x) y = 0) :=
  mem_rhoTauSigmaDerivationSubmodule_zero_one_zero

/-- Characterization of `(0, 1, δ)`-derivations of `S`: `d x ⊣ y + δ • (x ⊣ d y) = 0` and
`d x ⊢ y + δ • (x ⊢ d y) = 0` (Section 3, Proposition 3.2(8)). -/
theorem mem_rhoTauSigmaDer_zero_one_delta (δ : K) {d : Module.End K S} :
    d ∈ RhoTauSigmaDer K S 0 1 δ ↔
      (∀ x y : S, DialgebraRing.dashv (d x) y + δ • DialgebraRing.dashv x (d y) = 0) ∧
      (∀ x y : S, DialgebraRing.vdash (d x) y + δ • DialgebraRing.vdash x (d y) = 0) :=
  mem_rhoTauSigmaDerivationSubmodule_zero_one_smul δ

/-- At `(0, 0, 0)`, every linear endomorphism of `S` is a `(0, 0, 0)`-derivation (Section 3,
proof of Proposition 3.2). -/
theorem rhoTauSigmaDer_zero_zero_zero_eq_top :
    RhoTauSigmaDer K S 0 0 0 = ⊤ :=
  rhoTauSigmaDerivationSubmodule_zero_zero_zero_eq_top

/-- Commutator closure: if `d₁, d₂ ∈ Der_{(ρ,τ,σ)}(S)`, then `[d₁, d₂] = d₁ * d₂ - d₂ * d₁`
belongs to `Der_{(ρ^2,τ^2,σ^2)}(S)` (Section 3, Proposition 3.3). -/
theorem commutator_mem_rhoTauSigmaDer {ρ τ σ : K} {d₁ d₂ : Module.End K S}
    (hd₁ : d₁ ∈ RhoTauSigmaDer K S ρ τ σ) (hd₂ : d₂ ∈ RhoTauSigmaDer K S ρ τ σ) :
    d₁ * d₂ - d₂ * d₁ ∈ RhoTauSigmaDer K S (ρ ^ 2) (τ ^ 2) (σ ^ 2) :=
  commutator_mem_rhoTauSigmaDerivationSubmodule hd₁ hd₂

/-- Structure-constant matrix equations characterizing `RhoTauSigmaDer K S ρ τ σ` on a finite
basis `b` (Section 4, lines 337–349). -/
theorem mem_rhoTauSigmaDer_iff_basis {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K S) (ρ τ σ : K) (d : Module.End K S) :
    d ∈ RhoTauSigmaDer K S ρ τ σ ↔
      (∀ i j s : ι,
        ∑ t : ι,
          (ρ * b.repr (DialgebraRing.dashv (b i) (b j)) t * b.repr (d (b t)) s -
            τ * b.repr (d (b i)) t * b.repr (DialgebraRing.dashv (b t) (b j)) s -
            σ * b.repr (d (b j)) t * b.repr (DialgebraRing.dashv (b i) (b t)) s) = 0) ∧
      (∀ i j s : ι,
        ∑ t : ι,
          (ρ * b.repr (DialgebraRing.vdash (b i) (b j)) t * b.repr (d (b t)) s -
            τ * b.repr (d (b i)) t * b.repr (DialgebraRing.vdash (b t) (b j)) s -
            σ * b.repr (d (b j)) t * b.repr (DialgebraRing.vdash (b i) (b t)) s) = 0) :=
  mem_rhoTauSigmaDerivationSubmodule_iff_basis b ρ τ σ d

end RhoTauSigma

section FieldProperties

variable {K : Type u} [Field K] {S : Type v} {S' : Type w}
  [DialgebraRing S] [DialgebraModule K S]
  [DialgebraRing S'] [DialgebraModule K S']

/-- Over a field `K`, for `ρ ≠ 0`, `Der_{(ρ,τ,σ)}(S) = Der_{(1, τ/ρ, σ/ρ)}(S)` (Section 3,
proof of Proposition 3.2). -/
theorem rhoTauSigmaDer_eq_one_div_of_ne_zero {ρ : K} (hρ : ρ ≠ 0) (τ σ : K) :
    RhoTauSigmaDer K S ρ τ σ = RhoTauSigmaDer K S 1 (τ / ρ) (σ / ρ) :=
  rhoTauSigmaDerivationSubmodule_eq_one_div_of_ne_zero hρ τ σ

/-- Over a field `K`, for `τ ≠ 0`, `Der_{(0,τ,σ)}(S) = Der_{(0, 1, σ/τ)}(S)` (Section 3,
proof of Proposition 3.2). -/
theorem rhoTauSigmaDer_zero_eq_zero_one_div {τ : K} (hτ : τ ≠ 0) (σ : K) :
    RhoTauSigmaDer K S 0 τ σ = RhoTauSigmaDer K S 0 1 (σ / τ) :=
  rhoTauSigmaDerivationSubmodule_zero_eq_zero_one_div hτ σ

/-- Over a field `K`, for `σ ≠ 0`, `Der_{(0,0,σ)}(S) = Der_{(0, 0, 1)}(S)` (Section 3,
proof of Proposition 3.2). -/
theorem rhoTauSigmaDer_zero_zero_eq_zero_zero_one {σ : K} (hσ : σ ≠ 0) :
    RhoTauSigmaDer K S 0 0 σ = RhoTauSigmaDer K S 0 0 1 :=
  rhoTauSigmaDerivationSubmodule_zero_zero_eq_zero_zero_one hσ

/-- Isomorphism invariance of dimension: `dim_K Der_{(ρ,τ,σ)}(S) = dim_K Der_{(ρ,τ,σ)}(S')` for
any dialgebra equivalence `e : DialgebraEquiv K S S'` (Section 3, Remark 3.4). -/
theorem finrank_rhoTauSigmaDer_eq_of_equiv (e : DialgebraEquiv K S S') (ρ τ σ : K) :
    Module.finrank K (RhoTauSigmaDer K S ρ τ σ) =
      Module.finrank K (RhoTauSigmaDer K S' ρ τ σ) :=
  finrank_rhoTauSigmaDerivationSubmodule_eq_of_equiv e ρ τ σ

end FieldProperties

end Papers.arxiv_2411_05716
