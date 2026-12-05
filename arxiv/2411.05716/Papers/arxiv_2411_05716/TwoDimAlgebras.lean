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

public import Papers.arxiv_2411_05716.Preliminaries
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Two-Dimensional Left-Symmetric Dialgebras $L^1_2$–$L^6_2$ and Matrix Criteria

Formalization of the six two-dimensional left-symmetric dialgebra families $L^1_2(a, b)$,
$L^2_2(b, c)$, $L^3_2(b)$, $L^4_2(c)$, $L^5_2(a, c)$, and $L^6_2(a)$ from Section 4 (Theorem 4.1,
lines 351–360) of `arXiv:2411.05716v1`, modeled on the canonical two-dimensional vector space
`Fin 2 → K`, together with explicit matrix-entry characterizations and dimension formulas for
submodules of `Module.End K (Fin 2 → K)`.

## Main declarations

- `Papers.arxiv_2411_05716.TwoDimBase`, `Papers.arxiv_2411_05716.TwoDimBase.basis`,
  `Papers.arxiv_2411_05716.TwoDimBase.mkEnd`,
  `Papers.arxiv_2411_05716.TwoDimBase.finrank_eq_zero_of_eq_zero`,
  `Papers.arxiv_2411_05716.TwoDimBase.finrank_eq_one_of_param`,
  `Papers.arxiv_2411_05716.TwoDimBase.finrank_eq_two_of_param`
- `Papers.arxiv_2411_05716.L1Algebra` ($L^1_2(a, b)$),
  `Papers.arxiv_2411_05716.L2Algebra` ($L^2_2(b, c)$),
  `Papers.arxiv_2411_05716.L3Algebra` ($L^3_2(b)$),
  `Papers.arxiv_2411_05716.L4Algebra` ($L^4_2(c)$),
  `Papers.arxiv_2411_05716.L5Algebra` ($L^5_2(a, c)$),
  `Papers.arxiv_2411_05716.L6Algebra` ($L^6_2(a)$)

## Source correspondence

- `main.tex` (`arXiv:2411.05716v1`):
  - Section 4, Theorem 4.1 (lines 351–360) — `L1Algebra`, `L2Algebra`, `L3Algebra`, `L4Algebra`,
    `L5Algebra`, `L6Algebra` and their `LeftSymmetricDialgebraRing` instances and basis products.

## Formalization Notes

- Theorem 4.1 (`main.tex:351–360`) states that every two-dimensional left-symmetric dialgebra
  belongs to one of the six isomorphism classes $L^1_2$–$L^6_2$, omitting degenerate/associative
  cases such as the zero two-dimensional dialgebra `NullDialgebra (Fin 2 → K)` (see
  `ErrataCounterexamples.lean` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2411_05716

open DialgebraModule DialgebraRing LeftSymmetricDialgebraRing

universe u

/-! ### 1. Matrix coordinates and dimension helpers on `Fin 2 → K` -/

/-- Typeclass exposing a canonical linear equivalence between a two-dimensional `K`-module `S`
and `Fin 2 → K`, used to extract $2 \times 2$ matrix coordinates `(d₁₁, d₁₂, d₂₁, d₂₂)` of
endomorphisms `d : Module.End K S`. -/
class TwoDimBase (K : Type u) (S : Type u) [CommRing K] [AddCommGroup S] [Module K S] where
  /-- Coordinate equivalence `S ≃ₗ[K] (Fin 2 → K)`. -/
  coordEquiv : S ≃ₗ[K] (Fin 2 → K)

namespace TwoDimBase

variable {K : Type u} {S : Type u} [CommRing K] [AddCommGroup S] [Module K S] [TwoDimBase K S]

/-- First standard basis vector `e₁` of `S`. -/
def e₁ : S := (TwoDimBase.coordEquiv (K := K) (S := S)).symm (Pi.single 0 1)

/-- Second standard basis vector `e₂` of `S`. -/
def e₂ : S := (TwoDimBase.coordEquiv (K := K) (S := S)).symm (Pi.single 1 1)

/-- The `(1, 1)` matrix entry `d₁₁` of `d : Module.End K S` (coefficient of `e₁` in `d(e₁)`). -/
def m11 (d : Module.End K S) : K :=
  TwoDimBase.coordEquiv (d (e₁ (K := K))) 0

/-- The `(2, 1)` matrix entry `d₂₁` of `d : Module.End K S` (coefficient of `e₂` in `d(e₁)`). -/
def m21 (d : Module.End K S) : K :=
  TwoDimBase.coordEquiv (d (e₁ (K := K))) 1

/-- The `(1, 2)` matrix entry `d₁₂` of `d : Module.End K S` (coefficient of `e₁` in `d(e₂)`). -/
def m12 (d : Module.End K S) : K :=
  TwoDimBase.coordEquiv (d (e₂ (K := K))) 0

/-- The `(2, 2)` matrix entry `d₂₂` of `d : Module.End K S` (coefficient of `e₂` in `d(e₂)`). -/
def m22 (d : Module.End K S) : K :=
  TwoDimBase.coordEquiv (d (e₂ (K := K))) 1

@[simp]
theorem coordEquiv_e₁_zero : TwoDimBase.coordEquiv (K := K) (e₁ (K := K) (S := S)) 0 = 1 := by
  simp [e₁]

@[simp]
theorem coordEquiv_e₁_one : TwoDimBase.coordEquiv (K := K) (e₁ (K := K) (S := S)) 1 = 0 := by
  simp [e₁]

@[simp]
theorem coordEquiv_e₂_zero : TwoDimBase.coordEquiv (K := K) (e₂ (K := K) (S := S)) 0 = 0 := by
  simp [e₂]

@[simp]
theorem coordEquiv_e₂_one : TwoDimBase.coordEquiv (K := K) (e₂ (K := K) (S := S)) 1 = 1 := by
  simp [e₂]

theorem coordEquiv_d_e₁_zero (d : Module.End K S) :
    TwoDimBase.coordEquiv (K := K) (d (e₁ (K := K))) 0 = m11 d := by rfl

theorem coordEquiv_d_e₁_one (d : Module.End K S) :
    TwoDimBase.coordEquiv (K := K) (d (e₁ (K := K))) 1 = m21 d := by rfl

theorem coordEquiv_d_e₂_zero (d : Module.End K S) :
    TwoDimBase.coordEquiv (K := K) (d (e₂ (K := K))) 0 = m12 d := by rfl

theorem coordEquiv_d_e₂_one (d : Module.End K S) :
    TwoDimBase.coordEquiv (K := K) (d (e₂ (K := K))) 1 = m22 d := by rfl

@[simp]
theorem m11_zero : m11 (0 : Module.End K S) = 0 := by simp [m11]

@[simp]
theorem m21_zero : m21 (0 : Module.End K S) = 0 := by simp [m21]

@[simp]
theorem m12_zero : m12 (0 : Module.End K S) = 0 := by simp [m12]

@[simp]
theorem m22_zero : m22 (0 : Module.End K S) = 0 := by simp [m22]

@[simp]
theorem m11_add (d₁ d₂ : Module.End K S) : m11 (d₁ + d₂) = m11 d₁ + m11 d₂ := by simp [m11]

@[simp]
theorem m21_add (d₁ d₂ : Module.End K S) : m21 (d₁ + d₂) = m21 d₁ + m21 d₂ := by simp [m21]

@[simp]
theorem m12_add (d₁ d₂ : Module.End K S) : m12 (d₁ + d₂) = m12 d₁ + m12 d₂ := by simp [m12]

@[simp]
theorem m22_add (d₁ d₂ : Module.End K S) : m22 (d₁ + d₂) = m22 d₁ + m22 d₂ := by simp [m22]

@[simp]
theorem m11_smul (c : K) (d : Module.End K S) : m11 (c • d) = c * m11 d := by simp [m11]

@[simp]
theorem m21_smul (c : K) (d : Module.End K S) : m21 (c • d) = c * m21 d := by simp [m21]

@[simp]
theorem m12_smul (c : K) (d : Module.End K S) : m12 (c • d) = c * m12 d := by simp [m12]

@[simp]
theorem m22_smul (c : K) (d : Module.End K S) : m22 (c • d) = c * m22 d := by simp [m22]

/-- Construct the `K`-linear endomorphism of `S` with matrix `[[a₁₁, a₁₂], [a₂₁, a₂₂]]`. -/
def mkEnd (a₁₁ a₁₂ a₂₁ a₂₂ : K) : Module.End K S :=
  (TwoDimBase.coordEquiv (K := K) (S := S)).symm.toLinearMap ∘ₗ
    { toFun := fun v i ↦ if i = 0 then a₁₁ * v 0 + a₁₂ * v 1 else a₂₁ * v 0 + a₂₂ * v 1
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by
        ext i; fin_cases i <;> simp <;> ring } ∘ₗ
    (TwoDimBase.coordEquiv (K := K) (S := S)).toLinearMap

@[simp]
theorem m11_mkEnd (a₁₁ a₁₂ a₂₁ a₂₂ : K) : m11 (mkEnd (S := S) a₁₁ a₁₂ a₂₁ a₂₂) = a₁₁ := by
  simp [m11, mkEnd, e₁]

@[simp]
theorem m12_mkEnd (a₁₁ a₁₂ a₂₁ a₂₂ : K) : m12 (mkEnd (S := S) a₁₁ a₁₂ a₂₁ a₂₂) = a₁₂ := by
  simp [m12, mkEnd, e₂]

@[simp]
theorem m21_mkEnd (a₁₁ a₁₂ a₂₁ a₂₂ : K) : m21 (mkEnd (S := S) a₁₁ a₁₂ a₂₁ a₂₂) = a₂₁ := by
  simp [m21, mkEnd, e₁]

@[simp]
theorem m22_mkEnd (a₁₁ a₁₂ a₂₁ a₂₂ : K) : m22 (mkEnd (S := S) a₁₁ a₁₂ a₂₁ a₂₂) = a₂₂ := by
  simp [m22, mkEnd, e₂]

/-- Two endomorphisms of `S` are equal iff their four matrix entries agree. -/
theorem end_ext_matrix {d₁ d₂ : Module.End K S}
    (h11 : m11 d₁ = m11 d₂) (h12 : m12 d₁ = m12 d₂)
    (h21 : m21 d₁ = m21 d₂) (h22 : m22 d₁ = m22 d₂) : d₁ = d₂ := by
  apply LinearMap.ext
  intro x
  apply (TwoDimBase.coordEquiv (K := K) (S := S)).injective
  have hx : x = TwoDimBase.coordEquiv (K := K) x 0 • e₁ (K := K) +
      TwoDimBase.coordEquiv (K := K) x 1 • e₂ (K := K) := by
    apply (TwoDimBase.coordEquiv (K := K) (S := S)).injective
    ext i; fin_cases i <;> simp [e₁, e₂]
  rw [hx, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
    map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  simp only [m11, m12, m21, m22] at h11 h12 h21 h22
  ext i
  fin_cases i
  · exact congrArg₂
      (fun u v ↦ TwoDimBase.coordEquiv (K := K) x 0 * u + TwoDimBase.coordEquiv (K := K) x 1 * v)
      h11 h12
  · exact congrArg₂
      (fun u v ↦ TwoDimBase.coordEquiv (K := K) x 0 * u + TwoDimBase.coordEquiv (K := K) x 1 * v)
      h21 h22

/-- Every endomorphism of `S` equals `mkEnd (m11 d) (m12 d) (m21 d) (m22 d)`. -/
theorem eq_mkEnd (d : Module.End K S) :
    d = mkEnd (m11 d) (m12 d) (m21 d) (m22 d) :=
  end_ext_matrix (by simp) (by simp) (by simp) (by simp)

/-- Coordinate expansion of any `x : S` in the basis `{e₁, e₂}`. -/
theorem eq_coord_smul (x : S) :
    x = TwoDimBase.coordEquiv (K := K) x 0 • e₁ (K := K) +
      TwoDimBase.coordEquiv (K := K) x 1 • e₂ (K := K) := by
  apply (TwoDimBase.coordEquiv (K := K) (S := S)).injective
  ext i; fin_cases i <;> simp [e₁, e₂]

/-- Image of `e₁` under `d` expanded in `{e₁, e₂}`. -/
theorem apply_e₁ (d : Module.End K S) :
    d (e₁ (K := K)) = m11 d • e₁ (K := K) + m21 d • e₂ (K := K) := by
  simpa [m11, m21] using eq_coord_smul (d (e₁ (K := K)))

/-- Image of `e₂` under `d` expanded in `{e₁, e₂}`. -/
theorem apply_e₂ (d : Module.End K S) :
    d (e₂ (K := K)) = m12 d • e₁ (K := K) + m22 d • e₂ (K := K) := by
  simpa [m12, m22] using eq_coord_smul (d (e₂ (K := K)))

/-- Bilinear identity `(∀ x y : S, ρ • d (mul x y) = τ • mul (d x) y + σ • mul x (d y))`
reduced to the four basis pairs `(e₁, e₁)`, `(e₁, e₂)`, `(e₂, e₁)`, `(e₂, e₂)`. -/
theorem bilin_eq_iff_basis_pairs (mul : S → S → S)
    (haddL : ∀ x y z : S, mul (x + y) z = mul x z + mul y z)
    (haddR : ∀ x y z : S, mul x (y + z) = mul x y + mul x z)
    (hsmulL : ∀ (r : K) (x y : S), mul (r • x) y = r • mul x y)
    (hsmulR : ∀ (r : K) (x y : S), mul x (r • y) = r • mul x y)
    (ρ τ σ : K) (d : Module.End K S) :
    (∀ x y : S, ρ • d (mul x y) = τ • mul (d x) y + σ • mul x (d y)) ↔
      (ρ • d (mul (e₁ (K := K)) (e₁ (K := K))) =
        τ • mul (d (e₁ (K := K))) (e₁ (K := K)) + σ • mul (e₁ (K := K)) (d (e₁ (K := K)))) ∧
      (ρ • d (mul (e₁ (K := K)) (e₂ (K := K))) =
        τ • mul (d (e₁ (K := K))) (e₂ (K := K)) + σ • mul (e₁ (K := K)) (d (e₂ (K := K)))) ∧
      (ρ • d (mul (e₂ (K := K)) (e₁ (K := K))) =
        τ • mul (d (e₂ (K := K))) (e₁ (K := K)) + σ • mul (e₂ (K := K)) (d (e₁ (K := K)))) ∧
      (ρ • d (mul (e₂ (K := K)) (e₂ (K := K))) =
        τ • mul (d (e₂ (K := K))) (e₂ (K := K)) + σ • mul (e₂ (K := K)) (d (e₂ (K := K)))) := by
  constructor
  · intro h
    exact ⟨h _ _, h _ _, h _ _, h _ _⟩
  · rintro ⟨h11, h12, h21, h22⟩ x y
    rw [eq_coord_smul (K := K) x, eq_coord_smul (K := K) y]
    set x₀ := TwoDimBase.coordEquiv (K := K) x 0
    set x₁ := TwoDimBase.coordEquiv (K := K) x 1
    set y₀ := TwoDimBase.coordEquiv (K := K) y 0
    set y₁ := TwoDimBase.coordEquiv (K := K) y 1
    simp only [haddL, haddR, hsmulL, hsmulR, map_add, map_smul, smul_add,
      smul_comm ρ, smul_comm τ, smul_comm σ]
    rw [h11, h12, h21, h22]
    simp only [smul_add]
    abel

section FieldDim

variable {F : Type u} [Field F] {M : Type u} [AddCommGroup M] [Module F M] [TwoDimBase F M]

/-- A submodule `W : Submodule F (Module.End F M)` whose elements all have zero matrix entries
has `Module.finrank F W = 0`. -/
theorem finrank_eq_zero_of_eq_zero (W : Submodule F (Module.End F M))
    (hW : ∀ d : Module.End F M, d ∈ W → m11 d = 0 ∧ m12 d = 0 ∧ m21 d = 0 ∧ m22 d = 0) :
    Module.finrank F W = 0 := by
  have hbot : W = ⊥ := by
    rw [eq_bot_iff]
    intro d hd
    rcases hW d hd with ⟨h11, h12, h21, h22⟩
    rw [Submodule.mem_bot]
    exact end_ext_matrix (by simpa using h11) (by simpa using h12)
      (by simpa using h21) (by simpa using h22)
  subst hbot
  exact finrank_bot F (Module.End F M)

/-- A submodule `W : Submodule F (Module.End F M)` parameterized linearly by a single scalar
`t : F` along `(c₁₁, c₁₂, c₂₁, c₂₂)` with coordinate projector `p` has `Module.finrank F W = 1`. -/
theorem finrank_eq_one_of_param (W : Submodule F (Module.End F M))
    (c₁₁ c₁₂ c₂₁ c₂₂ : F) (p : Module.End F M → F)
    (hp : ∀ t : F, p (mkEnd (c₁₁ * t) (c₁₂ * t) (c₂₁ * t) (c₂₂ * t)) = t)
    (hW : ∀ d : Module.End F M, d ∈ W ↔
      ∃ t : F, m11 d = c₁₁ * t ∧ m12 d = c₁₂ * t ∧ m21 d = c₂₁ * t ∧ m22 d = c₂₂ * t) :
    Module.finrank F W = 1 := by
  let e : F ≃ₗ[F] W :=
    { toFun := fun t ↦ ⟨mkEnd (c₁₁ * t) (c₁₂ * t) (c₂₁ * t) (c₂₂ * t),
        (hW _).mpr ⟨t, by simp, by simp, by simp, by simp⟩⟩
      invFun := fun d ↦ p d.1
      map_add' := fun t₁ t₂ ↦ Subtype.ext <|
        end_ext_matrix (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring)
      map_smul' := fun r t ↦ Subtype.ext <|
        end_ext_matrix (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring)
      left_inv := hp
      right_inv := fun d ↦ by
        rcases (hW d.1).mp d.2 with ⟨t, h11, h12, h21, h22⟩
        have hd : d.1 = mkEnd (c₁₁ * t) (c₁₂ * t) (c₂₁ * t) (c₂₂ * t) :=
          end_ext_matrix (by simp [h11]) (by simp [h12]) (by simp [h21]) (by simp [h22])
        exact Subtype.ext (by simp only [hd, hp]) }
  rw [← e.finrank_eq, Module.finrank_self]

/-- A submodule `W : Submodule F (Module.End F M)` parameterized linearly by two independent
scalars `(t₁, t₂) : F × F` has `Module.finrank F W = 2`. -/
theorem finrank_eq_two_of_param (W : Submodule F (Module.End F M))
    (a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ : F)
    (p₁ p₂ : Module.End F M → F)
    (hp₁ : ∀ t₁ t₂ : F,
      p₁ (mkEnd (a₁₁ * t₁ + b₁₁ * t₂) (a₁₂ * t₁ + b₁₂ * t₂)
        (a₂₁ * t₁ + b₂₁ * t₂) (a₂₂ * t₁ + b₂₂ * t₂)) = t₁)
    (hp₂ : ∀ t₁ t₂ : F,
      p₂ (mkEnd (a₁₁ * t₁ + b₁₁ * t₂) (a₁₂ * t₁ + b₁₂ * t₂)
        (a₂₁ * t₁ + b₂₁ * t₂) (a₂₂ * t₁ + b₂₂ * t₂)) = t₂)
    (hW : ∀ d : Module.End F M, d ∈ W ↔
      ∃ t₁ t₂ : F,
        m11 d = a₁₁ * t₁ + b₁₁ * t₂ ∧ m12 d = a₁₂ * t₁ + b₁₂ * t₂ ∧
        m21 d = a₂₁ * t₁ + b₂₁ * t₂ ∧ m22 d = a₂₂ * t₁ + b₂₂ * t₂) :
    Module.finrank F W = 2 := by
  let e : (F × F) ≃ₗ[F] W :=
    { toFun := fun p ↦
        ⟨mkEnd (a₁₁ * p.1 + b₁₁ * p.2) (a₁₂ * p.1 + b₁₂ * p.2)
          (a₂₁ * p.1 + b₂₁ * p.2) (a₂₂ * p.1 + b₂₂ * p.2),
          (hW _).mpr ⟨p.1, p.2, by simp, by simp, by simp, by simp⟩⟩
      invFun := fun d ↦ (p₁ d.1, p₂ d.1)
      map_add' := fun p q ↦ Subtype.ext <|
        end_ext_matrix (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring)
      map_smul' := fun r p ↦ Subtype.ext <|
        end_ext_matrix (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring)
      left_inv := fun p ↦ Prod.ext (hp₁ p.1 p.2) (hp₂ p.1 p.2)
      right_inv := fun d ↦ by
        rcases (hW d.1).mp d.2 with ⟨t₁, t₂, h11, h12, h21, h22⟩
        have hd : d.1 = mkEnd (a₁₁ * t₁ + b₁₁ * t₂) (a₁₂ * t₁ + b₁₂ * t₂)
            (a₂₁ * t₁ + b₂₁ * t₂) (a₂₂ * t₁ + b₂₂ * t₂) :=
          end_ext_matrix (by simp [h11]) (by simp [h12]) (by simp [h21]) (by simp [h22])
        exact Subtype.ext (by simp only [hd, hp₁, hp₂]) }
  rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_self]

end FieldDim

end TwoDimBase

/-! ### 2. The six two-dimensional left-symmetric dialgebra families $L^1_2$–$L^6_2$ -/

/-- The two-dimensional left-symmetric dialgebra $L^1_2(a, b)$ over `K` with multiplication table
`e₁ ⊣ e₂ = e₁`, `e₂ ⊣ e₂ = e₂`, `e₂ ⊢ e₁ = a e₁`, `e₂ ⊢ e₂ = b e₁ + e₂` (Section 4,
Theorem 4.1). -/
@[ext]
structure L1Algebra (K : Type u) [CommRing K] (_a _b : K) : Type u where
  /-- Underlying coordinate vector in `Fin 2 → K`. -/
  toInner : Fin 2 → K

namespace L1Algebra

variable {K : Type u} [CommRing K] {a b : K}

/-- Embed `Fin 2 → K` into `L1Algebra K a b`. -/
def of (v : Fin 2 → K) : L1Algebra K a b := ⟨v⟩

@[simp] theorem toInner_of (v : Fin 2 → K) : (of v : L1Algebra K a b).toInner = v := by rfl
@[simp] theorem of_toInner (x : L1Algebra K a b) : of x.toInner = x := by rfl

instance instAddCommGroup : AddCommGroup (L1Algebra K a b) where
  add x y := ⟨x.toInner + y.toInner⟩
  add_assoc _ _ _ := L1Algebra.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := L1Algebra.ext (zero_add _)
  add_zero _ := L1Algebra.ext (add_zero _)
  nsmul n x := ⟨n • x.toInner⟩
  nsmul_zero _ := L1Algebra.ext (zero_nsmul _)
  nsmul_succ n _ := L1Algebra.ext (succ_nsmul _ _)
  neg x := ⟨-x.toInner⟩
  zsmul z x := ⟨z • x.toInner⟩
  zsmul_zero' _ := L1Algebra.ext (zero_zsmul _)
  zsmul_succ' n x := L1Algebra.ext (SubNegMonoid.zsmul_succ' n x.toInner)
  zsmul_neg' n x := L1Algebra.ext (SubNegMonoid.zsmul_neg' n x.toInner)
  neg_add_cancel _ := L1Algebra.ext (neg_add_cancel _)
  add_comm _ _ := L1Algebra.ext (add_comm _ _)

@[simp] theorem toInner_zero : (0 : L1Algebra K a b).toInner = 0 := by rfl
@[simp] theorem toInner_add (x y : L1Algebra K a b) :
    (x + y).toInner = x.toInner + y.toInner := by rfl
@[simp] theorem toInner_neg (x : L1Algebra K a b) : (-x).toInner = -x.toInner := by rfl
@[simp] theorem toInner_sub (x y : L1Algebra K a b) :
    (x - y).toInner = x.toInner - y.toInner := by
  rw [sub_eq_add_neg, toInner_add, toInner_neg, ← sub_eq_add_neg]

instance instModule : Module K (L1Algebra K a b) where
  smul r x := ⟨r • x.toInner⟩
  one_smul _ := L1Algebra.ext (one_smul _ _)
  mul_smul _ _ _ := L1Algebra.ext (mul_smul _ _ _)
  smul_zero _ := L1Algebra.ext (smul_zero _)
  smul_add _ _ _ := L1Algebra.ext (smul_add _ _ _)
  add_smul _ _ _ := L1Algebra.ext (add_smul _ _ _)
  zero_smul _ := L1Algebra.ext (zero_smul _ _)

@[simp] theorem toInner_smul (r : K) (x : L1Algebra K a b) :
    (r • x).toInner = r • x.toInner := by rfl

instance instTwoDimBase : TwoDimBase K (L1Algebra K a b) where
  coordEquiv :=
    { toFun := toInner
      invFun := of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := of_toInner
      right_inv := toInner_of }

instance instDialgebraRing : DialgebraRing (L1Algebra K a b) where
  dashv x y := of ![x.toInner 0 * y.toInner 1, x.toInner 1 * y.toInner 1]
  vdash x y := of ![a * x.toInner 1 * y.toInner 0 + b * x.toInner 1 * y.toInner 1,
    x.toInner 1 * y.toInner 1]
  add_dashv _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  dashv_add _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  add_vdash _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  vdash_add _ _ _ := by ext i; fin_cases i <;> simp <;> ring

@[simp] theorem dashv_apply_zero (x y : L1Algebra K a b) :
    (DialgebraRing.dashv x y).toInner 0 = x.toInner 0 * y.toInner 1 := by rfl
@[simp] theorem dashv_apply_one (x y : L1Algebra K a b) :
    (DialgebraRing.dashv x y).toInner 1 = x.toInner 1 * y.toInner 1 := by rfl
@[simp] theorem vdash_apply_zero (x y : L1Algebra K a b) :
    (DialgebraRing.vdash x y).toInner 0 =
      a * x.toInner 1 * y.toInner 0 + b * x.toInner 1 * y.toInner 1 := by rfl
@[simp] theorem vdash_apply_one (x y : L1Algebra K a b) :
    (DialgebraRing.vdash x y).toInner 1 = x.toInner 1 * y.toInner 1 := by rfl

instance instDialgebraModule : DialgebraModule K (L1Algebra K a b) where
  smul_dashv _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  dashv_smul _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  smul_vdash _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  vdash_smul _ _ _ := by ext i; fin_cases i <;> simp <;> ring

instance instLeftSymmetricDialgebraRing : LeftSymmetricDialgebraRing (L1Algebra K a b) where
  dashv_dashv_eq_dashv_vdash' _ _ _ := by ext i; fin_cases i <;> simp
  vdash_vdash_eq_dashv_vdash' _ _ _ := by ext i; fin_cases i <;> simp
  lsd_mixed' _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  lsd_vdash' _ _ _ := by ext i; fin_cases i <;> simp <;> ring

end L1Algebra

/-- The two-dimensional left-symmetric dialgebra $L^2_2(b, c)$ over `K` with multiplication table
`e₁ ⊣ e₂ = e₁`, `e₂ ⊣ e₂ = c e₁ + e₂`, `e₂ ⊢ e₂ = b e₁ + e₂` (Section 4, Theorem 4.1). -/
@[ext]
structure L2Algebra (K : Type u) [CommRing K] (_b _c : K) : Type u where
  /-- Underlying coordinate vector in `Fin 2 → K`. -/
  toInner : Fin 2 → K

namespace L2Algebra

variable {K : Type u} [CommRing K] {b c : K}

/-- Embed `Fin 2 → K` into `L2Algebra K b c`. -/
def of (v : Fin 2 → K) : L2Algebra K b c := ⟨v⟩

@[simp] theorem toInner_of (v : Fin 2 → K) : (of v : L2Algebra K b c).toInner = v := by rfl
@[simp] theorem of_toInner (x : L2Algebra K b c) : of x.toInner = x := by rfl

instance instAddCommGroup : AddCommGroup (L2Algebra K b c) where
  add x y := ⟨x.toInner + y.toInner⟩
  add_assoc _ _ _ := L2Algebra.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := L2Algebra.ext (zero_add _)
  add_zero _ := L2Algebra.ext (add_zero _)
  nsmul n x := ⟨n • x.toInner⟩
  nsmul_zero _ := L2Algebra.ext (zero_nsmul _)
  nsmul_succ n _ := L2Algebra.ext (succ_nsmul _ _)
  neg x := ⟨-x.toInner⟩
  zsmul z x := ⟨z • x.toInner⟩
  zsmul_zero' _ := L2Algebra.ext (zero_zsmul _)
  zsmul_succ' n x := L2Algebra.ext (SubNegMonoid.zsmul_succ' n x.toInner)
  zsmul_neg' n x := L2Algebra.ext (SubNegMonoid.zsmul_neg' n x.toInner)
  neg_add_cancel _ := L2Algebra.ext (neg_add_cancel _)
  add_comm _ _ := L2Algebra.ext (add_comm _ _)

@[simp] theorem toInner_zero : (0 : L2Algebra K b c).toInner = 0 := by rfl
@[simp] theorem toInner_add (x y : L2Algebra K b c) :
    (x + y).toInner = x.toInner + y.toInner := by rfl
@[simp] theorem toInner_neg (x : L2Algebra K b c) : (-x).toInner = -x.toInner := by rfl
@[simp] theorem toInner_sub (x y : L2Algebra K b c) :
    (x - y).toInner = x.toInner - y.toInner := by
  rw [sub_eq_add_neg, toInner_add, toInner_neg, ← sub_eq_add_neg]

instance instModule : Module K (L2Algebra K b c) where
  smul r x := ⟨r • x.toInner⟩
  one_smul _ := L2Algebra.ext (one_smul _ _)
  mul_smul _ _ _ := L2Algebra.ext (mul_smul _ _ _)
  smul_zero _ := L2Algebra.ext (smul_zero _)
  smul_add _ _ _ := L2Algebra.ext (smul_add _ _ _)
  add_smul _ _ _ := L2Algebra.ext (add_smul _ _ _)
  zero_smul _ := L2Algebra.ext (zero_smul _ _)

@[simp] theorem toInner_smul (r : K) (x : L2Algebra K b c) :
    (r • x).toInner = r • x.toInner := by rfl

instance instTwoDimBase : TwoDimBase K (L2Algebra K b c) where
  coordEquiv :=
    { toFun := toInner
      invFun := of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := of_toInner
      right_inv := toInner_of }

instance instDialgebraRing : DialgebraRing (L2Algebra K b c) where
  dashv x y := of ![x.toInner 0 * y.toInner 1 + c * x.toInner 1 * y.toInner 1,
    x.toInner 1 * y.toInner 1]
  vdash x y := of ![b * x.toInner 1 * y.toInner 1, x.toInner 1 * y.toInner 1]
  add_dashv _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  dashv_add _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  add_vdash _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  vdash_add _ _ _ := by ext i; fin_cases i <;> simp <;> ring

@[simp] theorem dashv_apply_zero (x y : L2Algebra K b c) :
    (DialgebraRing.dashv x y).toInner 0 =
      x.toInner 0 * y.toInner 1 + c * x.toInner 1 * y.toInner 1 := by rfl
@[simp] theorem dashv_apply_one (x y : L2Algebra K b c) :
    (DialgebraRing.dashv x y).toInner 1 = x.toInner 1 * y.toInner 1 := by rfl
@[simp] theorem vdash_apply_zero (x y : L2Algebra K b c) :
    (DialgebraRing.vdash x y).toInner 0 = b * x.toInner 1 * y.toInner 1 := by rfl
@[simp] theorem vdash_apply_one (x y : L2Algebra K b c) :
    (DialgebraRing.vdash x y).toInner 1 = x.toInner 1 * y.toInner 1 := by rfl

instance instDialgebraModule : DialgebraModule K (L2Algebra K b c) where
  smul_dashv _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  dashv_smul _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  smul_vdash _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  vdash_smul _ _ _ := by ext i; fin_cases i <;> simp <;> ring

instance instLeftSymmetricDialgebraRing : LeftSymmetricDialgebraRing (L2Algebra K b c) where
  dashv_dashv_eq_dashv_vdash' _ _ _ := by ext i; fin_cases i <;> simp
  vdash_vdash_eq_dashv_vdash' _ _ _ := by ext i; fin_cases i <;> simp
  lsd_mixed' _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  lsd_vdash' _ _ _ := by ext i; fin_cases i <;> simp <;> ring

end L2Algebra

/-- The two-dimensional left-symmetric dialgebra $L^3_2(b)$ over `K` with multiplication table
`e₁ ⊣ e₂ = e₁`, `e₂ ⊣ e₂ = e₂`, `e₂ ⊢ e₂ = b e₁ + e₂` (Section 4, Theorem 4.1). -/
@[ext]
structure L3Algebra (K : Type u) [CommRing K] (_b : K) : Type u where
  /-- Underlying coordinate vector in `Fin 2 → K`. -/
  toInner : Fin 2 → K

namespace L3Algebra

variable {K : Type u} [CommRing K] {b : K}

/-- Embed `Fin 2 → K` into `L3Algebra K b`. -/
def of (v : Fin 2 → K) : L3Algebra K b := ⟨v⟩

@[simp] theorem toInner_of (v : Fin 2 → K) : (of v : L3Algebra K b).toInner = v := by rfl
@[simp] theorem of_toInner (x : L3Algebra K b) : of x.toInner = x := by rfl

instance instAddCommGroup : AddCommGroup (L3Algebra K b) where
  add x y := ⟨x.toInner + y.toInner⟩
  add_assoc _ _ _ := L3Algebra.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := L3Algebra.ext (zero_add _)
  add_zero _ := L3Algebra.ext (add_zero _)
  nsmul n x := ⟨n • x.toInner⟩
  nsmul_zero _ := L3Algebra.ext (zero_nsmul _)
  nsmul_succ n _ := L3Algebra.ext (succ_nsmul _ _)
  neg x := ⟨-x.toInner⟩
  zsmul z x := ⟨z • x.toInner⟩
  zsmul_zero' _ := L3Algebra.ext (zero_zsmul _)
  zsmul_succ' n x := L3Algebra.ext (SubNegMonoid.zsmul_succ' n x.toInner)
  zsmul_neg' n x := L3Algebra.ext (SubNegMonoid.zsmul_neg' n x.toInner)
  neg_add_cancel _ := L3Algebra.ext (neg_add_cancel _)
  add_comm _ _ := L3Algebra.ext (add_comm _ _)

@[simp] theorem toInner_zero : (0 : L3Algebra K b).toInner = 0 := by rfl
@[simp] theorem toInner_add (x y : L3Algebra K b) :
    (x + y).toInner = x.toInner + y.toInner := by rfl
@[simp] theorem toInner_neg (x : L3Algebra K b) : (-x).toInner = -x.toInner := by rfl
@[simp] theorem toInner_sub (x y : L3Algebra K b) :
    (x - y).toInner = x.toInner - y.toInner := by
  rw [sub_eq_add_neg, toInner_add, toInner_neg, ← sub_eq_add_neg]

instance instModule : Module K (L3Algebra K b) where
  smul r x := ⟨r • x.toInner⟩
  one_smul _ := L3Algebra.ext (one_smul _ _)
  mul_smul _ _ _ := L3Algebra.ext (mul_smul _ _ _)
  smul_zero _ := L3Algebra.ext (smul_zero _)
  smul_add _ _ _ := L3Algebra.ext (smul_add _ _ _)
  add_smul _ _ _ := L3Algebra.ext (add_smul _ _ _)
  zero_smul _ := L3Algebra.ext (zero_smul _ _)

@[simp] theorem toInner_smul (r : K) (x : L3Algebra K b) :
    (r • x).toInner = r • x.toInner := by rfl

instance instTwoDimBase : TwoDimBase K (L3Algebra K b) where
  coordEquiv :=
    { toFun := toInner
      invFun := of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := of_toInner
      right_inv := toInner_of }

instance instDialgebraRing : DialgebraRing (L3Algebra K b) where
  dashv x y := of ![x.toInner 0 * y.toInner 1, x.toInner 1 * y.toInner 1]
  vdash x y := of ![b * x.toInner 1 * y.toInner 1, x.toInner 1 * y.toInner 1]
  add_dashv _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  dashv_add _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  add_vdash _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  vdash_add _ _ _ := by ext i; fin_cases i <;> simp <;> ring

@[simp] theorem dashv_apply_zero (x y : L3Algebra K b) :
    (DialgebraRing.dashv x y).toInner 0 = x.toInner 0 * y.toInner 1 := by rfl
@[simp] theorem dashv_apply_one (x y : L3Algebra K b) :
    (DialgebraRing.dashv x y).toInner 1 = x.toInner 1 * y.toInner 1 := by rfl
@[simp] theorem vdash_apply_zero (x y : L3Algebra K b) :
    (DialgebraRing.vdash x y).toInner 0 = b * x.toInner 1 * y.toInner 1 := by rfl
@[simp] theorem vdash_apply_one (x y : L3Algebra K b) :
    (DialgebraRing.vdash x y).toInner 1 = x.toInner 1 * y.toInner 1 := by rfl

instance instDialgebraModule : DialgebraModule K (L3Algebra K b) where
  smul_dashv _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  dashv_smul _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  smul_vdash _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  vdash_smul _ _ _ := by ext i; fin_cases i <;> simp <;> ring

instance instLeftSymmetricDialgebraRing : LeftSymmetricDialgebraRing (L3Algebra K b) where
  dashv_dashv_eq_dashv_vdash' _ _ _ := by ext i; fin_cases i <;> simp
  vdash_vdash_eq_dashv_vdash' _ _ _ := by ext i; fin_cases i <;> simp
  lsd_mixed' _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  lsd_vdash' _ _ _ := by ext i; fin_cases i <;> simp <;> ring

end L3Algebra

/-- The two-dimensional left-symmetric dialgebra $L^4_2(c)$ over `K` with multiplication table
`e₂ ⊣ e₂ = c e₁ + e₂`, `e₂ ⊢ e₁ = e₁`, `e₂ ⊢ e₂ = e₂` (Section 4, Theorem 4.1). -/
@[ext]
structure L4Algebra (K : Type u) [CommRing K] (_c : K) : Type u where
  /-- Underlying coordinate vector in `Fin 2 → K`. -/
  toInner : Fin 2 → K

namespace L4Algebra

variable {K : Type u} [CommRing K] {c : K}

/-- Embed `Fin 2 → K` into `L4Algebra K c`. -/
def of (v : Fin 2 → K) : L4Algebra K c := ⟨v⟩

@[simp] theorem toInner_of (v : Fin 2 → K) : (of v : L4Algebra K c).toInner = v := by rfl
@[simp] theorem of_toInner (x : L4Algebra K c) : of x.toInner = x := by rfl

instance instAddCommGroup : AddCommGroup (L4Algebra K c) where
  add x y := ⟨x.toInner + y.toInner⟩
  add_assoc _ _ _ := L4Algebra.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := L4Algebra.ext (zero_add _)
  add_zero _ := L4Algebra.ext (add_zero _)
  nsmul n x := ⟨n • x.toInner⟩
  nsmul_zero _ := L4Algebra.ext (zero_nsmul _)
  nsmul_succ n _ := L4Algebra.ext (succ_nsmul _ _)
  neg x := ⟨-x.toInner⟩
  zsmul z x := ⟨z • x.toInner⟩
  zsmul_zero' _ := L4Algebra.ext (zero_zsmul _)
  zsmul_succ' n x := L4Algebra.ext (SubNegMonoid.zsmul_succ' n x.toInner)
  zsmul_neg' n x := L4Algebra.ext (SubNegMonoid.zsmul_neg' n x.toInner)
  neg_add_cancel _ := L4Algebra.ext (neg_add_cancel _)
  add_comm _ _ := L4Algebra.ext (add_comm _ _)

@[simp] theorem toInner_zero : (0 : L4Algebra K c).toInner = 0 := by rfl
@[simp] theorem toInner_add (x y : L4Algebra K c) :
    (x + y).toInner = x.toInner + y.toInner := by rfl
@[simp] theorem toInner_neg (x : L4Algebra K c) : (-x).toInner = -x.toInner := by rfl
@[simp] theorem toInner_sub (x y : L4Algebra K c) :
    (x - y).toInner = x.toInner - y.toInner := by
  rw [sub_eq_add_neg, toInner_add, toInner_neg, ← sub_eq_add_neg]

instance instModule : Module K (L4Algebra K c) where
  smul r x := ⟨r • x.toInner⟩
  one_smul _ := L4Algebra.ext (one_smul _ _)
  mul_smul _ _ _ := L4Algebra.ext (mul_smul _ _ _)
  smul_zero _ := L4Algebra.ext (smul_zero _)
  smul_add _ _ _ := L4Algebra.ext (smul_add _ _ _)
  add_smul _ _ _ := L4Algebra.ext (add_smul _ _ _)
  zero_smul _ := L4Algebra.ext (zero_smul _ _)

@[simp] theorem toInner_smul (r : K) (x : L4Algebra K c) :
    (r • x).toInner = r • x.toInner := by rfl

instance instTwoDimBase : TwoDimBase K (L4Algebra K c) where
  coordEquiv :=
    { toFun := toInner
      invFun := of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := of_toInner
      right_inv := toInner_of }

instance instDialgebraRing : DialgebraRing (L4Algebra K c) where
  dashv x y := of ![c * x.toInner 1 * y.toInner 1, x.toInner 1 * y.toInner 1]
  vdash x y := of ![x.toInner 1 * y.toInner 0, x.toInner 1 * y.toInner 1]
  add_dashv _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  dashv_add _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  add_vdash _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  vdash_add _ _ _ := by ext i; fin_cases i <;> simp <;> ring

@[simp] theorem dashv_apply_zero (x y : L4Algebra K c) :
    (DialgebraRing.dashv x y).toInner 0 = c * x.toInner 1 * y.toInner 1 := by rfl
@[simp] theorem dashv_apply_one (x y : L4Algebra K c) :
    (DialgebraRing.dashv x y).toInner 1 = x.toInner 1 * y.toInner 1 := by rfl
@[simp] theorem vdash_apply_zero (x y : L4Algebra K c) :
    (DialgebraRing.vdash x y).toInner 0 = x.toInner 1 * y.toInner 0 := by rfl
@[simp] theorem vdash_apply_one (x y : L4Algebra K c) :
    (DialgebraRing.vdash x y).toInner 1 = x.toInner 1 * y.toInner 1 := by rfl

instance instDialgebraModule : DialgebraModule K (L4Algebra K c) where
  smul_dashv _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  dashv_smul _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  smul_vdash _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  vdash_smul _ _ _ := by ext i; fin_cases i <;> simp <;> ring

instance instLeftSymmetricDialgebraRing : LeftSymmetricDialgebraRing (L4Algebra K c) where
  dashv_dashv_eq_dashv_vdash' _ _ _ := by ext i; fin_cases i <;> simp
  vdash_vdash_eq_dashv_vdash' _ _ _ := by ext i; fin_cases i <;> simp
  lsd_mixed' _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  lsd_vdash' _ _ _ := by ext i; fin_cases i <;> simp <;> ring

end L4Algebra

/-- The two-dimensional left-symmetric dialgebra $L^5_2(a, c)$ over `K` with multiplication table
`e₂ ⊣ e₂ = c e₁ + e₂`, `e₂ ⊢ e₁ = a e₁`, `e₂ ⊢ e₂ = c(1 - a)e₁ + e₂` (Section 4,
Theorem 4.1). -/
@[ext]
structure L5Algebra (K : Type u) [CommRing K] (_a _c : K) : Type u where
  /-- Underlying coordinate vector in `Fin 2 → K`. -/
  toInner : Fin 2 → K

namespace L5Algebra

variable {K : Type u} [CommRing K] {a c : K}

/-- Embed `Fin 2 → K` into `L5Algebra K a c`. -/
def of (v : Fin 2 → K) : L5Algebra K a c := ⟨v⟩

@[simp] theorem toInner_of (v : Fin 2 → K) : (of v : L5Algebra K a c).toInner = v := by rfl
@[simp] theorem of_toInner (x : L5Algebra K a c) : of x.toInner = x := by rfl

instance instAddCommGroup : AddCommGroup (L5Algebra K a c) where
  add x y := ⟨x.toInner + y.toInner⟩
  add_assoc _ _ _ := L5Algebra.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := L5Algebra.ext (zero_add _)
  add_zero _ := L5Algebra.ext (add_zero _)
  nsmul n x := ⟨n • x.toInner⟩
  nsmul_zero _ := L5Algebra.ext (zero_nsmul _)
  nsmul_succ n _ := L5Algebra.ext (succ_nsmul _ _)
  neg x := ⟨-x.toInner⟩
  zsmul z x := ⟨z • x.toInner⟩
  zsmul_zero' _ := L5Algebra.ext (zero_zsmul _)
  zsmul_succ' n x := L5Algebra.ext (SubNegMonoid.zsmul_succ' n x.toInner)
  zsmul_neg' n x := L5Algebra.ext (SubNegMonoid.zsmul_neg' n x.toInner)
  neg_add_cancel _ := L5Algebra.ext (neg_add_cancel _)
  add_comm _ _ := L5Algebra.ext (add_comm _ _)

@[simp] theorem toInner_zero : (0 : L5Algebra K a c).toInner = 0 := by rfl
@[simp] theorem toInner_add (x y : L5Algebra K a c) :
    (x + y).toInner = x.toInner + y.toInner := by rfl
@[simp] theorem toInner_neg (x : L5Algebra K a c) : (-x).toInner = -x.toInner := by rfl
@[simp] theorem toInner_sub (x y : L5Algebra K a c) :
    (x - y).toInner = x.toInner - y.toInner := by
  rw [sub_eq_add_neg, toInner_add, toInner_neg, ← sub_eq_add_neg]

instance instModule : Module K (L5Algebra K a c) where
  smul r x := ⟨r • x.toInner⟩
  one_smul _ := L5Algebra.ext (one_smul _ _)
  mul_smul _ _ _ := L5Algebra.ext (mul_smul _ _ _)
  smul_zero _ := L5Algebra.ext (smul_zero _)
  smul_add _ _ _ := L5Algebra.ext (smul_add _ _ _)
  add_smul _ _ _ := L5Algebra.ext (add_smul _ _ _)
  zero_smul _ := L5Algebra.ext (zero_smul _ _)

@[simp] theorem toInner_smul (r : K) (x : L5Algebra K a c) :
    (r • x).toInner = r • x.toInner := by rfl

instance instTwoDimBase : TwoDimBase K (L5Algebra K a c) where
  coordEquiv :=
    { toFun := toInner
      invFun := of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := of_toInner
      right_inv := toInner_of }

instance instDialgebraRing : DialgebraRing (L5Algebra K a c) where
  dashv x y := of ![c * x.toInner 1 * y.toInner 1, x.toInner 1 * y.toInner 1]
  vdash x y := of ![a * x.toInner 1 * y.toInner 0 + c * (1 - a) * x.toInner 1 * y.toInner 1,
    x.toInner 1 * y.toInner 1]
  add_dashv _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  dashv_add _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  add_vdash _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  vdash_add _ _ _ := by ext i; fin_cases i <;> simp <;> ring

@[simp] theorem dashv_apply_zero (x y : L5Algebra K a c) :
    (DialgebraRing.dashv x y).toInner 0 = c * x.toInner 1 * y.toInner 1 := by rfl
@[simp] theorem dashv_apply_one (x y : L5Algebra K a c) :
    (DialgebraRing.dashv x y).toInner 1 = x.toInner 1 * y.toInner 1 := by rfl
@[simp] theorem vdash_apply_zero (x y : L5Algebra K a c) :
    (DialgebraRing.vdash x y).toInner 0 =
      a * x.toInner 1 * y.toInner 0 + c * (1 - a) * x.toInner 1 * y.toInner 1 := by rfl
@[simp] theorem vdash_apply_one (x y : L5Algebra K a c) :
    (DialgebraRing.vdash x y).toInner 1 = x.toInner 1 * y.toInner 1 := by rfl

instance instDialgebraModule : DialgebraModule K (L5Algebra K a c) where
  smul_dashv _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  dashv_smul _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  smul_vdash _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  vdash_smul _ _ _ := by ext i; fin_cases i <;> simp <;> ring

instance instLeftSymmetricDialgebraRing : LeftSymmetricDialgebraRing (L5Algebra K a c) where
  dashv_dashv_eq_dashv_vdash' _ _ _ := by ext i; fin_cases i <;> simp
  vdash_vdash_eq_dashv_vdash' _ _ _ := by ext i; fin_cases i <;> simp
  lsd_mixed' _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  lsd_vdash' _ _ _ := by ext i; fin_cases i <;> simp <;> ring

end L5Algebra

/-- The two-dimensional left-symmetric dialgebra $L^6_2(a)$ over `K` with multiplication table
`e₂ ⊣ e₂ = e₂`, `e₂ ⊢ e₁ = a e₁`, `e₂ ⊢ e₂ = e₂` (Section 4, Theorem 4.1). -/
@[ext]
structure L6Algebra (K : Type u) [CommRing K] (_a : K) : Type u where
  /-- Underlying coordinate vector in `Fin 2 → K`. -/
  toInner : Fin 2 → K

namespace L6Algebra

variable {K : Type u} [CommRing K] {a : K}

/-- Embed `Fin 2 → K` into `L6Algebra K a`. -/
def of (v : Fin 2 → K) : L6Algebra K a := ⟨v⟩

@[simp] theorem toInner_of (v : Fin 2 → K) : (of v : L6Algebra K a).toInner = v := by rfl
@[simp] theorem of_toInner (x : L6Algebra K a) : of x.toInner = x := by rfl

instance instAddCommGroup : AddCommGroup (L6Algebra K a) where
  add x y := ⟨x.toInner + y.toInner⟩
  add_assoc _ _ _ := L6Algebra.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := L6Algebra.ext (zero_add _)
  add_zero _ := L6Algebra.ext (add_zero _)
  nsmul n x := ⟨n • x.toInner⟩
  nsmul_zero _ := L6Algebra.ext (zero_nsmul _)
  nsmul_succ n _ := L6Algebra.ext (succ_nsmul _ _)
  neg x := ⟨-x.toInner⟩
  zsmul z x := ⟨z • x.toInner⟩
  zsmul_zero' _ := L6Algebra.ext (zero_zsmul _)
  zsmul_succ' n x := L6Algebra.ext (SubNegMonoid.zsmul_succ' n x.toInner)
  zsmul_neg' n x := L6Algebra.ext (SubNegMonoid.zsmul_neg' n x.toInner)
  neg_add_cancel _ := L6Algebra.ext (neg_add_cancel _)
  add_comm _ _ := L6Algebra.ext (add_comm _ _)

@[simp] theorem toInner_zero : (0 : L6Algebra K a).toInner = 0 := by rfl
@[simp] theorem toInner_add (x y : L6Algebra K a) :
    (x + y).toInner = x.toInner + y.toInner := by rfl
@[simp] theorem toInner_neg (x : L6Algebra K a) : (-x).toInner = -x.toInner := by rfl
@[simp] theorem toInner_sub (x y : L6Algebra K a) :
    (x - y).toInner = x.toInner - y.toInner := by
  rw [sub_eq_add_neg, toInner_add, toInner_neg, ← sub_eq_add_neg]

instance instModule : Module K (L6Algebra K a) where
  smul r x := ⟨r • x.toInner⟩
  one_smul _ := L6Algebra.ext (one_smul _ _)
  mul_smul _ _ _ := L6Algebra.ext (mul_smul _ _ _)
  smul_zero _ := L6Algebra.ext (smul_zero _)
  smul_add _ _ _ := L6Algebra.ext (smul_add _ _ _)
  add_smul _ _ _ := L6Algebra.ext (add_smul _ _ _)
  zero_smul _ := L6Algebra.ext (zero_smul _ _)

@[simp] theorem toInner_smul (r : K) (x : L6Algebra K a) :
    (r • x).toInner = r • x.toInner := by rfl

instance instTwoDimBase : TwoDimBase K (L6Algebra K a) where
  coordEquiv :=
    { toFun := toInner
      invFun := of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := of_toInner
      right_inv := toInner_of }

instance instDialgebraRing : DialgebraRing (L6Algebra K a) where
  dashv x y := of ![0, x.toInner 1 * y.toInner 1]
  vdash x y := of ![a * x.toInner 1 * y.toInner 0, x.toInner 1 * y.toInner 1]
  add_dashv _ _ _ := by ext i; fin_cases i <;> simp; ring
  dashv_add _ _ _ := by ext i; fin_cases i <;> simp; ring
  add_vdash _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  vdash_add _ _ _ := by ext i; fin_cases i <;> simp <;> ring

@[simp] theorem dashv_apply_zero (x y : L6Algebra K a) :
    (DialgebraRing.dashv x y).toInner 0 = 0 := by rfl
@[simp] theorem dashv_apply_one (x y : L6Algebra K a) :
    (DialgebraRing.dashv x y).toInner 1 = x.toInner 1 * y.toInner 1 := by rfl
@[simp] theorem vdash_apply_zero (x y : L6Algebra K a) :
    (DialgebraRing.vdash x y).toInner 0 = a * x.toInner 1 * y.toInner 0 := by rfl
@[simp] theorem vdash_apply_one (x y : L6Algebra K a) :
    (DialgebraRing.vdash x y).toInner 1 = x.toInner 1 * y.toInner 1 := by rfl

instance instDialgebraModule : DialgebraModule K (L6Algebra K a) where
  smul_dashv _ _ _ := by ext i; fin_cases i <;> simp; ring
  dashv_smul _ _ _ := by ext i; fin_cases i <;> simp; ring
  smul_vdash _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  vdash_smul _ _ _ := by ext i; fin_cases i <;> simp <;> ring

instance instLeftSymmetricDialgebraRing : LeftSymmetricDialgebraRing (L6Algebra K a) where
  dashv_dashv_eq_dashv_vdash' _ _ _ := by ext i; fin_cases i <;> simp
  vdash_vdash_eq_dashv_vdash' _ _ _ := by ext i; fin_cases i <;> simp
  lsd_mixed' _ _ _ := by ext i; fin_cases i <;> simp; ring
  lsd_vdash' _ _ _ := by ext i; fin_cases i <;> simp <;> ring

end L6Algebra

end Papers.arxiv_2411_05716
