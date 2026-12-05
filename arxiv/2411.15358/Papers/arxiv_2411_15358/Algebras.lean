module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imed Basdouri, Bouzid Mosbahi, "Rota-type
   operators on 2-dimensional dendriform algebras", arXiv:2411.15358,
   https://arxiv.org/abs/2411.15358. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.RotaBaxter.DendriformOperators
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.StdBasis

/-!
# Two-Dimensional Dendriform Algebras (`Theorem 1.1`)

Formalization of the coordinate space `Vec2 K = Fin 2 → K`, the standard basis vectors `e₁`,
`e₂` (`e₁_def`, `e₂_def`), the row-convention matrix representation `linOpOfMat` of linear
operators on `Vec2 K` (`main.tex`, Section 1), and the twelve classification families `Dend_2^1`,
`Dend_2^2(\alpha)`, and `Dend_2^3 .. Dend_2^{12}` of Theorem 1.1 (`main.tex`, Section 1, citing
Rikhsiboev–Rakhimov–Basri 2010), together with verification of all dendriform identities and
pairwise non-isomorphism over `ℂ` (`theorem_1_1_pairwise_nonisomorphic`).
-/

namespace Papers.arxiv_2411_15358

public section

section Coordinates

/-- Two-dimensional coordinate space `K² = Fin 2 → K`. -/
abbrev Vec2 (K : Type*) := Fin 2 → K

/-- Standard ordered basis `{e₁, e₂}` of `Vec2 K`. -/
noncomputable def stdBasis2 (K : Type*) [Semiring K] : Module.Basis (Fin 2) K (Vec2 K) :=
  Pi.basisFun K (Fin 2)

/-- First standard basis vector `e₁ = (1, 0)`. -/
def e₁ (K : Type*) [Semiring K] : Vec2 K := ![1, 0]

/-- Second standard basis vector `e₂ = (0, 1)`. -/
def e₂ (K : Type*) [Semiring K] : Vec2 K := ![0, 1]

/-- Defining vector form of `e₁`. -/
theorem e₁_def (K : Type*) [Semiring K] : e₁ K = ![1, 0] := by simp [e₁]

/-- Defining vector form of `e₂`. -/
theorem e₂_def (K : Type*) [Semiring K] : e₂ K = ![0, 1] := by simp [e₂]

@[simp]
theorem e₁_zero (K : Type*) [Semiring K] : e₁ K 0 = 1 := by simp [e₁]

@[simp]
theorem e₁_one (K : Type*) [Semiring K] : e₁ K 1 = 0 := by simp [e₁]

@[simp]
theorem e₂_zero (K : Type*) [Semiring K] : e₂ K 0 = 0 := by simp [e₂]

@[simp]
theorem e₂_one (K : Type*) [Semiring K] : e₂ K 1 = 1 := by simp [e₂]

@[simp]
theorem stdBasis2_zero (K : Type*) [Semiring K] : stdBasis2 K 0 = e₁ K := by
  ext i; fin_cases i <;> simp [stdBasis2, Pi.basisFun_apply]

@[simp]
theorem stdBasis2_one (K : Type*) [Semiring K] : stdBasis2 K 1 = e₂ K := by
  ext i; fin_cases i <;> simp [stdBasis2, Pi.basisFun_apply]

/-- Every vector in `Vec2 K` decomposes uniquely along `e₁ K` and `e₂ K`. -/
theorem vec2_eq_linComb {K : Type*} [Semiring K] (u : Vec2 K) :
    u = u 0 • e₁ K + u 1 • e₂ K := by
  ext i; fin_cases i <;> simp

/-- Linear endomorphism of `Vec2 K` represented in row convention by `[[a₁₁, a₁₂], [a₂₁, a₂₂]]`:
`P(e₁) = a₁₁ e₁ + a₁₂ e₂` and `P(e₂) = a₂₁ e₁ + a₂₂ e₂`. -/
def linOpOfMat {K : Type*} [CommRing K] (a₁₁ a₁₂ a₂₁ a₂₂ : K) : Vec2 K →ₗ[K] Vec2 K where
  toFun u := ![u 0 * a₁₁ + u 1 * a₂₁, u 0 * a₁₂ + u 1 * a₂₂]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r u := by ext i; fin_cases i <;> simp <;> ring

@[simp]
theorem linOpOfMat_apply {K : Type*} [CommRing K] (a₁₁ a₁₂ a₂₁ a₂₂ : K) (u : Vec2 K) :
    linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ u = ![u 0 * a₁₁ + u 1 * a₂₁, u 0 * a₁₂ + u 1 * a₂₂] := by
  simp [linOpOfMat]

theorem linOpOfMat_e₁ {K : Type*} [CommRing K] (a₁₁ a₁₂ a₂₁ a₂₂ : K) :
    linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ (e₁ K) = ![a₁₁, a₁₂] := by
  ext i; fin_cases i <;> simp

theorem linOpOfMat_e₂ {K : Type*} [CommRing K] (a₁₁ a₁₂ a₂₁ a₂₂ : K) :
    linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ (e₂ K) = ![a₂₁, a₂₂] := by
  ext i; fin_cases i <;> simp

/-- Every `K`-linear endomorphism of `Vec2 K` equals `linOpOfMat` of its action on `e₁, e₂`. -/
theorem eq_linOpOfMat {K : Type*} [CommRing K] (P : Vec2 K →ₗ[K] Vec2 K) :
    P = linOpOfMat (P (e₁ K) 0) (P (e₁ K) 1) (P (e₂ K) 0) (P (e₂ K) 1) := by
  refine LinearMap.ext fun u ↦ ?_
  have hu : P u = P (u 0 • e₁ K + u 1 • e₂ K) := by rw [← vec2_eq_linComb u]
  rw [hu, map_add, map_smul, map_smul]
  ext i; fin_cases i <;> simp

/-- Zero matrix represents the zero linear map on `Vec2 K`. -/
theorem linOpOfMat_zero {K : Type*} [CommRing K] :
    linOpOfMat (0 : K) 0 0 0 = 0 := by
  ext u i; fin_cases i <;> simp

/-- Two row-matrix operators are equal if and only if all four entries match. -/
theorem linOpOfMat_inj {K : Type*} [CommRing K]
    {a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ : K} :
    linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ = linOpOfMat b₁₁ b₁₂ b₂₁ b₂₂ ↔
      a₁₁ = b₁₁ ∧ a₁₂ = b₁₂ ∧ a₂₁ = b₂₁ ∧ a₂₂ = b₂₂ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h10 := congrArg (fun f : Vec2 K →ₗ[K] Vec2 K ↦ f (e₁ K) 0) h
    have h11 := congrArg (fun f : Vec2 K →ₗ[K] Vec2 K ↦ f (e₁ K) 1) h
    have h20 := congrArg (fun f : Vec2 K →ₗ[K] Vec2 K ↦ f (e₂ K) 0) h
    have h21 := congrArg (fun f : Vec2 K →ₗ[K] Vec2 K ↦ f (e₂ K) 1) h
    simp only [linOpOfMat_e₁, linOpOfMat_e₂, Matrix.cons_val_zero, Matrix.cons_val_one]
      at h10 h11 h20 h21
    exact ⟨h10, h11, h20, h21⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- A row-matrix operator equals zero if and only if all four entries are zero. -/
theorem linOpOfMat_eq_zero_iff {K : Type*} [CommRing K] {a₁₁ a₁₂ a₂₁ a₂₂ : K} :
    linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ = 0 ↔ a₁₁ = 0 ∧ a₁₂ = 0 ∧ a₂₁ = 0 ∧ a₂₂ = 0 := by
  rw [← linOpOfMat_zero, linOpOfMat_inj]

end Coordinates

section Algebras

private def bilinVec2 {K : Type*} [CommRing K]
    (c₀₀₀ c₀₁₀ c₁₀₀ c₁₁₀ c₀₀₁ c₀₁₁ c₁₀₁ c₁₁₁ : K) : Vec2 K →ₗ[K] Vec2 K →ₗ[K] Vec2 K :=
  LinearMap.mk₂ K
    (fun u v ↦
      ![c₀₀₀ * (u 0 * v 0) + c₀₁₀ * (u 0 * v 1) + c₁₀₀ * (u 1 * v 0) + c₁₁₀ * (u 1 * v 1),
        c₀₀₁ * (u 0 * v 0) + c₀₁₁ * (u 0 * v 1) + c₁₀₁ * (u 1 * v 0) + c₁₁₁ * (u 1 * v 1)])
    (fun u₁ u₂ v ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun r u v ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun u v₁ v₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun r u v ↦ by ext i; fin_cases i <;> simp <;> ring)

/-- `Dend_2^1`: `e₁ ≺ e₁ = e₁`, `e₁ ≻ e₂ = e₂`. -/
def dend2_1 (K : Type*) [CommRing K] : DendriformAlgebra K (Vec2 K) where
  prec := bilinVec2 1 0 0 0 0 0 0 0
  succ := bilinVec2 0 0 0 0 0 1 0 0
  prec_prec' u v w := by
    ext i; fin_cases i
    · simp [bilinVec2]; ring
    · simp [bilinVec2]
  prec_succ' u v w := by ext i; fin_cases i <;> simp [bilinVec2]
  succ_succ' u v w := by
    ext i; fin_cases i
    · simp [bilinVec2]
    · simp [bilinVec2]; ring

/-- `Dend_2^2(α)`: `e₁ ≺ e₁ = e₂`, `e₁ ≻ e₁ = α e₂`. -/
def dend2_2 {K : Type*} [CommRing K] (α : K) : DendriformAlgebra K (Vec2 K) where
  prec := bilinVec2 0 0 0 0 1 0 0 0
  succ := bilinVec2 0 0 0 0 α 0 0 0
  prec_prec' u v w := by ext i; fin_cases i <;> simp [bilinVec2]
  prec_succ' u v w := by ext i; fin_cases i <;> simp [bilinVec2]
  succ_succ' u v w := by ext i; fin_cases i <;> simp [bilinVec2]

/-- `Dend_2^3`: `e₁ ≺ e₁ = e₁`, `e₂ ≺ e₁ = e₂`, `e₁ ≻ e₂ = e₂`, `e₂ ≻ e₁ = -e₂`. -/
def dend2_3 (K : Type*) [CommRing K] : DendriformAlgebra K (Vec2 K) where
  prec := bilinVec2 1 0 0 0 0 0 1 0
  succ := bilinVec2 0 0 0 0 0 1 (-1) 0
  prec_prec' u v w := by
    ext i; fin_cases i
    · simp [bilinVec2]; ring
    · simp [bilinVec2]; ring
  prec_succ' u v w := by
    ext i; fin_cases i
    · simp [bilinVec2]
    · simp [bilinVec2]; ring
  succ_succ' u v w := by
    ext i; fin_cases i
    · simp [bilinVec2]
    · simp [bilinVec2]; ring

/-- `Dend_2^4`: `e₂ ≺ e₁ = e₂`, `e₁ ≻ e₁ = e₁`. -/
def dend2_4 (K : Type*) [CommRing K] : DendriformAlgebra K (Vec2 K) where
  prec := bilinVec2 0 0 0 0 0 0 1 0
  succ := bilinVec2 1 0 0 0 0 0 0 0
  prec_prec' u v w := by
    ext i; fin_cases i
    · simp [bilinVec2]
    · simp [bilinVec2]; ring
  prec_succ' u v w := by ext i; fin_cases i <;> simp [bilinVec2]
  succ_succ' u v w := by
    ext i; fin_cases i
    · simp [bilinVec2]; ring
    · simp [bilinVec2]

/-- `Dend_2^5`: `e₁ ≺ e₂ = -e₂`, `e₂ ≺ e₁ = e₂`, `e₁ ≻ e₁ = e₁`, `e₁ ≻ e₂ = e₂`. -/
def dend2_5 (K : Type*) [CommRing K] : DendriformAlgebra K (Vec2 K) where
  prec := bilinVec2 0 0 0 0 0 (-1) 1 0
  succ := bilinVec2 1 0 0 0 0 1 0 0
  prec_prec' u v w := by
    ext i; fin_cases i
    · simp [bilinVec2]
    · simp [bilinVec2]; ring
  prec_succ' u v w := by
    ext i; fin_cases i
    · simp [bilinVec2]
    · simp [bilinVec2]; ring
  succ_succ' u v w := by
    ext i; fin_cases i
    · simp [bilinVec2]; ring
    · simp [bilinVec2]; ring

/-- `Dend_2^6`: `e₁ ≺ e₁ = e₁`, `e₂ ≻ e₂ = e₂`. -/
def dend2_6 (K : Type*) [CommRing K] : DendriformAlgebra K (Vec2 K) where
  prec := bilinVec2 1 0 0 0 0 0 0 0
  succ := bilinVec2 0 0 0 0 0 0 0 1
  prec_prec' u v w := by
    ext i; fin_cases i
    · simp [bilinVec2]; ring
    · simp [bilinVec2]
  prec_succ' u v w := by ext i; fin_cases i <;> simp [bilinVec2]
  succ_succ' u v w := by
    ext i; fin_cases i
    · simp [bilinVec2]
    · simp [bilinVec2]; ring

/-- `Dend_2^7`: `e₁ ≺ e₂ = -e₂`, `e₂ ≺ e₂ = e₂`, `e₁ ≻ e₁ = e₁`, `e₁ ≻ e₂ = e₂`. -/
def dend2_7 (K : Type*) [CommRing K] : DendriformAlgebra K (Vec2 K) where
  prec := bilinVec2 0 0 0 0 0 (-1) 0 1
  succ := bilinVec2 1 0 0 0 0 1 0 0
  prec_prec' u v w := by
    ext i; fin_cases i
    · simp [bilinVec2]
    · simp [bilinVec2]; ring
  prec_succ' u v w := by
    ext i; fin_cases i
    · simp [bilinVec2]
    · simp [bilinVec2]; ring
  succ_succ' u v w := by
    ext i; fin_cases i
    · simp [bilinVec2]; ring
    · simp [bilinVec2]; ring

/-- `Dend_2^8`: `e₁ ≺ e₁ = e₁ + e₂`, `e₁ ≺ e₂ = -e₂`, `e₂ ≺ e₂ = e₂`,
`e₁ ≻ e₁ = -e₂`, `e₁ ≻ e₂ = e₂`. -/
def dend2_8 (K : Type*) [CommRing K] : DendriformAlgebra K (Vec2 K) where
  prec := bilinVec2 1 0 0 0 1 (-1) 0 1
  succ := bilinVec2 0 0 0 0 (-1) 1 0 0
  prec_prec' u v w := by
    ext i; fin_cases i
    · simp [bilinVec2]; ring
    · simp [bilinVec2]; ring
  prec_succ' u v w := by
    ext i; fin_cases i
    · simp [bilinVec2]
    · simp [bilinVec2]; ring
  succ_succ' u v w := by
    ext i; fin_cases i
    · simp [bilinVec2]
    · simp [bilinVec2]; ring

/-- `Dend_2^9`: `e₁ ≺ e₁ = e₁`, `e₂ ≺ e₁ = e₂`, `e₂ ≻ e₁ = -e₂`, `e₂ ≻ e₂ = e₂`. -/
def dend2_9 (K : Type*) [CommRing K] : DendriformAlgebra K (Vec2 K) where
  prec := bilinVec2 1 0 0 0 0 0 1 0
  succ := bilinVec2 0 0 0 0 0 0 (-1) 1
  prec_prec' u v w := by
    ext i; fin_cases i
    · simp [bilinVec2]; ring
    · simp [bilinVec2]; ring
  prec_succ' u v w := by
    ext i; fin_cases i
    · simp [bilinVec2]
    · simp [bilinVec2]; ring
  succ_succ' u v w := by
    ext i; fin_cases i
    · simp [bilinVec2]
    · simp [bilinVec2]; ring

/-- `Dend_2^{10}`: `e₁ ≺ e₁ = -e₂`, `e₂ ≺ e₁ = e₂`,
`e₁ ≻ e₁ = e₁ + e₂`, `e₂ ≻ e₁ = -e₂`, `e₂ ≻ e₂ = e₂`. -/
def dend2_10 (K : Type*) [CommRing K] : DendriformAlgebra K (Vec2 K) where
  prec := bilinVec2 0 0 0 0 (-1) 0 1 0
  succ := bilinVec2 1 0 0 0 1 0 (-1) 1
  prec_prec' u v w := by
    ext i; fin_cases i
    · simp [bilinVec2]
    · simp [bilinVec2]; ring
  prec_succ' u v w := by
    ext i; fin_cases i
    · simp [bilinVec2]
    · simp [bilinVec2]; ring
  succ_succ' u v w := by
    ext i; fin_cases i
    · simp [bilinVec2]; ring
    · simp [bilinVec2]; ring

/-- `Dend_2^{11}`: `e₂ ≺ e₁ = e₂`, `e₁ ≻ e₁ = e₁`, `e₁ ≻ e₂ = e₂`. -/
def dend2_11 (K : Type*) [CommRing K] : DendriformAlgebra K (Vec2 K) where
  prec := bilinVec2 0 0 0 0 0 0 1 0
  succ := bilinVec2 1 0 0 0 0 1 0 0
  prec_prec' u v w := by
    ext i; fin_cases i
    · simp [bilinVec2]
    · simp [bilinVec2]; ring
  prec_succ' u v w := by
    ext i; fin_cases i
    · simp [bilinVec2]
    · simp [bilinVec2]; ring
  succ_succ' u v w := by
    ext i; fin_cases i
    · simp [bilinVec2]; ring
    · simp [bilinVec2]; ring

/-- `Dend_2^{12}`: `e₁ ≺ e₁ = e₁`, `e₂ ≺ e₁ = e₂`, `e₁ ≻ e₂ = e₂`. -/
def dend2_12 (K : Type*) [CommRing K] : DendriformAlgebra K (Vec2 K) where
  prec := bilinVec2 1 0 0 0 0 0 1 0
  succ := bilinVec2 0 0 0 0 0 1 0 0
  prec_prec' u v w := by
    ext i; fin_cases i
    · simp [bilinVec2]; ring
    · simp [bilinVec2]; ring
  prec_succ' u v w := by
    ext i; fin_cases i
    · simp [bilinVec2]
    · simp [bilinVec2]; ring
  succ_succ' u v w := by
    ext i; fin_cases i
    · simp [bilinVec2]
    · simp [bilinVec2]; ring

@[simp]
theorem dend2_1_prec (K : Type*) [CommRing K] (u v : Vec2 K) :
    (dend2_1 K).prec u v = ![u 0 * v 0, 0] := by
  ext i; fin_cases i <;> simp [dend2_1, bilinVec2]

@[simp]
theorem dend2_1_succ (K : Type*) [CommRing K] (u v : Vec2 K) :
    (dend2_1 K).succ u v = ![0, u 0 * v 1] := by
  ext i; fin_cases i <;> simp [dend2_1, bilinVec2]

@[simp]
theorem dend2_2_prec {K : Type*} [CommRing K] (α : K) (u v : Vec2 K) :
    (dend2_2 α).prec u v = ![0, u 0 * v 0] := by
  ext i; fin_cases i <;> simp [dend2_2, bilinVec2]

@[simp]
theorem dend2_2_succ {K : Type*} [CommRing K] (α : K) (u v : Vec2 K) :
    (dend2_2 α).succ u v = ![0, α * (u 0 * v 0)] := by
  ext i; fin_cases i <;> simp [dend2_2, bilinVec2]

@[simp]
theorem dend2_3_prec (K : Type*) [CommRing K] (u v : Vec2 K) :
    (dend2_3 K).prec u v = ![u 0 * v 0, u 1 * v 0] := by
  ext i; fin_cases i <;> simp [dend2_3, bilinVec2]

@[simp]
theorem dend2_3_succ (K : Type*) [CommRing K] (u v : Vec2 K) :
    (dend2_3 K).succ u v = ![0, u 0 * v 1 - u 1 * v 0] := by
  ext i; fin_cases i <;> simp [dend2_3, bilinVec2, sub_eq_add_neg]

@[simp]
theorem dend2_4_prec (K : Type*) [CommRing K] (u v : Vec2 K) :
    (dend2_4 K).prec u v = ![0, u 1 * v 0] := by
  ext i; fin_cases i <;> simp [dend2_4, bilinVec2]

@[simp]
theorem dend2_4_succ (K : Type*) [CommRing K] (u v : Vec2 K) :
    (dend2_4 K).succ u v = ![u 0 * v 0, 0] := by
  ext i; fin_cases i <;> simp [dend2_4, bilinVec2]

@[simp]
theorem dend2_5_prec (K : Type*) [CommRing K] (u v : Vec2 K) :
    (dend2_5 K).prec u v = ![0, -u 0 * v 1 + u 1 * v 0] := by
  ext i; fin_cases i <;> simp [dend2_5, bilinVec2]

@[simp]
theorem dend2_5_succ (K : Type*) [CommRing K] (u v : Vec2 K) :
    (dend2_5 K).succ u v = ![u 0 * v 0, u 0 * v 1] := by
  ext i; fin_cases i <;> simp [dend2_5, bilinVec2]

@[simp]
theorem dend2_6_prec (K : Type*) [CommRing K] (u v : Vec2 K) :
    (dend2_6 K).prec u v = ![u 0 * v 0, 0] := by
  ext i; fin_cases i <;> simp [dend2_6, bilinVec2]

@[simp]
theorem dend2_6_succ (K : Type*) [CommRing K] (u v : Vec2 K) :
    (dend2_6 K).succ u v = ![0, u 1 * v 1] := by
  ext i; fin_cases i <;> simp [dend2_6, bilinVec2]

@[simp]
theorem dend2_7_prec (K : Type*) [CommRing K] (u v : Vec2 K) :
    (dend2_7 K).prec u v = ![0, -u 0 * v 1 + u 1 * v 1] := by
  ext i; fin_cases i <;> simp [dend2_7, bilinVec2]

@[simp]
theorem dend2_7_succ (K : Type*) [CommRing K] (u v : Vec2 K) :
    (dend2_7 K).succ u v = ![u 0 * v 0, u 0 * v 1] := by
  ext i; fin_cases i <;> simp [dend2_7, bilinVec2]

@[simp]
theorem dend2_8_prec (K : Type*) [CommRing K] (u v : Vec2 K) :
    (dend2_8 K).prec u v = ![u 0 * v 0, u 0 * v 0 - u 0 * v 1 + u 1 * v 1] := by
  ext i; fin_cases i
  · simp [dend2_8, bilinVec2]
  · simp [dend2_8, bilinVec2]; ring

@[simp]
theorem dend2_8_succ (K : Type*) [CommRing K] (u v : Vec2 K) :
    (dend2_8 K).succ u v = ![0, -u 0 * v 0 + u 0 * v 1] := by
  ext i; fin_cases i <;> simp [dend2_8, bilinVec2]

@[simp]
theorem dend2_9_prec (K : Type*) [CommRing K] (u v : Vec2 K) :
    (dend2_9 K).prec u v = ![u 0 * v 0, u 1 * v 0] := by
  ext i; fin_cases i <;> simp [dend2_9, bilinVec2]

@[simp]
theorem dend2_9_succ (K : Type*) [CommRing K] (u v : Vec2 K) :
    (dend2_9 K).succ u v = ![0, -u 1 * v 0 + u 1 * v 1] := by
  ext i; fin_cases i <;> simp [dend2_9, bilinVec2]

@[simp]
theorem dend2_10_prec (K : Type*) [CommRing K] (u v : Vec2 K) :
    (dend2_10 K).prec u v = ![0, -u 0 * v 0 + u 1 * v 0] := by
  ext i; fin_cases i <;> simp [dend2_10, bilinVec2]

@[simp]
theorem dend2_10_succ (K : Type*) [CommRing K] (u v : Vec2 K) :
    (dend2_10 K).succ u v = ![u 0 * v 0, u 0 * v 0 - u 1 * v 0 + u 1 * v 1] := by
  ext i; fin_cases i
  · simp [dend2_10, bilinVec2]
  · simp [dend2_10, bilinVec2]; ring

@[simp]
theorem dend2_11_prec (K : Type*) [CommRing K] (u v : Vec2 K) :
    (dend2_11 K).prec u v = ![0, u 1 * v 0] := by
  ext i; fin_cases i <;> simp [dend2_11, bilinVec2]

@[simp]
theorem dend2_11_succ (K : Type*) [CommRing K] (u v : Vec2 K) :
    (dend2_11 K).succ u v = ![u 0 * v 0, u 0 * v 1] := by
  ext i; fin_cases i <;> simp [dend2_11, bilinVec2]

@[simp]
theorem dend2_12_prec (K : Type*) [CommRing K] (u v : Vec2 K) :
    (dend2_12 K).prec u v = ![u 0 * v 0, u 1 * v 0] := by
  ext i; fin_cases i <;> simp [dend2_12, bilinVec2]

@[simp]
theorem dend2_12_succ (K : Type*) [CommRing K] (u v : Vec2 K) :
    (dend2_12 K).succ u v = ![0, u 0 * v 1] := by
  ext i; fin_cases i <;> simp [dend2_12, bilinVec2]

end Algebras

section NonIsomorphism

/-- Index of the twelve classification families in Theorem 1.1. -/
inductive Dend2Family (K : Type*)
  | d1
  | d2 (α : K)
  | d3
  | d4
  | d5
  | d6
  | d7
  | d8
  | d9
  | d10
  | d11
  | d12
  deriving DecidableEq

/-- The two-dimensional dendriform algebra indexed by `Dend2Family K`. -/
def dend2OfFamily {K : Type*} [CommRing K] : Dend2Family K → DendriformAlgebra K (Vec2 K)
  | .d1 => dend2_1 K
  | .d2 α => dend2_2 α
  | .d3 => dend2_3 K
  | .d4 => dend2_4 K
  | .d5 => dend2_5 K
  | .d6 => dend2_6 K
  | .d7 => dend2_7 K
  | .d8 => dend2_8 K
  | .d9 => dend2_9 K
  | .d10 => dend2_10 K
  | .d11 => dend2_11 K
  | .d12 => dend2_12 K

@[simp] theorem dend2OfFamily_d1 (K : Type*) [CommRing K] :
    dend2OfFamily (Dend2Family.d1 : Dend2Family K) = dend2_1 K := by simp [dend2OfFamily]

@[simp] theorem dend2OfFamily_d2 {K : Type*} [CommRing K] (α : K) :
    dend2OfFamily (Dend2Family.d2 α) = dend2_2 α := by simp [dend2OfFamily]

@[simp] theorem dend2OfFamily_d3 (K : Type*) [CommRing K] :
    dend2OfFamily (Dend2Family.d3 : Dend2Family K) = dend2_3 K := by simp [dend2OfFamily]

@[simp] theorem dend2OfFamily_d4 (K : Type*) [CommRing K] :
    dend2OfFamily (Dend2Family.d4 : Dend2Family K) = dend2_4 K := by simp [dend2OfFamily]

@[simp] theorem dend2OfFamily_d5 (K : Type*) [CommRing K] :
    dend2OfFamily (Dend2Family.d5 : Dend2Family K) = dend2_5 K := by simp [dend2OfFamily]

@[simp] theorem dend2OfFamily_d6 (K : Type*) [CommRing K] :
    dend2OfFamily (Dend2Family.d6 : Dend2Family K) = dend2_6 K := by simp [dend2OfFamily]

@[simp] theorem dend2OfFamily_d7 (K : Type*) [CommRing K] :
    dend2OfFamily (Dend2Family.d7 : Dend2Family K) = dend2_7 K := by simp [dend2OfFamily]

@[simp] theorem dend2OfFamily_d8 (K : Type*) [CommRing K] :
    dend2OfFamily (Dend2Family.d8 : Dend2Family K) = dend2_8 K := by simp [dend2OfFamily]

@[simp] theorem dend2OfFamily_d9 (K : Type*) [CommRing K] :
    dend2OfFamily (Dend2Family.d9 : Dend2Family K) = dend2_9 K := by simp [dend2OfFamily]

@[simp] theorem dend2OfFamily_d10 (K : Type*) [CommRing K] :
    dend2OfFamily (Dend2Family.d10 : Dend2Family K) = dend2_10 K := by simp [dend2OfFamily]

@[simp] theorem dend2OfFamily_d11 (K : Type*) [CommRing K] :
    dend2OfFamily (Dend2Family.d11 : Dend2Family K) = dend2_11 K := by simp [dend2OfFamily]

@[simp] theorem dend2OfFamily_d12 (K : Type*) [CommRing K] :
    dend2OfFamily (Dend2Family.d12 : Dend2Family K) = dend2_12 K := by simp [dend2OfFamily]

private def IsTwoStepNilpotentTotal {K E : Type*} [CommSemiring K] [AddCommMonoid E] [Module K E]
    (A : DendriformAlgebra K E) : Prop :=
  ∀ u v w : E, A.totalMul (A.totalMul u v) w = 0

private def HasPrecIdem {K E : Type*} [CommSemiring K] [AddCommMonoid E] [Module K E]
    (A : DendriformAlgebra K E) : Prop :=
  ∃ x : E, x ≠ 0 ∧ A.prec x x = x

private def HasSuccIdem {K E : Type*} [CommSemiring K] [AddCommMonoid E] [Module K E]
    (A : DendriformAlgebra K E) : Prop :=
  ∃ x : E, x ≠ 0 ∧ A.succ x x = x

private def IsPrecAlt {K E : Type*} [CommSemiring K] [AddCommMonoid E] [Module K E]
    (A : DendriformAlgebra K E) : Prop :=
  ∀ u : E, A.prec u u = 0

private def IsSuccAlt {K E : Type*} [CommSemiring K] [AddCommMonoid E] [Module K E]
    (A : DendriformAlgebra K E) : Prop :=
  ∀ u : E, A.succ u u = 0

private def IsPrecComm {K E : Type*} [CommSemiring K] [AddCommMonoid E] [Module K E]
    (A : DendriformAlgebra K E) : Prop :=
  ∀ u v : E, A.prec u v = A.prec v u

private def IsSuccComm {K E : Type*} [CommSemiring K] [AddCommMonoid E] [Module K E]
    (A : DendriformAlgebra K E) : Prop :=
  ∀ u v : E, A.succ u v = A.succ v u

private def IsTotalComm {K E : Type*} [CommSemiring K] [AddCommMonoid E] [Module K E]
    (A : DendriformAlgebra K E) : Prop :=
  ∀ u v : E, A.totalMul u v = A.totalMul v u

private def HasAnn {E : Type*} [Zero E] (m : E → E → E) : Prop :=
  ∃ x : E, x ≠ 0 ∧ ∀ y : E, m x y = 0

private theorem isTwoStepNilpotentTotal_iff {K E F : Type*} [CommSemiring K]
    [AddCommMonoid E] [Module K E] [AddCommMonoid F] [Module K F]
    {A : DendriformAlgebra K E} {B : DendriformAlgebra K F}
    (e : DendriformAlgebra.Equiv A B) :
    IsTwoStepNilpotentTotal A ↔ IsTwoStepNilpotentTotal B := by
  constructor
  · intro h u v w
    have h0 := congrArg e (h (e.symm u) (e.symm v) (e.symm w))
    simpa [e.map_totalMul] using h0
  · intro h u v w
    have h0 := h (e u) (e v) (e w)
    rw [← e.map_totalMul, ← e.map_totalMul] at h0
    exact e.toLinearEquiv.injective (by simpa using h0)

private theorem hasIdem_iff {K E F : Type*} [CommSemiring K]
    [AddCommMonoid E] [Module K E] [AddCommMonoid F] [Module K F]
    {A : DendriformAlgebra K E} {B : DendriformAlgebra K F}
    (e : DendriformAlgebra.Equiv A B)
    (mA : E → E → E) (mB : F → F → F) (hm : ∀ u v : E, e (mA u v) = mB (e u) (e v)) :
    (∃ x : E, x ≠ 0 ∧ mA x x = x) ↔ (∃ y : F, y ≠ 0 ∧ mB y y = y) := by
  have hms : ∀ u v : F, e.symm (mB u v) = mA (e.symm u) (e.symm v) := fun u v ↦
    e.toLinearEquiv.injective (by simp [hm])
  constructor
  · rintro ⟨x, hx, hxx⟩
    refine ⟨e x, fun h ↦ hx (e.toLinearEquiv.injective (by simpa using h)), ?_⟩
    rw [← hm, hxx]
  · rintro ⟨y, hy, hyy⟩
    refine ⟨e.symm y, fun h ↦ hy (e.symm.toLinearEquiv.injective (by simpa using h)), ?_⟩
    rw [← hms, hyy]

private theorem isAlt_iff {K E F : Type*} [CommSemiring K]
    [AddCommMonoid E] [Module K E] [AddCommMonoid F] [Module K F]
    {A : DendriformAlgebra K E} {B : DendriformAlgebra K F}
    (e : DendriformAlgebra.Equiv A B)
    (mA : E → E → E) (mB : F → F → F) (hm : ∀ u v : E, e (mA u v) = mB (e u) (e v)) :
    (∀ u : E, mA u u = 0) ↔ (∀ v : F, mB v v = 0) := by
  constructor
  · intro h v
    have h0 := congrArg e (h (e.symm v))
    simpa [hm] using h0
  · intro h u
    have h0 := h (e u)
    rw [← hm] at h0
    exact e.toLinearEquiv.injective (by simpa using h0)

private theorem isComm_iff {K E F : Type*} [CommSemiring K]
    [AddCommMonoid E] [Module K E] [AddCommMonoid F] [Module K F]
    {A : DendriformAlgebra K E} {B : DendriformAlgebra K F}
    (e : DendriformAlgebra.Equiv A B)
    (mA : E → E → E) (mB : F → F → F) (hm : ∀ u v : E, e (mA u v) = mB (e u) (e v)) :
    (∀ u v : E, mA u v = mA v u) ↔ (∀ u v : F, mB u v = mB v u) := by
  constructor
  · intro h u v
    have h0 := congrArg e (h (e.symm u) (e.symm v))
    simpa [hm] using h0
  · intro h u v
    have h0 := h (e u) (e v)
    rw [← hm, ← hm] at h0
    exact e.toLinearEquiv.injective h0

private theorem hasAnn_iff {K E F : Type*} [CommSemiring K]
    [AddCommMonoid E] [Module K E] [AddCommMonoid F] [Module K F]
    {A : DendriformAlgebra K E} {B : DendriformAlgebra K F}
    (e : DendriformAlgebra.Equiv A B)
    (mA : E → E → E) (mB : F → F → F) (hm : ∀ u v : E, e (mA u v) = mB (e u) (e v)) :
    HasAnn mA ↔ HasAnn mB := by
  have hms : ∀ u v : F, e.symm (mB u v) = mA (e.symm u) (e.symm v) := fun u v ↦
    e.toLinearEquiv.injective (by simp [hm])
  constructor
  · rintro ⟨x, hx, hxy⟩
    refine ⟨e x, fun h ↦ hx (e.toLinearEquiv.injective (by simpa using h)), fun y ↦ ?_⟩
    have h0 := congrArg e (hxy (e.symm y))
    simpa [hm] using h0
  · rintro ⟨y, hy, hyx⟩
    refine ⟨e.symm y, fun h ↦ hy (e.symm.toLinearEquiv.injective (by simpa using h)), fun x ↦ ?_⟩
    have h0 := congrArg e.symm (hyx (e x))
    simpa [hms] using h0

private theorem d2_not_equiv_of_ne {α β : ℂ} (hαβ : α ≠ β) :
    IsEmpty (DendriformAlgebra.Equiv (dend2_2 α) (dend2_2 β)) := by
  refine ⟨fun e ↦ hαβ ?_⟩
  have h1 : ∀ u v : Vec2 ℂ, (dend2_2 α).succ u v = α • (dend2_2 α).prec u v := by
    intro u v; ext i; fin_cases i <;> simp
  have h2 := congrArg e (h1 (e.symm (e₁ ℂ)) (e.symm (e₁ ℂ)))
  simp only [e.map_succ, e.map_prec, e.apply_symm_apply, map_smul] at h2
  have h3 := congr_fun h2 1
  simp at h3
  exact h3.symm

private theorem vec2_ne_zero_of_zero {u : Vec2 ℂ} (h : u 0 ≠ 0) : u ≠ 0 :=
  fun h0 ↦ h (by simp [h0])

private theorem vec2_ne_zero_of_one {u : Vec2 ℂ} (h : u 1 ≠ 0) : u ≠ 0 :=
  fun h0 ↦ h (by simp [h0])

private theorem not_equiv_of_inv {A B : DendriformAlgebra ℂ (Vec2 ℂ)}
    (P : DendriformAlgebra ℂ (Vec2 ℂ) → Prop)
    (hiff : ∀ {C D : DendriformAlgebra ℂ (Vec2 ℂ)}, DendriformAlgebra.Equiv C D → (P C ↔ P D))
    (hA : P A) (hB : ¬ P B) :
    IsEmpty (DendriformAlgebra.Equiv A B) :=
  ⟨fun e ↦ hB ((hiff e).mp hA)⟩

private theorem not_equiv_symm {A B : DendriformAlgebra ℂ (Vec2 ℂ)}
    (h : IsEmpty (DendriformAlgebra.Equiv A B)) :
    IsEmpty (DendriformAlgebra.Equiv B A) :=
  ⟨fun e ↦ h.false e.symm⟩

private def invClass : Dend2Family ℂ → Fin 4
  | .d2 _ => 0
  | .d1 | .d3 | .d8 | .d12 => 1
  | .d4 | .d5 | .d10 | .d11 => 2
  | .d6 | .d7 | .d9 => 3

private theorem hasPrecIdem_d1 : HasPrecIdem (dend2_1 ℂ) :=
  ⟨e₁ ℂ, vec2_ne_zero_of_zero one_ne_zero, by ext i; fin_cases i <;> simp⟩

private theorem hasPrecIdem_d3 : HasPrecIdem (dend2_3 ℂ) :=
  ⟨e₁ ℂ, vec2_ne_zero_of_zero one_ne_zero, by ext i; fin_cases i <;> simp⟩

private theorem hasPrecIdem_d6 : HasPrecIdem (dend2_6 ℂ) :=
  ⟨e₁ ℂ, vec2_ne_zero_of_zero one_ne_zero, by ext i; fin_cases i <;> simp⟩

private theorem hasPrecIdem_d7 : HasPrecIdem (dend2_7 ℂ) :=
  ⟨e₂ ℂ, vec2_ne_zero_of_one one_ne_zero, by ext i; fin_cases i <;> simp⟩

private theorem hasPrecIdem_d8 : HasPrecIdem (dend2_8 ℂ) :=
  ⟨e₂ ℂ, vec2_ne_zero_of_one one_ne_zero, by ext i; fin_cases i <;> simp⟩

private theorem hasPrecIdem_d9 : HasPrecIdem (dend2_9 ℂ) :=
  ⟨e₁ ℂ, vec2_ne_zero_of_zero one_ne_zero, by ext i; fin_cases i <;> simp⟩

private theorem hasPrecIdem_d12 : HasPrecIdem (dend2_12 ℂ) :=
  ⟨e₁ ℂ, vec2_ne_zero_of_zero one_ne_zero, by ext i; fin_cases i <;> simp⟩

private theorem not_hasPrecIdem_d4 : ¬ HasPrecIdem (dend2_4 ℂ) := by
  rintro ⟨x, hx, hxx⟩
  have h0 := congr_fun hxx 0
  have h1 := congr_fun hxx 1
  simp only [dend2_4_prec, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hx0 : x 0 = 0 := h0.symm
  rw [hx0, mul_zero] at h1
  apply hx; ext i; fin_cases i <;> simp [hx0, h1.symm]

private theorem not_hasPrecIdem_d5 : ¬ HasPrecIdem (dend2_5 ℂ) := by
  rintro ⟨x, hx, hxx⟩
  have h0 := congr_fun hxx 0
  have h1 := congr_fun hxx 1
  simp only [dend2_5_prec, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hx1 : x 1 = 0 := by linear_combination -h1
  apply hx; ext i; fin_cases i <;> simp [h0.symm, hx1]

private theorem not_hasPrecIdem_d10 : ¬ HasPrecIdem (dend2_10 ℂ) := by
  rintro ⟨x, hx, hxx⟩
  have h0 := congr_fun hxx 0
  have h1 := congr_fun hxx 1
  simp only [dend2_10_prec, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hx0 : x 0 = 0 := h0.symm
  rw [hx0] at h1
  simp only [mul_zero, neg_zero, zero_add] at h1
  apply hx; ext i; fin_cases i <;> simp [hx0, h1.symm]

private theorem not_hasPrecIdem_d11 : ¬ HasPrecIdem (dend2_11 ℂ) := by
  rintro ⟨x, hx, hxx⟩
  have h0 := congr_fun hxx 0
  have h1 := congr_fun hxx 1
  simp only [dend2_11_prec, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hx0 : x 0 = 0 := h0.symm
  rw [hx0, mul_zero] at h1
  apply hx; ext i; fin_cases i <;> simp [hx0, h1.symm]

private theorem hasSuccIdem_d4 : HasSuccIdem (dend2_4 ℂ) :=
  ⟨e₁ ℂ, vec2_ne_zero_of_zero one_ne_zero, by ext i; fin_cases i <;> simp⟩

private theorem hasSuccIdem_d5 : HasSuccIdem (dend2_5 ℂ) :=
  ⟨e₁ ℂ, vec2_ne_zero_of_zero one_ne_zero, by ext i; fin_cases i <;> simp⟩

private theorem hasSuccIdem_d6 : HasSuccIdem (dend2_6 ℂ) :=
  ⟨e₂ ℂ, vec2_ne_zero_of_one one_ne_zero, by ext i; fin_cases i <;> simp⟩

private theorem hasSuccIdem_d7 : HasSuccIdem (dend2_7 ℂ) :=
  ⟨e₁ ℂ, vec2_ne_zero_of_zero one_ne_zero, by ext i; fin_cases i <;> simp⟩

private theorem hasSuccIdem_d9 : HasSuccIdem (dend2_9 ℂ) :=
  ⟨e₂ ℂ, vec2_ne_zero_of_one one_ne_zero, by ext i; fin_cases i <;> simp⟩

private theorem hasSuccIdem_d10 : HasSuccIdem (dend2_10 ℂ) :=
  ⟨e₂ ℂ, vec2_ne_zero_of_one one_ne_zero, by ext i; fin_cases i <;> simp⟩

private theorem hasSuccIdem_d11 : HasSuccIdem (dend2_11 ℂ) :=
  ⟨e₁ ℂ, vec2_ne_zero_of_zero one_ne_zero, by ext i; fin_cases i <;> simp⟩

private theorem not_hasSuccIdem_d1 : ¬ HasSuccIdem (dend2_1 ℂ) := by
  rintro ⟨x, hx, hxx⟩
  have h0 := congr_fun hxx 0
  have h1 := congr_fun hxx 1
  simp only [dend2_1_succ, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hx0 : x 0 = 0 := h0.symm
  rw [hx0, zero_mul] at h1
  apply hx; ext i; fin_cases i <;> simp [hx0, h1.symm]

private theorem not_hasSuccIdem_d3 : ¬ HasSuccIdem (dend2_3 ℂ) := by
  rintro ⟨x, hx, hxx⟩
  have h0 := congr_fun hxx 0
  have h1 := congr_fun hxx 1
  simp only [dend2_3_succ, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hx1 : x 1 = 0 := by linear_combination -h1
  apply hx; ext i; fin_cases i <;> simp [h0.symm, hx1]

private theorem not_hasSuccIdem_d8 : ¬ HasSuccIdem (dend2_8 ℂ) := by
  rintro ⟨x, hx, hxx⟩
  have h0 := congr_fun hxx 0
  have h1 := congr_fun hxx 1
  simp only [dend2_8_succ, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hx0 : x 0 = 0 := h0.symm
  rw [hx0] at h1
  simp only [zero_mul, neg_zero, zero_add] at h1
  apply hx; ext i; fin_cases i <;> simp [hx0, h1.symm]

private theorem not_hasSuccIdem_d12 : ¬ HasSuccIdem (dend2_12 ℂ) := by
  rintro ⟨x, hx, hxx⟩
  have h0 := congr_fun hxx 0
  have h1 := congr_fun hxx 1
  simp only [dend2_12_succ, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hx0 : x 0 = 0 := h0.symm
  rw [hx0, zero_mul] at h1
  apply hx; ext i; fin_cases i <;> simp [hx0, h1.symm]

private theorem invClass_invariant {f₁ f₂ : Dend2Family ℂ} (hne : invClass f₁ ≠ invClass f₂) :
    IsEmpty (DendriformAlgebra.Equiv (dend2OfFamily f₁) (dend2OfFamily f₂)) := by
  have hnil : ∀ f : Dend2Family ℂ, invClass f ≠ 0 →
      ¬ IsTwoStepNilpotentTotal (dend2OfFamily f) := by
    intro f hf h0
    have hidem : (dend2OfFamily f).totalMul (e₁ ℂ) (e₁ ℂ) = e₁ ℂ := by
      cases f with
      | d2 _ => exact absurd rfl hf
      | d1 | d3 | d4 | d5 | d6 | d7 | d8 | d9 | d10 | d11 | d12 =>
        ext i; fin_cases i <;> simp [dend2OfFamily, DendriformAlgebra.totalMul_apply]
    have h1 := congr_fun (h0 (e₁ ℂ) (e₁ ℂ) (e₁ ℂ)) 0
    rw [hidem, hidem] at h1
    simp at h1
  have hpi : ∀ f : Dend2Family ℂ,
      (invClass f = 1 ∨ invClass f = 3) → HasPrecIdem (dend2OfFamily f) := by
    intro f hf
    cases f with
    | d1 => exact hasPrecIdem_d1
    | d3 => exact hasPrecIdem_d3
    | d6 => exact hasPrecIdem_d6
    | d7 => exact hasPrecIdem_d7
    | d8 => exact hasPrecIdem_d8
    | d9 => exact hasPrecIdem_d9
    | d12 => exact hasPrecIdem_d12
    | d2 _ | d4 | d5 | d10 | d11 => simp [invClass] at hf
  have hnpi : ∀ f : Dend2Family ℂ, invClass f = 2 → ¬ HasPrecIdem (dend2OfFamily f) := by
    intro f hf
    cases f with
    | d4 => exact not_hasPrecIdem_d4
    | d5 => exact not_hasPrecIdem_d5
    | d10 => exact not_hasPrecIdem_d10
    | d11 => exact not_hasPrecIdem_d11
    | d1 | d2 _ | d3 | d6 | d7 | d8 | d9 | d12 => simp [invClass] at hf
  have hsi : ∀ f : Dend2Family ℂ,
      (invClass f = 2 ∨ invClass f = 3) → HasSuccIdem (dend2OfFamily f) := by
    intro f hf
    cases f with
    | d4 => exact hasSuccIdem_d4
    | d5 => exact hasSuccIdem_d5
    | d6 => exact hasSuccIdem_d6
    | d7 => exact hasSuccIdem_d7
    | d9 => exact hasSuccIdem_d9
    | d10 => exact hasSuccIdem_d10
    | d11 => exact hasSuccIdem_d11
    | d1 | d2 _ | d3 | d8 | d12 => simp [invClass] at hf
  have hnsi : ∀ f : Dend2Family ℂ, invClass f = 1 → ¬ HasSuccIdem (dend2OfFamily f) := by
    intro f hf
    cases f with
    | d1 => exact not_hasSuccIdem_d1
    | d3 => exact not_hasSuccIdem_d3
    | d8 => exact not_hasSuccIdem_d8
    | d12 => exact not_hasSuccIdem_d12
    | d2 _ | d4 | d5 | d6 | d7 | d9 | d10 | d11 => simp [invClass] at hf
  have h_nil_step : ∀ {g₁ g₂}, invClass g₁ = 0 → invClass g₂ ≠ 0 →
      IsEmpty (DendriformAlgebra.Equiv (dend2OfFamily g₁) (dend2OfFamily g₂)) := by
    intro g₁ g₂ hg1 hg2
    refine not_equiv_of_inv IsTwoStepNilpotentTotal isTwoStepNilpotentTotal_iff ?_ (hnil g₂ hg2)
    cases g₁ with
    | d2 α =>
      intro u v w; ext i; fin_cases i <;> simp [dend2OfFamily, DendriformAlgebra.totalMul_apply]
    | d1 | d3 | d4 | d5 | d6 | d7 | d8 | d9 | d10 | d11 | d12 => simp [invClass] at hg1
  have hpi_iff : ∀ {C D : DendriformAlgebra ℂ (Vec2 ℂ)},
      DendriformAlgebra.Equiv C D → (HasPrecIdem C ↔ HasPrecIdem D) :=
    fun e ↦ hasIdem_iff e _ _ e.map_prec
  have hsi_iff : ∀ {C D : DendriformAlgebra ℂ (Vec2 ℂ)},
      DendriformAlgebra.Equiv C D → (HasSuccIdem C ↔ HasSuccIdem D) :=
    fun e ↦ hasIdem_iff e _ _ e.map_succ
  rcases eq_or_ne (invClass f₁) 0 with h1 | h1
  · exact h_nil_step h1 (h1 ▸ hne.symm)
  rcases eq_or_ne (invClass f₂) 0 with h2 | h2
  · exact not_equiv_symm (h_nil_step h2 (h2 ▸ hne))
  generalize hc1 : invClass f₁ = c1 at h1 hne
  generalize hc2 : invClass f₂ = c2 at h2 hne
  fin_cases c1 <;> fin_cases c2
  all_goals first
    | exact absurd rfl h1
    | exact absurd rfl h2
    | exact absurd rfl hne
    | exact not_equiv_of_inv HasPrecIdem hpi_iff (hpi f₁ (Or.inl hc1)) (hnpi f₂ hc2)
    | exact not_equiv_symm
        (not_equiv_of_inv HasSuccIdem hsi_iff (hsi f₂ (Or.inr hc2)) (hnsi f₁ hc1))
    | exact not_equiv_symm
        (not_equiv_of_inv HasPrecIdem hpi_iff (hpi f₂ (Or.inl hc2)) (hnpi f₁ hc1))
    | exact not_equiv_symm
        (not_equiv_of_inv HasPrecIdem hpi_iff (hpi f₂ (Or.inr hc2)) (hnpi f₁ hc1))
    | exact not_equiv_of_inv HasSuccIdem hsi_iff (hsi f₁ (Or.inr hc1)) (hnsi f₂ hc2)
    | exact not_equiv_of_inv HasPrecIdem hpi_iff (hpi f₁ (Or.inr hc1)) (hnpi f₂ hc2)

private theorem class1_not_equiv {f₁ f₂ : Dend2Family ℂ}
    (hc1 : invClass f₁ = 1) (hc2 : invClass f₂ = 1) (hne : f₁ ≠ f₂) :
    IsEmpty (DendriformAlgebra.Equiv (dend2OfFamily f₁) (dend2OfFamily f₂)) := by
  have hsa_iff : ∀ {C D : DendriformAlgebra ℂ (Vec2 ℂ)},
      DendriformAlgebra.Equiv C D → (IsSuccAlt C ↔ IsSuccAlt D) :=
    fun e ↦ isAlt_iff e _ _ e.map_succ
  have hpc_iff : ∀ {C D : DendriformAlgebra ℂ (Vec2 ℂ)},
      DendriformAlgebra.Equiv C D → (IsPrecComm C ↔ IsPrecComm D) :=
    fun e ↦ isComm_iff e _ _ e.map_prec
  have hrpa_iff : ∀ {C D : DendriformAlgebra ℂ (Vec2 ℂ)},
      DendriformAlgebra.Equiv C D →
        (HasAnn (fun x y ↦ C.prec y x) ↔ HasAnn (fun x y ↦ D.prec y x)) :=
    fun e ↦ hasAnn_iff e _ _ (fun u v ↦ e.map_prec v u)
  have hd3 : IsSuccAlt (dend2_3 ℂ) := fun u ↦ by
    ext i; fin_cases i
    · simp
    · simp; ring
  have hnd_sa : ∀ f : Dend2Family ℂ, f = .d1 ∨ f = .d8 ∨ f = .d12 →
      ¬ IsSuccAlt (dend2OfFamily f) := by
    intro f hf h
    rcases hf with rfl | rfl | rfl
    · have h0 := congr_fun (h (e₁ ℂ + e₂ ℂ)) 1; simp [dend2OfFamily] at h0
    · have h0 := congr_fun (h (e₁ ℂ)) 1; simp [dend2OfFamily] at h0
    · have h0 := congr_fun (h (e₁ ℂ + e₂ ℂ)) 1; simp [dend2OfFamily] at h0
  have hd1_pc : IsPrecComm (dend2_1 ℂ) := fun u v ↦ by
    ext i; fin_cases i
    · simp; ring
    · simp
  have hnd8_pc : ¬ IsPrecComm (dend2_8 ℂ) := fun h ↦ by
    have h0 := congr_fun (h (e₁ ℂ) (e₂ ℂ)) 1; simp at h0
  have hnd12_pc : ¬ IsPrecComm (dend2_12 ℂ) := fun h ↦ by
    have h0 := congr_fun (h (e₁ ℂ) (e₂ ℂ)) 1; simp at h0
  have hd12_rpa : HasAnn (fun x y ↦ (dend2_12 ℂ).prec y x) :=
    ⟨e₂ ℂ, vec2_ne_zero_of_one one_ne_zero, fun y ↦ by ext i; fin_cases i <;> simp⟩
  have hnd8_rpa : ¬ HasAnn (fun x y ↦ (dend2_8 ℂ).prec y x) := by
    rintro ⟨x, hx, hxy⟩
    have h0 := congr_fun (hxy (e₁ ℂ)) 0
    have h1 := congr_fun (hxy (e₂ ℂ)) 1
    simp at h0 h1
    apply hx; ext i; fin_cases i <;> simp [h0, h1]
  cases f₁ <;> simp [invClass] at hc1 <;> cases f₂ <;> simp [invClass] at hc2
  all_goals solve
    | exact absurd rfl hne
    | exact not_equiv_of_inv IsSuccAlt hsa_iff hd3 (hnd_sa _ (by decide))
    | exact not_equiv_symm (not_equiv_of_inv IsSuccAlt hsa_iff hd3 (hnd_sa _ (by decide)))
    | exact not_equiv_of_inv IsPrecComm hpc_iff hd1_pc hnd8_pc
    | exact not_equiv_of_inv IsPrecComm hpc_iff hd1_pc hnd12_pc
    | exact not_equiv_symm (not_equiv_of_inv IsPrecComm hpc_iff hd1_pc hnd8_pc)
    | exact not_equiv_symm (not_equiv_of_inv IsPrecComm hpc_iff hd1_pc hnd12_pc)
    | exact not_equiv_of_inv _ hrpa_iff hd12_rpa hnd8_rpa
    | exact not_equiv_symm (not_equiv_of_inv _ hrpa_iff hd12_rpa hnd8_rpa)

private theorem class2_not_equiv {f₁ f₂ : Dend2Family ℂ}
    (hc1 : invClass f₁ = 2) (hc2 : invClass f₂ = 2) (hne : f₁ ≠ f₂) :
    IsEmpty (DendriformAlgebra.Equiv (dend2OfFamily f₁) (dend2OfFamily f₂)) := by
  have hpa_iff : ∀ {C D : DendriformAlgebra ℂ (Vec2 ℂ)},
      DendriformAlgebra.Equiv C D → (IsPrecAlt C ↔ IsPrecAlt D) :=
    fun e ↦ isAlt_iff e _ _ e.map_prec
  have hsc_iff : ∀ {C D : DendriformAlgebra ℂ (Vec2 ℂ)},
      DendriformAlgebra.Equiv C D → (IsSuccComm C ↔ IsSuccComm D) :=
    fun e ↦ isComm_iff e _ _ e.map_succ
  have hlsa_iff : ∀ {C D : DendriformAlgebra ℂ (Vec2 ℂ)},
      DendriformAlgebra.Equiv C D →
        (HasAnn (fun x y ↦ C.succ x y) ↔ HasAnn (fun x y ↦ D.succ x y)) :=
    fun e ↦ hasAnn_iff e _ _ e.map_succ
  have hd5 : IsPrecAlt (dend2_5 ℂ) := fun u ↦ by
    ext i; fin_cases i
    · simp
    · simp; ring
  have hnd_pa : ∀ f : Dend2Family ℂ, f = .d4 ∨ f = .d10 ∨ f = .d11 →
      ¬ IsPrecAlt (dend2OfFamily f) := by
    intro f hf h
    rcases hf with rfl | rfl | rfl
    · have h0 := congr_fun (h (e₁ ℂ + e₂ ℂ)) 1; simp [dend2OfFamily] at h0
    · have h0 := congr_fun (h (e₁ ℂ)) 1; simp [dend2OfFamily] at h0
    · have h0 := congr_fun (h (e₁ ℂ + e₂ ℂ)) 1; simp [dend2OfFamily] at h0
  have hd4_sc : IsSuccComm (dend2_4 ℂ) := fun u v ↦ by
    ext i; fin_cases i
    · simp; ring
    · simp
  have hnd10_sc : ¬ IsSuccComm (dend2_10 ℂ) := fun h ↦ by
    have h0 := congr_fun (h (e₁ ℂ) (e₂ ℂ)) 1; simp at h0
  have hnd11_sc : ¬ IsSuccComm (dend2_11 ℂ) := fun h ↦ by
    have h0 := congr_fun (h (e₁ ℂ) (e₂ ℂ)) 1; simp at h0
  have hd11_lsa : HasAnn (fun x y ↦ (dend2_11 ℂ).succ x y) :=
    ⟨e₂ ℂ, vec2_ne_zero_of_one one_ne_zero, fun y ↦ by ext i; fin_cases i <;> simp⟩
  have hnd10_lsa : ¬ HasAnn (fun x y ↦ (dend2_10 ℂ).succ x y) := by
    rintro ⟨x, hx, hxy⟩
    have h0 := congr_fun (hxy (e₁ ℂ)) 0
    have h1 := congr_fun (hxy (e₂ ℂ)) 1
    simp at h0 h1
    apply hx; ext i; fin_cases i <;> simp [h0, h1]
  cases f₁ <;> simp [invClass] at hc1 <;> cases f₂ <;> simp [invClass] at hc2
  all_goals solve
    | exact absurd rfl hne
    | exact not_equiv_of_inv IsPrecAlt hpa_iff hd5 (hnd_pa _ (by decide))
    | exact not_equiv_symm (not_equiv_of_inv IsPrecAlt hpa_iff hd5 (hnd_pa _ (by decide)))
    | exact not_equiv_of_inv IsSuccComm hsc_iff hd4_sc hnd10_sc
    | exact not_equiv_of_inv IsSuccComm hsc_iff hd4_sc hnd11_sc
    | exact not_equiv_symm (not_equiv_of_inv IsSuccComm hsc_iff hd4_sc hnd10_sc)
    | exact not_equiv_symm (not_equiv_of_inv IsSuccComm hsc_iff hd4_sc hnd11_sc)
    | exact not_equiv_of_inv _ hlsa_iff hd11_lsa hnd10_lsa
    | exact not_equiv_symm (not_equiv_of_inv _ hlsa_iff hd11_lsa hnd10_lsa)

private theorem class3_not_equiv {f₁ f₂ : Dend2Family ℂ}
    (hc1 : invClass f₁ = 3) (hc2 : invClass f₂ = 3) (hne : f₁ ≠ f₂) :
    IsEmpty (DendriformAlgebra.Equiv (dend2OfFamily f₁) (dend2OfFamily f₂)) := by
  have hpc_iff : ∀ {C D : DendriformAlgebra ℂ (Vec2 ℂ)},
      DendriformAlgebra.Equiv C D → (IsPrecComm C ↔ IsPrecComm D) :=
    fun e ↦ isComm_iff e _ _ e.map_prec
  have hlpa_iff : ∀ {C D : DendriformAlgebra ℂ (Vec2 ℂ)},
      DendriformAlgebra.Equiv C D →
        (HasAnn (fun x y ↦ C.prec x y) ↔ HasAnn (fun x y ↦ D.prec x y)) :=
    fun e ↦ hasAnn_iff e _ _ e.map_prec
  have hd6_pc : IsPrecComm (dend2_6 ℂ) := fun u v ↦ by
    ext i; fin_cases i
    · simp; ring
    · simp
  have hnd7_pc : ¬ IsPrecComm (dend2_7 ℂ) := fun h ↦ by
    have h0 := congr_fun (h (e₁ ℂ) (e₂ ℂ)) 1; simp at h0
  have hd6_lpa : HasAnn (fun x y ↦ (dend2_6 ℂ).prec x y) :=
    ⟨e₂ ℂ, vec2_ne_zero_of_one one_ne_zero, fun y ↦ by ext i; fin_cases i <;> simp⟩
  have hd7_lpa : HasAnn (fun x y ↦ (dend2_7 ℂ).prec x y) :=
    ⟨e₁ ℂ + e₂ ℂ, vec2_ne_zero_of_zero (by simp), fun y ↦ by ext i; fin_cases i <;> simp⟩
  have hnd9_lpa : ¬ HasAnn (fun x y ↦ (dend2_9 ℂ).prec x y) := by
    rintro ⟨x, hx, hxy⟩
    have h0 := congr_fun (hxy (e₁ ℂ)) 0
    have h1 := congr_fun (hxy (e₁ ℂ)) 1
    simp at h0 h1
    apply hx; ext i; fin_cases i <;> simp [h0, h1]
  cases f₁ <;> simp [invClass] at hc1 <;> cases f₂ <;> simp [invClass] at hc2
  all_goals solve
    | exact absurd rfl hne
    | exact not_equiv_of_inv IsPrecComm hpc_iff hd6_pc hnd7_pc
    | exact not_equiv_of_inv _ hlpa_iff hd6_lpa hnd9_lpa
    | exact not_equiv_symm (not_equiv_of_inv IsPrecComm hpc_iff hd6_pc hnd7_pc)
    | exact not_equiv_symm (not_equiv_of_inv _ hlpa_iff hd6_lpa hnd9_lpa)
    | exact not_equiv_of_inv _ hlpa_iff hd7_lpa hnd9_lpa
    | exact not_equiv_symm (not_equiv_of_inv _ hlpa_iff hd7_lpa hnd9_lpa)

/-- The twelve explicit two-dimensional complex dendriform algebra families `Dend_2^1`,
`Dend_2^2(α)` (`α ∈ ℂ`), and `Dend_2^3 .. Dend_2^{12}` are pairwise non-isomorphic. -/
theorem theorem_1_1_pairwise_nonisomorphic :
    Pairwise fun f₁ f₂ : Dend2Family ℂ ↦
      IsEmpty (DendriformAlgebra.Equiv (dend2OfFamily f₁) (dend2OfFamily f₂)) := by
  intro f₁ f₂ hne
  rcases ne_or_eq (invClass f₁) (invClass f₂) with hclass | hclass
  · exact invClass_invariant hclass
  generalize hc1 : invClass f₁ = c1
  have hc2 : invClass f₂ = c1 := hclass.symm.trans hc1
  fin_cases c1
  · cases f₁ <;> simp [invClass] at hc1
    cases f₂ <;> simp [invClass] at hc2
    exact d2_not_equiv_of_ne (fun h ↦ hne (congrArg Dend2Family.d2 h))
  · exact class1_not_equiv hc1 hc2 hne
  · exact class2_not_equiv hc1 hc2 hne
  · exact class3_not_equiv hc1 hc2 hne

end NonIsomorphism

end

end Papers.arxiv_2411_15358
