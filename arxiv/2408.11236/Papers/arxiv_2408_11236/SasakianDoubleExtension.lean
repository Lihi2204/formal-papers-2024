module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. C. Rodríguez-Vallarte, G. Salgado, O. A.
   Sánchez-Valenzuela, "On extensions of Frobenius-K\"ahler and Sasakian Lie algebras",
   arXiv:2408.11236, https://arxiv.org/abs/2408.11236, DOI:
   https://doi.org/10.1142/s0219498827500939. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11236.Defs
public import TauCeti.Algebra.Lie.Heisenberg.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sasakian Double Extensions (`arXiv:2408.11236`, §3.1)

Formalizes §3.1 (`main.tex:691-1145`) on Sasakian structures on `G = DoubleExt cθ D`:
`α = ᾱ + z^*`, `ξ = u + a • ξ̄ + b • z`, `w = c₀ • ξ̄ + d • z`, `Φ` (`doubleExtPhi`),
normality obstruction `sasakianObstruction` (`M`), Lemmas 3.2–3.8 (`main.tex:803-1144`),
repaired Theorem 3.1 (`sasakian_doubleExt_iff` with `α (D z) ≠ 0` at `main.tex:704`),
unconditional `doubleExtSasakianStructure`, and 5D Heisenberg counterexamples.

## Source correspondence & errata
- Theorem 3.1 (1) (`main.tex:775`): `θ(φ̄ x, y) + θ(y, φ̄ y) = 0` is a typo for
  `θ(φ̄ x, y) + θ(x, φ̄ y) = 0` (`main.tex:808`).
- Lemma 3.2 (`main.tex:825,828,839`): signs on `θ(φ̄ x, y) Φ(z)` and `θ(x, φ̄ y) Φ(z)` should
  be `-`; pointwise `M(x, y) = 0` fails to force (1) when `Φ(z) = 0`.
- Lemmas 3.3–3.4 (`main.tex:854-867,938-949`): `⟹` fails when `ξ̄ ∉ Rad(θ)` (even `a = 1, b = 0`).
- Lemma 3.5 (`main.tex:1025-1037`): `[φ̄ x, ξ̄]` contributes `-a θ(φ̄ x, ξ̄) Φ(z)` to `M(x, ξ)`.
- Lemma 3.8 (`main.tex:1101-1114`): `c [ξ̄, u] + Φ(D ξ) = 0 → M(D, ξ) = 0` uses `α([ξ, D]) = 0`.
- Theorem 3.1 (`main.tex:756-782`): `⟹` requires `α(D z) ≠ 0` (fails at `a = 0, b = 1`).
-/

public section

namespace Papers.arxiv_2408_11236

open LieAlgebra LieModule.Cohomology LinearMap TauCeti
open LinearMap (BilinForm)
open Module (Dual)

/-! ### 1. Setup: `α`, `ξ`, `w`, `Φ`, and the Obstruction `M` -/

section Setup

/-- Normality obstruction `M(U, V) = -⁅U, V⁆ + ⁅Φ U, Φ V⁆ - Φ ⁅Φ U, V⁆ - Φ ⁅U, Φ V⁆`. -/
def sasakianObstruction {G : Type*} [LieRing G] [LieAlgebra ℝ G] (Φ : G →ₗ[ℝ] G) :
    G →ₗ[ℝ] G →ₗ[ℝ] G :=
  -(lieBracket ℝ G) + (lieBracket ℝ G).compl₁₂ Φ Φ -
    ((lieBracket ℝ G).compl₁₂ Φ LinearMap.id).compr₂ Φ -
    ((lieBracket ℝ G).compl₁₂ LinearMap.id Φ).compr₂ Φ
theorem sasakianObstruction_def {G : Type*} [LieRing G] [LieAlgebra ℝ G] (Φ : G →ₗ[ℝ] G) :
    sasakianObstruction Φ = -(lieBracket ℝ G) + (lieBracket ℝ G).compl₁₂ Φ Φ -
      ((lieBracket ℝ G).compl₁₂ Φ LinearMap.id).compr₂ Φ -
      ((lieBracket ℝ G).compl₁₂ LinearMap.id Φ).compr₂ Φ := by rfl
@[simp] theorem sasakianObstruction_apply {G : Type*} [LieRing G] [LieAlgebra ℝ G]
    (Φ : G →ₗ[ℝ] G) (U V : G) :
    sasakianObstruction Φ U V = -⁅U, V⁆ + ⁅Φ U, Φ V⁆ - Φ ⁅Φ U, V⁆ - Φ ⁅U, Φ V⁆ := by rfl
/-- Vanishing `M(U, U) = 0` by skew-symmetry of the Lie bracket. -/
theorem sasakianObstruction_self {G : Type*} [LieRing G] [LieAlgebra ℝ G]
    (Φ : G →ₗ[ℝ] G) (U : G) : sasakianObstruction Φ U U = 0 := by
  rw [sasakianObstruction_apply, lie_self, lie_self, neg_zero, zero_add, ← lie_skew (Φ U) U,
    map_neg]; abel

/-- Skew-symmetry `M(V, U) = -M(U, V)` of `sasakianObstruction`. -/
theorem sasakianObstruction_skew {G : Type*} [LieRing G] [LieAlgebra ℝ G]
    (Φ : G →ₗ[ℝ] G) (U V : G) : sasakianObstruction Φ V U = -sasakianObstruction Φ U V := by
  rw [sasakianObstruction_apply, sasakianObstruction_apply, ← lie_skew U V,
    ← lie_skew (Φ U) (Φ V), ← lie_skew U (Φ V), ← lie_skew (Φ U) V, map_neg, map_neg]; abel

/-- Exact relation `N_Φ(U, V) = M(U, V) + (-dα(U, V)) • ξ` for an almost contact Lie algebra. -/
theorem nijenhuisTorsion_eq_sasakianObstruction_add {G : Type*} [LieRing G] [LieAlgebra ℝ G]
    (S : AlmostContactStructure G) (U V : G) :
    nijenhuisTorsion (lieBracket ℝ G) S.φ U V =
      sasakianObstruction S.φ U V + (-dOneForm S.η U V) • S.ξ := by
  rw [nijenhuisTorsion_apply, sasakianObstruction_apply, dOneForm_apply, neg_neg,
    lieBracket_apply, lieBracket_apply, lieBracket_apply, lieBracket_apply, S.φ_apply_φ]; abel

/-- Normality `N_Φ = -dα ⊗ ξ` holds at `(U, V)` iff `M(U, V) = 0`. -/
theorem nijenhuisTorsion_eq_iff_sasakianObstruction_eq_zero {G : Type*} [LieRing G]
    [LieAlgebra ℝ G] (S : AlmostContactStructure G) (U V : G) :
    nijenhuisTorsion (lieBracket ℝ G) S.φ U V = (-dOneForm S.η U V) • S.ξ ↔
      sasakianObstruction S.φ U V = 0 := by
  rw [nijenhuisTorsion_eq_sasakianObstruction_add, add_eq_right]

/-- Vanishing `M(U, V) = 0` implies `α([Φ U, Φ V]) = α([U, V])` because `α ∘ Φ = 0`. -/
theorem kirillov_eq_of_sasakianObstruction_eq_zero {G : Type*} [LieRing G] [LieAlgebra ℝ G]
    (S : AlmostContactStructure G) {U V : G} (hM : sasakianObstruction S.φ U V = 0) :
    S.η ⁅S.φ U, S.φ V⁆ = S.η ⁅U, V⁆ := by
  have h := congrArg S.η hM
  rw [sasakianObstruction_apply, map_sub, map_sub, map_add, map_neg, S.η_φ, S.η_φ, map_zero,
    sub_zero, sub_zero, neg_add_eq_zero] at h; exact h.symm

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
variable (Sb : SasakianStructure L) (c : twoCocycle ℝ L (TrivialLieModule ℝ L ℝ))
variable (D : LieDerivation ℝ (CentralExt c) (CentralExt c))

/-- Extension of `Sb.η` to `DoubleExt c D` vanishing on `centralGen c` and `derivGen D`. -/
def doubleExtBaseForm : Dual ℝ (DoubleExt c D) := liftDualDeriv D (liftDualCentral c Sb.η)
theorem doubleExtBaseForm_def :
    doubleExtBaseForm Sb c D = liftDualDeriv D (liftDualCentral c Sb.η) := by rfl
@[simp] theorem doubleExtBaseForm_derivInl (v : CentralExt c) :
    doubleExtBaseForm Sb c D (derivInl D v) = liftDualCentral c Sb.η v := by
  simp [doubleExtBaseForm_def]
@[simp] theorem doubleExtBaseForm_derivGen : doubleExtBaseForm Sb c D (derivGen D) = 0 := by
  simp [doubleExtBaseForm_def]

/-- Candidate contact $1$-form `α = ᾱ + z^*` on `DoubleExt c D` vanishing on `derivGen D`. -/
def doubleExtForm : Dual ℝ (DoubleExt c D) :=
  liftDualDeriv D (liftDualCentral c Sb.η) + liftDualDeriv D (centralDual c)
theorem doubleExtForm_def : doubleExtForm Sb c D =
    liftDualDeriv D (liftDualCentral c Sb.η) + liftDualDeriv D (centralDual c) := by rfl
/-- Evaluation of `doubleExtForm` on `derivInl D v`. -/
theorem doubleExtForm_derivInl (v : CentralExt c) :
    doubleExtForm Sb c D (derivInl D v) = liftDualCentral c Sb.η v + centralDual c v := by
  simp [doubleExtForm_def]
@[simp] theorem doubleExtForm_centralInl (x : L) :
    doubleExtForm Sb c D (derivInl D (centralInl c x)) = Sb.η x := by
  rw [doubleExtForm_derivInl, liftDualCentral_centralInl, centralDual_centralInl, add_zero]
@[simp] theorem doubleExtForm_centralGen :
    doubleExtForm Sb c D (derivInl D (centralGen c)) = 1 := by
  rw [doubleExtForm_derivInl, liftDualCentral_centralGen, centralDual_centralGen, zero_add]
@[simp] theorem doubleExtForm_derivGen : doubleExtForm Sb c D (derivGen D) = 0 := by
  simp [doubleExtForm_def]

/-- Central-extension representative `u + a • xi₀ + b • z` of the candidate Reeb vector. -/
def doubleExtXiCentral (u xi₀ : L) (a b : ℝ) : CentralExt c :=
  centralInl c u + a • centralInl c xi₀ + b • centralGen c
theorem doubleExtXiCentral_def (u xi₀ : L) (a b : ℝ) : doubleExtXiCentral c u xi₀ a b =
    centralInl c u + a • centralInl c xi₀ + b • centralGen c := by rfl

/-- Candidate Reeb vector `ξ = u + a • xi₀ + b • z` in `DoubleExt c D`. -/
def doubleExtXi (u xi₀ : L) (a b : ℝ) : DoubleExt c D :=
  derivInl D (doubleExtXiCentral c u xi₀ a b)
theorem doubleExtXi_def (u xi₀ : L) (a b : ℝ) :
    doubleExtXi c D u xi₀ a b = derivInl D (doubleExtXiCentral c u xi₀ a b) := by rfl
/-- Evaluation of `doubleExtForm` on `doubleExtXi`. -/
theorem doubleExtForm_doubleExtXi {u : L} (hu : u ∈ LinearMap.ker Sb.η) {a b : ℝ}
    (hab : a + b = 1) : doubleExtForm Sb c D (doubleExtXi c D u Sb.ξ a b) = 1 := by
  simpa only [doubleExtXi_def, doubleExtXiCentral_def, map_add, map_smul,
    doubleExtForm_centralInl, doubleExtForm_centralGen, LinearMap.mem_ker.mp hu, Sb.η_ξ,
    smul_eq_mul, mul_one, zero_add] using hab

/-- Auxiliary vector `w = c₀ • xi₀ + d • z` in `ker α`. -/
def doubleExtW (xi₀ : L) (c₀ d : ℝ) : DoubleExt c D :=
  derivInl D (c₀ • centralInl c xi₀ + d • centralGen c)
theorem doubleExtW_def (xi₀ : L) (c₀ d : ℝ) :
    doubleExtW c D xi₀ c₀ d = derivInl D (c₀ • centralInl c xi₀ + d • centralGen c) := by rfl
/-- Evaluation of `doubleExtForm` on `doubleExtW`. -/
theorem doubleExtForm_doubleExtW {c₀ d : ℝ} (hcd : c₀ + d = 0) :
    doubleExtForm Sb c D (doubleExtW c D Sb.ξ c₀ d) = 0 := by
  simpa only [doubleExtW_def, map_add, map_smul, doubleExtForm_centralInl,
    doubleExtForm_centralGen, Sb.η_ξ, smul_eq_mul, mul_one] using hcd

private lemma delta_ne_zero {a b c₀ d : ℝ} (hab : a + b = 1) (hcd : c₀ + d = 0)
    (hc : c₀ ≠ 0) : a * d - b * c₀ ≠ 0 := by
  rw [show a * d - b * c₀ = a * (c₀ + d) - c₀ * (a + b) by ring, hcd, hab]; simp [hc]

/-- Extended endomorphism `Φ` on `DoubleExt c D` defined from `Sb.φ` and `(u, a, b, c₀, d)`. -/
noncomputable def doubleExtPhi (u : L) (a b c₀ d : ℝ) : DoubleExt c D →ₗ[ℝ] DoubleExt c D :=
  let δ := a * d - b * c₀
  let vξ : DoubleExt c D := -δ⁻¹ • (b • derivGen D + d • derivInl D (centralInl c (Sb.φ u)))
  let vz : DoubleExt c D := δ⁻¹ • (a • derivGen D + c₀ • derivInl D (centralInl c (Sb.φ u)))
  ((derivInl D).toLinearMap.comp (centralInl c) ∘ₗ Sb.φ ∘ₗ
        (ofTwoCocycle.proj c).toLinearMap ∘ₗ derivProj D) +
    (Sb.η ∘ₗ (ofTwoCocycle.proj c).toLinearMap ∘ₗ derivProj D).smulRight vξ +
    ((centralDual c).comp (derivProj D)).smulRight vz +
    (derivDual D).smulRight (-doubleExtW c D Sb.ξ c₀ d)
theorem doubleExtPhi_def (u : L) (a b c₀ d : ℝ) : doubleExtPhi Sb c D u a b c₀ d =
    ((derivInl D).toLinearMap.comp (centralInl c) ∘ₗ Sb.φ ∘ₗ
        (ofTwoCocycle.proj c).toLinearMap ∘ₗ derivProj D) +
      (Sb.η ∘ₗ (ofTwoCocycle.proj c).toLinearMap ∘ₗ derivProj D).smulRight
        (-(a * d - b * c₀)⁻¹ • (b • derivGen D + d • derivInl D (centralInl c (Sb.φ u)))) +
      ((centralDual c).comp (derivProj D)).smulRight
        ((a * d - b * c₀)⁻¹ • (a • derivGen D + c₀ • derivInl D (centralInl c (Sb.φ u)))) +
      (derivDual D).smulRight (-doubleExtW c D Sb.ξ c₀ d) := by rfl

local notation "Φ" => doubleExtPhi Sb c D

@[simp] theorem doubleExtPhi_derivGen (u : L) (a b c₀ d : ℝ) :
    Φ u a b c₀ d (derivGen D) = -doubleExtW c D Sb.ξ c₀ d := by simp [doubleExtPhi_def]
/-- Action of `doubleExtPhi` on `derivInl D (centralGen c)`. -/
theorem doubleExtPhi_centralGen (u : L) (a b c₀ d : ℝ) :
    Φ u a b c₀ d (derivInl D (centralGen c)) =
      (a * d - b * c₀)⁻¹ • (a • derivGen D + c₀ • derivInl D (centralInl c (Sb.φ u))) := by
  simp [doubleExtPhi_def]
/-- Action of `doubleExtPhi` on `derivInl D (centralInl c Sb.ξ)`. -/
theorem doubleExtPhi_centralInl_xi (u : L) (a b c₀ d : ℝ) :
    Φ u a b c₀ d (derivInl D (centralInl c Sb.ξ)) =
      -(a * d - b * c₀)⁻¹ • (b • derivGen D + d • derivInl D (centralInl c (Sb.φ u))) := by
  simp [doubleExtPhi_def, Sb.φ_ξ, Sb.η_ξ]
/-- Action of `doubleExtPhi` on `derivInl D (centralInl c x)` for general `x : L`. -/
theorem doubleExtPhi_centralInl (u : L) (a b c₀ d : ℝ) (x : L) :
    Φ u a b c₀ d (derivInl D (centralInl c x)) =
      derivInl D (centralInl c (Sb.φ x)) +
        Sb.η x • Φ u a b c₀ d (derivInl D (centralInl c Sb.ξ)) := by
  rw [doubleExtPhi_centralInl_xi]; simp [doubleExtPhi_def]
/-- Action of `doubleExtPhi` on `derivInl D (centralInl c x)` when `x ∈ ker Sb.η`. -/
theorem doubleExtPhi_centralInl_of_mem_ker (u : L) (a b c₀ d : ℝ) {x : L}
    (hx : x ∈ LinearMap.ker Sb.η) :
    Φ u a b c₀ d (derivInl D (centralInl c x)) = derivInl D (centralInl c (Sb.φ x)) := by
  rw [doubleExtPhi_centralInl, LinearMap.mem_ker.mp hx, zero_smul, add_zero]

/-- `doubleExtBaseForm` vanishes on `doubleExtPhi (derivInl D v)` for every `v : CentralExt c`. -/
@[simp] theorem doubleExtBaseForm_doubleExtPhi_derivInl (u : L) (a b c₀ d : ℝ)
    (v : CentralExt c) : doubleExtBaseForm Sb c D (Φ u a b c₀ d (derivInl D v)) = 0 := by
  rw [centralExt_decomp c v, map_add, map_smul, map_add, map_smul, doubleExtPhi_centralInl,
    doubleExtPhi_centralInl_xi, doubleExtPhi_centralGen]
  simp only [map_add, map_smul, doubleExtBaseForm_derivInl, doubleExtBaseForm_derivGen,
    liftDualCentral_centralInl, Sb.η_φ, smul_zero, add_zero]

/-- The `centralGen` coordinate of `doubleExtPhi (derivInl D v)` vanishes for all `v`. -/
@[simp] theorem centralDual_derivProj_doubleExtPhi_derivInl (u : L) (a b c₀ d : ℝ)
    (v : CentralExt c) : centralDual c (derivProj D (Φ u a b c₀ d (derivInl D v))) = 0 := by
  rw [centralExt_decomp c v, map_add, map_smul, map_add, map_smul, doubleExtPhi_centralInl,
    doubleExtPhi_centralInl_xi, doubleExtPhi_centralGen]
  simp only [map_add, map_smul, derivProj_derivInl, derivProj_derivGen, centralDual_centralInl,
    map_zero, smul_zero, add_zero]

/-- `doubleExtPhi` maps `w` to `derivGen D`. -/
theorem doubleExtPhi_doubleExtW (u : L) {a b c₀ d : ℝ}
    (hab : a + b = 1) (hcd : c₀ + d = 0) (hc : c₀ ≠ 0) :
    Φ u a b c₀ d (doubleExtW c D Sb.ξ c₀ d) = derivGen D := by
  set δ := a * d - b * c₀; have hδ : δ ≠ 0 := delta_ne_zero hab hcd hc
  rw [doubleExtW_def, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
    doubleExtPhi_centralInl_xi, doubleExtPhi_centralGen]
  calc _ = (c₀ * -(δ⁻¹ * b) + d * (δ⁻¹ * a)) • derivGen D +
        (c₀ * -(δ⁻¹ * d) + d * (δ⁻¹ * c₀)) • derivInl D (centralInl c (Sb.φ u)) := by module
    _ = derivGen D := by
      rw [show c₀ * -(δ⁻¹ * b) + d * (δ⁻¹ * a) = δ * δ⁻¹ by dsimp [δ]; ring, mul_inv_cancel₀ hδ,
        show c₀ * -(δ⁻¹ * d) + d * (δ⁻¹ * c₀) = 0 by ring, one_smul, zero_smul, add_zero]

/-- `doubleExtPhi` annihilates `ξ`. -/
theorem doubleExtPhi_doubleExtXi {u : L} (hu : u ∈ LinearMap.ker Sb.η) {a b c₀ d : ℝ}
    (hab : a + b = 1) (hcd : c₀ + d = 0) (hc : c₀ ≠ 0) :
    Φ u a b c₀ d (doubleExtXi c D u Sb.ξ a b) = 0 := by
  set δ := a * d - b * c₀; have hδ : δ ≠ 0 := delta_ne_zero hab hcd hc
  rw [doubleExtXi_def, doubleExtXiCentral_def, map_add, map_add, map_smul, map_smul, map_add,
    map_add, map_smul, map_smul, doubleExtPhi_centralInl_of_mem_ker Sb c D u a b c₀ d hu,
    doubleExtPhi_centralInl_xi, doubleExtPhi_centralGen]
  calc _ = (a * -(δ⁻¹ * b) + b * (δ⁻¹ * a)) • derivGen D +
        (1 + a * -(δ⁻¹ * d) + b * (δ⁻¹ * c₀)) • derivInl D (centralInl c (Sb.φ u)) := by module
    _ = 0 := by
      rw [show a * -(δ⁻¹ * b) + b * (δ⁻¹ * a) = 0 by ring,
        show 1 + a * -(δ⁻¹ * d) + b * (δ⁻¹ * c₀) = 1 - δ * δ⁻¹ by dsimp [δ]; ring,
        mul_inv_cancel₀ hδ, sub_self, zero_smul, zero_smul, add_zero]

/-- `doubleExtForm` vanishes on the image of `doubleExtPhi`. -/
theorem doubleExtForm_doubleExtPhi (u : L) {a b c₀ d : ℝ} (hcd : c₀ + d = 0)
    (V : DoubleExt c D) : doubleExtForm Sb c D (Φ u a b c₀ d V) = 0 := by
  have hproj : ∀ W : DoubleExt c D, doubleExtForm Sb c D W =
      doubleExtBaseForm Sb c D W + centralDual c (derivProj D W) := fun W ↦ by
    rw [doubleExtForm_def, doubleExtBaseForm_def, LinearMap.add_apply]; congr 1
    conv_lhs => rw [derivExt_decomp D W]
    simp only [map_add, map_smul, liftDualDeriv_derivInl, liftDualDeriv_derivGen, smul_zero,
      add_zero]
  rw [derivExt_decomp D V, map_add, map_smul, map_add, map_smul, doubleExtPhi_derivGen, map_neg,
    doubleExtForm_doubleExtW _ _ _ hcd, neg_zero, smul_zero, add_zero, hproj,
    doubleExtBaseForm_doubleExtPhi_derivInl, centralDual_derivProj_doubleExtPhi_derivInl,
    add_zero]

/-- Decomposition of any element of `DoubleExt c D` along `ker Sb.η ⊕ ⟨w, D⟩ ⊕ ⟨ξ⟩`. -/
theorem doubleExt_decomp (u : L) (hu : u ∈ LinearMap.ker Sb.η) {a b c₀ d : ℝ}
    (hab : a + b = 1) (hcd : c₀ + d = 0) (hc : c₀ ≠ 0) (V : DoubleExt c D) :
    ∃ (x : L) (s_w s_D s_ξ : ℝ), x ∈ LinearMap.ker Sb.η ∧
      V = derivInl D (centralInl c x) + s_w • doubleExtW c D Sb.ξ c₀ d +
        s_D • derivGen D + s_ξ • doubleExtXi c D u Sb.ξ a b := by
  let v := derivProj D V; let y := ofTwoCocycle.proj c v; let s := centralDual c v
  let δ := a * d - b * c₀; have hδ : δ ≠ 0 := delta_ne_zero hab hcd hc
  let s_ξ := (d * Sb.η y - c₀ * s) / δ; let s_w := (-b * Sb.η y + a * s) / δ
  refine ⟨y - Sb.η y • Sb.ξ - s_ξ • u, s_w, derivDual D V, s_ξ,
    by simp [LinearMap.mem_ker, Sb.η_ξ, LinearMap.mem_ker.mp hu], derivExt_ext ?_ ?_⟩
  · simp only [map_add, map_smul, derivProj_derivInl, derivProj_derivGen, smul_zero, add_zero,
      doubleExtW_def, doubleExtXi_def, doubleExtXiCentral_def]
    refine centralExt_ext ?_ ?_
    · simp only [map_add, map_smul, proj_centralInl, proj_centralGen, smul_zero, add_zero]
      have hξ_c : -Sb.η y + s_w * c₀ + s_ξ * a = 0 := by
        dsimp [s_w, s_ξ]; field_simp [hδ]; dsimp [δ]; ring
      nth_rw 1 [← sub_zero y]; rw [← zero_smul ℝ Sb.ξ, ← hξ_c]; module
    · simp only [map_add, map_smul, centralDual_centralInl, centralDual_centralGen, zero_add,
        smul_eq_mul, mul_zero, mul_one]
      change s = s_w * d + s_ξ * b; dsimp [s_w, s_ξ]; field_simp [hδ]; dsimp [δ]; ring
  · simp only [map_add, map_smul, derivDual_derivInl, derivDual_derivGen, doubleExtW_def,
      doubleExtXi_def, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero]

/-- Almost contact identity `Φ (Φ V) = -V + α V • ξ` on `DoubleExt c D`. -/
theorem doubleExtPhi_apply_apply {u : L} (hu : u ∈ LinearMap.ker Sb.η) {a b c₀ d : ℝ}
    (hab : a + b = 1) (hcd : c₀ + d = 0) (hc : c₀ ≠ 0) (V : DoubleExt c D) :
    Φ u a b c₀ d (Φ u a b c₀ d V) = -V + doubleExtForm Sb c D V • doubleExtXi c D u Sb.ξ a b := by
  obtain ⟨x, s_w, s_D, s_ξ, hx, rfl⟩ := doubleExt_decomp Sb c D u hu hab hcd hc V
  simp only [map_add, map_smul, map_neg, doubleExtPhi_centralInl_of_mem_ker Sb c D u a b c₀ d hx,
    doubleExtPhi_centralInl_of_mem_ker Sb c D u a b c₀ d (Sb.φ_mem_ker_η x),
    doubleExtPhi_doubleExtW Sb c D u hab hcd hc, doubleExtPhi_derivGen,
    doubleExtPhi_doubleExtXi Sb c D hu hab hcd hc, smul_zero, add_zero,
    doubleExtForm_centralInl, LinearMap.mem_ker.mp hx, doubleExtForm_doubleExtW Sb c D hcd,
    doubleExtForm_derivGen, doubleExtForm_doubleExtXi Sb c D hu hab, zero_add,
    Sb.φ_apply_φ x, smul_eq_mul, mul_one]; module

/-- Bundle `(doubleExtPhi, doubleExtXi, doubleExtForm)` as a `TauCeti.AlmostContactStructure`. -/
noncomputable def doubleExtAlmostContact {u : L} (hu : u ∈ LinearMap.ker Sb.η)
    {a b c₀ d : ℝ} (hab : a + b = 1) (hcd : c₀ + d = 0) (hc : c₀ ≠ 0) :
    AlmostContactStructure (DoubleExt c D) where
  φ := Φ u a b c₀ d; ξ := doubleExtXi c D u Sb.ξ a b; η := doubleExtForm Sb c D
  η_ξ := doubleExtForm_doubleExtXi Sb c D hu hab
  φ_apply_φ := doubleExtPhi_apply_apply Sb c D hu hab hcd hc
@[simp] theorem doubleExtAlmostContact_φ {u : L} (hu : u ∈ LinearMap.ker Sb.η) {a b c₀ d : ℝ}
    (hab : a + b = 1) (hcd : c₀ + d = 0) (hc : c₀ ≠ 0) :
    (doubleExtAlmostContact Sb c D hu hab hcd hc).φ = Φ u a b c₀ d := by rfl
@[simp] theorem doubleExtAlmostContact_ξ {u : L} (hu : u ∈ LinearMap.ker Sb.η) {a b c₀ d : ℝ}
    (hab : a + b = 1) (hcd : c₀ + d = 0) (hc : c₀ ≠ 0) :
    (doubleExtAlmostContact Sb c D hu hab hcd hc).ξ = doubleExtXi c D u Sb.ξ a b := by rfl
@[simp] theorem doubleExtAlmostContact_η {u : L} (hu : u ∈ LinearMap.ker Sb.η) {a b c₀ d : ℝ}
    (hab : a + b = 1) (hcd : c₀ + d = 0) (hc : c₀ ≠ 0) :
    (doubleExtAlmostContact Sb c D hu hab hcd hc).η = doubleExtForm Sb c D := by rfl

local notation "KηS" => LinearMap.ker Sb.η
local notation "ιS" => centralInl c
local notation "wS" => doubleExtW c D Sb.ξ
local notation "ξS" => doubleExtXi c D
local notation "Mₛ" => sasakianObstruction
private lemma linearMap_doubleExt_eq_zero {u : L} (hu : u ∈ KηS) {a b c₀ d : ℝ} (hab : a + b = 1)
    (hcd : c₀ + d = 0) (hc : c₀ ≠ 0) {N : Type*} [AddCommGroup N] [Module ℝ N]
    (f : DoubleExt c D →ₗ[ℝ] N) (hx : ∀ x ∈ KηS, f (derivInl D (ιS x)) = 0)
    (hw : f (wS c₀ d) = 0) (hD : f (derivGen D) = 0) (hξ : f (ξS u Sb.ξ a b) = 0)
    (V : DoubleExt c D) : f V = 0 := by
  obtain ⟨x, _, _, _, hxm, rfl⟩ := doubleExt_decomp Sb c D u hu hab hcd hc V
  simp only [map_add, map_smul, hx x hxm, hw, hD, hξ, smul_zero, add_zero]
private lemma sasakianObstruction_eq_zero_of_generators {u : L} (hu : u ∈ KηS) {a b c₀ d : ℝ}
    (hab : a + b = 1) (hcd : c₀ + d = 0) (hc : c₀ ≠ 0) (Ψ : DoubleExt c D →ₗ[ℝ] DoubleExt c D)
    (hxx : ∀ x ∈ KηS, ∀ y ∈ KηS, Mₛ Ψ (derivInl D (ιS x)) (derivInl D (ιS y)) = 0)
    (hxw : ∀ x ∈ KηS, Mₛ Ψ (derivInl D (ιS x)) (wS c₀ d) = 0)
    (hxD : ∀ x ∈ KηS, Mₛ Ψ (derivInl D (ιS x)) (derivGen D) = 0)
    (hxξ : ∀ x ∈ KηS, Mₛ Ψ (derivInl D (ιS x)) (ξS u Sb.ξ a b) = 0)
    (hwD : Mₛ Ψ (wS c₀ d) (derivGen D) = 0) (hwξ : Mₛ Ψ (wS c₀ d) (ξS u Sb.ξ a b) = 0)
    (hDξ : Mₛ Ψ (derivGen D) (ξS u Sb.ξ a b) = 0) : ∀ U V : DoubleExt c D, Mₛ Ψ U V = 0 := by
  let go := @linearMap_doubleExt_eq_zero _ _ _ Sb c D _ hu _ _ _ _ hab hcd hc (DoubleExt c D) _ _
  have hs : ∀ {U V}, Mₛ Ψ U V = 0 → Mₛ Ψ V U = 0 := fun h ↦ by
    rw [sasakianObstruction_skew, h, neg_zero]
  have h0 := sasakianObstruction_self Ψ
  exact fun U V ↦ go ((Mₛ Ψ).flip V)
    (fun x hx ↦ go _ (hxx x hx) (hxw x hx) (hxD x hx) (hxξ x hx) V)
    (go _ (fun _ hy ↦ hs (hxw _ hy)) (h0 _) hwD hwξ V)
    (go _ (fun _ hy ↦ hs (hxD _ hy)) (hs hwD) (h0 _) hDξ V)
    (go _ (fun _ hy ↦ hs (hxξ _ hy)) (hs hwξ) (hs hDξ) (h0 _) V) U

end Setup

/-! ### 2. Component Formulas and Lemmas (`main.tex:803-1144`) -/

section ComponentLemmas
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

private lemma bilin_right_eq_zero {θ : BilinForm ℝ L} (hAlt : θ.IsAlt) {v : L}
    (hv : v ∈ LinearMap.ker θ) (x : L) : θ x v = 0 := by
  rw [← hAlt.neg_eq, LinearMap.mem_ker.mp hv, LinearMap.zero_apply, neg_zero]
/-- Skew-commutation `ad_L(u) = -φ̄ ∘ ad_L(u) ∘ φ̄` on `ker Sb.η` already forces `u = 0`. -/
theorem eq_zero_of_ad_ker_anticommute_phi (Sb : SasakianStructure L) {u : L}
    (hu : u ∈ LinearMap.ker Sb.η) (had : ∀ x ∈ LinearMap.ker Sb.η, ⁅u, x⁆ = -Sb.φ ⁅u, Sb.φ x⁆) :
    u = 0 := by
  refine ((isContactLieForm_iff Sb.η).mp Sb.isContact).2 u (LinearMap.mem_ker.mp hu) fun x hx ↦ ?_
  have h := congrArg Sb.η (had x (LinearMap.mem_ker.mpr hx))
  rwa [map_neg, Sb.η_φ, neg_zero] at h

variable (Sb : SasakianStructure L) (θ : BilinForm ℝ L) (hAlt : θ.IsAlt)
  (hCoc : θ.IsLieTwoCocycle)
  (D : LieDerivation ℝ (CentralExt (scalarTwoCocycle θ hAlt hCoc))
    (CentralExt (scalarTwoCocycle θ hAlt hCoc)))
local notation "cθ" => scalarTwoCocycle θ hAlt hCoc
local notation "Φ" => doubleExtPhi Sb cθ D
local notation "Kη" => LinearMap.ker Sb.η
local notation "Kθ" => LinearMap.ker θ
local notation "ιθ" => centralInl cθ
local notation "zθ" => derivInl D (centralGen cθ)
local notation "wθ" => doubleExtW cθ D Sb.ξ
local notation "ξθ" => doubleExtXi cθ D
local notation "ξcθ" => doubleExtXiCentral cθ
local notation "M₀" => sasakianObstruction

private lemma doubleExtPhi_lie_xi (u : L) (a b c₀ d : ℝ) (x : L) :
    Φ u a b c₀ d (derivInl D (ιθ ⁅x, Sb.ξ⁆)) = derivInl D (ιθ ⁅Sb.φ x, Sb.ξ⁆) := by
  rw [doubleExtPhi_centralInl_of_mem_ker Sb cθ D u a b c₀ d
    (LinearMap.mem_ker.mpr (Sb.lie_ξ_right _)), Sb.φ_lie_ξ_right]
private lemma doubleExtPhi_lie_phi_xi (u : L) (a b c₀ d : ℝ) (x : L) :
    Φ u a b c₀ d (derivInl D (ιθ ⁅Sb.φ x, Sb.ξ⁆)) = -derivInl D (ιθ ⁅x, Sb.ξ⁆) := by
  rw [doubleExtPhi_centralInl_of_mem_ker Sb cθ D u a b c₀ d
    (LinearMap.mem_ker.mpr (Sb.lie_ξ_right _)), Sb.φ_lie_φ_ξ, map_neg, map_neg]

/-- Pointwise formula for `M(x, y)` on `x, y ∈ ker Sb.η`. -/
theorem sasakianObstruction_inl_inl (u : L) (a b c₀ d : ℝ) {x y : L} (hx : x ∈ Kη) (hy : y ∈ Kη) :
    M₀ (Φ u a b c₀ d) (derivInl D (ιθ x)) (derivInl D (ιθ y)) =
      (θ (Sb.φ x) (Sb.φ y) - θ x y) • zθ - (θ (Sb.φ x) y + θ x (Sb.φ y)) • Φ u a b c₀ d zθ := by
  have hbr : ∀ p q : L,
      ⁅derivInl D (ιθ p), derivInl D (ιθ q)⁆ = derivInl D (ιθ ⁅p, q⁆) + θ p q • zθ := fun p q ↦ by
    rw [lie_derivInl_derivInl, lie_centralInl_scalar θ hAlt hCoc, map_add, map_smul]
  have hL := congrArg (fun z ↦ derivInl D (ιθ z)) <|
    (nijenhuisTorsion_eq_iff_sasakianObstruction_eq_zero _ x y).mp (Sb.normal x y)
  simp only [sasakianObstruction_apply, map_sub, map_add, map_neg, map_zero] at hL
  rw [sasakianObstruction_apply, doubleExtPhi_centralInl_of_mem_ker Sb cθ D u a b c₀ d hx,
    doubleExtPhi_centralInl_of_mem_ker Sb cθ D u a b c₀ d hy, hbr, hbr, hbr, hbr]
  simp only [map_add, map_smul]; rw [doubleExtPhi_centralInl Sb cθ D u a b c₀ d ⁅Sb.φ x, y⁆,
    doubleExtPhi_centralInl Sb cθ D u a b c₀ d ⁅x, Sb.φ y⁆, ← sub_eq_zero]
  have h0 : (-derivInl D (ιθ ⁅x, y⁆) + derivInl D (ιθ ⁅Sb.φ x, Sb.φ y⁆) -
      derivInl D (ιθ (Sb.φ ⁅Sb.φ x, y⁆)) - derivInl D (ιθ (Sb.φ ⁅x, Sb.φ y⁆))) -
      (Sb.η ⁅Sb.φ x, y⁆ + Sb.η ⁅x, Sb.φ y⁆) • Φ u a b c₀ d (derivInl D (ιθ Sb.ξ)) = 0 := by
    rw [hL, Sb.kirillov_φ_add, zero_smul, sub_zero]
  rw [← h0]; simp only [sub_smul, add_smul]; abel

/-- Vanishing of `M(x, y)` on `ker Sb.η` is equivalent to `θ(φ̄ x, y) + θ(x, φ̄ y) = 0` on
`ker Sb.η`. -/
theorem forall_sasakianObstruction_inl_inl_iff (u : L) (a b c₀ d : ℝ) :
    (∀ x ∈ Kη, ∀ y ∈ Kη, M₀ (Φ u a b c₀ d) (derivInl D (ιθ x)) (derivInl D (ιθ y)) = 0) ↔
      ∀ x ∈ Kη, ∀ y ∈ Kη, θ (Sb.φ x) y + θ x (Sb.φ y) = 0 := by
  have hiff : (∀ x ∈ Kη, ∀ y ∈ Kη, θ (Sb.φ x) (Sb.φ y) - θ x y = 0) ↔
      ∀ x ∈ Kη, ∀ y ∈ Kη, θ (Sb.φ x) y + θ x (Sb.φ y) = 0 := by
    constructor <;> intro h x hx y hy <;> have h1 := h x hx (Sb.φ y) (Sb.φ_mem_ker_η y) <;>
      rw [Sb.φ_apply_φ y, LinearMap.mem_ker.mp hy, zero_smul, add_zero, map_neg] at h1 <;>
      linarith
  constructor
  · intro hM; refine hiff.mp fun x hx y hy ↦ ?_
    simpa only [sasakianObstruction_inl_inl Sb θ hAlt hCoc D u a b c₀ d hx hy, map_sub,
      map_smul, derivProj_derivInl, centralDual_centralGen,
      centralDual_derivProj_doubleExtPhi_derivInl, smul_eq_mul, mul_one, mul_zero, sub_zero,
      map_zero] using congrArg (fun V ↦ centralDual cθ (derivProj D V)) (hM x hx y hy)
  · intro h x hx y hy
    rw [sasakianObstruction_inl_inl Sb θ hAlt hCoc D u a b c₀ d hx hy, hiff.mpr h x hx y hy,
      h x hx y hy, zero_smul, zero_smul, sub_zero]

/-- Pointwise formula for `M(x, w)` for `x ∈ ker Sb.η`. -/
theorem sasakianObstruction_inl_w (u : L) {a b c₀ d : ℝ} (hab : a + b = 1) (hcd : c₀ + d = 0)
    (hc : c₀ ≠ 0) {x : L} (hx : x ∈ Kη) :
    M₀ (Φ u a b c₀ d) (derivInl D (ιθ x)) (wθ c₀ d) =
      -derivInl D (D (ιθ (Sb.φ x))) + Φ u a b c₀ d (derivInl D (D (ιθ x))) -
        (c₀ * θ x Sb.ξ) • zθ - (c₀ * θ (Sb.φ x) Sb.ξ) • Φ u a b c₀ d zθ := by
  rw [sasakianObstruction_apply, doubleExtPhi_centralInl_of_mem_ker Sb cθ D u a b c₀ d hx,
    doubleExtPhi_doubleExtW _ _ _ u hab hcd hc, doubleExtW_def]
  simp only [map_add, map_smul, map_zero, lie_add, lie_smul, lie_derivInl_derivInl,
    lie_centralGen_right, lie_centralInl_scalar θ hAlt hCoc, lie_derivInl_derivGen, map_neg,
    smul_zero, add_zero, doubleExtPhi_lie_phi_xi Sb θ hAlt hCoc D u a b c₀ d x, smul_neg,
    smul_add, smul_smul, sub_neg_eq_add]; abel

/-- Vanishing `M(x, w) = 0` for `x ∈ ker Sb.η` is equivalent to `D(φ̄ x) = Φ(D x)` when
`Sb.ξ ∈ ker θ`. -/
theorem sasakianObstruction_inl_w_eq_zero_iff_of_xi_mem_ker (u : L) {a b c₀ d : ℝ}
    (hab : a + b = 1) (hcd : c₀ + d = 0) (hc : c₀ ≠ 0) (hξ : Sb.ξ ∈ Kθ) {x : L} (hx : x ∈ Kη) :
    M₀ (Φ u a b c₀ d) (derivInl D (ιθ x)) (wθ c₀ d) = 0 ↔
      derivInl D (D (ιθ (Sb.φ x))) = Φ u a b c₀ d (derivInl D (D (ιθ x))) := by
  rw [sasakianObstruction_inl_w Sb θ hAlt hCoc D u hab hcd hc hx,
    bilin_right_eq_zero hAlt hξ x, bilin_right_eq_zero hAlt hξ (Sb.φ x)]
  simp only [mul_zero, zero_smul, sub_zero, neg_add_eq_zero]

/-- Pointwise formula for `M(x, D)` for `x ∈ ker Sb.η`. -/
theorem sasakianObstruction_inl_derivGen (u : L) (a b c₀ d : ℝ) {x : L} (hx : x ∈ Kη) :
    M₀ (Φ u a b c₀ d) (derivInl D (ιθ x)) (derivGen D) =
      derivInl D (D (ιθ x)) + Φ u a b c₀ d (derivInl D (D (ιθ (Sb.φ x)))) +
        c₀ • (θ x Sb.ξ • Φ u a b c₀ d zθ - θ (Sb.φ x) Sb.ξ • zθ) := by
  rw [sasakianObstruction_apply, doubleExtPhi_centralInl_of_mem_ker Sb cθ D u a b c₀ d hx,
    doubleExtPhi_derivGen, doubleExtW_def]
  simp only [map_neg, map_add, map_smul, map_zero, lie_neg, lie_add, lie_smul,
    lie_derivInl_derivGen, lie_derivInl_derivInl, lie_centralGen_right,
    lie_centralInl_scalar θ hAlt hCoc, smul_zero, add_zero, doubleExtPhi_lie_xi Sb θ hAlt hCoc D
      u a b c₀ d x, neg_neg, smul_add, smul_sub, smul_smul]; abel

/-- Vanishing of `M(x, D)` for all `x ∈ ker Sb.η` is equivalent to `D(φ̄ x) = Φ(D x)` on
`ker Sb.η` when `Sb.ξ ∈ ker θ`. -/
theorem sasakianObstruction_inl_derivGen_eq_zero_iff_of_xi_mem_ker (u : L) (a b c₀ d : ℝ)
    (hξ : Sb.ξ ∈ Kθ) :
    (∀ x ∈ Kη, M₀ (Φ u a b c₀ d) (derivInl D (ιθ x)) (derivGen D) = 0) ↔
      ∀ x ∈ Kη, derivInl D (D (ιθ (Sb.φ x))) = Φ u a b c₀ d (derivInl D (D (ιθ x))) := by
  have hpt : ∀ {x}, x ∈ Kη → (M₀ (Φ u a b c₀ d) (derivInl D (ιθ x)) (derivGen D) = 0 ↔
      derivInl D (D (ιθ x)) + Φ u a b c₀ d (derivInl D (D (ιθ (Sb.φ x)))) = 0) := fun {x} hx ↦ by
    rw [sasakianObstruction_inl_derivGen Sb θ hAlt hCoc D u a b c₀ d hx,
      bilin_right_eq_zero hAlt hξ x, bilin_right_eq_zero hAlt hξ (Sb.φ x)]
    simp only [zero_smul, sub_zero, smul_zero, add_zero]
  constructor <;> intro h x hx
  · have h1 := (hpt (Sb.φ_mem_ker_η x)).mp (h (Sb.φ x) (Sb.φ_mem_ker_η x))
    rw [Sb.φ_apply_φ x, LinearMap.mem_ker.mp hx, zero_smul, add_zero, map_neg, map_neg,
      map_neg, map_neg] at h1; exact add_neg_eq_zero.mp h1
  · refine (hpt hx).mpr ?_; have h1 := h (Sb.φ x) (Sb.φ_mem_ker_η x)
    rw [Sb.φ_apply_φ x, LinearMap.mem_ker.mp hx, zero_smul, add_zero, map_neg, map_neg,
      map_neg] at h1; rw [← h1]; abel

/-- Pointwise formula for `M(x, ξ)` for `x ∈ ker Sb.η`. -/
theorem sasakianObstruction_inl_xi {u : L} (hu : u ∈ Kη) {a b c₀ d : ℝ}
    (hab : a + b = 1) (hcd : c₀ + d = 0) (hc : c₀ ≠ 0) {x : L} (hx : x ∈ Kη) :
    M₀ (Φ u a b c₀ d) (derivInl D (ιθ x)) (ξθ u Sb.ξ a b) =
      -derivInl D (ιθ ⁅x, u⁆) - Φ u a b c₀ d (derivInl D (ιθ ⁅Sb.φ x, u⁆)) -
        (θ x u + a * θ x Sb.ξ) • zθ - (θ (Sb.φ x) u + a * θ (Sb.φ x) Sb.ξ) • Φ u a b c₀ d zθ := by
  rw [sasakianObstruction_apply, doubleExtPhi_centralInl_of_mem_ker Sb cθ D u a b c₀ d hx,
    doubleExtPhi_doubleExtXi _ _ _ hu hab hcd hc, doubleExtXi_def, doubleExtXiCentral_def]
  simp only [lie_zero, map_zero, map_add, map_smul, lie_add, lie_smul, lie_derivInl_derivInl,
    lie_centralGen_right, lie_centralInl_scalar θ hAlt hCoc, smul_zero, add_zero, sub_zero,
    doubleExtPhi_lie_phi_xi Sb θ hAlt hCoc D u a b c₀ d x, smul_neg, smul_add, smul_smul,
    add_smul]; abel

/-- Vanishing of `M(x, ξ)` for all `x ∈ ker Sb.η` already forces `u = 0`. -/
theorem eq_zero_of_forall_sasakianObstruction_inl_xi_eq_zero {u : L}
    (hu : u ∈ Kη) {a b c₀ d : ℝ} (hab : a + b = 1) (hcd : c₀ + d = 0) (hc : c₀ ≠ 0)
    (hM : ∀ x ∈ Kη, M₀ (Φ u a b c₀ d) (derivInl D (ιθ x)) (ξθ u Sb.ξ a b) = 0) : u = 0 := by
  refine ((isContactLieForm_iff Sb.η).mp Sb.isContact).2 u (LinearMap.mem_ker.mp hu)
    fun x hx ↦ ?_
  have hη := congrArg (doubleExtBaseForm Sb cθ D) (hM x (LinearMap.mem_ker.mpr hx))
  rw [sasakianObstruction_inl_xi Sb θ hAlt hCoc D hu hab hcd hc (LinearMap.mem_ker.mpr hx)] at hη
  simp only [map_sub, map_neg, map_smul, doubleExtBaseForm_derivInl,
    doubleExtBaseForm_doubleExtPhi_derivInl, liftDualCentral_centralInl,
    liftDualCentral_centralGen, smul_zero, map_zero] at hη
  rw [← lie_skew u x, map_neg, show Sb.η ⁅x, u⁆ = 0 by linarith, neg_zero]

/-- Under `Sb.ξ ∈ ker θ`, `(∀ x ∈ ker Sb.η, M(x, ξ) = 0)` is equivalent to
`ad_L(u) = -Sb.φ ∘ ad_L(u) ∘ Sb.φ` (and both are equivalent to `u = 0`). -/
theorem forall_sasakianObstruction_inl_xi_eq_zero_iff_of_mem_ker {u : L}
    (hu : u ∈ Kη) {a b c₀ d : ℝ} (hab : a + b = 1) (hcd : c₀ + d = 0)
    (hc : c₀ ≠ 0) (hξθ : Sb.ξ ∈ Kθ) :
    (∀ x ∈ Kη, M₀ (Φ u a b c₀ d) (derivInl D (ιθ x)) (ξθ u Sb.ξ a b) = 0) ↔
      ∀ x : L, ⁅u, x⁆ = -Sb.φ ⁅u, Sb.φ x⁆ := by
  constructor
  · intro hM x; have hu0 := eq_zero_of_forall_sasakianObstruction_inl_xi_eq_zero
      Sb θ hAlt hCoc D hu hab hcd hc hM; simp only [hu0, zero_lie, map_zero, neg_zero]
  · intro had x hx
    rw [sasakianObstruction_inl_xi Sb θ hAlt hCoc D hu hab hcd hc hx,
      eq_zero_of_ad_ker_anticommute_phi Sb hu fun z _ ↦ had z,
      bilin_right_eq_zero hAlt hξθ x, bilin_right_eq_zero hAlt hξθ (Sb.φ x)]
    simp only [lie_zero, map_zero, mul_zero, add_zero, zero_smul, neg_zero, sub_zero]

/-- `M(w, D) = 0` unconditionally. -/
theorem sasakianObstruction_w_derivGen (u : L) {a b c₀ d : ℝ} (hab : a + b = 1)
    (hcd : c₀ + d = 0) (hc : c₀ ≠ 0) : M₀ (Φ u a b c₀ d) (wθ c₀ d) (derivGen D) = 0 := by
  rw [sasakianObstruction_apply, doubleExtPhi_doubleExtW _ _ _ u hab hcd hc,
    doubleExtPhi_derivGen, lie_self, map_zero, sub_zero, lie_neg, lie_neg, map_neg, lie_self,
    map_zero, neg_zero, sub_zero, ← lie_skew (wθ c₀ d) (derivGen D)]; abel

/-- Pointwise formula for `M(w, ξ)`. -/
theorem sasakianObstruction_w_xi {u : L} (hu : u ∈ Kη) {a b c₀ d : ℝ}
    (hab : a + b = 1) (hcd : c₀ + d = 0) (hc : c₀ ≠ 0) :
    M₀ (Φ u a b c₀ d) (wθ c₀ d) (ξθ u Sb.ξ a b) =
      -c₀ • (derivInl D (ιθ ⁅Sb.ξ, u⁆) + θ Sb.ξ u • zθ) -
        Φ u a b c₀ d (derivInl D (D (ξcθ u Sb.ξ a b))) := by
  rw [sasakianObstruction_apply, doubleExtPhi_doubleExtW _ _ _ u hab hcd hc,
    doubleExtPhi_doubleExtXi _ _ _ hu hab hcd hc, doubleExtW_def, doubleExtXi_def,
    lie_derivGen_derivInl, doubleExtXiCentral_def]
  simp only [lie_zero, map_zero, sub_zero, add_lie, smul_lie, lie_add, lie_smul,
    lie_derivInl_derivInl, lie_centralGen_right, lie_centralGen_left, lie_self,
    lie_centralInl_scalar θ hAlt hCoc, map_add, map_smul, smul_zero, add_zero, neg_smul]

/-- Under `Sb.ξ ∈ ker θ`, `M(w, ξ) = 0 ↔ c₀ [ξ̄, u] + Φ(D(ξ)) = 0`. -/
theorem sasakianObstruction_w_xi_eq_zero_iff_of_xi_mem_ker {u : L} (hu : u ∈ Kη) {a b c₀ d : ℝ}
    (hab : a + b = 1) (hcd : c₀ + d = 0) (hc : c₀ ≠ 0) (hξ : Sb.ξ ∈ Kθ) :
    M₀ (Φ u a b c₀ d) (wθ c₀ d) (ξθ u Sb.ξ a b) = 0 ↔
      c₀ • derivInl D (ιθ ⁅Sb.ξ, u⁆) + Φ u a b c₀ d (derivInl D (D (ξcθ u Sb.ξ a b))) = 0 := by
  rw [sasakianObstruction_w_xi Sb θ hAlt hCoc D hu hab hcd hc, LinearMap.mem_ker.mp hξ,
    LinearMap.zero_apply, zero_smul, add_zero, neg_smul, sub_eq_add_neg, ← neg_add, neg_eq_zero]

/-- Pointwise formula for `M(D, ξ)`. -/
theorem sasakianObstruction_derivGen_xi {u : L} (hu : u ∈ Kη) {a b c₀ d : ℝ}
    (hab : a + b = 1) (hcd : c₀ + d = 0) (hc : c₀ ≠ 0) :
    M₀ (Φ u a b c₀ d) (derivGen D) (ξθ u Sb.ξ a b) =
      -derivInl D (D (ξcθ u Sb.ξ a b)) +
        c₀ • (Φ u a b c₀ d (derivInl D (ιθ ⁅Sb.ξ, u⁆)) + θ Sb.ξ u • Φ u a b c₀ d zθ) := by
  rw [sasakianObstruction_apply, doubleExtPhi_derivGen,
    doubleExtPhi_doubleExtXi _ _ _ hu hab hcd hc, doubleExtXi_def, lie_derivGen_derivInl,
    doubleExtW_def, doubleExtXiCentral_def]
  simp only [lie_zero, map_zero, neg_lie, map_neg, neg_zero, add_lie, smul_lie, lie_add,
    lie_smul, lie_derivInl_derivInl, lie_centralGen_right, lie_centralGen_left, lie_self,
    lie_centralInl_scalar θ hAlt hCoc, map_add, map_smul, smul_zero, add_zero, sub_zero,
    sub_neg_eq_add, smul_add, smul_smul]

/-- Under `Sb.ξ ∈ ker θ` and Reeb condition `α([ξ, D]) = 0`,
`M(D, ξ) = 0 ↔ c₀ [ξ̄, u] + Φ(D(ξ)) = 0`. -/
theorem sasakianObstruction_derivGen_xi_eq_zero_iff_of_xi_mem_ker {u : L}
    (hu : u ∈ Kη) {a b c₀ d : ℝ} (hab : a + b = 1) (hcd : c₀ + d = 0) (hc : c₀ ≠ 0)
    (hξ : Sb.ξ ∈ Kθ) (hReebD : doubleExtForm Sb cθ D ⁅ξθ u Sb.ξ a b, derivGen D⁆ = 0) :
    M₀ (Φ u a b c₀ d) (derivGen D) (ξθ u Sb.ξ a b) = 0 ↔
      c₀ • derivInl D (ιθ ⁅Sb.ξ, u⁆) + Φ u a b c₀ d (derivInl D (D (ξcθ u Sb.ξ a b))) = 0 := by
  rw [sasakianObstruction_derivGen_xi Sb θ hAlt hCoc D hu hab hcd hc,
    LinearMap.mem_ker.mp hξ, LinearMap.zero_apply, zero_smul, add_zero]
  have hDξ_form : doubleExtForm Sb cθ D (derivInl D (D (ξcθ u Sb.ξ a b))) = 0 := by
    rw [← lie_derivGen_derivInl, ← doubleExtXi_def, ← lie_skew, map_neg, hReebD, neg_zero]
  have hΦ_br : Φ u a b c₀ d (Φ u a b c₀ d (derivInl D (ιθ ⁅Sb.ξ, u⁆))) =
      -derivInl D (ιθ ⁅Sb.ξ, u⁆) := by
    rw [doubleExtPhi_apply_apply Sb cθ D hu hab hcd hc, doubleExtForm_centralInl, Sb.lie_ξ_left,
      zero_smul, add_zero]
  constructor <;> intro h <;> have hΦ := congrArg (Φ u a b c₀ d) h
  · rw [map_add, map_neg, map_smul, hΦ_br, smul_neg, map_zero] at hΦ
    rw [← neg_eq_zero, ← hΦ]; abel
  · rw [map_add, map_smul, doubleExtPhi_apply_apply Sb cθ D hu hab hcd hc, hDξ_form, zero_smul,
      add_zero, map_zero] at hΦ; rwa [add_comm]

/-! ### 3. Repaired Main Equivalence (`main.tex:756-782`) -/
local notation "αₑ" => doubleExtForm Sb cθ D

/-- Sufficient direction: conditions (1)–(5) (together with `IsContactLieForm α` and the Reeb
property `α([ξ, ·]) = 0`) yield a `SasakianStructure` on `DoubleExt cθ D`, without assuming
`α(D z) ≠ 0`. -/
noncomputable def doubleExtSasakianStructure {u : L} (hu : u ∈ Kη)
    {a b c₀ d : ℝ} (hab : a + b = 1) (hcd : c₀ + d = 0) (hc : c₀ ≠ 0)
    (hContact : IsContactLieForm αₑ) (hReeb : ∀ V, αₑ ⁅ξθ u Sb.ξ a b, V⁆ = 0)
    (h1 : ∀ x ∈ Kη, ∀ y ∈ Kη, θ (Sb.φ x) y + θ x (Sb.φ y) = 0) (h2 : u ∈ Kθ ∧ Sb.ξ ∈ Kθ)
    (h3 : ∀ x ∈ Kη, derivInl D (D (ιθ (Sb.φ x))) = Φ u a b c₀ d (derivInl D (D (ιθ x))))
    (h4 : ∀ x : L, ⁅u, x⁆ = -Sb.φ ⁅u, Sb.φ x⁆)
    (h5 : c₀ • derivInl D (ιθ ⁅Sb.ξ, u⁆) + Φ u a b c₀ d (derivInl D (D (ξcθ u Sb.ξ a b))) = 0) :
    SasakianStructure (DoubleExt cθ D) :=
  let S₀ := doubleExtAlmostContact Sb cθ D hu hab hcd hc
  have hM_all : ∀ U V : DoubleExt cθ D, M₀ (Φ u a b c₀ d) U V = 0 :=
    sasakianObstruction_eq_zero_of_generators Sb cθ D hu hab hcd hc _
      ((forall_sasakianObstruction_inl_inl_iff Sb θ hAlt hCoc D u a b c₀ d).mpr h1)
      (fun x hx ↦ (sasakianObstruction_inl_w_eq_zero_iff_of_xi_mem_ker Sb θ hAlt hCoc D u hab
        hcd hc h2.2 hx).mpr (h3 x hx))
      ((sasakianObstruction_inl_derivGen_eq_zero_iff_of_xi_mem_ker Sb θ hAlt hCoc D u a b c₀ d
        h2.2).mpr h3)
      ((forall_sasakianObstruction_inl_xi_eq_zero_iff_of_mem_ker Sb θ hAlt hCoc D hu hab hcd hc
        h2.2).mpr h4)
      (sasakianObstruction_w_derivGen Sb θ hAlt hCoc D u hab hcd hc)
      ((sasakianObstruction_w_xi_eq_zero_iff_of_xi_mem_ker Sb θ hAlt hCoc D hu hab hcd hc
        h2.2).mpr h5)
      ((sasakianObstruction_derivGen_xi_eq_zero_iff_of_xi_mem_ker Sb θ hAlt hCoc D hu hab hcd hc
        h2.2 (hReeb (derivGen D))).mpr h5)
  { toAlmostContactStructure := S₀, isContact := hContact, lie_ξ := hReeb
    kirillov_φ := fun U V ↦ kirillov_eq_of_sasakianObstruction_eq_zero S₀ (hM_all U V)
    normal := fun U V ↦
      (nijenhuisTorsion_eq_iff_sasakianObstruction_eq_zero S₀ U V).mpr (hM_all U V) }

/-- Assuming `(G, α)` is contact with Reeb vector `ξ` and `α(D z) ≠ 0`, `(ξ, α, Φ)` is a Sasakian
structure on `G = DoubleExt cθ D` if and only if conditions (1)–(5) hold. -/
theorem sasakian_doubleExt_iff {u : L} (hu : u ∈ Kη) {a b c₀ d : ℝ}
    (hab : a + b = 1) (hcd : c₀ + d = 0) (hc : c₀ ≠ 0) (hContact : IsContactLieForm αₑ)
    (hReeb : ∀ V, αₑ ⁅ξθ u Sb.ξ a b, V⁆ = 0) (hDz : αₑ (derivInl D (D (centralGen cθ))) ≠ 0) :
    (∃ S : SasakianStructure (DoubleExt cθ D),
        S.φ = Φ u a b c₀ d ∧ S.ξ = ξθ u Sb.ξ a b ∧ S.η = αₑ) ↔
      (∀ x ∈ Kη, ∀ y ∈ Kη, θ (Sb.φ x) y + θ x (Sb.φ y) = 0) ∧ (u ∈ Kθ ∧ Sb.ξ ∈ Kθ) ∧
      (∀ x ∈ Kη, derivInl D (D (ιθ (Sb.φ x))) = Φ u a b c₀ d (derivInl D (D (ιθ x)))) ∧
      (∀ x : L, ⁅u, x⁆ = -Sb.φ ⁅u, Sb.φ x⁆) ∧
      (c₀ • derivInl D (ιθ ⁅Sb.ξ, u⁆) + Φ u a b c₀ d (derivInl D (D (ξcθ u Sb.ξ a b))) = 0) := by
  constructor
  · rintro ⟨S, hφ, _, _⟩
    have hM_all : ∀ U V : DoubleExt cθ D, M₀ (Φ u a b c₀ d) U V = 0 := fun U V ↦ by
      rw [← hφ]
      exact (nijenhuisTorsion_eq_iff_sasakianObstruction_eq_zero _ U V).mp (S.normal U V)
    have hu0 : u = 0 := eq_zero_of_forall_sasakianObstruction_inl_xi_eq_zero Sb θ hAlt hCoc D hu
      hab hcd hc fun _ _ ↦ hM_all _ _
    have hDξ0 : D (ξcθ 0 Sb.ξ a b) = 0 := by
      have hM_Dξ := hM_all (derivGen D) (ξθ u Sb.ξ a b)
      rw [sasakianObstruction_derivGen_xi Sb θ hAlt hCoc D hu hab hcd hc, hu0] at hM_Dξ
      simp only [lie_zero, map_zero, zero_smul, add_zero, smul_zero, neg_eq_zero] at hM_Dξ
      exact derivInl_injective D (by rw [hM_Dξ, map_zero])
    have ha0 : a ≠ 0 := fun ha ↦ hDz (by
      rw [doubleExtXiCentral_def, ha, show b = 1 by linarith] at hDξ0
      simp only [map_zero, zero_smul, one_smul, zero_add] at hDξ0; rw [hDξ0, map_zero, map_zero])
    have hξθ : Sb.ξ ∈ Kθ := by
      rw [LinearMap.mem_ker]; ext x; rw [LinearMap.zero_apply]
      have hr := hReeb (derivInl D (ιθ x))
      rw [doubleExtXi_def, doubleExtXiCentral_def, hu0] at hr
      simp only [map_zero, zero_add, map_add, map_smul, add_lie, smul_lie,
        lie_derivInl_derivInl, lie_centralGen_left, lie_centralInl_scalar θ hAlt hCoc, smul_zero,
        doubleExtForm_centralInl, doubleExtForm_centralGen, Sb.lie_ξ_left, smul_eq_mul,
        mul_one, add_zero] at hr
      exact (mul_eq_zero.mp hr).resolve_left ha0
    refine ⟨(forall_sasakianObstruction_inl_inl_iff Sb θ hAlt hCoc D u a b c₀ d).mp
        fun _ _ _ _ ↦ hM_all _ _, ⟨by rw [hu0]; exact Submodule.zero_mem _, hξθ⟩,
      fun x hx ↦ (sasakianObstruction_inl_w_eq_zero_iff_of_xi_mem_ker Sb θ hAlt hCoc D u hab
        hcd hc hξθ hx).mp (hM_all _ _), fun _ ↦ by simp [hu0],
      (sasakianObstruction_w_xi_eq_zero_iff_of_xi_mem_ker Sb θ hAlt hCoc D hu hab hcd hc hξθ).mp
        (hM_all _ _)⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨doubleExtSasakianStructure Sb θ hAlt hCoc D hu hab hcd hc hContact hReeb h1 h2 h3 h4
      h5, rfl, rfl, rfl⟩

end ComponentLemmas

/-! ### 4. 5D Heisenberg Double-Extension Counterexamples -/

section HeisenbergCounterexample

local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
private def heisC (i : Fin 3) : Dual ℝ (heisenberg ℝ) :=
  (LinearMap.proj i).comp (heisenbergEquivFun ℝ).toLinearMap
private lemma c0 (A : heisenberg ℝ) : heisC 0 A = (A : M3) 0 1 := by simp [heisC]
private lemma c1 (A : heisenberg ℝ) : heisC 1 A = (A : M3) 1 2 := by simp [heisC]
private lemma c2 (A : heisenberg ℝ) : heisC 2 A = (A : M3) 0 2 := by simp [heisC]
@[simp] private lemma heisC_X (i : Fin 3) : heisC i (heisenbergX ℝ) = if i = 0 then 1 else 0 := by
  fin_cases i <;> simp [heisC, heisenbergEquivFun_apply, coe_heisenbergX]
@[simp] private lemma heisC_Y (i : Fin 3) : heisC i (heisenbergY ℝ) = if i = 1 then 1 else 0 := by
  fin_cases i <;> simp [heisC, heisenbergEquivFun_apply, coe_heisenbergY]
@[simp] private lemma heisC_Z (i : Fin 3) : heisC i (heisenbergZ ℝ) = if i = 2 then 1 else 0 := by
  fin_cases i <;> simp [heisC, heisenbergEquivFun_apply, coe_heisenbergZ]
private def heisPhi : heisenberg ℝ →ₗ[ℝ] heisenberg ℝ :=
  (heisenbergEquivFun ℝ).symm.toLinearMap.comp
    (LinearMap.pi ![ -heisC 1, heisC 0, (0 : Dual ℝ (heisenberg ℝ)) ])
@[simp] private lemma heisPhi_apply (A : heisenberg ℝ) :
    heisPhi A = -(heisC 1 A) • heisenbergX ℝ + (heisC 0 A) • heisenbergY ℝ := by
  simp [heisPhi, heisenbergEquivFun_symm_apply]
private lemma c0_lie (A B : heisenberg ℝ) : heisC 0 ⁅A, B⁆ = 0 := by
  rw [lie_eq_smul_heisenbergZ, map_smul, heisC_Z]; simp
private lemma c1_lie (A B : heisenberg ℝ) : heisC 1 ⁅A, B⁆ = 0 := by
  rw [lie_eq_smul_heisenbergZ, map_smul, heisC_Z]; simp
private lemma c2_lie (A B : heisenberg ℝ) :
    heisC 2 ⁅A, B⁆ = heisC 0 A * heisC 1 B - heisC 0 B * heisC 1 A := by
  rw [lie_eq_smul_heisenbergZ, map_smul, heisC_Z]; simp [c0, c1]

/-- Standard 3D Sasakian structure `(Z, e₃, φ̄)` on `TauCeti.heisenberg ℝ`. -/
def heisSasakian : SasakianStructure (heisenberg ℝ) where
  φ := heisPhi; ξ := heisenbergZ ℝ; η := heisC 2
  η_ξ := heisC_Z 2; lie_ξ A := by rw [heisenbergZ_lie, map_zero]
  φ_apply_φ A := by
    conv_rhs => rw [eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A]
    simp only [heisPhi_apply, map_add, map_smul, heisC_X, heisC_Y, heisC_Z, c0 A, c1 A,
      Fin.reduceEq, ↓reduceIte, zero_smul, one_smul, add_zero]; module
  isContact := (isContactLieForm_iff (heisC 2)).mpr
    ⟨fun h0 ↦ one_ne_zero ((heisC_Z 2).symm.trans (by rw [h0]; rfl)), fun v hv hvw ↦ by
      have hv0 : (v : M3) 0 1 = 0 := by simpa [c2_lie, c0] using hvw (heisenbergY ℝ) (heisC_Y 2)
      have hv1 : (v : M3) 1 2 = 0 := by simpa [c2_lie, c1] using hvw (heisenbergX ℝ) (heisC_X 2)
      have hv2 : (v : M3) 0 2 = 0 := by simpa [c2] using hv
      rw [eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ v, hv0, hv1, hv2]; module⟩
  kirillov_φ A B := by
    simp only [c2_lie, heisPhi_apply, map_add, map_smul, heisC_X, heisC_Y]; simp; ring
  normal A B := by
    have hφ : ∀ U V : heisenberg ℝ, heisPhi ⁅U, V⁆ = 0 := fun U V ↦ by
      rw [heisPhi_apply, c1_lie, c0_lie, neg_zero, zero_smul, zero_smul, add_zero]
    rw [nijenhuisTorsion_apply, dOneForm_apply, neg_neg, lieBracket_apply, lieBracket_apply,
      lieBracket_apply, lieBracket_apply, hφ, hφ, hφ, map_zero, sub_zero, sub_zero, add_zero,
      lie_eq_smul_heisenbergZ, ← c0, ← c1, ← c0, ← c1, ← c2_lie]
    congr 1; simp only [c2_lie, heisPhi_apply, map_add, map_smul, heisC_X, heisC_Y]; simp; ring

/-- Alternating $2$-cocycle `θ = e¹ ∧ e³` on `TauCeti.heisenberg ℝ`. -/
def heisTheta : BilinForm ℝ (heisenberg ℝ) :=
  LinearMap.mk₂ ℝ (fun A B ↦ heisC 0 A * heisC 2 B - heisC 2 A * heisC 0 B)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp [smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp [smul_eq_mul]; ring)
private lemma heisTheta_eq (A B : heisenberg ℝ) :
    heisTheta A B = heisC 0 A * heisC 2 B - heisC 2 A * heisC 0 B := by rfl
@[simp] theorem heisTheta_apply (A B : heisenberg ℝ) :
    heisTheta A B = (A : Matrix (Fin 3) (Fin 3) ℝ) 0 1 * (B : Matrix (Fin 3) (Fin 3) ℝ) 0 2 -
      (A : Matrix (Fin 3) (Fin 3) ℝ) 0 2 * (B : Matrix (Fin 3) (Fin 3) ℝ) 0 1 := by
  rw [heisTheta_eq, c0, c0, c2, c2]
/-- `heisTheta` is alternating. -/
theorem heisTheta_isAlt : heisTheta.IsAlt := fun A ↦ by
  rw [heisTheta_apply, mul_comm ((A : M3) 0 1), sub_self]
/-- `heisTheta` is a scalar Lie $2$-cocycle on `TauCeti.heisenberg ℝ`. -/
theorem heisTheta_isLieTwoCocycle : heisTheta.IsLieTwoCocycle := by
  rw [BilinForm.isLieTwoCocycle_iff]; intro A B C
  have h1 : ∀ U V W, heisTheta ⁅U, V⁆ W = -heisC 2 ⁅U, V⁆ * heisC 0 W := fun U V W ↦ by
    rw [heisTheta_eq, c0_lie, zero_mul, zero_sub, neg_mul]
  change heisTheta ⁅A, B⁆ C + heisTheta ⁅B, C⁆ A + heisTheta ⁅C, A⁆ B = 0
  rw [h1, h1, h1, c2_lie, c2_lie, c2_lie]; ring

/-- Central $2$-cocycle associated to `heisTheta`. -/
abbrev heisCocycle : twoCocycle ℝ (heisenberg ℝ) (TrivialLieModule ℝ (heisenberg ℝ) ℝ) :=
  scalarTwoCocycle heisTheta heisTheta_isAlt heisTheta_isLieTwoCocycle

/-- Lie derivation `D` on `CentralExt heisCocycle` sending `Y ↦ -z` and `X, Z, z ↦ 0`. -/
def heisDeriv : LieDerivation ℝ (CentralExt heisCocycle) (CentralExt heisCocycle) where
  toLinearMap := ((-heisC 1).comp (ofTwoCocycle.proj heisCocycle).toLinearMap).smulRight
    (centralGen heisCocycle)
  leibniz' u v := by
    simp only [LinearMap.smulRight_apply, LinearMap.comp_apply, LinearMap.neg_apply,
      LieHom.coe_toLinearMap, LieHom.map_lie, c1_lie, neg_zero, zero_smul, lie_smul,
      lie_centralGen_right, smul_zero, sub_zero]
@[simp] theorem heisDeriv_apply (v : CentralExt heisCocycle) :
    heisDeriv v = -((ofTwoCocycle.proj heisCocycle v : Matrix (Fin 3) (Fin 3) ℝ) 1 2) •
      centralGen heisCocycle := by
  change -(heisC 1 (ofTwoCocycle.proj heisCocycle v)) • centralGen heisCocycle = _; rw [c1]

local notation "cH" => heisCocycle
local notation "DH" => heisDeriv
local notation "ΘH" => heisTheta
local notation "AH" => heisTheta_isAlt
local notation "CH" => heisTheta_isLieTwoCocycle
local notation "Φ₀" => doubleExtPhi heisSasakian cH DH 0
local notation "α₀" => doubleExtForm heisSasakian cH DH
local notation "KηH" => LinearMap.ker heisSasakian.η
local notation "M_H" => sasakianObstruction
private lemma heisDeriv_centralGen : DH (centralGen cH) = 0 := by
  change -(heisC 1 (ofTwoCocycle.proj cH (centralGen cH))) • centralGen cH = 0; simp
private lemma heisDeriv_centralInl (x : heisenberg ℝ) :
    DH (centralInl cH x) = -(heisC 1 x) • centralGen cH := by
  change -(heisC 1 (ofTwoCocycle.proj cH (centralInl cH x))) • centralGen cH = _; simp
private lemma heisDoubleExt_form_bracket (x y : heisenberg ℝ) (s t r q : ℝ) :
    α₀ ⁅derivInl DH (centralInl cH x + s • centralGen cH) + t • derivGen DH,
        derivInl DH (centralInl cH y + r • centralGen cH) + q • derivGen DH⁆ =
      heisC 2 ⁅x, y⁆ + heisTheta x y - t * heisC 1 y + q * heisC 1 x := by
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_derivInl_derivInl, lie_derivGen_derivInl,
    lie_derivInl_derivGen, lie_derivGen_self, lie_centralGen_left, lie_centralGen_right,
    lie_centralInl_scalar ΘH AH CH, heisDeriv_centralInl, heisDeriv_centralGen, map_add, map_neg,
    map_smul, map_zero, doubleExtForm_centralInl, doubleExtForm_centralGen, neg_zero, smul_zero,
    add_zero, smul_eq_mul, mul_one]
  change heisC 2 ⁅x, y⁆ + heisTheta x y + t * -heisC 1 y + q * - -heisC 1 x = _; ring

/-- Contact property `IsContactLieForm` for the 5D Heisenberg double extension `(G, α)`. -/
theorem isContactLieForm_heisDoubleExt : IsContactLieForm α₀ := by
  rw [isContactLieForm_iff]
  refine ⟨fun h0 ↦ one_ne_zero ((doubleExtForm_centralGen _ _ _).symm.trans (by rw [h0]; rfl)),
    fun V hV hVW ↦ ?_⟩
  rw [derivExt_decomp DH V, centralExt_decomp cH (derivProj DH V)] at hV ⊢
  set x := ofTwoCocycle.proj cH (derivProj DH V)
  set s := centralDual cH (derivProj DH V); set t := derivDual DH V
  have hxs : heisC 2 x + s = 0 := by
    simp only [map_add, map_smul, doubleExtForm_centralInl, doubleExtForm_centralGen,
      doubleExtForm_derivGen, smul_eq_mul, mul_one, mul_zero, add_zero] at hV; exact hV
  have htest (y : heisenberg ℝ) (q : ℝ) :
      heisC 2 ⁅x, y⁆ + heisTheta x y - t * heisC 1 y + q * heisC 1 x = 0 := by
    have h := hVW (derivInl DH (centralInl cH y + (-heisC 2 y) • centralGen cH) +
        q • derivGen DH) (by
      simp only [map_add, map_smul, doubleExtForm_centralInl, doubleExtForm_centralGen,
        doubleExtForm_derivGen, smul_eq_mul, mul_one, mul_zero, add_zero]
      exact add_neg_cancel _)
    rwa [derivExt_decomp DH V, centralExt_decomp cH (derivProj DH V),
      heisDoubleExt_form_bracket] at h
  have hx0 : heisC 0 x = 0 := by
    simpa only [c2_lie, heisTheta_eq, heisC_Z, ↓reduceIte, Fin.reduceEq, mul_zero, mul_one,
      zero_mul, sub_zero, add_zero, zero_add] using htest (heisenbergZ ℝ) 0
  have ht0 : t = 0 := by
    simpa only [c2_lie, heisTheta_eq, hx0, heisC_Y, ↓reduceIte, Fin.reduceEq, mul_one, zero_mul,
      sub_zero, mul_zero, add_zero, zero_sub, neg_eq_zero] using htest (heisenbergY ℝ) 0
  have hy0 : heisC 1 x = 0 := by
    simpa only [lie_zero, map_zero, mul_zero, sub_zero, ht0, zero_add, add_zero, one_mul] using
      htest 0 1
  have hz0 : heisC 2 x = 0 := by
    simpa only [c2_lie, heisTheta_eq, hx0, hy0, heisC_X, ↓reduceIte, Fin.reduceEq, mul_zero,
      sub_zero, zero_sub, add_zero, zero_add, mul_one, ht0, neg_eq_zero] using
      htest (heisenbergX ℝ) 0
  have hx_zero : x = 0 := by
    rw [eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ x, ← c0, ← c1, ← c2,
      hx0, hy0, hz0]; module
  simp only [hx_zero, show s = 0 by linarith, ht0, map_zero, zero_smul, add_zero]

/-- Reeb property `α([z, V]) = 0` for `ξ = z` (`a = 0, b = 1, u = 0`) on the 5D Heisenberg double
extension. -/
theorem heisDoubleExt_reeb (V : DoubleExt cH DH) :
    α₀ ⁅doubleExtXi cH DH 0 heisSasakian.ξ 0 1, V⁆ = 0 := by
  have hξ : doubleExtXi cH DH 0 heisSasakian.ξ 0 1 = derivInl DH (centralGen cH) := by
    simp only [doubleExtXi_def, doubleExtXiCentral_def, map_zero, zero_smul, one_smul, zero_add]
  rw [hξ, derivExt_decomp DH V, lie_add, lie_smul, lie_derivInl_derivInl, lie_centralGen_left,
    ← lie_skew _ (derivGen DH), lie_derivGen_derivInl, heisDeriv_centralGen, map_zero, neg_zero,
    smul_zero, add_zero, map_zero]

private lemma heis_xi_notMem_ker_theta : ¬ (heisSasakian.ξ ∈ LinearMap.ker heisTheta) := by
  intro hξ; have h0 := congrArg (fun f ↦ f (heisenbergX ℝ)) (LinearMap.mem_ker.mp hξ)
  simp [heisSasakian] at h0
private lemma heis_not_deriv_comm_phi (a b c₀ d : ℝ) :
    ¬ (∀ x ∈ KηH, derivInl DH (DH (centralInl cH (heisSasakian.φ x))) =
      Φ₀ a b c₀ d (derivInl DH (DH (centralInl cH x)))) := by
  intro h3; have h0 := h3 (heisenbergX ℝ) (by simp [LinearMap.mem_ker, heisSasakian])
  have hDX : DH (centralInl cH (heisenbergX ℝ)) = 0 := by rw [heisDeriv_centralInl, heisC_X]; simp
  have hDY : DH (centralInl cH (heisSasakian.φ (heisenbergX ℝ))) = -centralGen cH := by
    change DH (centralInl cH (heisPhi (heisenbergX ℝ))) = _
    rw [heisDeriv_centralInl, heisPhi_apply]; simp
  simp only [hDX, hDY, map_zero, map_neg, neg_eq_zero] at h0
  have h1 := congrArg α₀ h0; simp only [doubleExtForm_centralGen, map_zero, one_ne_zero] at h1
private lemma heisTheta_ker {x y : heisenberg ℝ} (hx : x ∈ KηH) (hy : y ∈ KηH) :
    heisTheta x y = 0 := by
  have hx0 : heisC 2 x = 0 := hx; have hy0 : heisC 2 y = 0 := hy
  rw [heisTheta_eq, hx0, hy0]; ring
private lemma heisTheta_xi {x : heisenberg ℝ} (hx : x ∈ KηH) :
    heisTheta x heisSasakian.ξ = heisC 0 x := by
  have hx0 : heisC 2 x = 0 := hx; change heisTheta x (heisenbergZ ℝ) = _
  rw [heisTheta_eq, hx0, heisC_Z, heisC_Z]; simp
private lemma heisTheta_phi_xi (x : heisenberg ℝ) :
    heisTheta (heisSasakian.φ x) heisSasakian.ξ = -heisC 1 x := by
  change heisTheta (heisPhi x) (heisenbergZ ℝ) = _; rw [heisTheta_eq, heisPhi_apply]; simp
private lemma heisC1_phi (x : heisenberg ℝ) : heisC 1 (heisSasakian.φ x) = heisC 0 x := by
  change heisC 1 (heisPhi x) = _; simp [heisPhi_apply]
private lemma heis_M_inl_w (a b : ℝ) (hab : a + b = 1) {x : heisenberg ℝ} (hx : x ∈ KηH) :
    M_H (Φ₀ a b 1 (-1)) (derivInl DH (centralInl cH x))
      (doubleExtW cH DH heisSasakian.ξ 1 (-1)) = 0 := by
  rw [sasakianObstruction_inl_w heisSasakian ΘH AH CH DH 0 hab (add_neg_cancel 1) one_ne_zero hx,
    heisDeriv_centralInl, heisDeriv_centralInl, heisC1_phi, heisTheta_xi hx, heisTheta_phi_xi]
  simp only [neg_smul, map_neg, map_smul, one_mul, mul_neg, neg_neg]; abel
private lemma heis_M_inl_derivGen (a b : ℝ) {x : heisenberg ℝ} (hx : x ∈ KηH) :
    M_H (Φ₀ a b 1 (-1)) (derivInl DH (centralInl cH x)) (derivGen DH) = 0 := by
  rw [sasakianObstruction_inl_derivGen heisSasakian ΘH AH CH DH 0 a b 1 (-1) hx,
    heisDeriv_centralInl, heisDeriv_centralInl, heisC1_phi, heisTheta_xi hx, heisTheta_phi_xi]
  simp only [neg_smul, map_neg, map_smul, one_smul, sub_neg_eq_add]; abel

/-- Counterexample: for `a = 0, b = 1, c₀ = 1, d = -1, u = 0` on the 5D Heisenberg double
extension, `(G, ξ, α, Φ)` is a genuine `SasakianStructure`, while `α(D z) = 0` and conditions
(2) and (3) both fail. -/
theorem counterexample_thm31_without_hDz :
    (∃ S : SasakianStructure (DoubleExt cH DH),
        S.φ = Φ₀ 0 1 1 (-1) ∧ S.ξ = doubleExtXi cH DH 0 heisSasakian.ξ 0 1 ∧ S.η = α₀) ∧
      α₀ (derivInl DH (DH (centralGen cH))) = 0 ∧ ¬ (heisSasakian.ξ ∈ LinearMap.ker heisTheta) ∧
      ¬ (∀ x ∈ KηH, derivInl DH (DH (centralInl cH (heisSasakian.φ x))) =
        Φ₀ 0 1 1 (-1) (derivInl DH (DH (centralInl cH x)))) := by
  have hhu : (0 : heisenberg ℝ) ∈ KηH := Submodule.zero_mem _
  have hab : (0 : ℝ) + 1 = 1 := zero_add 1; have hcd : (1 : ℝ) + (-1) = 0 := add_neg_cancel 1
  have hΦz : Φ₀ 0 1 1 (-1) (derivInl DH (centralGen cH)) = 0 := by
    rw [doubleExtPhi_centralGen, heisSasakian]
    simp only [map_zero, smul_zero, add_zero, zero_smul]
  have hξc : doubleExtXiCentral cH 0 heisSasakian.ξ 0 1 = centralGen cH := by
    simp only [doubleExtXiCentral_def, map_zero, zero_smul, one_smul, zero_add]
  have hM_all : ∀ U V : DoubleExt cH DH, M_H (Φ₀ 0 1 1 (-1)) U V = 0 :=
    sasakianObstruction_eq_zero_of_generators heisSasakian cH DH hhu hab hcd one_ne_zero _
      (fun x hx y hy ↦ by
        rw [sasakianObstruction_inl_inl heisSasakian ΘH AH CH DH 0 0 1 1 (-1) hx hy, hΦz,
          heisTheta_ker (heisSasakian.φ_mem_ker_η x) (heisSasakian.φ_mem_ker_η y),
          heisTheta_ker hx hy]; simp only [smul_zero, sub_self, zero_smul])
      (fun _ hx ↦ heis_M_inl_w 0 1 hab hx) (fun _ hx ↦ heis_M_inl_derivGen 0 1 hx)
      (fun x hx ↦ by
        rw [sasakianObstruction_inl_xi heisSasakian ΘH AH CH DH hhu hab hcd one_ne_zero hx, hΦz,
          heisTheta_ker hx hhu, heisTheta_xi hx]
        simp only [lie_zero, map_zero, zero_mul, add_zero, zero_smul, neg_zero, sub_zero])
      (sasakianObstruction_w_derivGen heisSasakian ΘH AH CH DH 0 hab hcd one_ne_zero)
      (by rw [sasakianObstruction_w_xi heisSasakian ΘH AH CH DH hhu hab hcd one_ne_zero, hξc,
            heisDeriv_centralGen]
          simp only [lie_zero, map_zero, zero_smul, add_zero, smul_zero, sub_zero])
      (by rw [sasakianObstruction_derivGen_xi heisSasakian ΘH AH CH DH hhu hab hcd one_ne_zero,
            hξc, heisDeriv_centralGen]
          simp only [lie_zero, map_zero, neg_zero, zero_smul, add_zero, smul_zero])
  let S₀ := doubleExtAlmostContact heisSasakian cH DH hhu hab hcd one_ne_zero
  let S : SasakianStructure (DoubleExt cH DH) := {
    toAlmostContactStructure := S₀, isContact := isContactLieForm_heisDoubleExt
    lie_ξ := heisDoubleExt_reeb
    kirillov_φ := fun U V ↦ kirillov_eq_of_sasakianObstruction_eq_zero S₀ (hM_all U V)
    normal := fun U V ↦
      (nijenhuisTorsion_eq_iff_sasakianObstruction_eq_zero S₀ U V).mpr (hM_all U V) }
  exact ⟨⟨S, rfl, rfl, rfl⟩, by rw [heisDeriv_centralGen, map_zero, map_zero],
    heis_xi_notMem_ker_theta, heis_not_deriv_comm_phi 0 1 1 (-1)⟩

/-- Counterexample: even with `a = 1, b = 0` (`c₀ = 1, d = -1, u = 0`) on the 5D Heisenberg double
extension, both `M(x, w) = 0` and `M(x, D) = 0` hold for all `x ∈ ker ᾱ`, while both
`ξ̄ ∈ Rad(θ)` and `D ∘ φ̄ = Φ ∘ D` on `ker ᾱ` fail. -/
theorem counterexample_lemma33_34_mp :
    (∀ x ∈ KηH, M_H (Φ₀ 1 0 1 (-1)) (derivInl DH (centralInl cH x))
        (doubleExtW cH DH heisSasakian.ξ 1 (-1)) = 0) ∧
      (∀ x ∈ KηH, M_H (Φ₀ 1 0 1 (-1)) (derivInl DH (centralInl cH x)) (derivGen DH) = 0) ∧
      ¬ (heisSasakian.ξ ∈ LinearMap.ker heisTheta) ∧
      ¬ (∀ x ∈ KηH, derivInl DH (DH (centralInl cH (heisSasakian.φ x))) =
        Φ₀ 1 0 1 (-1) (derivInl DH (DH (centralInl cH x)))) :=
  ⟨fun _ hx ↦ heis_M_inl_w 1 0 (add_zero 1) hx, fun _ hx ↦ heis_M_inl_derivGen 1 0 hx,
    heis_xi_notMem_ker_theta, heis_not_deriv_comm_phi 1 0 1 (-1)⟩

end HeisenbergCounterexample

end Papers.arxiv_2408_11236
