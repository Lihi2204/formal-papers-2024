module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majidkhan Azizov, "Anti-Rota-Baxter
   operators on Witt and Virasoro algebras", arXiv:2411.14731v1,
   https://arxiv.org/abs/2411.14731. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14731.Defs
public import Papers.arxiv_2411_14731.Witt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homogeneous Anti-Rota-Baxter Operators on the Algebraic Virasoro Algebra

Formalizes Section 2.2 of `arXiv:2411.14731v1`, classifying all homogeneous anti-Rota-Baxter
operators of integer degree $k \in \mathbb{Z}$ on the algebraic complex Virasoro Lie algebra
`virasoroSubalgebra` $\le \mathrm{VirasoroLieAlgebra}\,\mathbb{C}$ under standard Lean axioms.

## Main declarations

* `virBasis_coord_center_virCenter`, `virBasis_coord_center_virGen`,
  `virBasis_coord_gen_virCenter`, `virBasis_coord_gen_virGen`, `virHomogOp_inj`: basis-coordinate
  projections and injectivity for `virHomogOp`.
* `virOpDegZero`, `virasoro_thm3_3`: degree-$0$ homogeneous operator family and Theorem 3.3
  classification (`k = 0`).
* `virAntiRBFunctionalEq`, `isAntiRotaBaxterOp_virHomogOp_iff`: scalar functional equations
  characterizing homogeneous anti-Rota-Baxter operators of nonzero degree `k ≠ 0`.
* `virOpTypeI`, `virOpTypeII`, `virOpTypeZero`, `virOpTypeIII`, `virOpTypeIV`,
  `virOpTypeIVStated`: degree-`k` operator families (repaired Type IV sign and omitted
  $\mathcal{J} = \{0\}$ family `virOpTypeZero`).
* `virasoro_thm3_6_IV_counterexample`, `virasoro_thm3_6_omitted_zero_family`: counterexample
  witnesses for the Theorem 3.6 statement discrepancies.
* `virasoro_thm3_6_repaired`, `isHomogeneousVirasoroOp_and_antiRB_iff`: repaired Theorem 3.6
  and unified degree-$k$ classification for all $k \in \mathbb{Z}$.

## Source correspondence

From `main.tex` (`arXiv:2411.14731v1`, Section 2.2):

* `\label{Thm3.3}`: `virOpDegZero`, `virasoro_thm3_3`.
* `\label{Thm3.6}`: `virOpTypeI`--`virOpTypeIV`, `virasoro_thm3_6_repaired`,
  `isHomogeneousVirasoroOp_and_antiRB_iff`.
-/

public section

namespace Papers.arxiv_2411_14731

open LieAlgebra Module

/-! ### Basis-coordinate projections and injectivity on `virasoroSubalgebra` -/

section BasisHelpers

/-- Central coordinate of `virCenter` in `virBasis.repr` is `1`. -/
@[simp, grind =]
theorem virBasis_repr_virCenter_none : virBasis.repr virCenter none = 1 := by
  rw [← virBasis_none, Basis.repr_self, Finsupp.single_eq_same]

/-- Central coordinate of `virGen m` in `virBasis.repr` is `0`. -/
@[simp, grind =]
theorem virBasis_repr_virGen_none (m : ℤ) : virBasis.repr (virGen m) none = 0 := by
  rw [← virBasis_some m, Basis.repr_self, Finsupp.single_eq_of_ne (by simp)]

/-- Mode-`r` coordinate of `virCenter` in `virBasis.repr` is `0`. -/
@[simp, grind =]
theorem virBasis_repr_virCenter_some (r : ℤ) : virBasis.repr virCenter (some r) = 0 := by
  rw [← virBasis_none, Basis.repr_self, Finsupp.single_eq_of_ne (by simp)]

/-- Mode-`r` coordinate of `virGen m` in `virBasis.repr` is `δ_{m,r}`. -/
@[simp, grind =]
theorem virBasis_repr_virGen_some (m r : ℤ) :
    virBasis.repr (virGen m) (some r) = if m = r then 1 else 0 := by
  rw [← virBasis_some m, Basis.repr_self, Finsupp.single_apply]
  simp

/-- Projecting `virCenter` onto the central coordinate gives `1`. -/
theorem virBasis_coord_center_virCenter : virBasis.coord none virCenter = 1 := by
  simp

/-- Projecting `virGen m` onto the central coordinate gives `0`. -/
theorem virBasis_coord_center_virGen (m : ℤ) : virBasis.coord none (virGen m) = 0 := by
  simp

/-- Projecting `virCenter` onto the mode-`r` coordinate gives `0`. -/
theorem virBasis_coord_gen_virCenter (r : ℤ) : virBasis.coord (some r) virCenter = 0 := by
  simp

/-- Projecting `virGen m` onto the mode-`r` coordinate gives `δ_{r,m}`. -/
theorem virBasis_coord_gen_virGen (r m : ℤ) :
    virBasis.coord (some r) (virGen m) = if r = m then 1 else 0 := by
  simp only [Basis.coord_apply, virBasis_repr_virGen_some]
  congr 1; exact propext eq_comm

/-- Projecting `virGen r` onto the mode-`r` coordinate gives `1`. -/
theorem virBasis_coord_gen_virGen_self (r : ℤ) :
    virBasis.coord (some r) (virGen r) = 1 := by
  simp

/-- Projecting `virGen m` onto the mode-`r` coordinate gives `0` when `r ≠ m`. -/
theorem virBasis_coord_gen_virGen_ne {r m : ℤ} (h : r ≠ m) :
    virBasis.coord (some r) (virGen m) = 0 := by
  simp [h.symm]

/-- Extensionality on `virasoroSubalgebra` via `virBasis` coordinates. -/
theorem virasoro_ext_coord {x y : virasoroSubalgebra}
    (hc : virBasis.coord none x = virBasis.coord none y)
    (hg : ∀ r : ℤ, virBasis.coord (some r) x = virBasis.coord (some r) y) : x = y := by
  apply virBasis.ext_elem
  intro i
  rcases i with _ | r
  · simpa [Basis.coord_apply] using hc
  · simpa [Basis.coord_apply] using hg r

/-- Two `virHomogOp` operators of degree `k` agree iff their defining parameters agree
(with `ν₁ = ν₂` only constrained when `k = 0`). -/
theorem virHomogOp_inj {k : ℤ} {f₁ f₂ : ℤ → ℂ} {θ₁ θ₂ μ₁ μ₂ ν₁ ν₂ : ℂ} :
    virHomogOp k f₁ θ₁ μ₁ ν₁ = virHomogOp k f₂ θ₂ μ₂ ν₂ ↔
      f₁ = f₂ ∧ θ₁ = θ₂ ∧ μ₁ = μ₂ ∧ (k = 0 → ν₁ = ν₂) := by
  constructor
  · intro h
    refine ⟨funext fun r ↦ ?_, ?_, ?_, fun hk ↦ ?_⟩
    · have heq := congrArg (virBasis.coord (some r))
        (LinearMap.congr_fun h (virGen (r - k)))
      rw [virHomogOp_apply_gen, virHomogOp_apply_gen, sub_add_cancel] at heq
      by_cases hr : r = 0
      · subst hr; simpa using heq
      · simpa [hr] using heq
    · have heq := congrArg (virBasis.coord none) (LinearMap.congr_fun h (virGen (-k)))
      rw [virHomogOp_apply_gen, virHomogOp_apply_gen, neg_add_cancel] at heq
      simpa using heq
    · have heq := congrArg (virBasis.coord (some k)) (LinearMap.congr_fun h virCenter)
      rw [virHomogOp_apply_center, virHomogOp_apply_center] at heq
      by_cases hk : k = 0
      · subst hk; simpa using heq
      · simpa [hk] using heq
    · subst hk
      have heq := congrArg (virBasis.coord none) (LinearMap.congr_fun h virCenter)
      rw [virHomogOp_apply_center, virHomogOp_apply_center] at heq
      simpa using heq
  · rintro ⟨rfl, rfl, rfl, hν⟩
    apply virBasis.ext
    intro i
    rcases i with _ | m
    · rw [virBasis_none, virHomogOp_apply_center, virHomogOp_apply_center]
      by_cases hk : k = 0
      · simp [hk, hν hk]
      · simp [hk]
    · rw [virBasis_some, virHomogOp_apply_gen, virHomogOp_apply_gen]

/-- For `k ≠ 0`, `virHomogOp k f θ μ ν` is independent of `ν`. -/
theorem virHomogOp_eq_zero_nu {k : ℤ} (hk : k ≠ 0) (f : ℤ → ℂ) (θ μ ν : ℂ) :
    virHomogOp k f θ μ ν = virHomogOp k f θ μ 0 :=
  virHomogOp_inj.mpr ⟨rfl, rfl, rfl, fun hk0 ↦ absurd hk0 hk⟩

private lemma antiRB_pair_swap {R : virasoroSubalgebra →ₗ[ℂ] virasoroSubalgebra}
    {x y : virasoroSubalgebra}
    (h : ⁅R x, R y⁆ = -R (⁅R x, y⁆ + ⁅x, R y⁆)) :
    ⁅R y, R x⁆ = -R (⁅R y, x⁆ + ⁅y, R x⁆) := by
  rw [← lie_skew (R y) (R x), h, ← lie_skew (R y) x, ← lie_skew y (R x), ← neg_add, map_neg,
    add_comm]

end BasisHelpers

/-! ### Homogeneous anti-Rota-Baxter operators of degree `k = 0` -/

section DegreeZero

/-- Degree-`0` homogeneous operator family `R_0^{α,θ,μ,ν}` sending `L_m ↦ δ_{m,0}(α L_0 + θ C)`
and `C ↦ μ L_0 + ν C`. -/
noncomputable def virOpDegZero (α θ μ ν : ℂ) :
    virasoroSubalgebra →ₗ[ℂ] virasoroSubalgebra :=
  virHomogOp 0 (fun m ↦ if m = 0 then α else 0) θ μ ν

/-- Evaluation of `virOpDegZero α θ μ ν` on `virGen m`. -/
@[simp, grind =]
theorem virOpDegZero_apply_gen (α θ μ ν : ℂ) (m : ℤ) :
    virOpDegZero α θ μ ν (virGen m) = if m = 0 then α • virGen 0 + θ • virCenter else 0 := by
  rw [virOpDegZero, virHomogOp_apply_gen]
  by_cases hm : m = 0
  · subst hm; simp
  · simp [hm]

/-- Evaluation of `virOpDegZero α θ μ ν` on `virCenter`. -/
@[simp, grind =]
theorem virOpDegZero_apply_center (α θ μ ν : ℂ) :
    virOpDegZero α θ μ ν virCenter = μ • virGen 0 + ν • virCenter := by
  rw [virOpDegZero, virHomogOp_apply_center]
  simp

/-- Definitional characterization of `virOpDegZero`. -/
theorem virOpDegZero_def (α θ μ ν : ℂ) :
    virOpDegZero α θ μ ν = virHomogOp 0 (fun m ↦ if m = 0 then α else 0) θ μ ν :=
  virBasis.ext fun i ↦ by
    rcases i with _ | m
    · rw [virBasis_none, virOpDegZero_apply_center, virHomogOp_apply_center]; simp
    · rw [virBasis_some, virOpDegZero_apply_gen, virHomogOp_apply_gen]
      by_cases hm : m = 0 <;> simp [hm]

/-- Every `virOpDegZero α θ μ ν` is homogeneous of degree `0`. -/
theorem isHomogeneousVirasoroOp_virOpDegZero (α θ μ ν : ℂ) :
    IsHomogeneousVirasoroOp 0 (virOpDegZero α θ μ ν) := by
  rw [virOpDegZero_def]; exact isHomogeneousVirasoroOp_virHomogOp 0 _ θ μ ν

/-- Every `virOpDegZero α θ μ ν` is an anti-Rota-Baxter operator on `virasoroSubalgebra`. -/
theorem isAntiRotaBaxterOp_virOpDegZero (α θ μ ν : ℂ) :
    IsAntiRotaBaxterOp (virOpDegZero α θ μ ν) := by
  refine isAntiRotaBaxterOp_of_basis virBasis (virOpDegZero α θ μ ν) fun i j ↦ ?_
  rcases i with _ | m <;> rcases j with _ | n
  · simp [virOpDegZero_apply_center, smul_lie, lie_smul]
  · rw [virBasis_none, virBasis_some]
    by_cases hn : n = 0
    · subst hn
      simp [virOpDegZero_apply_center, virOpDegZero_apply_gen, smul_lie, lie_smul]
    · simp [virOpDegZero_apply_center, virOpDegZero_apply_gen, hn, smul_lie]
  · rw [virBasis_some, virBasis_none]
    by_cases hm : m = 0
    · subst hm
      simp [virOpDegZero_apply_center, virOpDegZero_apply_gen, smul_lie, lie_smul]
    · simp [virOpDegZero_apply_center, virOpDegZero_apply_gen, hm, lie_smul]
  · rw [virBasis_some, virBasis_some]
    by_cases hm : m = 0 <;> by_cases hn : n = 0
    · subst hm hn
      simp [virOpDegZero_apply_gen, smul_lie, lie_smul]
    · subst hm
      simp [virOpDegZero_apply_gen, hn, smul_lie]
    · subst hn
      simp [virOpDegZero_apply_gen, hm, lie_smul]
    · simp [virOpDegZero_apply_gen, hm, hn]

private lemma virHomogOp_degZero_center_eq (f : ℤ → ℂ) (θ μ ν : ℂ)
    (hRB : IsAntiRotaBaxterOp (virHomogOp 0 f θ μ ν)) (m : ℤ) :
    2 * (m : ℂ) * μ * f m = 0 := by
  have h := hRB.map_lie (virGen m) virCenter
  have hlhs :
      ⁅virHomogOp 0 f θ μ ν (virGen m), virHomogOp 0 f θ μ ν virCenter⁆ =
        (f m * μ * (m : ℂ)) • virGen m := by
    rw [virHomogOp_apply_gen, virHomogOp_apply_center]
    simp only [add_zero, ↓reduceIte, add_lie, lie_add, smul_lie, lie_smul,
      lie_virCenter_right, smul_zero, lie_virGen_virGen, sub_zero]
    by_cases hm : m = 0
    · subst hm; simp
    · simp [hm, smul_smul]; congr 1; ring
  have hrhs :
      -(virHomogOp 0 f θ μ ν)
        (⁅virHomogOp 0 f θ μ ν (virGen m), virCenter⁆ +
          ⁅virGen m, virHomogOp 0 f θ μ ν virCenter⁆) =
        -(μ * (m : ℂ) * f m) • virGen m := by
    rw [virHomogOp_apply_center]
    simp only [add_zero, ↓reduceIte, lie_virCenter_right, zero_add, lie_add, lie_smul,
      smul_zero, lie_virGen_virGen, sub_zero]
    by_cases hm : m = 0
    · subst hm; simp
    · simp only [hm, ↓reduceIte, add_zero, map_smul, virHomogOp_apply_gen, smul_smul, ← neg_smul]
  rw [hlhs, hrhs] at h
  have hc := congrArg (virBasis.coord (some m)) h
  simp only [map_smul, Basis.coord_apply, virBasis_repr_virGen_some, ↓reduceIte,
    smul_eq_mul, mul_one] at hc
  linear_combination hc

private lemma virHomogOp_degZero_wittEq (f : ℤ → ℂ) (θ ν : ℂ)
    (hRB : IsAntiRotaBaxterOp (virHomogOp 0 f θ 0 ν)) :
    wittAntiRBFunctionalEq 0 f := by
  rw [wittAntiRBFunctionalEq_zero_iff]
  intro m n
  have h := hRB.map_lie (virGen m) (virGen n)
  have hlhs :
      ⁅virHomogOp 0 f θ 0 ν (virGen m), virHomogOp 0 f θ 0 ν (virGen n)⁆ =
        (f m * f n) • ⁅virGen m, virGen n⁆ := by
    rw [virHomogOp_apply_gen, virHomogOp_apply_gen]
    by_cases hm : m = 0 <;> by_cases hn : n = 0
    · simp [hm, hn]
    · simp only [hm, hn, ↓reduceIte, zero_add, add_zero, add_lie, smul_lie, lie_smul,
        lie_virCenter_left, smul_zero, lie_virGen_virGen, smul_smul]
      congr 1; ring
    · simp only [hm, hn, ↓reduceIte, add_zero, lie_add, smul_lie, lie_smul,
        lie_virCenter_right, smul_zero, lie_virGen_virGen, smul_smul]
      congr 1; ring
    · simp only [hm, hn, ↓reduceIte, add_zero, smul_lie, lie_smul,
        lie_virGen_virGen, smul_add, smul_smul]
      congr 1 <;> (congr 1; ring)
  have hrhs :
      -(virHomogOp 0 f θ 0 ν)
        (⁅virHomogOp 0 f θ 0 ν (virGen m), virGen n⁆ +
          ⁅virGen m, virHomogOp 0 f θ 0 ν (virGen n)⁆) =
        -((f m + f n) • (virHomogOp 0 f θ 0 ν) ⁅virGen m, virGen n⁆) := by
    have hinner :
        ⁅virHomogOp 0 f θ 0 ν (virGen m), virGen n⁆ +
          ⁅virGen m, virHomogOp 0 f θ 0 ν (virGen n)⁆ =
          (f m + f n) • ⁅virGen m, virGen n⁆ := by
      rw [virHomogOp_apply_gen, virHomogOp_apply_gen]
      by_cases hm : m = 0 <;> by_cases hn : n = 0 <;>
        simp only [hm, hn, ↓reduceIte, add_zero, add_lie, lie_add, smul_lie, lie_smul,
          lie_virCenter_left, lie_virCenter_right, smul_zero, ← add_smul]
    rw [hinner, map_smul]
  rw [hlhs, hrhs] at h
  have hc := congrArg (virBasis.coord (some (m + n))) h
  rw [lie_virGen_virGen] at hc
  by_cases hmn : m + n = 0
  · simp only [hmn, ↓reduceIte, map_neg, map_add, map_smul, virHomogOp_apply_gen,
      virHomogOp_apply_center, zero_smul, zero_add, add_zero, Basis.coord_apply,
      virBasis_repr_virGen_some, virBasis_repr_virCenter_some, smul_eq_mul, mul_one,
      mul_zero] at hc
    rw [hmn]
    push_cast at hc ⊢
    linear_combination hc
  · simp only [hmn, ↓reduceIte, add_zero, map_neg, map_smul, virHomogOp_apply_gen,
      Basis.coord_apply, virBasis_repr_virGen_some, smul_eq_mul, mul_one] at hc
    push_cast at hc ⊢
    linear_combination hc

/-- A linear operator of degree `0` on `virasoroSubalgebra` is a homogeneous anti-Rota-Baxter
operator iff it has the form `virOpDegZero α θ μ ν`. -/
theorem virasoro_thm3_3 (R : virasoroSubalgebra →ₗ[ℂ] virasoroSubalgebra) :
    IsHomogeneousVirasoroOp 0 R ∧ IsAntiRotaBaxterOp R ↔
      ∃ α θ μ ν : ℂ, R = virOpDegZero α θ μ ν := by
  constructor
  · rintro ⟨hHom, hRB⟩
    obtain ⟨f, θ, μ, ν, rfl⟩ := exists_eq_virHomogOp_of_isHomogeneousVirasoroOp hHom
    refine ⟨f 0, θ, μ, ν, ?_⟩
    rw [virOpDegZero_def, virHomogOp_inj]
    refine ⟨funext fun m ↦ ?_, rfl, rfl, fun _ ↦ rfl⟩
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm0)]
      by_cases hμ : μ = 0
      · subst hμ
        have hw := virHomogOp_degZero_wittEq f θ ν hRB
        have hfp := witt_prop1 hw m
        simpa [hm0] using hfp
      · have hcm := virHomogOp_degZero_center_eq f θ μ ν hRB m
        have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm0
        have h2mμ : 2 * (m : ℂ) * μ ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) hmC) hμ
        exact (mul_eq_zero.mp hcm).resolve_left h2mμ
  · rintro ⟨α, θ, μ, ν, rfl⟩
    exact ⟨isHomogeneousVirasoroOp_virOpDegZero α θ μ ν,
      isAntiRotaBaxterOp_virOpDegZero α θ μ ν⟩

end DegreeZero

/-! ### Functional equations for nonzero degree `k ≠ 0` -/

section NonzeroFunctionalEq

/-- Scalar functional-equation system characterizing `IsAntiRotaBaxterOp (virHomogOp k f θ μ 0)`
when `k ≠ 0`. -/
def virAntiRBFunctionalEq (k : ℤ) (f : ℤ → ℂ) (θ μ : ℂ) : Prop :=
  (∀ m n : ℤ, m + n ≠ k →
    f m * f n * (n - m : ℂ) =
      f (m + n) * (f m * (m - n + k : ℂ) + f n * (m - n - k : ℂ))) ∧
  (∀ m n : ℤ, m + n = k →
    f m * f n * (m - n : ℂ) +
      f k * (f m * (2 * m : ℂ) - f n * (2 * n : ℂ)) +
      μ * (f m * (((m : ℂ) ^ 3 - m) / 12) - f n * (((n : ℂ) ^ 3 - n) / 12)) = 0) ∧
  (∀ p : ℤ,
    (((p : ℂ) ^ 3 - p) / 12) * f p * f (-p) +
      θ * (f p * (2 * p + k : ℂ) + f (-p) * (2 * p - k : ℂ)) = 0) ∧
  (∀ r : ℤ,
    μ * (((r : ℂ) - k) * f r + ((r : ℂ) - 2 * k) * f (r + k) -
      (if r = 0 then μ * (((k : ℂ) ^ 3 - k) / 12) else 0)) = 0) ∧
  μ * (f (-k) * (((k : ℂ) ^ 2 - 1) / 12) + 3 * θ) = 0

/-- Definitional characterization of `virAntiRBFunctionalEq`. -/
theorem virAntiRBFunctionalEq_def (k : ℤ) (f : ℤ → ℂ) (θ μ : ℂ) :
    virAntiRBFunctionalEq k f θ μ ↔
      (∀ m n : ℤ, m + n ≠ k →
        f m * f n * (n - m : ℂ) =
          f (m + n) * (f m * (m - n + k : ℂ) + f n * (m - n - k : ℂ))) ∧
      (∀ m n : ℤ, m + n = k →
        f m * f n * (m - n : ℂ) +
          f k * (f m * (2 * m : ℂ) - f n * (2 * n : ℂ)) +
          μ * (f m * (((m : ℂ) ^ 3 - m) / 12) - f n * (((n : ℂ) ^ 3 - n) / 12)) = 0) ∧
      (∀ p : ℤ,
        (((p : ℂ) ^ 3 - p) / 12) * f p * f (-p) +
          θ * (f p * (2 * p + k : ℂ) + f (-p) * (2 * p - k : ℂ)) = 0) ∧
      (∀ r : ℤ,
        μ * (((r : ℂ) - k) * f r + ((r : ℂ) - 2 * k) * f (r + k) -
          (if r = 0 then μ * (((k : ℂ) ^ 3 - k) / 12) else 0)) = 0) ∧
      μ * (f (-k) * (((k : ℂ) ^ 2 - 1) / 12) + 3 * θ) = 0 :=
  Iff.rfl

private lemma virHomogOp_gen_gen_lhs {k : ℤ} (f : ℤ → ℂ) (θ μ ν : ℂ) (p q : ℤ) :
    ⁅virHomogOp k f θ μ ν (virGen (p - k)), virHomogOp k f θ μ ν (virGen (q - k))⁆ =
      (f p * f q * ((p : ℂ) - q)) • virGen (p + q) +
        (if p + q = 0 then
          (f p * f q * (((p : ℂ) ^ 3 - p) / 12)) • virCenter
        else 0) := by
  rw [virHomogOp_apply_gen, virHomogOp_apply_gen, sub_add_cancel, sub_add_cancel]
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_virGen_virGen]
  have hc1 : ⁅if p = 0 then θ • virCenter else 0, virGen q⁆ = 0 := by
    by_cases hp0 : p = 0 <;> simp [hp0, smul_lie]
  have hc2 : ⁅virGen p, if q = 0 then θ • virCenter else 0⁆ = 0 := by
    by_cases hq0 : q = 0 <;> simp [hq0, lie_smul]
  have hc3 : ⁅if p = 0 then θ • virCenter else 0, if q = 0 then θ • virCenter else 0⁆ = 0 := by
    by_cases hp0 : p = 0 <;> by_cases hq0 : q = 0 <;> simp [hp0, hq0]
  rw [hc1, hc2, hc3, add_zero, add_zero, smul_zero, add_zero]
  by_cases hpq : p + q = 0
  · simp only [hpq, ↓reduceIte, Int.cast_sub, Int.cast_pow, smul_add, smul_smul]
    congr 1 <;> (congr 1; ring)
  · simp only [hpq, ↓reduceIte, add_zero, Int.cast_sub, smul_smul]
    congr 1; ring

private lemma virHomogOp_gen_gen_rhs {k : ℤ} (hk : k ≠ 0) (f : ℤ → ℂ) (θ μ ν : ℂ)
    (p q : ℤ) :
    -(virHomogOp k f θ μ ν)
        (⁅virHomogOp k f θ μ ν (virGen (p - k)), virGen (q - k)⁆ +
          ⁅virGen (p - k), virHomogOp k f θ μ ν (virGen (q - k))⁆) =
      -((f (p + q) * (f p * ((p : ℂ) - q + k) + f q * ((p : ℂ) - q - k))) • virGen (p + q) +
        (if p + q = 0 then
          (θ * (f p * ((p : ℂ) - q + k) + f q * ((p : ℂ) - q - k))) • virCenter
        else 0) +
        (if p + q = k then
          (μ * (f p * (((p : ℂ) ^ 3 - p) / 12) - f q * (((q : ℂ) ^ 3 - q) / 12))) • virGen k
        else 0)) := by
  rw [virHomogOp_apply_gen, virHomogOp_apply_gen, sub_add_cancel, sub_add_cancel]
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_virGen_virGen]
  have hc1 : ⁅if p = 0 then θ • virCenter else 0, virGen (q - k)⁆ = 0 := by
    by_cases hp0 : p = 0 <;> simp [hp0, smul_lie, lie_virCenter_left]
  have hc2 : ⁅virGen (p - k), if q = 0 then θ • virCenter else 0⁆ = 0 := by
    by_cases hq0 : q = 0 <;> simp [hq0, lie_smul, lie_virCenter_right]
  have h1 : p + (q - k) = p + q - k := by ring
  have h2 : (p - k) + q = p + q - k := by ring
  have hadd : (p + q - k) + k = p + q := by ring
  have hne : ¬ (p + q = 0 ∧ p + q = k) := fun ⟨h0, hk0⟩ ↦ hk (h0.symm.trans hk0).symm
  rw [hc1, hc2, add_zero, add_zero, h1, h2]
  by_cases hpq0 : p + q = 0 <;> by_cases hpqk : p + q = k
  · exact (hne ⟨hpq0, hpqk⟩).elim
  · have hpk' : p + q - k ≠ 0 := by omega
    simp only [hpk', hpqk, ↓reduceIte, add_zero, smul_smul]
    rw [← add_smul, map_smul, virHomogOp_apply_gen, hadd]
    simp only [hpq0, ↓reduceIte, smul_add, smul_smul, neg_inj]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  · have hpk' : p + q - k = 0 := by omega
    have ha : p - k = -q := by omega
    have hpqC : (p : ℂ) + q = k := by exact_mod_cast hpqk
    have hpC : (p : ℂ) = k - q := by linear_combination hpqC
    simp only [hpk', ↓reduceIte, map_add, map_smul, virHomogOp_apply_gen,
      virHomogOp_apply_center, hk, hpq0, zero_add, add_zero,
      smul_add, smul_smul, ha, neg_inj]
    rw [hpqk]
    simp only [↓reduceIte, ← add_smul]
    congr 1
    push_cast
    rw [hpC]
    ring
  · have hpk' : p + q - k ≠ 0 := by omega
    simp only [hpk', hpq0, hpqk, ↓reduceIte, add_zero, smul_smul]
    rw [← add_smul, map_smul, virHomogOp_apply_gen, hadd]
    simp only [hpq0, ↓reduceIte, add_zero, smul_smul, neg_inj]
    congr 1; push_cast; ring

private lemma virHomogOp_gen_center_lhs {k : ℤ} (hk : k ≠ 0) (f : ℤ → ℂ) (θ μ ν : ℂ) (r : ℤ) :
    ⁅virHomogOp k f θ μ ν (virGen (r - k)), virHomogOp k f θ μ ν virCenter⁆ =
      (f r * μ * ((r : ℂ) - k)) • virGen (r + k) +
        (if r + k = 0 then
          (f r * μ * (((r : ℂ) ^ 3 - r) / 12)) • virCenter
        else 0) := by
  rw [virHomogOp_apply_gen, virHomogOp_apply_center, sub_add_cancel]
  simp only [hk, ↓reduceIte, add_zero, add_lie, smul_lie, lie_smul, lie_virGen_virGen]
  by_cases hr0 : r = 0 <;> by_cases hrk : r + k = 0
  · exact absurd (by omega : k = 0) hk
  · subst hr0
    simp only [hrk, ↓reduceIte, add_zero, smul_lie, lie_virCenter_left,
      smul_zero, smul_smul]
    congr 1; push_cast; ring
  · simp only [hr0, hrk, ↓reduceIte, zero_lie, add_zero,
      Int.cast_sub, Int.cast_pow, smul_add, smul_smul]
    congr 1 <;> (congr 1; ring)
  · simp only [hr0, hrk, ↓reduceIte, add_zero, zero_lie,
      Int.cast_sub, smul_smul]
    congr 1; ring

private lemma virHomogOp_gen_center_rhs {k : ℤ} (hk : k ≠ 0) (f : ℤ → ℂ) (θ μ ν : ℂ) (r : ℤ) :
    -(virHomogOp k f θ μ ν)
        (⁅virHomogOp k f θ μ ν (virGen (r - k)), virCenter⁆ +
          ⁅virGen (r - k), virHomogOp k f θ μ ν virCenter⁆) =
      -((μ * ((r : ℂ) - 2 * k) * f (r + k) -
          (if r = 0 then μ ^ 2 * (((k : ℂ) ^ 3 - k) / 12) else 0)) • virGen (r + k) +
        (if r + k = 0 then (μ * ((r : ℂ) - 2 * k) * θ) • virCenter else 0)) := by
  rw [virHomogOp_apply_gen, virHomogOp_apply_center, sub_add_cancel]
  simp only [hk, ↓reduceIte, zero_add, add_zero, lie_virCenter_right, lie_smul,
    lie_virGen_virGen, sub_add_cancel]
  by_cases hr0 : r = 0 <;> by_cases hrk : r + k = 0
  · exact absurd (by omega : k = 0) hk
  · subst hr0
    simp only [↓reduceIte, zero_sub, zero_add, map_add, map_smul,
      virHomogOp_apply_gen, virHomogOp_apply_center, hk, smul_add, smul_smul,
      add_zero, neg_inj]
    rw [← add_smul]
    congr 1; push_cast; ring
  · simp only [hr0, hrk, ↓reduceIte, add_zero, map_smul, virHomogOp_apply_gen, smul_add,
      smul_smul, neg_inj]
    congr 1 <;> (congr 1; push_cast; ring)
  · simp only [hr0, hrk, ↓reduceIte, add_zero, sub_zero, map_smul, virHomogOp_apply_gen,
      smul_smul, neg_inj]
    congr 1; push_cast; ring

/-- For `k ≠ 0`, `virHomogOp k f θ μ ν` is an anti-Rota-Baxter operator iff
`virAntiRBFunctionalEq k f θ μ` holds. -/
theorem isAntiRotaBaxterOp_virHomogOp_iff {k : ℤ} (hk : k ≠ 0) (f : ℤ → ℂ) (θ μ ν : ℂ) :
    IsAntiRotaBaxterOp (virHomogOp k f θ μ ν) ↔ virAntiRBFunctionalEq k f θ μ := by
  constructor
  · intro hRB
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro m n hmn
      have h := hRB.map_lie (virGen (m - k)) (virGen (n - k))
      rw [virHomogOp_gen_gen_lhs, virHomogOp_gen_gen_rhs hk] at h
      have hc := congrArg (virBasis.coord (some (m + n))) h
      by_cases hmn0 : m + n = 0
      · simp only [hmn0, Ne.symm hk, ↓reduceIte, add_zero, map_neg, map_add, map_smul,
          Basis.coord_apply, virBasis_repr_virGen_some, virBasis_repr_virCenter_some,
          smul_eq_mul, mul_one, mul_zero] at hc
        rw [hmn0]
        linear_combination -hc
      · simp only [hmn, hmn0, ↓reduceIte, add_zero, map_neg, map_smul,
          Basis.coord_apply, virBasis_repr_virGen_some, smul_eq_mul, mul_one] at hc
        linear_combination -hc
    · intro m n hmn
      have h := hRB.map_lie (virGen (m - k)) (virGen (n - k))
      rw [virHomogOp_gen_gen_lhs, virHomogOp_gen_gen_rhs hk] at h
      have hc := congrArg (virBasis.coord (some k)) h
      simp only [hmn, hk, ↓reduceIte, add_zero, map_neg, map_add, map_smul,
        Basis.coord_apply, virBasis_repr_virGen_some, smul_eq_mul, mul_one] at hc
      have hkC : (k : ℂ) = m + n := by exact_mod_cast hmn.symm
      have heq1 : (m : ℂ) - n + k = 2 * m := by linear_combination hkC
      have heq2 : (m : ℂ) - n - k = -2 * n := by linear_combination -hkC
      rw [heq1, heq2] at hc
      linear_combination hc
    · intro p
      have h := hRB.map_lie (virGen (p - k)) (virGen (-p - k))
      rw [virHomogOp_gen_gen_lhs, virHomogOp_gen_gen_rhs hk] at h
      have hc := congrArg (virBasis.coord none) h
      simp only [add_neg_cancel, Ne.symm hk, ↓reduceIte, map_zero, map_neg, map_add, map_smul,
        Basis.coord_apply, virBasis_repr_virGen_none, virBasis_repr_virCenter_none,
        smul_eq_mul, mul_zero, zero_add, mul_one] at hc
      have h2p : (p : ℂ) - (-p : ℤ) + k = 2 * p + k ∧
          (p : ℂ) - (-p : ℤ) - k = 2 * p - k := by
        push_cast; constructor <;> ring
      rw [h2p.1, h2p.2] at hc
      linear_combination hc
    · intro r
      have h := hRB.map_lie (virGen (r - k)) virCenter
      rw [virHomogOp_gen_center_lhs hk, virHomogOp_gen_center_rhs hk] at h
      have hc := congrArg (virBasis.coord (some (r + k))) h
      by_cases hrk : r + k = 0
      · simp only [hrk, ↓reduceIte, map_neg, map_add, map_smul, Basis.coord_apply,
          virBasis_repr_virGen_some, virBasis_repr_virCenter_some, smul_eq_mul, mul_one,
          mul_zero, add_zero] at hc
        have hr0 : r ≠ 0 := by omega
        simp only [hr0, ↓reduceIte] at hc ⊢
        rw [hrk]
        linear_combination hc
      · simp only [hrk, ↓reduceIte, add_zero, map_neg, map_smul, Basis.coord_apply,
          virBasis_repr_virGen_some, smul_eq_mul, mul_one] at hc
        by_cases hr0 : r = 0
        · simp only [hr0, ↓reduceIte] at hc ⊢
          linear_combination hc
        · simp only [hr0, ↓reduceIte, sub_zero] at hc ⊢
          linear_combination hc
    · have h := hRB.map_lie (virGen (-k - k)) virCenter
      rw [virHomogOp_gen_center_lhs hk, virHomogOp_gen_center_rhs hk] at h
      have hc := congrArg (virBasis.coord none) h
      simp only [neg_add_cancel, show (-k : ℤ) ≠ 0 by omega, ↓reduceIte, map_neg, map_add,
        map_smul, Basis.coord_apply, virBasis_repr_virGen_none, virBasis_repr_virCenter_none,
        smul_eq_mul, mul_zero, zero_add, mul_one] at hc
      have hrel : -(k : ℂ) * (μ * (f (-k) * (((k : ℂ) ^ 2 - 1) / 12) + 3 * θ)) = 0 := by
        push_cast at hc ⊢
        linear_combination hc
      have hkC : -(k : ℂ) ≠ 0 := neg_ne_zero.mpr (Int.cast_ne_zero.mpr hk)
      exact (mul_eq_zero.mp hrel).resolve_left hkC
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine isAntiRotaBaxterOp_of_basis virBasis (virHomogOp k f θ μ ν) fun i j ↦ ?_
    have hgen_center : ∀ c : ℤ,
        ⁅virHomogOp k f θ μ ν (virGen c), virHomogOp k f θ μ ν virCenter⁆ =
          -(virHomogOp k f θ μ ν)
            (⁅virHomogOp k f θ μ ν (virGen c), virCenter⁆ +
              ⁅virGen c, virHomogOp k f θ μ ν virCenter⁆) := by
      intro c
      rw [show c = (c + k) - k by ring,
        virHomogOp_gen_center_lhs hk, virHomogOp_gen_center_rhs hk]
      generalize hr : c + k = r
      clear hr
      apply virasoro_ext_coord
      · by_cases hrk : r + k = 0
        · have hr : r = -k := by omega
          simp only [hr, neg_add_cancel, show (-k : ℤ) ≠ 0 by omega, ↓reduceIte,
            map_neg, map_add, map_smul, Basis.coord_apply, virBasis_repr_virGen_none,
            virBasis_repr_virCenter_none, smul_eq_mul, mul_zero, zero_add, mul_one]
          push_cast
          linear_combination -(k : ℂ) * h5
        · simp [hrk]
      · intro t
        by_cases ht : t = r + k
        · rw [ht]
          by_cases hrk : r + k = 0
          · have hr0 : r ≠ 0 := by omega
            simp only [hrk, hr0, ↓reduceIte, sub_zero, map_neg, map_add, map_smul,
              Basis.coord_apply, virBasis_repr_virGen_some, virBasis_repr_virCenter_some,
              smul_eq_mul, mul_one, mul_zero, add_zero]
            have h4r := h4 r
            simp only [hr0, hrk, ↓reduceIte, sub_zero] at h4r
            linear_combination h4r
          · simp only [hrk, ↓reduceIte, add_zero, map_neg, map_smul, Basis.coord_apply,
              virBasis_repr_virGen_some, smul_eq_mul, mul_one]
            by_cases hr0 : r = 0
            · have h4r := h4 r
              simp only [hr0, ↓reduceIte] at h4r ⊢
              linear_combination h4r
            · have h4r := h4 r
              simp only [hr0, ↓reduceIte, sub_zero] at h4r ⊢
              linear_combination h4r
        · by_cases hrk : r + k = 0
          · rw [hrk] at ht ⊢
            simp [Ne.symm ht]
          · simp [hrk, Ne.symm ht]
    rcases i with _ | a <;> rcases j with _ | b
    · rw [virBasis_none, virHomogOp_apply_center]
      simp [hk, smul_lie, lie_smul]
    · rw [virBasis_none, virBasis_some]
      exact antiRB_pair_swap (hgen_center b)
    · rw [virBasis_some, virBasis_none]
      exact hgen_center a
    · rw [virBasis_some, virBasis_some]
      rw [show a = (a + k) - k by ring, show b = (b + k) - k by ring,
        virHomogOp_gen_gen_lhs, virHomogOp_gen_gen_rhs hk]
      generalize hp : a + k = p, hq : b + k = q
      clear hp hq
      apply virasoro_ext_coord
      · by_cases hpq : p + q = 0
        · have hq' : q = -p := by omega
          simp only [hpq, Ne.symm hk, ↓reduceIte, add_zero, map_neg, map_add, map_smul,
            Basis.coord_apply, virBasis_repr_virGen_none, virBasis_repr_virCenter_none,
            smul_eq_mul, mul_zero, zero_add, mul_one]
          rw [hq']
          have hp3 := h3 p
          push_cast at hp3 ⊢
          linear_combination hp3
        · by_cases hpqk : p + q = k <;> simp [hpq, hpqk, hk]
      · intro t
        by_cases hpqk : p + q = k
        · by_cases htk : t = k
          · rw [htk]
            simp only [hpqk, hk, ↓reduceIte, add_zero, map_neg, map_add, map_smul,
              Basis.coord_apply, virBasis_repr_virGen_some, smul_eq_mul, mul_one]
            have hh2 := h2 p q hpqk
            have hkC : (k : ℂ) = p + q := by exact_mod_cast hpqk.symm
            have heq1 : (p : ℂ) - q + k = 2 * p := by linear_combination hkC
            have heq2 : (p : ℂ) - q - k = -2 * q := by linear_combination -hkC
            rw [heq1, heq2]
            linear_combination hh2
          · simp [hpqk, hk, Ne.symm htk]
        · by_cases htpq : t = p + q
          · rw [htpq]
            by_cases hpq0 : p + q = 0
            · simp only [hpq0, Ne.symm hk, ↓reduceIte, add_zero, map_neg, map_add, map_smul,
                Basis.coord_apply, virBasis_repr_virGen_some, virBasis_repr_virCenter_some,
                smul_eq_mul, mul_one, mul_zero]
              have hh1 := h1 p q hpqk
              rw [hpq0] at hh1
              linear_combination -hh1
            · simp only [hpqk, hpq0, ↓reduceIte, add_zero, map_neg, map_smul,
                Basis.coord_apply, virBasis_repr_virGen_some, smul_eq_mul, mul_one]
              linear_combination -(h1 p q hpqk)
          · by_cases hpq0 : p + q = 0
            · rw [hpq0] at htpq ⊢
              simp [Ne.symm hk, Ne.symm htpq]
            · simp [hpqk, hpq0, Ne.symm htpq]

private lemma virAntiRBFunctionalEq_of_wittEq (k : ℤ) (f : ℤ → ℂ) (θ : ℂ)
    (hw : wittAntiRBFunctionalEq k f)
    (hc : ∀ p : ℤ,
      (((p : ℂ) ^ 3 - p) / 12) * f p * f (-p) +
        θ * (f p * (2 * p + k : ℂ) + f (-p) * (2 * p - k : ℂ)) = 0) :
    virAntiRBFunctionalEq k f θ 0 := by
  have hw' := wittAntiRBFunctionalEq_iff.mp hw
  refine ⟨fun m n _ ↦ hw' m n, fun m n hmn ↦ ?_, hc, fun _ ↦ by simp, by simp⟩
  have hmn' := hw' m n
  have hkC : (k : ℂ) = m + n := by exact_mod_cast hmn.symm
  have heq1 : (m : ℂ) - n + k = 2 * m := by linear_combination hkC
  have heq2 : (m : ℂ) - n - k = -2 * n := by linear_combination -hkC
  rw [heq1, heq2, hmn] at hmn'
  linear_combination -hmn'

end NonzeroFunctionalEq

/-! ### Degree-`k` operator families and Erratum 2 counterexamples -/

section FamiliesAndErratum

/-- Type I homogeneous degree-`k` operator `R_k^θ`: `L_m ↦ θ δ_{m+k,0} C`, `C ↦ 0`. -/
noncomputable def virOpTypeI (k : ℤ) (θ : ℂ) :
    virasoroSubalgebra →ₗ[ℂ] virasoroSubalgebra :=
  virHomogOp k (fun _ ↦ 0) θ 0 0

/-- Evaluation of `virOpTypeI k θ` on `virGen m`. -/
@[simp, grind =]
theorem virOpTypeI_apply_gen (k : ℤ) (θ : ℂ) (m : ℤ) :
    virOpTypeI k θ (virGen m) = if m + k = 0 then θ • virCenter else 0 := by
  rw [virOpTypeI, virHomogOp_apply_gen]
  simp

/-- Evaluation of `virOpTypeI k θ` on `virCenter`. -/
@[simp, grind =]
theorem virOpTypeI_apply_center (k : ℤ) (θ : ℂ) :
    virOpTypeI k θ virCenter = 0 := by
  rw [virOpTypeI, virHomogOp_apply_center]
  simp

/-- Definitional characterization of `virOpTypeI`. -/
theorem virOpTypeI_def (k : ℤ) (θ : ℂ) :
    virOpTypeI k θ = virHomogOp k (fun _ ↦ 0) θ 0 0 :=
  virBasis.ext fun i ↦ by
    rcases i with _ | m
    · rw [virBasis_none, virOpTypeI_apply_center, virHomogOp_apply_center]; simp
    · rw [virBasis_some, virOpTypeI_apply_gen, virHomogOp_apply_gen]; simp

/-- Every `virOpTypeI k θ` is homogeneous of degree `k`. -/
theorem isHomogeneousVirasoroOp_virOpTypeI (k : ℤ) (θ : ℂ) :
    IsHomogeneousVirasoroOp k (virOpTypeI k θ) := by
  rw [virOpTypeI_def]; exact isHomogeneousVirasoroOp_virHomogOp k _ θ 0 0

/-- Every `virOpTypeI k θ` is an anti-Rota-Baxter operator on `virasoroSubalgebra`. -/
theorem isAntiRotaBaxterOp_virOpTypeI (k : ℤ) (θ : ℂ) :
    IsAntiRotaBaxterOp (virOpTypeI k θ) := by
  by_cases hk : k = 0
  · subst hk
    have h : virOpTypeI 0 θ = virOpDegZero 0 θ 0 0 := by
      rw [virOpTypeI_def, virOpDegZero_def, virHomogOp_inj]
      exact ⟨funext fun m ↦ by split_ifs <;> rfl, rfl, rfl, fun _ ↦ rfl⟩
    rw [h]; exact isAntiRotaBaxterOp_virOpDegZero 0 θ 0 0
  · rw [virOpTypeI_def, isAntiRotaBaxterOp_virHomogOp_iff hk]
    refine ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ ↦ by simp,
      fun _ ↦ by simp, by simp⟩

/-- Type II homogeneous degree-`k` operator `R_k^α`: `L_m ↦ α δ_{m+2k,0} L_{m+k}`, `C ↦ 0`. -/
noncomputable def virOpTypeII (k : ℤ) (α : ℂ) :
    virasoroSubalgebra →ₗ[ℂ] virasoroSubalgebra :=
  virHomogOp k (fun m ↦ if m = -k then α else 0) 0 0 0

/-- Evaluation of `virOpTypeII k α` on `virGen m`. -/
@[simp, grind =]
theorem virOpTypeII_apply_gen (k : ℤ) (α : ℂ) (m : ℤ) :
    virOpTypeII k α (virGen m) = (if m + 2 * k = 0 then α else 0) • virGen (m + k) := by
  rw [virOpTypeII, virHomogOp_apply_gen]
  simp [show (m + k = -k) ↔ (m + 2 * k = 0) by omega]

/-- Evaluation of `virOpTypeII k α` on `virCenter`. -/
@[simp, grind =]
theorem virOpTypeII_apply_center (k : ℤ) (α : ℂ) :
    virOpTypeII k α virCenter = 0 := by
  rw [virOpTypeII, virHomogOp_apply_center]
  simp

/-- Definitional characterization of `virOpTypeII`. -/
theorem virOpTypeII_def (k : ℤ) (α : ℂ) :
    virOpTypeII k α = virHomogOp k (fun m ↦ if m = -k then α else 0) 0 0 0 :=
  virBasis.ext fun i ↦ by
    rcases i with _ | m
    · rw [virBasis_none, virOpTypeII_apply_center, virHomogOp_apply_center]; simp
    · rw [virBasis_some, virOpTypeII_apply_gen, virHomogOp_apply_gen]
      simp [show (m + k = -k) ↔ (m + 2 * k = 0) by omega]

/-- Every `virOpTypeII k α` is homogeneous of degree `k`. -/
theorem isHomogeneousVirasoroOp_virOpTypeII (k : ℤ) (α : ℂ) :
    IsHomogeneousVirasoroOp k (virOpTypeII k α) := by
  rw [virOpTypeII_def]; exact isHomogeneousVirasoroOp_virHomogOp k _ 0 0 0

/-- Every `virOpTypeII k α` is an anti-Rota-Baxter operator on `virasoroSubalgebra`. -/
theorem isAntiRotaBaxterOp_virOpTypeII (k : ℤ) (α : ℂ) :
    IsAntiRotaBaxterOp (virOpTypeII k α) := by
  by_cases hk : k = 0
  · subst hk
    have h : virOpTypeII 0 α = virOpDegZero α 0 0 0 := by
      rw [virOpTypeII_def, virOpDegZero_def, virHomogOp_inj]
      exact ⟨funext fun m ↦ by simp, rfl, rfl, fun _ ↦ rfl⟩
    rw [h]; exact isAntiRotaBaxterOp_virOpDegZero α 0 0 0
  · rw [virOpTypeII_def, isAntiRotaBaxterOp_virHomogOp_iff hk]
    refine virAntiRBFunctionalEq_of_wittEq k _ 0 (wittAntiRBFunctionalEq_typeI k α) fun p ↦ ?_
    by_cases hp : p = -k
    · simp [hp, show k ≠ -k by omega]
    · simp [hp]

/-- Omitted `𝒥 = {0}` homogeneous degree-`k` family `virOpTypeZero k γ θ`:
`L_m ↦ δ_{m+k,0}(γ L_0 + θ C)`, `C ↦ 0`. -/
noncomputable def virOpTypeZero (k : ℤ) (γ θ : ℂ) :
    virasoroSubalgebra →ₗ[ℂ] virasoroSubalgebra :=
  virHomogOp k (fun m ↦ if m = 0 then γ else 0) θ 0 0

/-- Evaluation of `virOpTypeZero k γ θ` on `virGen m`. -/
@[simp, grind =]
theorem virOpTypeZero_apply_gen (k : ℤ) (γ θ : ℂ) (m : ℤ) :
    virOpTypeZero k γ θ (virGen m) =
      if m + k = 0 then γ • virGen 0 + θ • virCenter else 0 := by
  rw [virOpTypeZero, virHomogOp_apply_gen]
  by_cases hmk : m + k = 0
  · simp [hmk]
  · simp [hmk]

/-- Evaluation of `virOpTypeZero k γ θ` on `virCenter`. -/
@[simp, grind =]
theorem virOpTypeZero_apply_center (k : ℤ) (γ θ : ℂ) :
    virOpTypeZero k γ θ virCenter = 0 := by
  rw [virOpTypeZero, virHomogOp_apply_center]
  simp

/-- Definitional characterization of `virOpTypeZero`. -/
theorem virOpTypeZero_def (k : ℤ) (γ θ : ℂ) :
    virOpTypeZero k γ θ = virHomogOp k (fun m ↦ if m = 0 then γ else 0) θ 0 0 :=
  virBasis.ext fun i ↦ by
    rcases i with _ | m
    · rw [virBasis_none, virOpTypeZero_apply_center, virHomogOp_apply_center]; simp
    · rw [virBasis_some, virOpTypeZero_apply_gen, virHomogOp_apply_gen]
      by_cases hmk : m + k = 0 <;> simp [hmk]

/-- Every `virOpTypeZero k γ θ` is homogeneous of degree `k`. -/
theorem isHomogeneousVirasoroOp_virOpTypeZero (k : ℤ) (γ θ : ℂ) :
    IsHomogeneousVirasoroOp k (virOpTypeZero k γ θ) := by
  rw [virOpTypeZero_def]; exact isHomogeneousVirasoroOp_virHomogOp k _ θ 0 0

/-- Every `virOpTypeZero k γ θ` is an anti-Rota-Baxter operator on `virasoroSubalgebra`. -/
theorem isAntiRotaBaxterOp_virOpTypeZero (k : ℤ) (γ θ : ℂ) :
    IsAntiRotaBaxterOp (virOpTypeZero k γ θ) := by
  by_cases hk : k = 0
  · subst hk
    have h : virOpTypeZero 0 γ θ = virOpDegZero γ θ 0 0 := by
      rw [virOpTypeZero_def, virOpDegZero_def, virHomogOp_inj]
      exact ⟨rfl, rfl, rfl, fun _ ↦ rfl⟩
    rw [h]; exact isAntiRotaBaxterOp_virOpDegZero γ θ 0 0
  · rw [virOpTypeZero_def, isAntiRotaBaxterOp_virHomogOp_iff hk]
    refine virAntiRBFunctionalEq_of_wittEq k _ θ (wittAntiRBFunctionalEq_typeZero k γ) fun p ↦ ?_
    by_cases hp : p = 0
    · subst hp; simp
    · simp [hp]

/-- Type III homogeneous degree-`2k'` operator `R_{2k'}^{'β+ϑ}`:
`L_m ↦ (β δ_{m+2k',0} + 4β δ_{m+3k',0}) L_{m+2k'} + ϑ δ_{m+2k',0} C`, `C ↦ 0`. -/
noncomputable def virOpTypeIII (k' : ℤ) (β ϑ : ℂ) :
    virasoroSubalgebra →ₗ[ℂ] virasoroSubalgebra :=
  virHomogOp (2 * k') (fun m ↦ (if m = 0 then β else 0) + 4 * (if m = -k' then β else 0)) ϑ 0 0

/-- Evaluation of `virOpTypeIII k' β ϑ` on `virGen m`. -/
@[simp, grind =]
theorem virOpTypeIII_apply_gen (k' : ℤ) (β ϑ : ℂ) (m : ℤ) :
    virOpTypeIII k' β ϑ (virGen m) =
      ((if m + 2 * k' = 0 then β else 0) + 4 * (if m + 3 * k' = 0 then β else 0)) •
        virGen (m + 2 * k') +
      (if m + 2 * k' = 0 then ϑ • virCenter else 0) := by
  rw [virOpTypeIII, virHomogOp_apply_gen]
  simp [show (m + 2 * k' = -k') ↔ (m + 3 * k' = 0) by omega]

/-- Evaluation of `virOpTypeIII k' β ϑ` on `virCenter`. -/
@[simp, grind =]
theorem virOpTypeIII_apply_center (k' : ℤ) (β ϑ : ℂ) :
    virOpTypeIII k' β ϑ virCenter = 0 := by
  rw [virOpTypeIII, virHomogOp_apply_center]
  simp

/-- Definitional characterization of `virOpTypeIII`. -/
theorem virOpTypeIII_def (k' : ℤ) (β ϑ : ℂ) :
    virOpTypeIII k' β ϑ =
      virHomogOp (2 * k')
        (fun m ↦ (if m = 0 then β else 0) + 4 * (if m = -k' then β else 0)) ϑ 0 0 :=
  virBasis.ext fun i ↦ by
    rcases i with _ | m
    · rw [virBasis_none, virOpTypeIII_apply_center, virHomogOp_apply_center]; simp
    · rw [virBasis_some, virOpTypeIII_apply_gen, virHomogOp_apply_gen]
      simp [show (m + 2 * k' = -k') ↔ (m + 3 * k' = 0) by omega]

/-- Every `virOpTypeIII k' β ϑ` is homogeneous of degree `2 * k'`. -/
theorem isHomogeneousVirasoroOp_virOpTypeIII (k' : ℤ) (β ϑ : ℂ) :
    IsHomogeneousVirasoroOp (2 * k') (virOpTypeIII k' β ϑ) := by
  rw [virOpTypeIII_def]; exact isHomogeneousVirasoroOp_virHomogOp (2 * k') _ ϑ 0 0

/-- Every `virOpTypeIII k' β ϑ` is an anti-Rota-Baxter operator on `virasoroSubalgebra`. -/
theorem isAntiRotaBaxterOp_virOpTypeIII (k' : ℤ) (β ϑ : ℂ) :
    IsAntiRotaBaxterOp (virOpTypeIII k' β ϑ) := by
  by_cases hk' : k' = 0
  · subst hk'
    have h : virOpTypeIII 0 β ϑ = virOpDegZero (5 * β) ϑ 0 0 := by
      rw [virOpTypeIII_def, virOpDegZero_def, mul_zero, virHomogOp_inj]
      refine ⟨funext fun m ↦ ?_, rfl, rfl, fun _ ↦ rfl⟩
      by_cases hm : m = 0 <;> simp [hm]; ring
    rw [h]; exact isAntiRotaBaxterOp_virOpDegZero (5 * β) ϑ 0 0
  · have hk : 2 * k' ≠ 0 := by omega
    rw [virOpTypeIII_def, isAntiRotaBaxterOp_virHomogOp_iff hk]
    refine virAntiRBFunctionalEq_of_wittEq (2 * k') _ ϑ
      (wittAntiRBFunctionalEq_typeII k' β) fun p ↦ ?_
    by_cases hp0 : p = 0
    · subst hp0; simp
    · by_cases hpk : p = k'
      · simp [hpk, hk', show k' ≠ -k' by omega]
      · by_cases hpnk : p = -k'
        · simp [hpnk, hk', show -k' ≠ 0 by omega, show k' ≠ -k' by omega]
        · simp [hp0, hpnk, show -p ≠ 0 by omega, show -p ≠ -k' by omega]

/-- Repaired Type IV homogeneous degree-`k` operator `virOpTypeIV k μ`:
`L_m ↦ -((k^2 - 1) / 24) μ δ_{m,0} L_{m+k}`, `C ↦ μ L_k`. -/
noncomputable def virOpTypeIV (k : ℤ) (μ : ℂ) :
    virasoroSubalgebra →ₗ[ℂ] virasoroSubalgebra :=
  virHomogOp k (fun m ↦ if m = k then -(((k : ℂ) ^ 2 - 1) / 24) * μ else 0) 0 μ 0

/-- Evaluation of `virOpTypeIV k μ` on `virGen m`. -/
@[simp, grind =]
theorem virOpTypeIV_apply_gen (k : ℤ) (μ : ℂ) (m : ℤ) :
    virOpTypeIV k μ (virGen m) =
      (if m = 0 then -(((k : ℂ) ^ 2 - 1) / 24) * μ else 0) • virGen (m + k) := by
  rw [virOpTypeIV, virHomogOp_apply_gen]
  simp [show (m + k = k) ↔ (m = 0) by omega]

/-- Evaluation of `virOpTypeIV k μ` on `virCenter`. -/
@[simp, grind =]
theorem virOpTypeIV_apply_center (k : ℤ) (μ : ℂ) :
    virOpTypeIV k μ virCenter = μ • virGen k := by
  rw [virOpTypeIV, virHomogOp_apply_center]
  simp

/-- Definitional characterization of `virOpTypeIV`. -/
theorem virOpTypeIV_def (k : ℤ) (μ : ℂ) :
    virOpTypeIV k μ =
      virHomogOp k (fun m ↦ if m = k then -(((k : ℂ) ^ 2 - 1) / 24) * μ else 0) 0 μ 0 :=
  virBasis.ext fun i ↦ by
    rcases i with _ | m
    · rw [virBasis_none, virOpTypeIV_apply_center, virHomogOp_apply_center]; simp
    · rw [virBasis_some, virOpTypeIV_apply_gen, virHomogOp_apply_gen]
      simp [show (m + k = k) ↔ (m = 0) by omega]

/-- Every `virOpTypeIV k μ` is homogeneous of degree `k`. -/
theorem isHomogeneousVirasoroOp_virOpTypeIV (k : ℤ) (μ : ℂ) :
    IsHomogeneousVirasoroOp k (virOpTypeIV k μ) := by
  rw [virOpTypeIV_def]; exact isHomogeneousVirasoroOp_virHomogOp k _ 0 μ 0

/-- Every `virOpTypeIV k μ` is an anti-Rota-Baxter operator on `virasoroSubalgebra`. -/
theorem isAntiRotaBaxterOp_virOpTypeIV (k : ℤ) (μ : ℂ) :
    IsAntiRotaBaxterOp (virOpTypeIV k μ) := by
  by_cases hk : k = 0
  · subst hk
    have h : virOpTypeIV 0 μ = virOpDegZero ((1 / 24 : ℂ) * μ) 0 μ 0 := by
      rw [virOpTypeIV_def, virOpDegZero_def, virHomogOp_inj]
      refine ⟨funext fun m ↦ ?_, rfl, rfl, fun _ ↦ rfl⟩
      by_cases hm : m = 0 <;> simp [hm]; ring
    rw [h]; exact isAntiRotaBaxterOp_virOpDegZero ((1 / 24 : ℂ) * μ) 0 μ 0
  · rw [virOpTypeIV_def, isAntiRotaBaxterOp_virHomogOp_iff hk]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro m n hmn
      simp only [hmn, ↓reduceIte, zero_mul]
      by_cases hm : m = k <;> by_cases hn : n = k
      · subst hm hn; simp
      · simp [hn]
      · simp [hm]
      · simp [hm, hn]
    · intro m n hmn
      by_cases hm : m = k
      · subst hm
        have hn : n = 0 := by omega
        subst hn
        simp [Ne.symm hk]
        ring
      · by_cases hn : n = k
        · subst hn
          have hm0 : m = 0 := by omega
          subst hm0
          simp [Ne.symm hk]
          ring
        · simp [hm, hn]
    · intro p
      by_cases hp : p = k
      · rw [hp]
        simp [show -k ≠ k by omega]
      · simp [hp]
    · intro r
      by_cases hr0 : r = 0
      · subst hr0
        simp only [Ne.symm hk, Int.cast_zero, zero_sub, neg_mul, mul_neg, neg_neg,
          mul_zero, zero_add, ↓reduceIte, mul_eq_zero]
        right; ring
      · by_cases hrk : r = k
        · rw [hrk]
          simp [hk, show k + k ≠ k by omega]
        · have hrkk : r + k ≠ k := by omega
          simp [hr0, hrk, hrkk]
    · simp [show -k ≠ k by omega]

/-- Positive-sign degree-`k` operator variant `virOpTypeIVStated k μ`:
`L_m ↦ ((k^2 - 1) / 24) μ δ_{m,0} L_{m+k}`, `C ↦ μ L_k`. -/
noncomputable def virOpTypeIVStated (k : ℤ) (μ : ℂ) :
    virasoroSubalgebra →ₗ[ℂ] virasoroSubalgebra :=
  virHomogOp k (fun m ↦ if m = k then (((k : ℂ) ^ 2 - 1) / 24) * μ else 0) 0 μ 0

/-- Evaluation of `virOpTypeIVStated k μ` on `virGen m`. -/
@[simp, grind =]
theorem virOpTypeIVStated_apply_gen (k : ℤ) (μ : ℂ) (m : ℤ) :
    virOpTypeIVStated k μ (virGen m) =
      (if m = 0 then (((k : ℂ) ^ 2 - 1) / 24) * μ else 0) • virGen (m + k) := by
  rw [virOpTypeIVStated, virHomogOp_apply_gen]
  simp [show (m + k = k) ↔ (m = 0) by omega]

/-- Evaluation of `virOpTypeIVStated k μ` on `virCenter`. -/
@[simp, grind =]
theorem virOpTypeIVStated_apply_center (k : ℤ) (μ : ℂ) :
    virOpTypeIVStated k μ virCenter = μ • virGen k := by
  rw [virOpTypeIVStated, virHomogOp_apply_center]
  simp

/-- Definitional characterization of `virOpTypeIVStated`. -/
theorem virOpTypeIVStated_def (k : ℤ) (μ : ℂ) :
    virOpTypeIVStated k μ =
      virHomogOp k (fun m ↦ if m = k then (((k : ℂ) ^ 2 - 1) / 24) * μ else 0) 0 μ 0 :=
  virBasis.ext fun i ↦ by
    rcases i with _ | m
    · rw [virBasis_none, virOpTypeIVStated_apply_center, virHomogOp_apply_center]; simp
    · rw [virBasis_some, virOpTypeIVStated_apply_gen, virHomogOp_apply_gen]
      simp [show (m + k = k) ↔ (m = 0) by omega]

/-- `virOpTypeIVStated 2 1` fails `IsAntiRotaBaxterOp` evaluated on `(virGen (-2), virCenter)`. -/
theorem virasoro_thm3_6_IV_counterexample :
    ¬ IsAntiRotaBaxterOp (virOpTypeIVStated 2 1) := by
  intro hRB
  have h := hRB.map_lie (virGen (-2)) virCenter
  have h1 : virOpTypeIVStated 2 1 (virGen (-2)) = 0 := by
    rw [virOpTypeIVStated_apply_gen]
    simp
  have h2 : virOpTypeIVStated 2 1 virCenter = virGen 2 := by
    rw [virOpTypeIVStated_apply_center, one_smul]
  have h0 : virOpTypeIVStated 2 1 (virGen 0) = (1 / 8 : ℂ) • virGen 2 := by
    rw [virOpTypeIVStated_apply_gen]
    simp only [↓reduceIte, zero_add]
    congr 1; norm_num
  rw [h1, h2, zero_lie, zero_lie, zero_add, lie_virGen_virGen] at h
  simp only [show (-2 : ℤ) + 2 = 0 by norm_num, ↓reduceIte, map_add, map_smul,
    h0, h2, smul_smul] at h
  have hc := congrArg (virBasis.coord (some 2)) h
  simp only [map_zero, map_neg, map_add, map_smul, Basis.coord_apply, virBasis_repr_virGen_some,
    ↓reduceIte, smul_eq_mul, mul_one] at hc
  norm_num at hc

/-- For `k = 1`, `virOpTypeZero 1 1 0` is a homogeneous degree-`1` anti-Rota-Baxter operator
distinct from every `virOpTypeI 1 θ`, `virOpTypeII 1 α`, `virOpTypeIV 1 μ`, and
`virOpTypeIVStated 1 μ`. -/
theorem virasoro_thm3_6_omitted_zero_family :
    IsHomogeneousVirasoroOp 1 (virOpTypeZero 1 1 0) ∧
      IsAntiRotaBaxterOp (virOpTypeZero 1 1 0) ∧
      (∀ θ : ℂ, virOpTypeZero 1 1 0 ≠ virOpTypeI 1 θ) ∧
      (∀ α : ℂ, virOpTypeZero 1 1 0 ≠ virOpTypeII 1 α) ∧
      (∀ μ : ℂ, virOpTypeZero 1 1 0 ≠ virOpTypeIV 1 μ) ∧
      (∀ μ : ℂ, virOpTypeZero 1 1 0 ≠ virOpTypeIVStated 1 μ) := by
  refine ⟨isHomogeneousVirasoroOp_virOpTypeZero 1 1 0,
    isAntiRotaBaxterOp_virOpTypeZero 1 1 0, ?_, ?_, ?_, ?_⟩
  · intro θ heq
    have hc := congrArg (virBasis.coord (some 0)) (LinearMap.congr_fun heq (virGen (-1)))
    simp at hc
  · intro α heq
    have hc := congrArg (virBasis.coord (some 0)) (LinearMap.congr_fun heq (virGen (-1)))
    simp at hc
  · intro μ heq
    have hc := congrArg (virBasis.coord (some 0)) (LinearMap.congr_fun heq (virGen (-1)))
    simp at hc
  · intro μ heq
    have hc := congrArg (virBasis.coord (some 0)) (LinearMap.congr_fun heq (virGen (-1)))
    simp at hc

end FamiliesAndErratum

/-! ### Repaired Theorem 3.6 and Unified Degree-`k` Classification -/

section Classification

private lemma vir_nonzero_mu_eq_zero_classify {k : ℤ} (hk : k ≠ 0) {f : ℤ → ℂ} {θ : ℂ}
    (hf : virAntiRBFunctionalEq k f θ 0) :
    (∃ θ' : ℂ, virHomogOp k f θ 0 0 = virOpTypeI k θ') ∨
    (∃ α : ℂ, α ≠ 0 ∧ virHomogOp k f θ 0 0 = virOpTypeII k α) ∨
    (∃ γ : ℂ, γ ≠ 0 ∧ ∃ θ' : ℂ, virHomogOp k f θ 0 0 = virOpTypeZero k γ θ') ∨
    (∃ k' : ℤ, k = 2 * k' ∧ ∃ β : ℂ, β ≠ 0 ∧ ∃ ϑ : ℂ,
      virHomogOp k f θ 0 0 = virOpTypeIII k' β ϑ) := by
  rcases hf with ⟨h1, h2, h3, -, -⟩
  have hw : wittAntiRBFunctionalEq k f := by
    rw [wittAntiRBFunctionalEq_iff]
    intro m n
    by_cases hmn : m + n = k
    · have hh2 := h2 m n hmn
      have hkC : (k : ℂ) = m + n := by exact_mod_cast hmn.symm
      have heq1 : (m : ℂ) - n + k = 2 * m := by linear_combination hkC
      have heq2 : (m : ℂ) - n - k = -2 * n := by linear_combination -hkC
      rw [heq1, heq2, hmn]
      linear_combination -hh2
    · exact h1 m n hmn
  rcases (wittAntiRBFunctionalEq_classification hk f).mp hw with
    ⟨α, hα⟩ | ⟨γ, hγ0, hγ⟩ | ⟨k', hk2, β, hβ0, hβ⟩
  · by_cases hα0 : α = 0
    · subst hα0
      refine Or.inl ⟨θ, ?_⟩
      rw [virOpTypeI_def, virHomogOp_inj]
      exact ⟨funext fun m ↦ by simpa using hα m, rfl, rfl, fun hk0 ↦ absurd hk0 hk⟩
    · have hp := h3 (-k)
      have hfk : f (-k) = α := by simpa using hα (-k)
      have hfk' : f (-(-k)) = 0 := by
        rw [hα (-(-k)), ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      rw [hfk, hfk'] at hp
      have hθ : θ * α * (-k : ℂ) = 0 := by
        push_cast at hp
        linear_combination hp
      have hkC : (-k : ℂ) ≠ 0 := neg_ne_zero.mpr (Int.cast_ne_zero.mpr hk)
      have hθα : θ * α = 0 := (mul_eq_zero.mp hθ).resolve_right hkC
      have hθ0 : θ = 0 := (mul_eq_zero.mp hθα).resolve_right hα0
      subst hθ0
      refine Or.inr (Or.inl ⟨α, hα0, ?_⟩)
      rw [virOpTypeII_def, virHomogOp_inj]
      exact ⟨funext hα, rfl, rfl, fun hk0 ↦ absurd hk0 hk⟩
  · refine Or.inr (Or.inr (Or.inl ⟨γ, hγ0, θ, ?_⟩))
    rw [virOpTypeZero_def, virHomogOp_inj]
    exact ⟨funext hγ, rfl, rfl, fun hk0 ↦ absurd hk0 hk⟩
  · refine Or.inr (Or.inr (Or.inr ⟨k', hk2, β, hβ0, θ, ?_⟩))
    subst hk2
    rw [virOpTypeIII_def, virHomogOp_inj]
    exact ⟨funext hβ, rfl, rfl, fun hk0 ↦ absurd hk0 hk⟩

private lemma vir_nonzero_mu_ne_zero_classify {k : ℤ} (hk : k ≠ 0) {f : ℤ → ℂ} {θ μ : ℂ}
    (hμ : μ ≠ 0) (hf : virAntiRBFunctionalEq k f θ μ) :
    virHomogOp k f θ μ 0 = virOpTypeIV k μ := by
  rcases hf with ⟨h1, -, -, h4, h5⟩
  have hrk := h4 (-k)
  have hnk0 : (-k : ℤ) ≠ 0 := by omega
  simp only [hnk0, ↓reduceIte, sub_zero, neg_add_cancel] at hrk
  have hlin : 2 * f (-k) + 3 * f 0 = 0 := by
    have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hfac : -(k : ℂ) * μ * (2 * f (-k) + 3 * f 0) = 0 := by
      push_cast at hrk
      linear_combination hrk
    have hnz : -(k : ℂ) * μ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hkC) hμ
    exact (mul_eq_zero.mp hfac).resolve_left hnz
  have hzero : ∀ r : ℤ, r ≠ k →
      f r * ((r + k : ℂ) * f r + (2 * r - k : ℂ) * f 0) = 0 := by
    intro r hrk'
    have hh1 := h1 r 0 (by simpa using hrk')
    simp only [add_zero, Int.cast_zero, zero_sub, sub_zero] at hh1
    linear_combination -hh1
  have hprod : f (-k) * f 0 = 0 := by
    have h := hzero (-k) (by omega)
    have hfac : -3 * (k : ℂ) * (f (-k) * f 0) = 0 := by
      push_cast at h
      linear_combination h
    have hnz : -3 * (k : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hk)
    exact (mul_eq_zero.mp hfac).resolve_left hnz
  have hf0 : f 0 = 0 := by
    rcases mul_eq_zero.mp hprod with hfk | hf0
    · rw [hfk] at hlin
      linear_combination hlin / 3
    · exact hf0
  have hfnk : f (-k) = 0 := by
    rw [hf0] at hlin
    linear_combination hlin / 2
  have hfr : ∀ r : ℤ, r ≠ k → f r = 0 := by
    intro r hrk'
    by_cases hrnk : r = -k
    · subst hrnk; exact hfnk
    · have h := hzero r hrk'
      rw [hf0, mul_zero, add_zero] at h
      have hsq : ((r + k : ℤ) : ℂ) * (f r * f r) = 0 := by
        push_cast at h ⊢
        linear_combination h
      have hrkC : ((r + k : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_left hrkC)
  have hθ : θ = 0 := by
    rw [hfnk, zero_mul, zero_add] at h5
    have h3 : 3 * θ = 0 := (mul_eq_zero.mp h5).resolve_left hμ
    linear_combination h3 / 3
  have hfk : f k = -(((k : ℂ) ^ 2 - 1) / 24) * μ := by
    have h0 := h4 0
    simp only [↓reduceIte, Int.cast_zero, zero_sub, zero_add] at h0
    rw [hf0, mul_zero, zero_add] at h0
    have hfac : -2 * (k : ℂ) * μ * (f k + (((k : ℂ) ^ 2 - 1) / 24) * μ) = 0 := by
      linear_combination h0
    have hnz : -2 * (k : ℂ) * μ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hk)) hμ
    have hsum : f k + (((k : ℂ) ^ 2 - 1) / 24) * μ = 0 :=
      (mul_eq_zero.mp hfac).resolve_left hnz
    linear_combination hsum
  rw [virOpTypeIV_def, virHomogOp_inj]
  refine ⟨funext fun r ↦ ?_, hθ, rfl, fun hk0 ↦ absurd hk0 hk⟩
  by_cases hrk : r = k
  · subst hrk; simp [hfk]
  · simp [hrk, hfr r hrk]

/-- Complete classification of homogeneous anti-Rota-Baxter operators of nonzero degree `k ≠ 0`
on `virasoroSubalgebra`. -/
theorem virasoro_thm3_6_repaired {k : ℤ} (hk : k ≠ 0)
    (R : virasoroSubalgebra →ₗ[ℂ] virasoroSubalgebra) :
    IsHomogeneousVirasoroOp k R ∧ IsAntiRotaBaxterOp R ↔
      (¬ Even k ∧
        ((∃ θ : ℂ, R = virOpTypeI k θ) ∨
         (∃ α : ℂ, α ≠ 0 ∧ R = virOpTypeII k α) ∨
         (∃ γ : ℂ, γ ≠ 0 ∧ ∃ θ : ℂ, R = virOpTypeZero k γ θ) ∨
         (∃ μ : ℂ, μ ≠ 0 ∧ R = virOpTypeIV k μ))) ∨
      (Even k ∧
        ((∃ θ : ℂ, R = virOpTypeI k θ) ∨
         (∃ α : ℂ, α ≠ 0 ∧ R = virOpTypeII k α) ∨
         (∃ γ : ℂ, γ ≠ 0 ∧ ∃ θ : ℂ, R = virOpTypeZero k γ θ) ∨
         (∃ k' : ℤ, k = 2 * k' ∧ ∃ β : ℂ, β ≠ 0 ∧ ∃ ϑ : ℂ, R = virOpTypeIII k' β ϑ) ∨
         (∃ μ : ℂ, μ ≠ 0 ∧ R = virOpTypeIV k μ))) := by
  constructor
  · rintro ⟨hHom, hRB⟩
    obtain ⟨f, θ, μ, ν, rfl⟩ := exists_eq_virHomogOp_of_isHomogeneousVirasoroOp hHom
    rw [virHomogOp_eq_zero_nu hk] at hRB ⊢
    have hf := (isAntiRotaBaxterOp_virHomogOp_iff hk f θ μ 0).mp hRB
    by_cases hμ : μ = 0
    · subst hμ
      rcases vir_nonzero_mu_eq_zero_classify hk hf with
        ⟨θ', h⟩ | ⟨α, hα, h⟩ | ⟨γ, hγ, θ', h⟩ | ⟨k', hk2, β, hβ, ϑ, h⟩
      · by_cases hev : Even k
        · exact Or.inr ⟨hev, Or.inl ⟨θ', h⟩⟩
        · exact Or.inl ⟨hev, Or.inl ⟨θ', h⟩⟩
      · by_cases hev : Even k
        · exact Or.inr ⟨hev, Or.inr (Or.inl ⟨α, hα, h⟩)⟩
        · exact Or.inl ⟨hev, Or.inr (Or.inl ⟨α, hα, h⟩)⟩
      · by_cases hev : Even k
        · exact Or.inr ⟨hev, Or.inr (Or.inr (Or.inl ⟨γ, hγ, θ', h⟩))⟩
        · exact Or.inl ⟨hev, Or.inr (Or.inr (Or.inl ⟨γ, hγ, θ', h⟩))⟩
      · have hev : Even k := ⟨k', by omega⟩
        exact Or.inr ⟨hev, Or.inr (Or.inr (Or.inr (Or.inl ⟨k', hk2, β, hβ, ϑ, h⟩)))⟩
    · have hIV := vir_nonzero_mu_ne_zero_classify hk hμ hf
      by_cases hev : Even k
      · exact Or.inr ⟨hev, Or.inr (Or.inr (Or.inr (Or.inr ⟨μ, hμ, hIV⟩)))⟩
      · exact Or.inl ⟨hev, Or.inr (Or.inr (Or.inr ⟨μ, hμ, hIV⟩))⟩
  · rintro (⟨_, ⟨θ, rfl⟩ | ⟨α, _, rfl⟩ | ⟨γ, _, θ, rfl⟩ | ⟨μ, _, rfl⟩⟩ |
      ⟨_, ⟨θ, rfl⟩ | ⟨α, _, rfl⟩ | ⟨γ, _, θ, rfl⟩ |
        ⟨k', rfl, β, _, ϑ, rfl⟩ | ⟨μ, _, rfl⟩⟩)
    · exact ⟨isHomogeneousVirasoroOp_virOpTypeI k θ, isAntiRotaBaxterOp_virOpTypeI k θ⟩
    · exact ⟨isHomogeneousVirasoroOp_virOpTypeII k α, isAntiRotaBaxterOp_virOpTypeII k α⟩
    · exact ⟨isHomogeneousVirasoroOp_virOpTypeZero k γ θ,
        isAntiRotaBaxterOp_virOpTypeZero k γ θ⟩
    · exact ⟨isHomogeneousVirasoroOp_virOpTypeIV k μ, isAntiRotaBaxterOp_virOpTypeIV k μ⟩
    · exact ⟨isHomogeneousVirasoroOp_virOpTypeI k θ, isAntiRotaBaxterOp_virOpTypeI k θ⟩
    · exact ⟨isHomogeneousVirasoroOp_virOpTypeII k α, isAntiRotaBaxterOp_virOpTypeII k α⟩
    · exact ⟨isHomogeneousVirasoroOp_virOpTypeZero k γ θ,
        isAntiRotaBaxterOp_virOpTypeZero k γ θ⟩
    · exact ⟨isHomogeneousVirasoroOp_virOpTypeIII k' β ϑ,
        isAntiRotaBaxterOp_virOpTypeIII k' β ϑ⟩
    · exact ⟨isHomogeneousVirasoroOp_virOpTypeIV k μ, isAntiRotaBaxterOp_virOpTypeIV k μ⟩

/-- Unified classification of all homogeneous anti-Rota-Baxter operators of integer degree `k`
on `virasoroSubalgebra`. -/
theorem isHomogeneousVirasoroOp_and_antiRB_iff (k : ℤ)
    (R : virasoroSubalgebra →ₗ[ℂ] virasoroSubalgebra) :
    IsHomogeneousVirasoroOp k R ∧ IsAntiRotaBaxterOp R ↔
      (k = 0 ∧ ∃ α θ μ ν : ℂ, R = virOpDegZero α θ μ ν) ∨
      (k ≠ 0 ∧ ¬ Even k ∧
        ((∃ θ : ℂ, R = virOpTypeI k θ) ∨
         (∃ α : ℂ, α ≠ 0 ∧ R = virOpTypeII k α) ∨
         (∃ γ : ℂ, γ ≠ 0 ∧ ∃ θ : ℂ, R = virOpTypeZero k γ θ) ∨
         (∃ μ : ℂ, μ ≠ 0 ∧ R = virOpTypeIV k μ))) ∨
      (k ≠ 0 ∧ Even k ∧
        ((∃ θ : ℂ, R = virOpTypeI k θ) ∨
         (∃ α : ℂ, α ≠ 0 ∧ R = virOpTypeII k α) ∨
         (∃ γ : ℂ, γ ≠ 0 ∧ ∃ θ : ℂ, R = virOpTypeZero k γ θ) ∨
         (∃ k' : ℤ, k = 2 * k' ∧ ∃ β : ℂ, β ≠ 0 ∧ ∃ ϑ : ℂ, R = virOpTypeIII k' β ϑ) ∨
         (∃ μ : ℂ, μ ≠ 0 ∧ R = virOpTypeIV k μ))) := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [virasoro_thm3_3]
    simp
  · have h6 := virasoro_thm3_6_repaired hk0 R
    constructor
    · intro h
      rcases h6.mp h with ⟨hev, hrest⟩ | ⟨hev, hrest⟩
      · exact Or.inr (Or.inl ⟨hk0, hev, hrest⟩)
      · exact Or.inr (Or.inr ⟨hk0, hev, hrest⟩)
    · rintro (⟨rfl, _⟩ | ⟨_, hev, hrest⟩ | ⟨_, hev, hrest⟩)
      · exact absurd rfl hk0
      · exact h6.mpr (Or.inl ⟨hev, hrest⟩)
      · exact h6.mpr (Or.inr ⟨hev, hrest⟩)

end Classification

end Papers.arxiv_2411_14731
