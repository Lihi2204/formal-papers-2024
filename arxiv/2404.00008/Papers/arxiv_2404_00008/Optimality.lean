module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinesha Peiris, Duy Khoa Pham, Nadezda
   Sukhorukova, "Best free knot linear spline approximation and its application to neural
   networks", arXiv:2404.00008, https://arxiv.org/abs/2404.00008v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00008.Defs

/-!
# Sufficient Optimality Conditions for One-Knot Free-Knot Linear Splines

This module formalizes the sufficient Chebyshev optimality conditions for best one-internal-knot
free-knot linear spline approximation on compact intervals and finite discretisation grids,
together with their underlying three-point and four-point alternating residual lower bounds and
knot-crossing inequalities, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_00008.HasAlternatingPointsOn`,
  `Papers.arxiv_2404_00008.HasAtLeastAlternatingPointsOn`,
  `Papers.arxiv_2404_00008.HasDiscreteAlternatingPointsOn`, and
  `Papers.arxiv_2404_00008.HasAtLeastDiscreteAlternatingPointsOn`: continuous and discretised
  alternating extreme-point predicates on subintervals `[u, v]` of `[c, d]`, together with
  interval-enlargement and point-count monotonicity lemmas and `@[simp, grind =]` equivalences.
* `Papers.arxiv_2404_00008.exists_le_abs_sub_affine_of_three_alternating`,
  `Papers.arxiv_2404_00008.affine_lt_at_knot_of_left_cross`, and
  `Papers.arxiv_2404_00008.affine_gt_at_knot_of_right_cross`: three-point affine de la Vallée
  Poussin lower bound and strict affine crossing inequalities at an internal knot `θ`.
* `Papers.arxiv_2404_00008.exists_le_abs_sub_joined_affine_of_four_alternating`,
  `Papers.arxiv_2404_00008.knot_ge_of_four_alternating_strict_last`,
  `Papers.arxiv_2404_00008.le_bestOneKnotError_of_four_alternating_affine`, and
  `Papers.arxiv_2404_00008.le_bestDiscreteOneKnotError_of_four_alternating_affine`: general
  four-point free-knot de la Vallée Poussin lower bounds against joined two-piece affine splines,
  sharp knot-location lower bound under a strict fourth alternating residual, and continuous and
  discretised best-error lower bounds.
* `Papers.arxiv_2404_00008.isBestOneKnotSpline_of_subinterval_alternating`,
  `Papers.arxiv_2404_00008.isBestOneKnotSpline_of_single_piece_four_alternating`,
  `Papers.arxiv_2404_00008.isBestOneKnotSpline_of_sufficient_conditions`,
  `Papers.arxiv_2404_00008.isBestDiscreteOneKnotSpline_of_subinterval_alternating`,
  `Papers.arxiv_2404_00008.isBestDiscreteOneKnotSpline_of_single_piece_four_alternating`, and
  `Papers.arxiv_2404_00008.isBestDiscreteOneKnotSpline_of_sufficient_conditions`: continuous and
  discretised sufficient optimality conditions for two-piece and single-piece one-knot linear
  splines, together with concrete non-vacuity benchmarks on `[-1, 1]`.

## Source correspondence

`mainArxiv.tex`, Section 4 (`\label{sec:SufficientCond}`,
lines 347–391):
* Alternating point notions on `[c, d]` and subintervals `[c, θ]`, `[θ, d]` (lines 115–121,
  355–366): `HasAlternatingPointsOn`, `HasAtLeastAlternatingPointsOn`,
  `HasDiscreteAlternatingPointsOn`, `HasAtLeastDiscreteAlternatingPointsOn`.
* Knot-crossing inequalities (`\label{eq:theta1}`, line 382; `\label{eq:theta2}`, line 386) and
  three- and four-point alternating lower bounds (lines 365–389):
  `exists_le_abs_sub_affine_of_three_alternating`, `affine_lt_at_knot_of_left_cross`,
  `affine_gt_at_knot_of_right_cross`, `exists_le_abs_sub_joined_affine_of_four_alternating`,
  `knot_ge_of_four_alternating_strict_last`, `le_bestOneKnotError_of_four_alternating_affine`,
  `le_bestDiscreteOneKnotError_of_four_alternating_affine`.
* Sufficient optimality theorem (`\label{thm:sufficient}`, lines 355–390):
  `isBestOneKnotSpline_of_subinterval_alternating`,
  `isBestOneKnotSpline_of_single_piece_four_alternating`,
  `isBestOneKnotSpline_of_sufficient_conditions`,
  `isBestDiscreteOneKnotSpline_of_subinterval_alternating`,
  `isBestDiscreteOneKnotSpline_of_single_piece_four_alternating`,
  `isBestDiscreteOneKnotSpline_of_sufficient_conditions`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_00008

/-! ### 1. Alternating Point Predicates on Compact Intervals and Discretised Grids -/

/-- The residual `f - s` of continuous functions `f, s : C(Set.Icc c d, ℝ)` has `m` strictly
increasing alternating extreme points in `Set.Icc u v` (lying inside `Set.Icc c d`) if there exist
`x : Fin m → ℝ` in `Set.Icc c d ∩ Set.Icc u v` and a sign `σ ∈ {1, -1}` such that `x` is strictly
increasing and `f (x j) - s (x j) = σ * (-1)^j * ‖s - f‖` for all `j : Fin m`. -/
def HasAlternatingPointsOn {c d : ℝ} (u v : ℝ) (m : ℕ) (f s : C(Set.Icc c d, ℝ)) : Prop :=
  ∃ (x : Fin m → ℝ) (hx_cd : ∀ j : Fin m, x j ∈ Set.Icc c d) (σ : ℝ),
    StrictMono x ∧ (∀ j : Fin m, x j ∈ Set.Icc u v) ∧ (σ = 1 ∨ σ = -1) ∧
      ∀ j : Fin m, f ⟨x j, hx_cd j⟩ - s ⟨x j, hx_cd j⟩ = σ * (-1) ^ (j : ℕ) * ‖s - f‖

/-- Definitional unfolding of `HasAlternatingPointsOn`. -/
theorem hasAlternatingPointsOn_def {c d : ℝ} (u v : ℝ) (m : ℕ) (f s : C(Set.Icc c d, ℝ)) :
    HasAlternatingPointsOn u v m f s =
      ∃ (x : Fin m → ℝ) (hx_cd : ∀ j : Fin m, x j ∈ Set.Icc c d) (σ : ℝ),
        StrictMono x ∧ (∀ j : Fin m, x j ∈ Set.Icc u v) ∧ (σ = 1 ∨ σ = -1) ∧
          ∀ j : Fin m,
            f ⟨x j, hx_cd j⟩ - s ⟨x j, hx_cd j⟩ = σ * (-1) ^ (j : ℕ) * ‖s - f‖ := by rfl

/-- Characterization of `HasAlternatingPointsOn` via `m` strictly increasing alternating extreme
points in `Set.Icc c d` and `Set.Icc u v`. -/
@[simp, grind =]
theorem hasAlternatingPointsOn_iff {c d u v : ℝ} {m : ℕ} {f s : C(Set.Icc c d, ℝ)} :
    HasAlternatingPointsOn u v m f s ↔
      ∃ (x : Fin m → ℝ) (hx_cd : ∀ j : Fin m, x j ∈ Set.Icc c d) (σ : ℝ),
        StrictMono x ∧ (∀ j : Fin m, x j ∈ Set.Icc u v) ∧ (σ = 1 ∨ σ = -1) ∧
          ∀ j : Fin m,
            f ⟨x j, hx_cd j⟩ - s ⟨x j, hx_cd j⟩ = σ * (-1) ^ (j : ℕ) * ‖s - f‖ := by rfl

/-- Enlarging the subinterval `[u, v]` to `[u', v']` (`u' ≤ u`, `v ≤ v'`) preserves
`HasAlternatingPointsOn`. -/
theorem HasAlternatingPointsOn.mono_interval {c d u v u' v' : ℝ} {m : ℕ}
    {f s : C(Set.Icc c d, ℝ)} (h : HasAlternatingPointsOn u v m f s) (hu : u' ≤ u)
    (hv : v ≤ v') : HasAlternatingPointsOn u' v' m f s := by
  rcases h with ⟨x, hx_cd, σ, hx_mono, hx_uv, hσ, halt⟩
  exact ⟨x, hx_cd, σ, hx_mono, fun j ↦ ⟨hu.trans (hx_uv j).1, (hx_uv j).2.trans hv⟩, hσ, halt⟩

/-- Decreasing the required number of alternating points (`m₁ ≤ m₂`) preserves
`HasAlternatingPointsOn` by restricting to the initial `m₁` nodes via `Fin.castLE`. -/
theorem HasAlternatingPointsOn.mono_count {c d u v : ℝ} {m₁ m₂ : ℕ} {f s : C(Set.Icc c d, ℝ)}
    (h : HasAlternatingPointsOn u v m₂ f s) (hm : m₁ ≤ m₂) :
    HasAlternatingPointsOn u v m₁ f s := by
  rcases h with ⟨x, hx_cd, σ, hx_mono, hx_uv, hσ, halt⟩
  refine ⟨fun j ↦ x (Fin.castLE hm j), fun j ↦ hx_cd (Fin.castLE hm j), σ,
    hx_mono.comp (Fin.strictMono_castLE hm), fun j ↦ hx_uv (Fin.castLE hm j), hσ, fun j ↦ ?_⟩
  simpa using halt (Fin.castLE hm j)

/-- `f - s` has at least `k` strictly increasing alternating extreme points in `Set.Icc u v` if
there exists `m ≥ k` for which `HasAlternatingPointsOn u v m f s` holds. -/
def HasAtLeastAlternatingPointsOn {c d : ℝ} (u v : ℝ) (k : ℕ) (f s : C(Set.Icc c d, ℝ)) : Prop :=
  ∃ m ≥ k, HasAlternatingPointsOn u v m f s

/-- Definitional unfolding of `HasAtLeastAlternatingPointsOn`. -/
theorem hasAtLeastAlternatingPointsOn_def {c d : ℝ} (u v : ℝ) (k : ℕ) (f s : C(Set.Icc c d, ℝ)) :
    HasAtLeastAlternatingPointsOn u v k f s = ∃ m ≥ k, HasAlternatingPointsOn u v m f s := by rfl

/-- Equivalence between having at least `k` alternating points and having `k` alternating points
on `Set.Icc u v`. -/
@[simp, grind =]
theorem hasAtLeastAlternatingPointsOn_iff {c d u v : ℝ} {k : ℕ} {f s : C(Set.Icc c d, ℝ)} :
    HasAtLeastAlternatingPointsOn u v k f s ↔ HasAlternatingPointsOn u v k f s :=
  ⟨fun ⟨_, hm, h⟩ ↦ h.mono_count hm, fun h ↦ ⟨k, le_rfl, h⟩⟩

/-- Discretised counterpart of `HasAlternatingPointsOn`: on a nonempty finite grid
`t : Fin N → ℝ` (`0 < N`), `f - s` has `m` strictly increasing alternating extreme grid points in
`Set.Icc u v` if there exist grid indices `idx : Fin m → Fin N` and `σ ∈ {1, -1}` such that
`t ∘ idx` is strictly increasing in `Set.Icc u v` and
`f (t (idx j)) - s (t (idx j)) = σ * (-1)^j * discreteChebyshevDev hN t s f`. -/
def HasDiscreteAlternatingPointsOn {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ) (u v : ℝ) (m : ℕ)
    (f s : ℝ → ℝ) : Prop :=
  ∃ (idx : Fin m → Fin N) (σ : ℝ),
    StrictMono (t ∘ idx) ∧ (∀ j : Fin m, t (idx j) ∈ Set.Icc u v) ∧ (σ = 1 ∨ σ = -1) ∧
      ∀ j : Fin m,
        f (t (idx j)) - s (t (idx j)) = σ * (-1) ^ (j : ℕ) * discreteChebyshevDev hN t s f

/-- Definitional unfolding of `HasDiscreteAlternatingPointsOn`. -/
theorem hasDiscreteAlternatingPointsOn_def {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ) (u v : ℝ) (m : ℕ)
    (f s : ℝ → ℝ) :
    HasDiscreteAlternatingPointsOn hN t u v m f s =
      ∃ (idx : Fin m → Fin N) (σ : ℝ),
        StrictMono (t ∘ idx) ∧ (∀ j : Fin m, t (idx j) ∈ Set.Icc u v) ∧ (σ = 1 ∨ σ = -1) ∧
          ∀ j : Fin m,
            f (t (idx j)) - s (t (idx j)) =
              σ * (-1) ^ (j : ℕ) * discreteChebyshevDev hN t s f := by rfl

/-- Characterization of `HasDiscreteAlternatingPointsOn` via `m` grid indices with strictly
increasing coordinates in `Set.Icc u v` and alternating maximal grid residuals. -/
@[simp, grind =]
theorem hasDiscreteAlternatingPointsOn_iff {N : ℕ} {hN : 0 < N} {t : Fin N → ℝ} {u v : ℝ}
    {m : ℕ} {f s : ℝ → ℝ} :
    HasDiscreteAlternatingPointsOn hN t u v m f s ↔
      ∃ (idx : Fin m → Fin N) (σ : ℝ),
        StrictMono (t ∘ idx) ∧ (∀ j : Fin m, t (idx j) ∈ Set.Icc u v) ∧ (σ = 1 ∨ σ = -1) ∧
          ∀ j : Fin m,
            f (t (idx j)) - s (t (idx j)) =
              σ * (-1) ^ (j : ℕ) * discreteChebyshevDev hN t s f := by rfl

/-- Enlarging the subinterval `[u, v]` to `[u', v']` (`u' ≤ u`, `v ≤ v'`) preserves
`HasDiscreteAlternatingPointsOn`. -/
theorem HasDiscreteAlternatingPointsOn.mono_interval {N : ℕ} {hN : 0 < N} {t : Fin N → ℝ}
    {u v u' v' : ℝ} {m : ℕ} {f s : ℝ → ℝ} (h : HasDiscreteAlternatingPointsOn hN t u v m f s)
    (hu : u' ≤ u) (hv : v ≤ v') : HasDiscreteAlternatingPointsOn hN t u' v' m f s := by
  rcases h with ⟨idx, σ, hmono, huv, hσ, halt⟩
  exact ⟨idx, σ, hmono, fun j ↦ ⟨hu.trans (huv j).1, (huv j).2.trans hv⟩, hσ, halt⟩

/-- Decreasing the required number of alternating grid points (`m₁ ≤ m₂`) preserves
`HasDiscreteAlternatingPointsOn` via `Fin.castLE`. -/
theorem HasDiscreteAlternatingPointsOn.mono_count {N : ℕ} {hN : 0 < N} {t : Fin N → ℝ} {u v : ℝ}
    {m₁ m₂ : ℕ} {f s : ℝ → ℝ} (h : HasDiscreteAlternatingPointsOn hN t u v m₂ f s)
    (hm : m₁ ≤ m₂) : HasDiscreteAlternatingPointsOn hN t u v m₁ f s := by
  rcases h with ⟨idx, σ, hmono, huv, hσ, halt⟩
  refine ⟨fun j ↦ idx (Fin.castLE hm j), σ, hmono.comp (Fin.strictMono_castLE hm),
    fun j ↦ huv (Fin.castLE hm j), hσ, fun j ↦ ?_⟩
  simpa using halt (Fin.castLE hm j)

/-- Discretised counterpart of `HasAtLeastAlternatingPointsOn`: `f - s` has at least `k`
alternating extreme grid points in `Set.Icc u v` if `HasDiscreteAlternatingPointsOn hN t u v m f s`
holds for some `m ≥ k`. -/
def HasAtLeastDiscreteAlternatingPointsOn {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ) (u v : ℝ) (k : ℕ)
    (f s : ℝ → ℝ) : Prop :=
  ∃ m ≥ k, HasDiscreteAlternatingPointsOn hN t u v m f s

/-- Definitional unfolding of `HasAtLeastDiscreteAlternatingPointsOn`. -/
theorem hasAtLeastDiscreteAlternatingPointsOn_def {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ) (u v : ℝ)
    (k : ℕ) (f s : ℝ → ℝ) :
    HasAtLeastDiscreteAlternatingPointsOn hN t u v k f s =
      ∃ m ≥ k, HasDiscreteAlternatingPointsOn hN t u v m f s := by rfl

/-- Equivalence between having at least `k` alternating grid points and having `k` alternating grid
points in `Set.Icc u v`. -/
@[simp, grind =]
theorem hasAtLeastDiscreteAlternatingPointsOn_iff {N : ℕ} {hN : 0 < N} {t : Fin N → ℝ} {u v : ℝ}
    {k : ℕ} {f s : ℝ → ℝ} :
    HasAtLeastDiscreteAlternatingPointsOn hN t u v k f s ↔
      HasDiscreteAlternatingPointsOn hN t u v k f s :=
  ⟨fun ⟨_, hm, h⟩ ↦ h.mono_count hm, fun h ↦ ⟨k, le_rfl, h⟩⟩

/-! ### 2. Three-Point Affine Alternation Lower Bound & Knot Crossing Inequalities -/

private noncomputable def mkRealAffine (m b : ℝ) : ℝ →ᵃ[ℝ] ℝ where
  toFun t := m * t + b
  linear := m • LinearMap.id
  map_vadd' p v := by
    simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul]; ring

@[simp]
private lemma mkRealAffine_apply (m b t : ℝ) : mkRealAffine m b t = m * t + b := rfl

private noncomputable def scaleRealAffine (σ : ℝ) (l : ℝ →ᵃ[ℝ] ℝ) : ℝ →ᵃ[ℝ] ℝ where
  toFun t := σ * l t
  linear := σ • l.linear
  map_vadd' p v := by
    have hv := l.map_vadd p v
    simp only [vadd_eq_add, LinearMap.smul_apply, smul_eq_mul] at hv ⊢
    rw [hv]; ring

@[simp]
private lemma scaleRealAffine_apply (σ : ℝ) (l : ℝ →ᵃ[ℝ] ℝ) (t : ℝ) :
    scaleRealAffine σ l t = σ * l t := rfl

private lemma realAffine_eq_point_slope (l : ℝ →ᵃ[ℝ] ℝ) (t x₀ : ℝ) :
    l t = l x₀ + l.linear 1 * (t - x₀) := by
  have ht : t = (t - x₀) +ᵥ x₀ := by simp [vadd_eq_add]
  have hlin : l.linear (t - x₀) = l.linear 1 * (t - x₀) := by
    have hsmul : (t - x₀ : ℝ) = (t - x₀) • (1 : ℝ) := by simp
    conv_lhs => rw [hsmul]
    rw [l.linear.map_smul, smul_eq_mul, mul_comm]
  conv_lhs => rw [ht]
  rw [AffineMap.map_vadd, hlin, vadd_eq_add, add_comm]

private lemma realAffine_collinear_identity (l : ℝ →ᵃ[ℝ] ℝ) (a b c : ℝ) :
    (b - a) * l c + (c - b) * l a = (c - a) * l b := by
  rw [realAffine_eq_point_slope l b a, realAffine_eq_point_slope l c a]
  ring

private lemma abs_sign_mul_negOnePow {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ) :
    |σ * (-1) ^ k| = 1 := by
  rcases hσ with rfl | rfl <;> simp

private lemma signed_le_abs {σ z : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ) :
    σ * (-1) ^ k * z ≤ |z| :=
  (le_abs_self _).trans_eq (by rw [abs_mul, abs_sign_mul_negOnePow hσ k, one_mul])

private lemma pos_sign_le_abs {σ z : ℝ} (hσ : σ = 1 ∨ σ = -1) : σ * z ≤ |z| := by
  simpa using signed_le_abs (z := z) hσ 0

private lemma neg_sign_le_abs {σ z : ℝ} (hσ : σ = 1 ∨ σ = -1) : -(σ * z) ≤ |z| := by
  simpa [neg_mul] using signed_le_abs (z := z) hσ 1

private lemma joined_affine_eval_left (l₁ l₂ : ℝ →ᵃ[ℝ] ℝ) {θ t : ℝ} (ht : t ≤ θ) :
    (if t ≤ θ then l₁ t else l₂ t) = l₁ t := by
  split_ifs
  · rfl

private lemma joined_affine_eval_right {l₁ l₂ : ℝ →ᵃ[ℝ] ℝ} {θ t : ℝ} (hjoin : l₁ θ = l₂ θ)
    (ht : θ ≤ t) : (if t ≤ θ then l₁ t else l₂ t) = l₂ t := by
  split_ifs with hle
  · have heq : t = θ := le_antisymm hle ht
    rw [heq, hjoin]
  · rfl

private lemma oneKnotSpline_eq_ite_affine {c d θ t : ℝ} (hθ : θ ∈ Set.Icc c d)
    (ht : t ∈ Set.Icc c d) (a₀ a₁ a₂ : ℝ) :
    oneKnotSpline c a₀ a₁ a₂ θ t =
      if t ≤ θ then mkRealAffine a₁ (a₀ - a₁ * c) t
      else mkRealAffine (a₁ + a₂) (a₀ - a₁ * c - a₂ * θ) t := by
  split_ifs with htθ
  · rw [oneKnotSpline_of_mem_left ⟨ht.1, htθ⟩, mkRealAffine_apply]; ring
  · rw [oneKnotSpline_of_mem_right hθ.1 ⟨le_of_not_ge htθ, ht.2⟩, mkRealAffine_apply]; ring

/-- **Three-point affine de la Vallée Poussin lower bound**: if `l₀, l : ℝ →ᵃ[ℝ] ℝ` are real
affine maps, `x : Fin 3 → ℝ` is strictly increasing, `σ ∈ {1, -1}`, and the residuals
`y j - l₀ (x j)` satisfy `μ ≤ σ * (-1)^j * (y j - l₀ (x j))` for all `j : Fin 3`, then
`μ ≤ |y j - l (x j)|` for at least one `j : Fin 3`. -/
theorem exists_le_abs_sub_affine_of_three_alternating (l₀ l : ℝ →ᵃ[ℝ] ℝ) {x : Fin 3 → ℝ}
    (hx : StrictMono x) (y : Fin 3 → ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {μ : ℝ}
    (halt : ∀ j : Fin 3, μ ≤ σ * (-1) ^ (j : ℕ) * (y j - l₀ (x j))) :
    ∃ j : Fin 3, μ ≤ |y j - l (x j)| := by
  by_contra! hlt
  have hx01 : 0 < x 1 - x 0 := sub_pos.mpr (hx (by decide : (0 : Fin 3) < 1))
  have hx12 : 0 < x 2 - x 1 := sub_pos.mpr (hx (by decide : (1 : Fin 3) < 2))
  have hx02 : 0 < x 2 - x 0 := by linarith
  have h0_lo : μ ≤ σ * (y 0 - l₀ (x 0)) := by simpa using halt 0
  have h1_lo : μ ≤ -(σ * (y 1 - l₀ (x 1))) := by simpa [neg_mul] using halt 1
  have h2_lo : μ ≤ σ * (y 2 - l₀ (x 2)) := by simpa using halt 2
  have h0_hi : σ * (y 0 - l (x 0)) < μ := (pos_sign_le_abs hσ).trans_lt (hlt 0)
  have h1_hi : -(σ * (y 1 - l (x 1))) < μ := (neg_sign_le_abs hσ).trans_lt (hlt 1)
  have h2_hi : σ * (y 2 - l (x 2)) < μ := (pos_sign_le_abs hσ).trans_lt (hlt 2)
  have hd0 : 0 < σ * (l (x 0) - l₀ (x 0)) := by linarith
  have hd1 : σ * (l (x 1) - l₀ (x 1)) < 0 := by linarith
  have hd2 : 0 < σ * (l (x 2) - l₀ (x 2)) := by linarith
  have hcol0 := realAffine_collinear_identity l₀ (x 0) (x 1) (x 2)
  have hcol := realAffine_collinear_identity l (x 0) (x 1) (x 2)
  have hcomb : (x 1 - x 0) * (σ * (l (x 2) - l₀ (x 2))) +
      (x 2 - x 1) * (σ * (l (x 0) - l₀ (x 0))) =
      (x 2 - x 0) * (σ * (l (x 1) - l₀ (x 1))) := by
    linear_combination σ * hcol - σ * hcol0
  have hlhs_pos : 0 < (x 1 - x 0) * (σ * (l (x 2) - l₀ (x 2))) +
      (x 2 - x 1) * (σ * (l (x 0) - l₀ (x 0))) :=
    add_pos (mul_pos hx01 hd2) (mul_pos hx12 hd0)
  have hrhs_neg : (x 2 - x 0) * (σ * (l (x 1) - l₀ (x 1))) < 0 :=
    mul_neg_of_pos_of_neg hx02 hd1
  linarith

/-- **Left knot-crossing inequality**: for real affine maps `l₁, l : ℝ →ᵃ[ℝ] ℝ` and points
`t₁ < t₂ < θ`, if `l t₁ < l₁ t₁` and `l₁ t₂ < l t₂`, then `l₁ θ < l θ`. -/
theorem affine_lt_at_knot_of_left_cross (l₁ l : ℝ →ᵃ[ℝ] ℝ) {t₁ t₂ θ : ℝ} (ht₁₂ : t₁ < t₂)
    (ht₂θ : t₂ < θ) (h₁ : l t₁ < l₁ t₁) (h₂ : l₁ t₂ < l t₂) :
    l₁ θ < l θ := by
  have hcol₁ := realAffine_collinear_identity l₁ t₁ t₂ θ
  have hcol := realAffine_collinear_identity l t₁ t₂ θ
  have hcomb : (t₂ - t₁) * (l θ - l₁ θ) =
      (θ - t₁) * (l t₂ - l₁ t₂) + (θ - t₂) * (l₁ t₁ - l t₁) := by
    linear_combination hcol - hcol₁
  have hrhs_pos : 0 < (θ - t₁) * (l t₂ - l₁ t₂) + (θ - t₂) * (l₁ t₁ - l t₁) :=
    add_pos (mul_pos (by linarith) (sub_pos.mpr h₂)) (mul_pos (sub_pos.mpr ht₂θ) (sub_pos.mpr h₁))
  have hpos : 0 < l θ - l₁ θ :=
    pos_of_mul_pos_right (hrhs_pos.trans_eq hcomb.symm) (sub_pos.mpr ht₁₂).le
  linarith

/-- **Right knot-crossing inequality**: for real affine maps `l₂, l : ℝ →ᵃ[ℝ] ℝ` and points
`θ < t₃ < t₄`, if `l t₃ < l₂ t₃` and `l₂ t₄ < l t₄`, then `l θ < l₂ θ`. -/
theorem affine_gt_at_knot_of_right_cross (l₂ l : ℝ →ᵃ[ℝ] ℝ) {θ t₃ t₄ : ℝ} (hθt₃ : θ < t₃)
    (ht₃₄ : t₃ < t₄) (h₃ : l t₃ < l₂ t₃) (h₄ : l₂ t₄ < l t₄) :
    l θ < l₂ θ := by
  have hcol₂ := realAffine_collinear_identity l₂ θ t₃ t₄
  have hcol := realAffine_collinear_identity l θ t₃ t₄
  have hcomb : (t₄ - t₃) * (l₂ θ - l θ) =
      (t₄ - θ) * (l₂ t₃ - l t₃) + (t₃ - θ) * (l t₄ - l₂ t₄) := by
    linear_combination hcol₂ - hcol
  have hrhs_pos : 0 < (t₄ - θ) * (l₂ t₃ - l t₃) + (t₃ - θ) * (l t₄ - l₂ t₄) :=
    add_pos (mul_pos (by linarith) (sub_pos.mpr h₃)) (mul_pos (sub_pos.mpr hθt₃) (sub_pos.mpr h₄))
  have hpos : 0 < l₂ θ - l θ :=
    pos_of_mul_pos_right (hrhs_pos.trans_eq hcomb.symm) (sub_pos.mpr ht₃₄).le
  linarith

/-- **General four-point free-knot de la Vallée Poussin lower bound**: if `l₀, l₁, l₂ : ℝ →ᵃ[ℝ] ℝ`
are real affine maps with `l₁ θ = l₂ θ`, `x : Fin 4 → ℝ` is strictly increasing, `σ ∈ {1, -1}`,
and `μ ≤ σ * (-1)^j * (y j - l₀ (x j))` for all `j : Fin 4`, then the continuous two-piece spline
`t ↦ if t ≤ θ then l₁ t else l₂ t` satisfies
`μ ≤ |y j - (if x j ≤ θ then l₁ (x j) else l₂ (x j))|` for at least one `j : Fin 4`. -/
theorem exists_le_abs_sub_joined_affine_of_four_alternating (l₀ l₁ l₂ : ℝ →ᵃ[ℝ] ℝ) {θ : ℝ}
    (hjoin : l₁ θ = l₂ θ) {x : Fin 4 → ℝ} (hx : StrictMono x) (y : Fin 4 → ℝ) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {μ : ℝ}
    (halt : ∀ j : Fin 4, μ ≤ σ * (-1) ^ (j : ℕ) * (y j - l₀ (x j))) :
    ∃ j : Fin 4, μ ≤ |y j - (if x j ≤ θ then l₁ (x j) else l₂ (x j))| := by
  by_contra! hlt
  by_cases hx2θ : x 2 ≤ θ
  · let xL : Fin 3 → ℝ := fun k ↦ x k.castSucc
    let yL : Fin 3 → ℝ := fun k ↦ y k.castSucc
    have hxL : StrictMono xL := fun a b hab ↦ hx (Fin.castSucc_lt_castSucc_iff.mpr hab)
    obtain ⟨k, hk⟩ := exists_le_abs_sub_affine_of_three_alternating l₀ l₁ hxL yL hσ
      (fun k ↦ by simpa [xL, yL, Fin.val_castSucc] using halt k.castSucc)
    have hk_le : x k.castSucc ≤ θ :=
      (hx.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last k))).trans hx2θ
    have hk_lt := hlt k.castSucc
    rw [joined_affine_eval_left l₁ l₂ hk_le] at hk_lt
    exact hk.not_gt hk_lt
  · push Not at hx2θ
    by_cases hθx1 : θ ≤ x 1
    · let xR : Fin 3 → ℝ := fun k ↦ x k.succ
      let yR : Fin 3 → ℝ := fun k ↦ y k.succ
      have hxR : StrictMono xR := fun a b hab ↦ hx (Fin.succ_lt_succ_iff.mpr hab)
      have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
      have haltR : ∀ k : Fin 3, μ ≤ (-σ) * (-1) ^ (k : ℕ) * (yR k - l₀ (xR k)) := by
        intro k
        have hk := halt k.succ
        rw [Fin.val_succ, pow_succ] at hk
        exact hk.trans_eq (by dsimp [xR, yR]; ring)
      obtain ⟨k, hk⟩ := exists_le_abs_sub_affine_of_three_alternating l₀ l₂ hxR yR hσ' haltR
      have hk_ge : θ ≤ x k.succ :=
        hθx1.trans (hx.monotone (Fin.succ_le_succ_iff.mpr (Fin.zero_le k)))
      have hk_lt := hlt k.succ
      rw [joined_affine_eval_right hjoin hk_ge] at hk_lt
      exact hk.not_gt hk_lt
    · push Not at hθx1
      have h0_lo : μ ≤ σ * (y 0 - l₀ (x 0)) := by simpa using halt 0
      have h1_lo : μ ≤ -(σ * (y 1 - l₀ (x 1))) := by simpa [neg_mul] using halt 1
      have h2_lo : μ ≤ σ * (y 2 - l₀ (x 2)) := by simpa using halt 2
      have h3_lo : μ ≤ -(σ * (y 3 - l₀ (x 3))) := by
        have h3 := halt 3
        norm_num at h3
        linarith
      have hx0_le : x 0 ≤ θ := (hx (by decide : (0 : Fin 4) < 1)).le.trans hθx1.le
      have hx3_ge : θ ≤ x 3 := hx2θ.le.trans (hx (by decide : (2 : Fin 4) < 3)).le
      have h0_lt := hlt 0; rw [joined_affine_eval_left l₁ l₂ hx0_le] at h0_lt
      have h1_lt := hlt 1; rw [joined_affine_eval_left l₁ l₂ hθx1.le] at h1_lt
      have h2_lt := hlt 2; rw [joined_affine_eval_right hjoin hx2θ.le] at h2_lt
      have h3_lt := hlt 3; rw [joined_affine_eval_right hjoin hx3_ge] at h3_lt
      have h0_hi : σ * (y 0 - l₁ (x 0)) < μ := (pos_sign_le_abs hσ).trans_lt h0_lt
      have h1_hi : -(σ * (y 1 - l₁ (x 1))) < μ := (neg_sign_le_abs hσ).trans_lt h1_lt
      have h2_hi : σ * (y 2 - l₂ (x 2)) < μ := (pos_sign_le_abs hσ).trans_lt h2_lt
      have h3_hi : -(σ * (y 3 - l₂ (x 3))) < μ := (neg_sign_le_abs hσ).trans_lt h3_lt
      have hcrossL := affine_lt_at_knot_of_left_cross (scaleRealAffine σ l₁)
        (scaleRealAffine σ l₀) (hx (by decide : (0 : Fin 4) < 1)) hθx1
        (by simp only [scaleRealAffine_apply]; linarith)
        (by simp only [scaleRealAffine_apply]; linarith)
      have hcrossR := affine_gt_at_knot_of_right_cross (scaleRealAffine σ l₂)
        (scaleRealAffine σ l₀) hx2θ (hx (by decide : (2 : Fin 4) < 3))
        (by simp only [scaleRealAffine_apply]; linarith)
        (by simp only [scaleRealAffine_apply]; linarith)
      simp only [scaleRealAffine_apply] at hcrossL hcrossR
      linarith [congrArg (σ * ·) hjoin]

/-- **Sharp knot-location lower bound under a strict fourth alternating residual**: if
`l₀, l₁, l₂ : ℝ →ᵃ[ℝ] ℝ` satisfy `l₁ θ = l₂ θ`, `x : Fin 4 → ℝ` is strictly increasing,
`σ ∈ {1, -1}`, `μ ≤ σ * (-1)^j * (y j - l₀ (x j))` for `j = 0, 1, 2`,
`μ < σ * (-1)^3 * (y 3 - l₀ (x 3))` strictly at the fourth point, and the joined two-piece spline
`t ↦ if t ≤ θ then l₁ t else l₂ t` has residual bounded by `μ` at all four nodes, then `x 2 ≤ θ`. -/
theorem knot_ge_of_four_alternating_strict_last (l₀ l₁ l₂ : ℝ →ᵃ[ℝ] ℝ) {θ : ℝ}
    (hjoin : l₁ θ = l₂ θ) {x : Fin 4 → ℝ} (hx : StrictMono x) (y : Fin 4 → ℝ) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {μ : ℝ}
    (halt : ∀ j : Fin 3, μ ≤ σ * (-1) ^ (j : ℕ) * (y j.castSucc - l₀ (x j.castSucc)))
    (hstrict : μ < σ * (-1) ^ 3 * (y 3 - l₀ (x 3)))
    (hle : ∀ j : Fin 4, |y j - (if x j ≤ θ then l₁ (x j) else l₂ (x j))| ≤ μ) :
    x 2 ≤ θ := by
  by_contra hx2θ
  push Not at hx2θ
  have h2_lo : μ ≤ σ * (y 2 - l₀ (x 2)) := by
    have h2 := halt ⟨2, by decide⟩
    norm_num [Fin.castSucc] at h2
    linarith
  have h3_lo : μ < -(σ * (y 3 - l₀ (x 3))) := by
    have h3 := hstrict
    norm_num at h3
    linarith
  have h2_le := hle 2
  have h3_le := hle 3
  rw [joined_affine_eval_right hjoin hx2θ.le] at h2_le
  rw [joined_affine_eval_right hjoin (hx2θ.trans (hx (by decide : (2 : Fin 4) < 3))).le] at h3_le
  have h2_hi : σ * (y 2 - l₂ (x 2)) ≤ μ := (pos_sign_le_abs hσ).trans h2_le
  have h3_hi : -(σ * (y 3 - l₂ (x 3))) ≤ μ := (neg_sign_le_abs hσ).trans h3_le
  have hd2 : 0 ≤ σ * (l₂ (x 2) - l₀ (x 2)) := by linarith
  have hd3 : σ * (l₂ (x 3) - l₀ (x 3)) < 0 := by linarith
  by_cases hθx1 : θ ≤ x 1
  · have h1_lo : μ ≤ -(σ * (y 1 - l₀ (x 1))) := by
      have h1 := halt ⟨1, by decide⟩
      norm_num [Fin.castSucc] at h1
      linarith
    have h1_le := hle 1
    rw [joined_affine_eval_right hjoin hθx1] at h1_le
    have h1_hi : -(σ * (y 1 - l₂ (x 1))) ≤ μ := (neg_sign_le_abs hσ).trans h1_le
    have hd1 : σ * (l₂ (x 1) - l₀ (x 1)) ≤ 0 := by linarith
    have hx12 : 0 < x 2 - x 1 := sub_pos.mpr (hx (by decide : (1 : Fin 4) < 2))
    have hx23 : 0 < x 3 - x 2 := sub_pos.mpr (hx (by decide : (2 : Fin 4) < 3))
    have hx13 : 0 < x 3 - x 1 := by linarith
    have hcol0 := realAffine_collinear_identity l₀ (x 1) (x 2) (x 3)
    have hcol2 := realAffine_collinear_identity l₂ (x 1) (x 2) (x 3)
    have hcomb : (x 2 - x 1) * (σ * (l₂ (x 3) - l₀ (x 3))) +
        (x 3 - x 2) * (σ * (l₂ (x 1) - l₀ (x 1))) =
        (x 3 - x 1) * (σ * (l₂ (x 2) - l₀ (x 2))) := by
      linear_combination σ * hcol2 - σ * hcol0
    have hlhs_neg : (x 2 - x 1) * (σ * (l₂ (x 3) - l₀ (x 3))) +
        (x 3 - x 2) * (σ * (l₂ (x 1) - l₀ (x 1))) < 0 :=
      add_lt_of_lt_of_nonpos (mul_neg_of_pos_of_neg hx12 hd3)
        (mul_nonpos_of_nonneg_of_nonpos hx23.le hd1)
    have hrhs_nonneg : 0 ≤ (x 3 - x 1) * (σ * (l₂ (x 2) - l₀ (x 2))) :=
      mul_nonneg hx13.le hd2
    linarith
  · push Not at hθx1
    have h0_lo : μ ≤ σ * (y 0 - l₀ (x 0)) := by
      have h0 := halt ⟨0, by decide⟩
      norm_num [Fin.castSucc] at h0
      linarith
    have h1_lo : μ ≤ -(σ * (y 1 - l₀ (x 1))) := by
      have h1 := halt ⟨1, by decide⟩
      norm_num [Fin.castSucc] at h1
      linarith
    have hx0_le : x 0 ≤ θ := (hx (by decide : (0 : Fin 4) < 1)).le.trans hθx1.le
    have h0_le := hle 0; rw [joined_affine_eval_left l₁ l₂ hx0_le] at h0_le
    have h1_le := hle 1; rw [joined_affine_eval_left l₁ l₂ hθx1.le] at h1_le
    have h0_hi : σ * (y 0 - l₁ (x 0)) ≤ μ := (pos_sign_le_abs hσ).trans h0_le
    have h1_hi : -(σ * (y 1 - l₁ (x 1))) ≤ μ := (neg_sign_le_abs hσ).trans h1_le
    have hd0 : 0 ≤ σ * (l₁ (x 0) - l₀ (x 0)) := by linarith
    have hd1 : σ * (l₁ (x 1) - l₀ (x 1)) ≤ 0 := by linarith
    have hx01 : 0 < x 1 - x 0 := sub_pos.mpr (hx (by decide : (0 : Fin 4) < 1))
    have hx23 : 0 < x 3 - x 2 := sub_pos.mpr (hx (by decide : (2 : Fin 4) < 3))
    have hcolL0 := realAffine_collinear_identity l₀ (x 0) (x 1) θ
    have hcolL1 := realAffine_collinear_identity l₁ (x 0) (x 1) θ
    have hcombL : (x 1 - x 0) * (σ * (l₁ θ - l₀ θ)) =
        (θ - x 0) * (σ * (l₁ (x 1) - l₀ (x 1))) -
          (θ - x 1) * (σ * (l₁ (x 0) - l₀ (x 0))) := by
      linear_combination σ * hcolL1 - σ * hcolL0
    have hrhsL_nonpos : (θ - x 0) * (σ * (l₁ (x 1) - l₀ (x 1))) -
        (θ - x 1) * (σ * (l₁ (x 0) - l₀ (x 0))) ≤ 0 :=
      sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (by linarith) hd1).trans
        (mul_nonneg (sub_pos.mpr hθx1).le hd0))
    have hdθL : σ * (l₁ θ - l₀ θ) ≤ 0 :=
      nonpos_of_mul_nonpos_right (hcombL.trans_le hrhsL_nonpos) hx01
    have hcolR0 := realAffine_collinear_identity l₀ θ (x 2) (x 3)
    have hcolR2 := realAffine_collinear_identity l₂ θ (x 2) (x 3)
    have hcombR : (x 3 - x 2) * (σ * (l₂ θ - l₀ θ)) =
        (x 3 - θ) * (σ * (l₂ (x 2) - l₀ (x 2))) -
          (x 2 - θ) * (σ * (l₂ (x 3) - l₀ (x 3))) := by
      linear_combination σ * hcolR2 - σ * hcolR0
    have hrhsR_pos : 0 < (x 3 - θ) * (σ * (l₂ (x 2) - l₀ (x 2))) -
        (x 2 - θ) * (σ * (l₂ (x 3) - l₀ (x 3))) := by
      have ht1 : 0 ≤ (x 3 - θ) * (σ * (l₂ (x 2) - l₀ (x 2))) :=
        mul_nonneg (by linarith) hd2
      have ht2 : (x 2 - θ) * (σ * (l₂ (x 3) - l₀ (x 3))) < 0 :=
        mul_neg_of_pos_of_neg (sub_pos.mpr hx2θ) hd3
      linarith
    have hdθR : 0 < σ * (l₂ θ - l₀ θ) :=
      pos_of_mul_pos_right (hrhsR_pos.trans_eq hcombR.symm) hx23.le
    linarith [congrArg (σ * ·) hjoin]

/-- **Continuous four-point affine alternating lower bound on `bestOneKnotError`**: if
`x : Fin 4 → ℝ` is strictly increasing in `Set.Icc c d`, `l₀ : ℝ →ᵃ[ℝ] ℝ` is an affine map,
`σ ∈ {1, -1}`, and `μ ≤ σ * (-1)^j * (f (x j) - l₀ (x j))` for all `j : Fin 4`, then
`μ ≤ bestOneKnotError c d f`. -/
theorem le_bestOneKnotError_of_four_alternating_affine {c d : ℝ} (f : C(Set.Icc c d, ℝ))
    {x : Fin 4 → ℝ} (hx_mono : StrictMono x) (hx : ∀ j : Fin 4, x j ∈ Set.Icc c d)
    (l₀ : ℝ →ᵃ[ℝ] ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {μ : ℝ}
    (halt : ∀ j : Fin 4, μ ≤ σ * (-1) ^ (j : ℕ) * (f ⟨x j, hx j⟩ - l₀ (x j))) :
    μ ≤ bestOneKnotError c d f := by
  have hcd : c ≤ d := (hx 0).1.trans (hx 0).2
  rw [le_bestOneKnotError_iff hcd f]
  intro a₀ a₁ a₂ θ hθ
  let l₁ : ℝ →ᵃ[ℝ] ℝ := mkRealAffine a₁ (a₀ - a₁ * c)
  let l₂ : ℝ →ᵃ[ℝ] ℝ := mkRealAffine (a₁ + a₂) (a₀ - a₁ * c - a₂ * θ)
  have hjoin : l₁ θ = l₂ θ := by simp [l₁, l₂]; ring
  obtain ⟨j, hj⟩ := exists_le_abs_sub_joined_affine_of_four_alternating l₀ l₁ l₂ hjoin hx_mono
    (fun j ↦ f ⟨x j, hx j⟩) hσ halt
  have heval : oneKnotSpline c a₀ a₁ a₂ θ (x j) = if x j ≤ θ then l₁ (x j) else l₂ (x j) :=
    oneKnotSpline_eq_ite_affine hθ (hx j) a₀ a₁ a₂
  rw [← heval, abs_sub_comm] at hj
  refine hj.trans ?_
  simpa [Real.norm_eq_abs] using
    ContinuousMap.norm_coe_le_norm (oneKnotSplineMap c d a₀ a₁ a₂ θ - f) ⟨x j, hx j⟩

/-- **Discretised four-point affine alternating lower bound on `bestDiscreteOneKnotError`**: if
`idx : Fin 4 → Fin N` selects four strictly increasing grid points `t (idx j) ∈ Set.Icc c d`,
`l₀ : ℝ →ᵃ[ℝ] ℝ` is an affine map, `σ ∈ {1, -1}`, and
`μ ≤ σ * (-1)^j * (f (t (idx j)) - l₀ (t (idx j)))` for all `j : Fin 4`, then
`μ ≤ bestDiscreteOneKnotError c d hN t f`. -/
theorem le_bestDiscreteOneKnotError_of_four_alternating_affine {c d : ℝ} {N : ℕ} (hN : 0 < N)
    (t : Fin N → ℝ) (f : ℝ → ℝ) {idx : Fin 4 → Fin N} (hmono : StrictMono (t ∘ idx))
    (ht_cd : ∀ j : Fin 4, t (idx j) ∈ Set.Icc c d) (l₀ : ℝ →ᵃ[ℝ] ℝ) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {μ : ℝ}
    (halt : ∀ j : Fin 4, μ ≤ σ * (-1) ^ (j : ℕ) * (f (t (idx j)) - l₀ (t (idx j)))) :
    μ ≤ bestDiscreteOneKnotError c d hN t f := by
  have hcd : c ≤ d := (ht_cd 0).1.trans (ht_cd 0).2
  rw [le_bestDiscreteOneKnotError_iff hcd hN t f]
  intro a₀ a₁ a₂ θ hθ
  let l₁ : ℝ →ᵃ[ℝ] ℝ := mkRealAffine a₁ (a₀ - a₁ * c)
  let l₂ : ℝ →ᵃ[ℝ] ℝ := mkRealAffine (a₁ + a₂) (a₀ - a₁ * c - a₂ * θ)
  have hjoin : l₁ θ = l₂ θ := by simp [l₁, l₂]; ring
  obtain ⟨j, hj⟩ := exists_le_abs_sub_joined_affine_of_four_alternating l₀ l₁ l₂ hjoin hmono
    (fun j ↦ f (t (idx j))) hσ halt
  change μ ≤ |f (t (idx j)) - (if t (idx j) ≤ θ then l₁ (t (idx j)) else l₂ (t (idx j)))| at hj
  have heval : oneKnotSpline c a₀ a₁ a₂ θ (t (idx j)) =
      if t (idx j) ≤ θ then l₁ (t (idx j)) else l₂ (t (idx j)) :=
    oneKnotSpline_eq_ite_affine hθ (ht_cd j) a₀ a₁ a₂
  rw [← heval, abs_sub_comm] at hj
  exact hj.trans (abs_sub_le_discreteChebyshevDev hN t (oneKnotSpline c a₀ a₁ a₂ θ) f (idx j))

/-! ### 3. Sufficient Optimality Conditions (Continuous and Discretised) -/

private lemma signed_residual_of_alternating_eq {σ y z μ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ)
    (heq : y - z = σ * (-1) ^ k * μ) : μ = σ * (-1) ^ k * (y - z) := by
  have hmul : σ * (-1) ^ k * (y - z) = (σ * (-1) ^ k) ^ 2 * μ := by rw [heq]; ring
  rw [hmul, ← sq_abs, abs_sign_mul_negOnePow hσ k, one_pow, one_mul]

/-- **Sufficient optimality condition (two-subinterval alternation, continuous)**: if `θ ∈ [c, d]`
and `oneKnotSplineMap c d a₀ a₁ a₂ θ` has at least three alternating extreme points for `f` on
both `[c, θ]` and `[θ, d]`, then `(a₀, a₁, a₂, θ)` is a best uniform one-knot linear spline
approximant to `f` on `[c, d]`. -/
theorem isBestOneKnotSpline_of_subinterval_alternating {c d a₀ a₁ a₂ θ : ℝ}
    {f : C(Set.Icc c d, ℝ)} (hθ : θ ∈ Set.Icc c d)
    (halt₁ : HasAtLeastAlternatingPointsOn c θ 3 f (oneKnotSplineMap c d a₀ a₁ a₂ θ))
    (halt₂ : HasAtLeastAlternatingPointsOn θ d 3 f (oneKnotSplineMap c d a₀ a₁ a₂ θ)) :
    IsBestOneKnotSpline c d f a₀ a₁ a₂ θ := by
  rw [isBestOneKnotSpline_iff_forall_le]
  refine ⟨hθ, fun a₀' a₁' a₂' θ' hθ' ↦ ?_⟩
  set s := oneKnotSplineMap c d a₀ a₁ a₂ θ
  set s' := oneKnotSplineMap c d a₀' a₁' a₂' θ'
  rcases le_total θ θ' with hθθ' | hθ'θ
  · obtain ⟨x, hx_cd, σ, hx_mono, hx_cθ, hσ, halt⟩ := hasAtLeastAlternatingPointsOn_iff.mp halt₁
    let l₀ : ℝ →ᵃ[ℝ] ℝ := mkRealAffine a₁ (a₀ - a₁ * c)
    let l' : ℝ →ᵃ[ℝ] ℝ := mkRealAffine a₁' (a₀' - a₁' * c)
    have halt' : ∀ j : Fin 3,
        ‖s - f‖ ≤ σ * (-1) ^ (j : ℕ) * (f ⟨x j, hx_cd j⟩ - l₀ (x j)) := fun j ↦ by
      have hsj : s ⟨x j, hx_cd j⟩ = l₀ (x j) := by
        simp only [s, l₀, oneKnotSplineMap_apply, oneKnotSpline_of_mem_left (hx_cθ j),
          mkRealAffine_apply]; ring
      exact (signed_residual_of_alternating_eq hσ j (hsj ▸ halt j)).le
    obtain ⟨j, hj⟩ := exists_le_abs_sub_affine_of_three_alternating l₀ l' hx_mono
      (fun j ↦ f ⟨x j, hx_cd j⟩) hσ halt'
    have hs'j : s' ⟨x j, hx_cd j⟩ = l' (x j) := by
      have hmem : x j ∈ Set.Icc c θ' := ⟨(hx_cθ j).1, (hx_cθ j).2.trans hθθ'⟩
      simp only [s', l', oneKnotSplineMap_apply, oneKnotSpline_of_mem_left hmem,
        mkRealAffine_apply]; ring
    rw [← hs'j, abs_sub_comm] at hj
    exact hj.trans (by simpa [Real.norm_eq_abs] using
      ContinuousMap.norm_coe_le_norm (s' - f) ⟨x j, hx_cd j⟩)
  · obtain ⟨x, hx_cd, σ, hx_mono, hx_θd, hσ, halt⟩ := hasAtLeastAlternatingPointsOn_iff.mp halt₂
    let l₀ : ℝ →ᵃ[ℝ] ℝ := mkRealAffine (a₁ + a₂) (a₀ - a₁ * c - a₂ * θ)
    let l' : ℝ →ᵃ[ℝ] ℝ := mkRealAffine (a₁' + a₂') (a₀' - a₁' * c - a₂' * θ')
    have halt' : ∀ j : Fin 3,
        ‖s - f‖ ≤ σ * (-1) ^ (j : ℕ) * (f ⟨x j, hx_cd j⟩ - l₀ (x j)) := fun j ↦ by
      have hsj : s ⟨x j, hx_cd j⟩ = l₀ (x j) := by
        simp only [s, l₀, oneKnotSplineMap_apply, oneKnotSpline_of_mem_right hθ.1 (hx_θd j),
          mkRealAffine_apply]; ring
      exact (signed_residual_of_alternating_eq hσ j (hsj ▸ halt j)).le
    obtain ⟨j, hj⟩ := exists_le_abs_sub_affine_of_three_alternating l₀ l' hx_mono
      (fun j ↦ f ⟨x j, hx_cd j⟩) hσ halt'
    have hs'j : s' ⟨x j, hx_cd j⟩ = l' (x j) := by
      have hmem : x j ∈ Set.Icc θ' d := ⟨hθ'θ.trans (hx_θd j).1, (hx_θd j).2⟩
      simp only [s', l', oneKnotSplineMap_apply, oneKnotSpline_of_mem_right hθ'.1 hmem,
        mkRealAffine_apply]; ring
    rw [← hs'j, abs_sub_comm] at hj
    exact hj.trans (by simpa [Real.norm_eq_abs] using
      ContinuousMap.norm_coe_le_norm (s' - f) ⟨x j, hx_cd j⟩)

/-- **Sufficient optimality condition (single-piece four-point alternation, continuous)**: if
`θ ∈ [c, d]`, `oneKnotSpline c a₀ a₁ a₂ θ` consists of a single affine piece on `[c, d]`, and
`oneKnotSplineMap c d a₀ a₁ a₂ θ` has at least four alternating extreme points for `f` on `[c, d]`,
then `(a₀, a₁, a₂, θ)` is a best uniform one-knot linear spline approximant to `f` on `[c, d]`. -/
theorem isBestOneKnotSpline_of_single_piece_four_alternating {c d a₀ a₁ a₂ θ : ℝ}
    {f : C(Set.Icc c d, ℝ)} (hθ : θ ∈ Set.Icc c d)
    (hsingle : IsSinglePieceOn c d (oneKnotSpline c a₀ a₁ a₂ θ))
    (halt : HasAtLeastAlternatingPointsOn c d 4 f (oneKnotSplineMap c d a₀ a₁ a₂ θ)) :
    IsBestOneKnotSpline c d f a₀ a₁ a₂ θ := by
  obtain ⟨l₀, hl₀⟩ := isSinglePieceOn_iff.mp hsingle
  obtain ⟨x, hx_cd, σ, hx_mono, -, hσ, halt_eq⟩ := hasAtLeastAlternatingPointsOn_iff.mp halt
  set s := oneKnotSplineMap c d a₀ a₁ a₂ θ
  have halt_le : ∀ j : Fin 4,
      ‖s - f‖ ≤ σ * (-1) ^ (j : ℕ) * (f ⟨x j, hx_cd j⟩ - l₀ (x j)) := fun j ↦ by
    have hsj : s ⟨x j, hx_cd j⟩ = l₀ (x j) := by simpa [s] using hl₀ (hx_cd j)
    exact (signed_residual_of_alternating_eq hσ j (hsj ▸ halt_eq j)).le
  exact isBestOneKnotSpline_iff.mpr ⟨hθ, le_antisymm
    (bestOneKnotError_le f a₀ a₁ a₂ hθ)
    (le_bestOneKnotError_of_four_alternating_affine f hx_mono hx_cd l₀ hσ halt_le) |>.symm⟩

/-- **Combined sufficient optimality theorem (continuous)**: a one-knot linear spline
`oneKnotSpline c a₀ a₁ a₂ θ` on `[c, d]` is optimal for `f : C(Set.Icc c d, ℝ)` whenever either
(1) it consists of two distinct affine pieces at `θ` and has at least three alternating extreme
points on each subinterval `[c, θ]` and `[θ, d]`, or (2) `θ ∈ [c, d]`, it consists of a single
affine piece on `[c, d]`, and it has at least four alternating extreme points on `[c, d]`. -/
theorem isBestOneKnotSpline_of_sufficient_conditions {c d a₀ a₁ a₂ θ : ℝ}
    {f : C(Set.Icc c d, ℝ)}
    (hsuff :
      (HasTwoDistinctPiecesOn c d θ (oneKnotSpline c a₀ a₁ a₂ θ) ∧
        HasAtLeastAlternatingPointsOn c θ 3 f (oneKnotSplineMap c d a₀ a₁ a₂ θ) ∧
        HasAtLeastAlternatingPointsOn θ d 3 f (oneKnotSplineMap c d a₀ a₁ a₂ θ)) ∨
      (θ ∈ Set.Icc c d ∧ IsSinglePieceOn c d (oneKnotSpline c a₀ a₁ a₂ θ) ∧
        HasAtLeastAlternatingPointsOn c d 4 f (oneKnotSplineMap c d a₀ a₁ a₂ θ))) :
    IsBestOneKnotSpline c d f a₀ a₁ a₂ θ := by
  rcases hsuff with ⟨htwo, halt₁, halt₂⟩ | ⟨hθ, hsingle, halt⟩
  · exact isBestOneKnotSpline_of_subinterval_alternating
      (Set.Ioo_subset_Icc_self (hasTwoDistinctPiecesOn_iff.mp htwo).1) halt₁ halt₂
  · exact isBestOneKnotSpline_of_single_piece_four_alternating hθ hsingle halt

/-- **Sufficient optimality condition (two-subinterval alternation, discretised)**: on a nonempty
finite grid `t : Fin N → ℝ` (`0 < N`), if `θ ∈ [c, d]` and `oneKnotSpline c a₀ a₁ a₂ θ` has at
least three alternating extreme grid points for `f` in `[c, θ]` and in `[θ, d]`, then
`(a₀, a₁, a₂, θ)` attains `bestDiscreteOneKnotError c d hN t f`. -/
theorem isBestDiscreteOneKnotSpline_of_subinterval_alternating {c d a₀ a₁ a₂ θ : ℝ} {N : ℕ}
    (hN : 0 < N) {t : Fin N → ℝ} {f : ℝ → ℝ} (hθ : θ ∈ Set.Icc c d)
    (halt₁ : HasAtLeastDiscreteAlternatingPointsOn hN t c θ 3 f (oneKnotSpline c a₀ a₁ a₂ θ))
    (halt₂ : HasAtLeastDiscreteAlternatingPointsOn hN t θ d 3 f (oneKnotSpline c a₀ a₁ a₂ θ)) :
    IsBestDiscreteOneKnotSpline c d hN t f a₀ a₁ a₂ θ := by
  rw [isBestDiscreteOneKnotSpline_iff_forall_le]
  refine ⟨hθ, fun a₀' a₁' a₂' θ' hθ' ↦ ?_⟩
  set s := oneKnotSpline c a₀ a₁ a₂ θ
  set s' := oneKnotSpline c a₀' a₁' a₂' θ'
  set dev := discreteChebyshevDev hN t s f
  rcases le_total θ θ' with hθθ' | hθ'θ
  · obtain ⟨idx, σ, hmono, h_cθ, hσ, halt⟩ := hasAtLeastDiscreteAlternatingPointsOn_iff.mp halt₁
    let l₀ : ℝ →ᵃ[ℝ] ℝ := mkRealAffine a₁ (a₀ - a₁ * c)
    let l' : ℝ →ᵃ[ℝ] ℝ := mkRealAffine a₁' (a₀' - a₁' * c)
    have halt' : ∀ j : Fin 3,
        dev ≤ σ * (-1) ^ (j : ℕ) * (f (t (idx j)) - l₀ (t (idx j))) := fun j ↦ by
      have hsj : s (t (idx j)) = l₀ (t (idx j)) := by
        simp only [s, l₀, oneKnotSpline_of_mem_left (h_cθ j), mkRealAffine_apply]; ring
      exact (signed_residual_of_alternating_eq hσ j (hsj ▸ halt j)).le
    obtain ⟨j, hj⟩ := exists_le_abs_sub_affine_of_three_alternating l₀ l' hmono
      (fun j ↦ f (t (idx j))) hσ halt'
    change dev ≤ |f (t (idx j)) - l' (t (idx j))| at hj
    have hs'j : s' (t (idx j)) = l' (t (idx j)) := by
      have hmem : t (idx j) ∈ Set.Icc c θ' := ⟨(h_cθ j).1, (h_cθ j).2.trans hθθ'⟩
      simp only [s', l', oneKnotSpline_of_mem_left hmem, mkRealAffine_apply]; ring
    rw [← hs'j, abs_sub_comm] at hj
    exact hj.trans (abs_sub_le_discreteChebyshevDev hN t s' f (idx j))
  · obtain ⟨idx, σ, hmono, h_θd, hσ, halt⟩ := hasAtLeastDiscreteAlternatingPointsOn_iff.mp halt₂
    let l₀ : ℝ →ᵃ[ℝ] ℝ := mkRealAffine (a₁ + a₂) (a₀ - a₁ * c - a₂ * θ)
    let l' : ℝ →ᵃ[ℝ] ℝ := mkRealAffine (a₁' + a₂') (a₀' - a₁' * c - a₂' * θ')
    have halt' : ∀ j : Fin 3,
        dev ≤ σ * (-1) ^ (j : ℕ) * (f (t (idx j)) - l₀ (t (idx j))) := fun j ↦ by
      have hsj : s (t (idx j)) = l₀ (t (idx j)) := by
        simp only [s, l₀, oneKnotSpline_of_mem_right hθ.1 (h_θd j), mkRealAffine_apply]; ring
      exact (signed_residual_of_alternating_eq hσ j (hsj ▸ halt j)).le
    obtain ⟨j, hj⟩ := exists_le_abs_sub_affine_of_three_alternating l₀ l' hmono
      (fun j ↦ f (t (idx j))) hσ halt'
    change dev ≤ |f (t (idx j)) - l' (t (idx j))| at hj
    have hs'j : s' (t (idx j)) = l' (t (idx j)) := by
      have hmem : t (idx j) ∈ Set.Icc θ' d := ⟨hθ'θ.trans (h_θd j).1, (h_θd j).2⟩
      simp only [s', l', oneKnotSpline_of_mem_right hθ'.1 hmem, mkRealAffine_apply]; ring
    rw [← hs'j, abs_sub_comm] at hj
    exact hj.trans (abs_sub_le_discreteChebyshevDev hN t s' f (idx j))

/-- **Sufficient optimality condition (single-piece four-point alternation, discretised)**: on a
nonempty finite grid `t : Fin N → ℝ` (`0 < N`), if `θ ∈ [c, d]`, `oneKnotSpline c a₀ a₁ a₂ θ`
consists of a single affine piece on `[c, d]`, and `oneKnotSpline c a₀ a₁ a₂ θ` has at least four
alternating extreme grid points for `f` in `[c, d]`, then `(a₀, a₁, a₂, θ)` attains
`bestDiscreteOneKnotError c d hN t f`. -/
theorem isBestDiscreteOneKnotSpline_of_single_piece_four_alternating {c d a₀ a₁ a₂ θ : ℝ} {N : ℕ}
    (hN : 0 < N) {t : Fin N → ℝ} {f : ℝ → ℝ} (hθ : θ ∈ Set.Icc c d)
    (hsingle : IsSinglePieceOn c d (oneKnotSpline c a₀ a₁ a₂ θ))
    (halt : HasAtLeastDiscreteAlternatingPointsOn hN t c d 4 f (oneKnotSpline c a₀ a₁ a₂ θ)) :
    IsBestDiscreteOneKnotSpline c d hN t f a₀ a₁ a₂ θ := by
  obtain ⟨l₀, hl₀⟩ := isSinglePieceOn_iff.mp hsingle
  obtain ⟨idx, σ, hmono, ht_cd, hσ, halt_eq⟩ := hasAtLeastDiscreteAlternatingPointsOn_iff.mp halt
  set s := oneKnotSpline c a₀ a₁ a₂ θ
  set dev := discreteChebyshevDev hN t s f
  have halt_le : ∀ j : Fin 4,
      dev ≤ σ * (-1) ^ (j : ℕ) * (f (t (idx j)) - l₀ (t (idx j))) := fun j ↦ by
    have hsj : s (t (idx j)) = l₀ (t (idx j)) := hl₀ (ht_cd j)
    exact (signed_residual_of_alternating_eq hσ j (hsj ▸ halt_eq j)).le
  exact isBestDiscreteOneKnotSpline_iff.mpr ⟨hθ, le_antisymm
    (bestDiscreteOneKnotError_le hN t f a₀ a₁ a₂ hθ)
    (le_bestDiscreteOneKnotError_of_four_alternating_affine hN t f hmono ht_cd l₀ hσ halt_le)
    |>.symm⟩

/-- **Combined sufficient optimality theorem (discretised)**: on a nonempty finite grid
`t : Fin N → ℝ` (`0 < N`), a one-knot linear spline `oneKnotSpline c a₀ a₁ a₂ θ` on `[c, d]`
attains `bestDiscreteOneKnotError c d hN t f` whenever either (1) it consists of two distinct
affine pieces at `θ` and has at least three alternating extreme grid points in both `[c, θ]` and
`[θ, d]`, or (2) `θ ∈ [c, d]`, it consists of a single affine piece on `[c, d]`, and it has at
least four alternating extreme grid points in `[c, d]`. -/
theorem isBestDiscreteOneKnotSpline_of_sufficient_conditions {c d a₀ a₁ a₂ θ : ℝ} {N : ℕ}
    (hN : 0 < N) {t : Fin N → ℝ} {f : ℝ → ℝ}
    (hsuff :
      (HasTwoDistinctPiecesOn c d θ (oneKnotSpline c a₀ a₁ a₂ θ) ∧
        HasAtLeastDiscreteAlternatingPointsOn hN t c θ 3 f (oneKnotSpline c a₀ a₁ a₂ θ) ∧
        HasAtLeastDiscreteAlternatingPointsOn hN t θ d 3 f (oneKnotSpline c a₀ a₁ a₂ θ)) ∨
      (θ ∈ Set.Icc c d ∧ IsSinglePieceOn c d (oneKnotSpline c a₀ a₁ a₂ θ) ∧
        HasAtLeastDiscreteAlternatingPointsOn hN t c d 4 f (oneKnotSpline c a₀ a₁ a₂ θ))) :
    IsBestDiscreteOneKnotSpline c d hN t f a₀ a₁ a₂ θ := by
  rcases hsuff with ⟨htwo, halt₁, halt₂⟩ | ⟨hθ, hsingle, halt⟩
  · exact isBestDiscreteOneKnotSpline_of_subinterval_alternating hN
      (Set.Ioo_subset_Icc_self (hasTwoDistinctPiecesOn_iff.mp htwo).1) halt₁ halt₂
  · exact isBestDiscreteOneKnotSpline_of_single_piece_four_alternating hN hθ hsingle halt

/-! ### 4. Concrete Non-Vacuity Benchmarks on `[-1, 1]` -/

/-- Non-vacuity benchmark for the single-piece four-point alternation branch of the sufficient
optimality conditions on `[-1, 1]`: for the cubic Chebyshev polynomial `t ↦ 4 * t^3 - 3 * t`, the
identically zero single-piece spline `oneKnotSpline (-1) 0 0 0 0` equioscillates with residual `1`
at `-1 < -1/2 < 1/2 < 1` and is therefore a best uniform one-knot linear spline approximant with
`bestOneKnotError = 1`. -/
theorem isBestOneKnotSpline_chebyshevThree_zero :
    let f : C(Set.Icc (-1 : ℝ) 1, ℝ) := ⟨fun t ↦ 4 * t.1 ^ 3 - 3 * t.1, by fun_prop⟩
    IsSinglePieceOn (-1) 1 (oneKnotSpline (-1) 0 0 0 0) ∧
      HasAtLeastAlternatingPointsOn (-1) 1 4 f (oneKnotSplineMap (-1) 1 0 0 0 0) ∧
      IsBestOneKnotSpline (-1) 1 f 0 0 0 0 ∧
      bestOneKnotError (-1) 1 f = 1 := by
  intro f
  have hs_zero : oneKnotSplineMap (-1) 1 0 0 0 0 = 0 := by
    ext t; simp [oneKnotSpline_def]
  have hnorm : ‖oneKnotSplineMap (-1) 1 0 0 0 0 - f‖ = 1 := by
    rw [hs_zero, zero_sub, norm_neg]
    refine le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr fun t ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_le]
      have h1 : -1 ≤ 4 * t.1 ^ 3 - 3 * t.1 := by
        have hfac : 4 * t.1 ^ 3 - 3 * t.1 + 1 = (t.1 + 1) * (2 * t.1 - 1) ^ 2 := by ring
        nlinarith [t.2.1, sq_nonneg (2 * t.1 - 1)]
      have h2 : 4 * t.1 ^ 3 - 3 * t.1 ≤ 1 := by
        have hfac : 1 - (4 * t.1 ^ 3 - 3 * t.1) = (1 - t.1) * (2 * t.1 + 1) ^ 2 := by ring
        nlinarith [t.2.2, sq_nonneg (2 * t.1 + 1)]
      exact ⟨h1, h2⟩
    · have hpt := ContinuousMap.norm_coe_le_norm f ⟨1, by norm_num⟩
      have hval : ‖f ⟨1, by norm_num⟩‖ = 1 := by simp [f, Real.norm_eq_abs]; norm_num
      linarith
  have hsingle : IsSinglePieceOn (-1) 1 (oneKnotSpline (-1) 0 0 0 0) :=
    isSinglePieceOn_oneKnotSpline_zero (-1) 1 0 0 0
  have halt : HasAtLeastAlternatingPointsOn (-1) 1 4 f (oneKnotSplineMap (-1) 1 0 0 0 0) := by
    rw [hasAtLeastAlternatingPointsOn_iff, hasAlternatingPointsOn_iff]
    let x : Fin 4 → ℝ := ![-1, -1 / 2, 1 / 2, 1]
    have hx : ∀ j : Fin 4, x j ∈ Set.Icc (-1 : ℝ) 1 := fun j ↦ by
      fin_cases j <;> norm_num [x]
    refine ⟨x, hx, -1, ?_, hx, Or.inr rfl, fun j ↦ ?_⟩
    · intro i k hik
      fin_cases i <;> fin_cases k <;> simp [x] at hik ⊢ <;> norm_num
    · rw [hnorm]
      fin_cases j <;> norm_num [f, x, oneKnotSpline_def]
  have hbest : IsBestOneKnotSpline (-1) 1 f 0 0 0 0 :=
    isBestOneKnotSpline_of_sufficient_conditions (Or.inr ⟨by norm_num, hsingle, halt⟩)
  exact ⟨hsingle, halt, hbest, (isBestOneKnotSpline_iff.mp hbest).2.symm.trans hnorm⟩

/-- Non-vacuity benchmark for the discretised two-subinterval three-point alternation branch of the
sufficient optimality conditions on `[-1, 1]`: on the five-point grid `![-1, -1/2, 0, 1/2, 1]`, for
`f x = |x| + (1 - 32 / 3 * x^2 * (1 - x^2))`, the two-piece spline
`oneKnotSpline (-1) 1 (-1) 2 0` at internal knot `0` alternates with residual `±1` across `[-1, 0]`
and `[0, 1]` and attains `bestDiscreteOneKnotError = 1`. -/
theorem isBestDiscreteOneKnotSpline_twoPiece_grid :
    let t : Fin 5 → ℝ := ![-1, -1 / 2, 0, 1 / 2, 1]
    let f : ℝ → ℝ := fun x ↦ |x| + (1 - 32 / 3 * x ^ 2 * (1 - x ^ 2))
    HasTwoDistinctPiecesOn (-1) 1 0 (oneKnotSpline (-1) 1 (-1) 2 0) ∧
      HasAtLeastDiscreteAlternatingPointsOn (by decide : 0 < 5) t (-1) 0 3 f
        (oneKnotSpline (-1) 1 (-1) 2 0) ∧
      HasAtLeastDiscreteAlternatingPointsOn (by decide : 0 < 5) t 0 1 3 f
        (oneKnotSpline (-1) 1 (-1) 2 0) ∧
      IsBestDiscreteOneKnotSpline (-1) 1 (by decide : 0 < 5) t f 1 (-1) 2 0 ∧
      bestDiscreteOneKnotError (-1) 1 (by decide : 0 < 5) t f = 1 := by
  intro t f
  set s := oneKnotSpline (-1) 1 (-1) 2 0
  have hN : 0 < 5 := by decide
  have hs_abs : ∀ i : Fin 5, s (t i) = |t i| := fun i ↦ by
    fin_cases i <;> norm_num [s, t, oneKnotSpline_def]
  have hdev : discreteChebyshevDev hN t s f = 1 := by
    refine le_antisymm ?_ ?_
    · rw [discreteChebyshevDev_le_iff]
      intro j
      rw [hs_abs j]
      fin_cases j <;> norm_num [t, f]
    · have h0 := abs_sub_le_discreteChebyshevDev hN t s f 2
      rw [hs_abs 2] at h0
      simpa [t, f] using h0
  have htwo : HasTwoDistinctPiecesOn (-1) 1 0 s :=
    (hasTwoDistinctPiecesOn_oneKnotSpline_iff (by norm_num) 1 (-1) 2).mpr (by norm_num)
  have halt₁ : HasAtLeastDiscreteAlternatingPointsOn hN t (-1) 0 3 f s := by
    rw [hasAtLeastDiscreteAlternatingPointsOn_iff, hasDiscreteAlternatingPointsOn_iff]
    let idx₁ : Fin 3 → Fin 5 := ![0, 1, 2]
    refine ⟨idx₁, 1, ?_, ?_, Or.inl rfl, fun j ↦ ?_⟩
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp [t, idx₁] at hab ⊢ <;> norm_num
    · intro j; fin_cases j <;> norm_num [t, idx₁]
    · rw [hdev, hs_abs (idx₁ j)]
      fin_cases j <;> norm_num [t, f, idx₁]
  have halt₂ : HasAtLeastDiscreteAlternatingPointsOn hN t 0 1 3 f s := by
    rw [hasAtLeastDiscreteAlternatingPointsOn_iff, hasDiscreteAlternatingPointsOn_iff]
    let idx₂ : Fin 3 → Fin 5 := ![2, 3, 4]
    refine ⟨idx₂, 1, ?_, ?_, Or.inl rfl, fun j ↦ ?_⟩
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab <;> norm_num [t, idx₂]
    · intro j; fin_cases j <;> norm_num [t, idx₂]
    · rw [hdev, hs_abs (idx₂ j)]
      fin_cases j <;> norm_num [t, f, idx₂]
  have hbest : IsBestDiscreteOneKnotSpline (-1) 1 hN t f 1 (-1) 2 0 :=
    isBestDiscreteOneKnotSpline_of_sufficient_conditions hN (Or.inl ⟨htwo, halt₁, halt₂⟩)
  exact ⟨htwo, halt₁, halt₂, hbest, (isBestDiscreteOneKnotSpline_iff.mp hbest).2.symm.trans hdev⟩

end Papers.arxiv_2404_00008
