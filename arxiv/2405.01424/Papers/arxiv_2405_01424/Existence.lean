module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Jameson Graber, Brady Zimmerman, "A
   Model Problem for First Order Mean Field Games with Discrete Initial Data", arXiv:2405.01424,
   https://arxiv.org/abs/2405.01424, DOI: https://doi.org/10.2140/involve.2026.19.121. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Dynamics.FixedPoints.Basic
public import Papers.arxiv_2405_01424.Structure

import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Existence of Bubble-Height Solutions via Brouwer's Fixed-Point Theorem

Existence of a bubble-height configuration `C ∈ 𝔾` solving `F(C) = a` for every vector `a` with
strictly positive coordinates in the static first-order mean field game with discrete initial data
of P. Jameson Graber and Brady Zimmerman (*A Model Problem for First Order Mean Field Games with
Discrete Initial Data*, `arXiv:2405.01424v2`, Involve 19 (2026), 121–143), proved under standard
Lean axioms.

1. **Brouwer's fixed-point theorem on compact convex subsets of Euclidean space**:
   `exists_isFixedPt_of_compact_convex`.
2. **Truncated positive-orthant geometry, step operator `L`, and `ℓ^1` retraction `P`**:
   `fixedPointStepL`, `exists_radius_l1Norm_fixedPointStepL_lt`, `l1Simplex`, and
   `l1SimplexRetract` (built on `EuclideanSpace.l1Norm`), together with continuity, convexity,
   compactness, and `ℓ^1` contraction outside a large simplex.
3. **Existence of solutions to `F(C) = a` on the effective domain `𝔾`**:
   `exists_mem_bubbleDomain_bubbleMassMap_eq` and `exists_bubbleMassMap_eq`.

## Main declarations

- `Papers.«arxiv-2405.01424».exists_isFixedPt_of_compact_convex`.
- `Papers.«arxiv-2405.01424».fixedPointStepL`, `Papers.«arxiv-2405.01424».fixedPointStepL_nonneg`,
  `Papers.«arxiv-2405.01424».fixedPointStepL_le_add`,
  `Papers.«arxiv-2405.01424».continuous_fixedPointStepL`,
  `Papers.«arxiv-2405.01424».exists_radius_l1Norm_fixedPointStepL_lt`.
- `Papers.«arxiv-2405.01424».l1Simplex`, `Papers.«arxiv-2405.01424».zero_mem_l1Simplex`,
  `Papers.«arxiv-2405.01424».convex_l1Simplex`, `Papers.«arxiv-2405.01424».isClosed_l1Simplex`,
  `Papers.«arxiv-2405.01424».isCompact_l1Simplex`.
- `Papers.«arxiv-2405.01424».l1SimplexRetract`,
  `Papers.«arxiv-2405.01424».continuous_l1SimplexRetract`,
  `Papers.«arxiv-2405.01424».l1Norm_l1SimplexRetract`,
  `Papers.«arxiv-2405.01424».l1SimplexRetract_mem_l1Simplex`.
- `Papers.«arxiv-2405.01424».exists_mem_bubbleDomain_bubbleMassMap_eq`,
  `Papers.«arxiv-2405.01424».exists_bubbleMassMap_eq`.

## Source correspondence

- `GraberZimmerman7-24-2024.tex` (`arXiv:2405.01424v2`):
  - Section 4, Lemma 4.1 (`\label{Brouwer}`, lines 673–675):
    `exists_isFixedPt_of_compact_convex`.
  - Section 4, Proof of Theorem 4.2 (`\label{eq:L1C}`, lines 683–723):
    `fixedPointStepL`, `exists_radius_l1Norm_fixedPointStepL_lt`, `l1Simplex`,
    `convex_l1Simplex`, `isCompact_l1Simplex`, `l1SimplexRetract`,
    `continuous_l1SimplexRetract`, `l1Norm_l1SimplexRetract`,
    `l1SimplexRetract_mem_l1Simplex` (using `EuclideanSpace.l1Norm`).
  - Section 4, Theorem 4.2 (`\label{MAIN}`, lines 677–754):
    `exists_mem_bubbleDomain_bubbleMassMap_eq`, `exists_bubbleMassMap_eq`.
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2405_01424

variable {n : ℕ}

/-! ### 1. Brouwer's fixed-point theorem on Euclidean space -/

/-- Every continuous self-map of a nonempty compact convex subset of `EuclideanSpace ℝ (Fin n)`
admits a fixed point. -/
theorem exists_isFixedPt_of_compact_convex {K : Set (EuclideanSpace ℝ (Fin n))}
    (hne : K.Nonempty) (hconv : Convex ℝ K) (hcomp : IsCompact K)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg : ContinuousOn g K)
    (hmaps : Set.MapsTo g K K) : ∃ C ∈ K, Function.IsFixedPt g C :=
  TauCeti.brouwerFixedPoint_compactConvex_continuousOn hcomp hconv hne hg hmaps

/-! ### 2. Fixed-point step operator `L` and large-norm `ℓ^1` contraction -/

private theorem l1Norm_eq_sum_of_nonneg {C : EuclideanSpace ℝ (Fin n)} (hC : ∀ i, 0 ≤ C i) :
    EuclideanSpace.l1Norm C = ∑ i, C i := by
  rw [EuclideanSpace.l1Norm_def]
  exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hC i)

private theorem l1Norm_le_mul_of_abs_le {C : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hM : ∀ i, |C i| ≤ M) : EuclideanSpace.l1Norm C ≤ (n : ℝ) * M := by
  rw [EuclideanSpace.l1Norm_def]
  calc
    ∑ i : Fin n, |C i| ≤ ∑ _i : Fin n, M := Finset.sum_le_sum fun i _ ↦ hM i
    _ = (n : ℝ) * M := by simp

/-- Nonnegative fixed-point step operator `L_i(C) = max(C_i + a_i - F_i(C), 0)`. -/
def fixedPointStepL (x : Fin n → ℝ) (a C : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ max (C i + a i - bubbleMass x C i) 0

theorem fixedPointStepL_def (x : Fin n → ℝ) (a C : EuclideanSpace ℝ (Fin n)) :
    fixedPointStepL x a C = WithLp.toLp 2 fun i ↦ max (C i + a i - bubbleMass x C i) 0 := by rfl

@[simp, grind =]
theorem fixedPointStepL_apply (x : Fin n → ℝ) (a C : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    fixedPointStepL x a C i = max (C i + a i - bubbleMass x C i) 0 := by rfl

/-- Every coordinate of `fixedPointStepL x a C` is nonnegative. -/
theorem fixedPointStepL_nonneg (x : Fin n → ℝ) (a C : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    0 ≤ fixedPointStepL x a C i := by
  rw [fixedPointStepL_apply]
  exact le_max_right _ _

/-- For `0 ≤ C i` and `0 ≤ a i`, `fixedPointStepL x a C i ≤ C i + a i`. -/
theorem fixedPointStepL_le_add (x : Fin n → ℝ) {a C : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hCi : 0 ≤ C i) (hai : 0 ≤ a i) : fixedPointStepL x a C i ≤ C i + a i := by
  rw [fixedPointStepL_apply]
  exact max_le (sub_le_self _ (bubbleMass_nonneg x C i)) (add_nonneg hCi hai)

/-- Under `StrictMono x`, the step operator `fixedPointStepL x a` is continuous on `ℝ^n`. -/
@[fun_prop]
theorem continuous_fixedPointStepL {x : Fin n → ℝ} (hx : StrictMono x)
    (a : EuclideanSpace ℝ (Fin n)) : Continuous (fixedPointStepL x a) := by
  have heq : fixedPointStepL x a =
      fun C ↦ WithLp.toLp 2 fun i ↦ max (C i + a i - bubbleMass x C i) 0 := by
    ext C i; exact fixedPointStepL_apply x a C i
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  exact (((PiLp.continuous_apply 2 _ i).add continuous_const).sub
    (continuous_bubbleMass hx i)).max continuous_const

/-- Large-radius `ℓ^1` strict contraction of `fixedPointStepL x a` on the nonnegative orthant:
when `n ≠ 0`, `StrictMono x`, and `∀ i, 0 < a i`, there exists `r > 0` such that
`EuclideanSpace.l1Norm (fixedPointStepL x a C) < EuclideanSpace.l1Norm C` whenever `∀ i, 0 ≤ C i`
and `r ≤ EuclideanSpace.l1Norm C`. -/
theorem exists_radius_l1Norm_fixedPointStepL_lt [NeZero n] {x : Fin n → ℝ} (hx : StrictMono x)
    {a : EuclideanSpace ℝ (Fin n)} (ha : ∀ i, 0 < a i) :
    ∃ r > 0, ∀ C : EuclideanSpace ℝ (Fin n),
      (∀ i, 0 ≤ C i) → r ≤ EuclideanSpace.l1Norm C →
        EuclideanSpace.l1Norm (fixedPointStepL x a C) < EuclideanSpace.l1Norm C := by
  have hn_pos : 0 < n := NeZero.pos n
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  obtain ⟨δ, ⟨hδ_pos, hδ_lt_one⟩, M, hM_pos, hcoer⟩ := exists_pos_lt_one_le_bubbleMass_of_max hx
  let r : ℝ := max ((n : ℝ) * M) (EuclideanSpace.l1Norm a * (n : ℝ) / δ) + 1
  have hr_pos : 0 < r := by
    have h1 : 0 < (n : ℝ) * M := mul_pos hn_real_pos hM_pos
    linarith [le_max_left ((n : ℝ) * M) (EuclideanSpace.l1Norm a * (n : ℝ) / δ)]
  refine ⟨r, hr_pos, fun C hC hrC ↦ ?_⟩
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn_pos⟩⟩
  obtain ⟨j, -, hj_max⟩ := Finset.exists_max_image Finset.univ (fun i ↦ C i) hne_univ
  have hmax : ∀ i, C i ≤ C j := fun i ↦ hj_max i (Finset.mem_univ i)
  have hl1_le_nCj : EuclideanSpace.l1Norm C ≤ (n : ℝ) * C j :=
    l1Norm_le_mul_of_abs_le fun i ↦ by rw [abs_of_nonneg (hC i)]; exact hmax i
  have hM_le_Cj : M ≤ C j := by
    have hnM_lt : (n : ℝ) * M < r := by
      linarith [le_max_left ((n : ℝ) * M) (EuclideanSpace.l1Norm a * (n : ℝ) / δ)]
    exact le_of_mul_le_mul_left ((hnM_lt.le.trans hrC).trans hl1_le_nCj) hn_real_pos
  have hFj : δ * C j ≤ bubbleMass x C j := hcoer C j hmax hM_le_Cj
  have hLj : fixedPointStepL x a C j ≤ C j + a j - δ * C j := by
    rw [fixedPointStepL_apply]
    have hnn : 0 ≤ C j + a j - δ * C j := by
      have h1 : C j + a j - δ * C j = (1 - δ) * C j + a j := by ring
      rw [h1]
      have h1δ : 0 < 1 - δ := sub_pos.mpr hδ_lt_one
      linarith [mul_nonneg h1δ.le (hC j), ha j]
    exact max_le (by linarith) hnn
  have hLi_bound : ∀ i : Fin n,
      fixedPointStepL x a C i ≤ C i + a i - if i = j then δ * C j else 0 := fun i ↦ by
    split_ifs with hij
    · subst hij; exact hLj
    · rw [sub_zero]; exact fixedPointStepL_le_add x (hC i) (ha i).le
  have hsum_step :
      EuclideanSpace.l1Norm (fixedPointStepL x a C) ≤
        EuclideanSpace.l1Norm C + EuclideanSpace.l1Norm a - δ * C j := by
    rw [l1Norm_eq_sum_of_nonneg (fixedPointStepL_nonneg x a C)]
    calc
      ∑ i : Fin n, fixedPointStepL x a C i
        ≤ ∑ i : Fin n, (C i + a i - if i = j then δ * C j else 0) :=
          Finset.sum_le_sum fun i _ ↦ hLi_bound i
      _ = (∑ i : Fin n, C i) + (∑ i : Fin n, a i) -
            ∑ i : Fin n, (if i = j then δ * C j else 0) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = EuclideanSpace.l1Norm C + EuclideanSpace.l1Norm a - δ * C j := by
          rw [← l1Norm_eq_sum_of_nonneg hC, ← l1Norm_eq_sum_of_nonneg fun i ↦ (ha i).le]
          simp
  have ha_lt_δCj : EuclideanSpace.l1Norm a < δ * C j := by
    have hdiv_lt : EuclideanSpace.l1Norm a * (n : ℝ) / δ < EuclideanSpace.l1Norm C := by
      have hle := le_max_right ((n : ℝ) * M) (EuclideanSpace.l1Norm a * (n : ℝ) / δ)
      linarith
    have hmul_lt : EuclideanSpace.l1Norm a * (n : ℝ) < EuclideanSpace.l1Norm C * δ :=
      (div_lt_iff₀ hδ_pos).mp hdiv_lt
    have hmul_le : EuclideanSpace.l1Norm C * δ ≤ ((n : ℝ) * C j) * δ :=
      mul_le_mul_of_nonneg_right hl1_le_nCj hδ_pos.le
    exact lt_of_mul_lt_mul_left
      (by linarith : (n : ℝ) * EuclideanSpace.l1Norm a < (n : ℝ) * (δ * C j)) hn_real_pos.le
  linarith

/-! ### 3. Compact convex truncated orthant `M_r` and radial `ℓ^1` retraction `P` -/

/-- Compact convex truncated nonnegative orthant `M_r = {C ∈ ℝ^n_{≥ 0} | ‖C‖₁ ≤ r}`. -/
def l1Simplex (n : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {C | (∀ i, 0 ≤ C i) ∧ EuclideanSpace.l1Norm C ≤ r}

theorem l1Simplex_def (n : ℕ) (r : ℝ) :
    l1Simplex n r = {C | (∀ i, 0 ≤ C i) ∧ EuclideanSpace.l1Norm C ≤ r} := by rfl

@[simp, grind =]
theorem mem_l1Simplex_iff {r : ℝ} {C : EuclideanSpace ℝ (Fin n)} :
    C ∈ l1Simplex n r ↔ (∀ i, 0 ≤ C i) ∧ EuclideanSpace.l1Norm C ≤ r := by rfl

/-- For `0 ≤ r`, the origin `0` belongs to `l1Simplex n r`. -/
theorem zero_mem_l1Simplex {r : ℝ} (hr : 0 ≤ r) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ l1Simplex n r := by
  simp [hr]

/-- The truncated nonnegative orthant `l1Simplex n r` is convex. -/
theorem convex_l1Simplex (n : ℕ) (r : ℝ) : Convex ℝ (l1Simplex n r) := by
  intro C₁ hC₁ C₂ hC₂ a b ha hb hab
  rw [mem_l1Simplex_iff] at hC₁ hC₂ ⊢
  have hnn : ∀ i, 0 ≤ (a • C₁ + b • C₂) i := fun i ↦ by
    change 0 ≤ a * C₁ i + b * C₂ i
    exact add_nonneg (mul_nonneg ha (hC₁.1 i)) (mul_nonneg hb (hC₂.1 i))
  refine ⟨hnn, ?_⟩
  rw [l1Norm_eq_sum_of_nonneg hnn]
  have hsum :
      (∑ i : Fin n, (a • C₁ + b • C₂) i) =
        a * EuclideanSpace.l1Norm C₁ + b * EuclideanSpace.l1Norm C₂ := by
    calc
      ∑ i : Fin n, (a • C₁ + b • C₂) i
        = ∑ i : Fin n, (a * C₁ i + b * C₂ i) := rfl
      _ = a * (∑ i : Fin n, C₁ i) + b * (∑ i : Fin n, C₂ i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = a * EuclideanSpace.l1Norm C₁ + b * EuclideanSpace.l1Norm C₂ := by
          rw [← l1Norm_eq_sum_of_nonneg hC₁.1, ← l1Norm_eq_sum_of_nonneg hC₂.1]
  rw [hsum]
  calc
    a * EuclideanSpace.l1Norm C₁ + b * EuclideanSpace.l1Norm C₂ ≤ a * r + b * r :=
      add_le_add (mul_le_mul_of_nonneg_left hC₁.2 ha) (mul_le_mul_of_nonneg_left hC₂.2 hb)
    _ = (a + b) * r := (add_mul a b r).symm
    _ = r := by rw [hab, one_mul]

/-- The truncated nonnegative orthant `l1Simplex n r` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_l1Simplex (n : ℕ) (r : ℝ) : IsClosed (l1Simplex n r) := by
  have heq :
      l1Simplex n r =
        (⋂ i : Fin n, {C | 0 ≤ C i}) ∩ {C | EuclideanSpace.l1Norm C ≤ r} := by
    ext C; simp
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)).inter
    (isClosed_le EuclideanSpace.continuous_l1Norm continuous_const)

/-- The truncated nonnegative orthant `l1Simplex n r` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_l1Simplex (n : ℕ) (r : ℝ) : IsCompact (l1Simplex n r) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r).of_isClosed_subset
    (isClosed_l1Simplex n r) fun C hC ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (EuclideanSpace.norm_le_l1Norm C).trans hC.2

/-- Radial `ℓ^1` retraction `P(D)` onto the `ℓ^1` ball of radius `r`. -/
def l1SimplexRetract (r : ℝ) (D : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if EuclideanSpace.l1Norm D ≤ r then D else (r / EuclideanSpace.l1Norm D) • D

theorem l1SimplexRetract_def (r : ℝ) (D : EuclideanSpace ℝ (Fin n)) :
    l1SimplexRetract r D =
      if EuclideanSpace.l1Norm D ≤ r then D else (r / EuclideanSpace.l1Norm D) • D := by rfl

/-- On `{D | EuclideanSpace.l1Norm D ≤ r}`, `l1SimplexRetract r` acts as the identity. -/
theorem l1SimplexRetract_of_le {r : ℝ} {D : EuclideanSpace ℝ (Fin n)}
    (h : EuclideanSpace.l1Norm D ≤ r) :
    l1SimplexRetract r D = D := by
  rw [l1SimplexRetract_def, ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]

/-- Outside `{D | EuclideanSpace.l1Norm D ≤ r}`,
`l1SimplexRetract r D = (r / EuclideanSpace.l1Norm D) • D`. -/
theorem l1SimplexRetract_of_gt {r : ℝ} {D : EuclideanSpace ℝ (Fin n)}
    (h : r < EuclideanSpace.l1Norm D) :
    l1SimplexRetract r D = (r / EuclideanSpace.l1Norm D) • D := by
  rw [l1SimplexRetract_def, ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le_of_gt h)]

/-- For `0 < r`, the radial `ℓ^1` retraction `l1SimplexRetract r` is continuous on `ℝ^n`. -/
@[fun_prop]
theorem continuous_l1SimplexRetract {r : ℝ} (hr : 0 < r) :
    Continuous (l1SimplexRetract r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  have heq : (l1SimplexRetract r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      fun D ↦ (min 1 (r / max (EuclideanSpace.l1Norm D) r)) • D := by
    ext D i
    rw [l1SimplexRetract_def]
    split_ifs with h
    · rw [max_eq_right h, div_self hr.ne', min_self, one_smul]
    · have hgt : r < EuclideanSpace.l1Norm D := lt_of_not_ge h
      have hpos : 0 < EuclideanSpace.l1Norm D := hr.trans hgt
      have hdiv_le : r / EuclideanSpace.l1Norm D ≤ 1 := (div_le_one hpos).mpr hgt.le
      rw [max_eq_left hgt.le, min_eq_right hdiv_le]
  rw [heq]
  have hden : Continuous fun D : EuclideanSpace ℝ (Fin n) ↦ max (EuclideanSpace.l1Norm D) r :=
    EuclideanSpace.continuous_l1Norm.max continuous_const
  have hden_ne : ∀ D : EuclideanSpace ℝ (Fin n), max (EuclideanSpace.l1Norm D) r ≠ 0 :=
    fun D ↦ (hr.trans_le (le_max_right _ _)).ne'
  exact (continuous_const.min (continuous_const.div hden hden_ne)).smul continuous_id

/-- For `0 < r`, `EuclideanSpace.l1Norm (l1SimplexRetract r D) = min (EuclideanSpace.l1Norm D) r`.
-/
theorem l1Norm_l1SimplexRetract {r : ℝ} (hr : 0 < r) (D : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace.l1Norm (l1SimplexRetract r D) = min (EuclideanSpace.l1Norm D) r := by
  rw [l1SimplexRetract_def]
  split_ifs with h
  · exact (min_eq_left h).symm
  · have hgt : r < EuclideanSpace.l1Norm D := lt_of_not_ge h
    have hpos : 0 < EuclideanSpace.l1Norm D := hr.trans hgt
    rw [EuclideanSpace.l1Norm_smul, abs_of_nonneg (div_nonneg hr.le hpos.le),
      div_mul_cancel₀ r hpos.ne', min_eq_right hgt.le]

/-- For `0 < r`, `l1SimplexRetract r` maps the nonnegative orthant into `l1Simplex n r`. -/
theorem l1SimplexRetract_mem_l1Simplex {r : ℝ} (hr : 0 < r) {D : EuclideanSpace ℝ (Fin n)}
    (hD : ∀ i, 0 ≤ D i) : l1SimplexRetract r D ∈ l1Simplex n r := by
  rw [mem_l1Simplex_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [l1SimplexRetract_def]
    split_ifs with h
    · exact hD i
    · have hpos : 0 < EuclideanSpace.l1Norm D := hr.trans (lt_of_not_ge h)
      exact mul_nonneg (div_nonneg hr.le hpos.le) (hD i)
  · rw [l1Norm_l1SimplexRetract hr D]
    exact min_le_right _ _

/-! ### 4. Existence of a solution to `F(C) = a` -/

/-- For strictly increasing initial positions `x` and strictly positive weights `a`, there exists
`C ∈ bubbleDomain x` solving `bubbleMassMap x C = a`. -/
theorem exists_mem_bubbleDomain_bubbleMassMap_eq {x : Fin n → ℝ} (hx : StrictMono x)
    {a : EuclideanSpace ℝ (Fin n)} (ha : ∀ j, 0 < a j) :
    ∃ C ∈ bubbleDomain x, bubbleMassMap x C = a := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, mem_bubbleDomain_iff.mpr fun j ↦ Fin.elim0 j, Subsingleton.elim _ _⟩
  · have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    obtain ⟨r, hr_pos, hcontr⟩ := exists_radius_l1Norm_fixedPointStepL_lt hx ha
    let Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun C ↦ l1SimplexRetract r (fixedPointStepL x a C)
    have hQ_cont : Continuous Q :=
      (continuous_l1SimplexRetract hr_pos).comp (continuous_fixedPointStepL hx a)
    have hQ_maps : Set.MapsTo Q (l1Simplex n r) (l1Simplex n r) :=
      fun C _ ↦ l1SimplexRetract_mem_l1Simplex hr_pos (fixedPointStepL_nonneg x a C)
    obtain ⟨C, hC_mem, hC_fix⟩ :=
      exists_isFixedPt_of_compact_convex ⟨0, zero_mem_l1Simplex hr_pos.le⟩
        (convex_l1Simplex n r) (isCompact_l1Simplex n r) hQ_cont.continuousOn hQ_maps
    obtain ⟨hC_nn, hC_le_r⟩ := mem_l1Simplex_iff.mp hC_mem
    have hQC_eq : l1SimplexRetract r (fixedPointStepL x a C) = C := hC_fix
    have hmin_eq :
        min (EuclideanSpace.l1Norm (fixedPointStepL x a C)) r = EuclideanSpace.l1Norm C := by
      rw [← l1Norm_l1SimplexRetract hr_pos (fixedPointStepL x a C), hQC_eq]
    have hC_lt_r : EuclideanSpace.l1Norm C < r := by
      rcases lt_or_eq_of_le hC_le_r with hlt | heq
      · exact hlt
      · exfalso
        have hLC_ge_r : r ≤ EuclideanSpace.l1Norm (fixedPointStepL x a C) := by
          have hm :
              min (EuclideanSpace.l1Norm (fixedPointStepL x a C)) r ≤
                EuclideanSpace.l1Norm (fixedPointStepL x a C) :=
            min_le_left _ _
          linarith
        have hLC_lt :
            EuclideanSpace.l1Norm (fixedPointStepL x a C) < EuclideanSpace.l1Norm C :=
          hcontr C hC_nn heq.ge
        linarith
    have hLC_lt_r : EuclideanSpace.l1Norm (fixedPointStepL x a C) < r := by
      by_contra hge
      push Not at hge
      have hm : min (EuclideanSpace.l1Norm (fixedPointStepL x a C)) r = r := min_eq_right hge
      linarith
    have hLC_eq : fixedPointStepL x a C = C :=
      (l1SimplexRetract_of_le hLC_lt_r.le).symm.trans hQC_eq
    have hF_eq : ∀ i : Fin n, bubbleMass x C i = a i := fun i ↦ by
      have hi_eq : max (C i + a i - bubbleMass x C i) 0 = C i := by
        rw [← fixedPointStepL_apply, hLC_eq]
      have hCi_pos : 0 < C i := by
        rcases eq_or_lt_of_le (hC_nn i) with h0 | hpos
        · exfalso
          have hF0 : bubbleMass x C i = 0 := bubbleMass_eq_zero_of_nonpos x h0.symm.le
          rw [← h0, hF0, zero_add, sub_zero, max_eq_left (ha i).le] at hi_eq
          linarith [ha i]
        · exact hpos
      rcases max_choice (C i + a i - bubbleMass x C i) 0 with hmax | hmax
      · linarith [hi_eq.symm.trans hmax]
      · exfalso; linarith [hi_eq.symm.trans hmax, hCi_pos]
    have hmap_eq : bubbleMassMap x C = a := by
      ext i
      rw [bubbleMassMap_apply, hF_eq i]
    refine ⟨C, ?_, hmap_eq⟩
    rw [mem_bubbleDomain_iff]
    intro j
    rw [hF_eq j]
    exact ha j

/-- For strictly increasing initial positions `x` and strictly positive weights `a`, there exists
`C : EuclideanSpace ℝ (Fin n)` solving `bubbleMassMap x C = a`. -/
theorem exists_bubbleMassMap_eq {x : Fin n → ℝ} (hx : StrictMono x)
    {a : EuclideanSpace ℝ (Fin n)} (ha : ∀ j, 0 < a j) :
    ∃ C, bubbleMassMap x C = a := by
  obtain ⟨C, -, hC⟩ := exists_mem_bubbleDomain_bubbleMassMap_eq hx ha
  exact ⟨C, hC⟩

end Papers.arxiv_2405_01424
