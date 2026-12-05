module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Exact objectives of
   random linear programs and mean widths of random polyhedrons", arXiv:2403.03637 (v1),
   https://arxiv.org/abs/2403.03637. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Symmetrization.Basic
public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
public import PaperLib.Probability.GaussianComparison.Concentration

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Random Linear Programs: Polyhedra, Duality, Mean Width, and Truncated Comparison

Foundational setup for random linear programs (RLPs) over `EuclideanSpace ℝ (Fin n)`:

* Polyhedral feasible sets `rlpPolyhedron`, convex-body packaging `rlpConvexBody`, scaled linear
  objective `rlpScaledLinearObj`, extended-real primal and Lagrangian objectives
  `rlpPrimalEReal` and `rlpLagrangianEReal`, strong Lagrangian / unrestricted-LP duality, and
  Borel measurability of `(A, a) ↦ rlpPrimalEReal A c a`.
* Mean width `polyhedronMeanWidth`, its nonnegativity and integral representation via
  `ConvexBody.width`, its connection to `innerSupportFun`, and right-orthogonal invariance under
  Householder reflections `EuclideanGeometry.orthReflection`.
* Positive-part vector `posPartVec`, nonnegative ball/sphere maximization, exact Euclidean-ball
  minimization, truncated minimax programs `rlpTruncPrimalVal` / `rlpTruncAuxVal`, and
  finite-dimensional Gordon / CGMT comparison and concentration bounds.
* Radial feasibility containment `rlpFeasVal` / `rlpPolyhedron_subset_closedBall_of_feas` and a
  finite-dimensional positive-probability unboundedness witness
  `measureReal_rlpPrimalEReal_eq_bot_ge`.

## Source correspondence

* Section 1 (`\label{sec:back}`), Section 2 (`\label{sec:randlincons}`), and Section 3
  (`\label{sec:randlinconsrdt}`) of `randlppltwdth.tex`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix NNReal InnerProductSpace Topology

namespace Papers.arxiv_2403_03637

/-! ### Polyhedra, LP objective, and Lagrangian / unrestricted LP duality -/

section PolyhedronAndDuality

/-- Polyhedral feasible set `{x | ∀ i, (A *ᵥ x.ofLp) i ≤ a i}` in `EuclideanSpace ℝ (Fin n)`. -/
def rlpPolyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (a : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, (A *ᵥ x.ofLp) i ≤ a i}

/-- Definitional unfolding of `rlpPolyhedron`. -/
theorem rlpPolyhedron_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (a : Fin m → ℝ) :
    rlpPolyhedron A a = {x | ∀ i, (A *ᵥ x.ofLp) i ≤ a i} := rfl

/-- Membership criterion for `rlpPolyhedron`. -/
@[simp, grind =]
theorem mem_rlpPolyhedron_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {a : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ rlpPolyhedron A a ↔ ∀ i, (A *ᵥ x.ofLp) i ≤ a i := Iff.rfl

/-- `rlpPolyhedron A a` is the preimage of `Matrix.matrixPolyhedron A a` under `WithLp.ofLp`. -/
theorem rlpPolyhedron_eq_preimage_matrixPolyhedron {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (a : Fin m → ℝ) :
    rlpPolyhedron A a = WithLp.ofLp ⁻¹' Matrix.matrixPolyhedron A a := rfl

/-- Every `rlpPolyhedron A a` is convex over `ℝ`. -/
theorem convex_rlpPolyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (a : Fin m → ℝ) :
    Convex ℝ (rlpPolyhedron A a) :=
  (Matrix.convex_matrixPolyhedron A a).linear_preimage
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap

/-- Every `rlpPolyhedron A a` is topologically closed. -/
theorem isClosed_rlpPolyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (a : Fin m → ℝ) :
    IsClosed (rlpPolyhedron A a) :=
  (Matrix.isClosed_matrixPolyhedron A a).preimage
    (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ))

/-- Any bounded `rlpPolyhedron A a` is compact. -/
theorem isCompact_rlpPolyhedron_of_isBounded {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (a : Fin m → ℝ)
    (hbdd : Bornology.IsBounded (rlpPolyhedron A a)) :
    IsCompact (rlpPolyhedron A a) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_rlpPolyhedron A a) hbdd

/-- A nonempty bounded polyhedron `rlpPolyhedron A a` packaged as a `ConvexBody`. -/
def rlpConvexBody {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {a : Fin m → ℝ}
    (hne : (rlpPolyhedron A a).Nonempty)
    (hbdd : Bornology.IsBounded (rlpPolyhedron A a)) :
    ConvexBody (EuclideanSpace ℝ (Fin n)) where
  carrier := rlpPolyhedron A a
  convex' := convex_rlpPolyhedron A a
  isCompact' := isCompact_rlpPolyhedron_of_isBounded A a hbdd
  nonempty' := hne

/-- Definitional unfolding of `rlpConvexBody`. -/
theorem rlpConvexBody_def {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {a : Fin m → ℝ}
    (hne : (rlpPolyhedron A a).Nonempty)
    (hbdd : Bornology.IsBounded (rlpPolyhedron A a)) :
    rlpConvexBody hne hbdd =
      ⟨rlpPolyhedron A a, convex_rlpPolyhedron A a,
        isCompact_rlpPolyhedron_of_isBounded A a hbdd, hne⟩ := rfl

/-- Underlying carrier of `rlpConvexBody`. -/
@[simp, grind =]
theorem coe_rlpConvexBody {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {a : Fin m → ℝ}
    (hne : (rlpPolyhedron A a).Nonempty)
    (hbdd : Bornology.IsBounded (rlpPolyhedron A a)) :
    (rlpConvexBody hne hbdd : Set (EuclideanSpace ℝ (Fin n))) = rlpPolyhedron A a := rfl

/-- Membership criterion for `rlpConvexBody`. -/
@[simp, grind =]
theorem mem_rlpConvexBody_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {a : Fin m → ℝ}
    (hne : (rlpPolyhedron A a).Nonempty)
    (hbdd : Bornology.IsBounded (rlpPolyhedron A a))
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ rlpConvexBody hne hbdd ↔ x ∈ rlpPolyhedron A a := Iff.rfl

/-- Normalized linear objective `n⁻¹/² * ⟪c, x⟫_ℝ` in `EuclideanSpace ℝ (Fin n)`. -/
def rlpScaledLinearObj {n : ℕ} (c x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ * ⟪c, x⟫_ℝ

/-- Definitional unfolding of `rlpScaledLinearObj`. -/
theorem rlpScaledLinearObj_def {n : ℕ} (c x : EuclideanSpace ℝ (Fin n)) :
    rlpScaledLinearObj c x = (Real.sqrt (n : ℝ))⁻¹ * ⟪c, x⟫_ℝ := rfl

private lemma inner_eq_dotProduct {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Extended-real primal value `sInf` of `rlpScaledLinearObj c` over `rlpPolyhedron A a`. -/
def rlpPrimalEReal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (a : Fin m → ℝ) : EReal :=
  sInf ((fun x ↦ (rlpScaledLinearObj c x : EReal)) '' rlpPolyhedron A a)

/-- Definitional unfolding of `rlpPrimalEReal`. -/
theorem rlpPrimalEReal_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (a : Fin m → ℝ) :
    rlpPrimalEReal A c a =
      sInf ((fun x ↦ (rlpScaledLinearObj c x : EReal)) '' rlpPolyhedron A a) := rfl

/-- Extended-real minimax Lagrangian objective over `x ∈ ℝⁿ` and `l ≥ 0`. -/
def rlpLagrangianEReal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (a : Fin m → ℝ) : EReal :=
  ⨅ x : EuclideanSpace ℝ (Fin n),
    ⨆ l : {l : Fin m → ℝ // ∀ i, 0 ≤ l i},
      ((rlpScaledLinearObj c x +
        (Real.sqrt (n : ℝ))⁻¹ * ∑ i, l.1 i * ((A *ᵥ x.ofLp) i - a i) : ℝ) : EReal)

/-- Definitional unfolding of `rlpLagrangianEReal`. -/
theorem rlpLagrangianEReal_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (a : Fin m → ℝ) :
    rlpLagrangianEReal A c a =
      ⨅ x : EuclideanSpace ℝ (Fin n),
        ⨆ l : {l : Fin m → ℝ // ∀ i, 0 ≤ l i},
          ((rlpScaledLinearObj c x +
            (Real.sqrt (n : ℝ))⁻¹ * ∑ i, l.1 i * ((A *ᵥ x.ofLp) i - a i) : ℝ) : EReal) :=
  rfl

/-- Extended-real Lagrangian characterization of the RLP primal value for `0 < n`. -/
theorem rlpPrimalEReal_eq_rlpLagrangianEReal {m n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n)) (a : Fin m → ℝ) :
    rlpPrimalEReal A c a = rlpLagrangianEReal A c a := by
  let L : EuclideanSpace ℝ (Fin n) → {l : Fin m → ℝ // ∀ i, 0 ≤ l i} → EReal :=
    fun x l ↦ ((rlpScaledLinearObj c x +
      (Real.sqrt (n : ℝ))⁻¹ * ∑ i, l.1 i * ((A *ᵥ x.ofLp) i - a i) : ℝ) : EReal)
  have hsqrt_pos : 0 < (Real.sqrt (n : ℝ))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  have hsup_mem {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ rlpPolyhedron A a) :
      (⨆ l, L x l) = (rlpScaledLinearObj c x : EReal) := by
    refine le_antisymm (iSup_le fun l ↦ EReal.coe_le_coe_iff.mpr ?_) ?_
    · have hsum : ∑ i : Fin m, l.1 i * ((A *ᵥ x.ofLp) i - a i) ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (l.2 i) (sub_nonpos.mpr (hx i))
      linarith [mul_nonpos_of_nonneg_of_nonpos hsqrt_pos.le hsum]
    · exact (show L x ⟨0, fun _ ↦ le_rfl⟩ = (rlpScaledLinearObj c x : EReal) by simp [L]) ▸
        le_iSup (L x) ⟨0, fun _ ↦ le_rfl⟩
  have hsup_notMem {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ rlpPolyhedron A a) :
      (⨆ l, L x l) = ⊤ := by
    rw [mem_rlpPolyhedron_iff, not_forall] at hx
    obtain ⟨i₀, hi₀⟩ := hx
    have hgap : 0 < (Real.sqrt (n : ℝ))⁻¹ * ((A *ᵥ x.ofLp) i₀ - a i₀) :=
      mul_pos hsqrt_pos (sub_pos.mpr (lt_of_not_ge hi₀))
    by_contra hne
    rcases eq_or_ne (⨆ l, L x l) ⊥ with hbot | hnbot
    · exact (EReal.bot_lt_coe _).not_ge (hbot ▸ le_iSup (L x) ⟨0, fun _ ↦ le_rfl⟩)
    · lift (⨆ l, L x l) to ℝ using ⟨hne, hnbot⟩ with M hM
      let t : ℝ := max 0 ((M + 1 - rlpScaledLinearObj c x) /
        ((Real.sqrt (n : ℝ))⁻¹ * ((A *ᵥ x.ofLp) i₀ - a i₀)))
      have ht0 : 0 ≤ t := le_max_left _ _
      let l₀ : {l : Fin m → ℝ // ∀ i, 0 ≤ l i} :=
        ⟨Pi.single i₀ t, fun i ↦ by by_cases hi : i = i₀ <;> simp [hi, ht0]⟩
      have hle := le_iSup (L x) l₀
      rw [← hM, EReal.coe_le_coe_iff] at hle
      have hsum_single : ∑ i : Fin m, l₀.1 i * ((A *ᵥ x.ofLp) i - a i) =
          t * ((A *ᵥ x.ofLp) i₀ - a i₀) := by simp [l₀, Pi.single_apply]
      have ht_ge : (M + 1 - rlpScaledLinearObj c x) /
          ((Real.sqrt (n : ℝ))⁻¹ * ((A *ᵥ x.ofLp) i₀ - a i₀)) ≤ t :=
        le_max_right 0 _
      have hmul := mul_le_mul_of_nonneg_right ht_ge hgap.le
      rw [div_mul_cancel₀ _ hgap.ne'] at hmul
      dsimp only [L] at hle
      rw [hsum_single] at hle
      linarith
  rw [rlpPrimalEReal_def, rlpLagrangianEReal_def]
  refine le_antisymm (le_iInf fun x ↦ ?_) (le_sInf ?_)
  · by_cases hx : x ∈ rlpPolyhedron A a
    · rw [hsup_mem hx]; exact sInf_le ⟨x, hx, rfl⟩
    · rw [hsup_notMem hx]; exact le_top
  · rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [← hsup_mem hx]
    exact iInf_le (fun x ↦ ⨆ l, L x l) x

/-- When the polyhedron is nonempty and the scaled linear objective is bounded below on it,
`rlpPrimalEReal` equals the coercion of the real `sInf`. -/
theorem rlpPrimalEReal_eq_coe_sInf_of_bddBelow {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {c : EuclideanSpace ℝ (Fin n)} {a : Fin m → ℝ}
    (hne : (rlpPolyhedron A a).Nonempty)
    (hbdd : BddBelow ((fun x ↦ rlpScaledLinearObj c x) '' rlpPolyhedron A a)) :
    rlpPrimalEReal A c a =
      ((sInf ((fun x ↦ rlpScaledLinearObj c x) '' rlpPolyhedron A a) : ℝ) : EReal) := by
  rw [rlpPrimalEReal_def]
  apply le_antisymm
  · cases h : sInf ((fun x ↦ (rlpScaledLinearObj c x : EReal)) '' rlpPolyhedron A a) with
    | bot => exact bot_le
    | top =>
        obtain ⟨x, hx⟩ := hne
        have hle := sInf_le (s := (fun x ↦ (rlpScaledLinearObj c x : EReal)) '' rlpPolyhedron A a)
          ⟨x, hx, rfl⟩
        exact absurd (h ▸ hle) (EReal.coe_lt_top _).not_ge
    | coe v =>
        rw [EReal.coe_le_coe_iff]
        refine le_csInf (hne.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        have hle := sInf_le (s := (fun x ↦ (rlpScaledLinearObj c x : EReal)) '' rlpPolyhedron A a)
          ⟨x, hx, rfl⟩
        exact EReal.coe_le_coe_iff.mp (h ▸ hle)
  · refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨x, hx, rfl⟩)

private lemma real_sInf_const_mul_image {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddBelow S)
    {k : ℝ} (hk : 0 < k) : sInf ((fun r ↦ k * r) '' S) = k * sInf S := by
  refine le_antisymm ?_ (le_csInf (hne.image _) fun _ ⟨r, hr, hr'⟩ ↦
      hr' ▸ mul_le_mul_of_nonneg_left (csInf_le hbdd hr) hk.le)
  obtain ⟨b, hb⟩ := hbdd
  have hbdd_k : BddBelow ((fun r ↦ k * r) '' S) :=
    ⟨k * b, fun _ ⟨r, hr, hr'⟩ ↦ hr' ▸ mul_le_mul_of_nonneg_left (hb hr) hk.le⟩
  exact (div_le_iff₀' hk).mp (le_csInf hne fun r hr ↦
    (div_le_iff₀' hk).mpr (csInf_le hbdd_k ⟨r, hr, rfl⟩))

private lemma real_sSup_const_mul_image {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S)
    {k : ℝ} (hk : 0 < k) : sSup ((fun r ↦ k * r) '' S) = k * sSup S := by
  refine le_antisymm (csSup_le (hne.image _) fun _ ⟨r, hr, hr'⟩ ↦
      hr' ▸ mul_le_mul_of_nonneg_left (le_csSup hbdd hr) hk.le) ?_
  obtain ⟨B, hB⟩ := hbdd
  have hbdd_k : BddAbove ((fun r ↦ k * r) '' S) :=
    ⟨k * B, fun _ ⟨r, hr, hr'⟩ ↦ hr' ▸ mul_le_mul_of_nonneg_left (hB hr) hk.le⟩
  exact (le_div_iff₀' hk).mp (csSup_le hne fun r hr ↦
    (le_div_iff₀' hk).mpr (le_csSup hbdd_k ⟨r, hr, rfl⟩))

/-- Strong unrestricted LP duality for the finite-dimensional RLP objective when `0 < n`, the
polyhedron is nonempty, and the primal objective is bounded below. -/
theorem rlpPrimal_eq_unrestrictedDual_of_bddBelow {m n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} {c : EuclideanSpace ℝ (Fin n)} {a : Fin m → ℝ}
    (hne : (rlpPolyhedron A a).Nonempty)
    (hbdd : BddBelow ((fun x ↦ rlpScaledLinearObj c x) '' rlpPolyhedron A a)) :
    sInf ((fun x ↦ rlpScaledLinearObj c x) '' rlpPolyhedron A a) =
      sSup ((fun y ↦ (Real.sqrt (n : ℝ))⁻¹ * ((-a) ⬝ᵥ y)) ''
        {y | LinearProgramming.IsUnrestrictedIneqDualFeasible (-A) c.ofLp y}) := by
  have hk : 0 < (Real.sqrt (n : ℝ))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  have hfeas_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      x ∈ rlpPolyhedron A a ↔
        LinearProgramming.IsUnrestrictedIneqPrimalFeasible (-A) (-a) x.ofLp := fun x ↦ by
    rw [mem_rlpPolyhedron_iff, LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff]
    refine forall_congr' fun i ↦ ?_
    rw [Matrix.neg_mulVec, Pi.neg_apply, Pi.neg_apply, neg_le_neg_iff]
  obtain ⟨x₀', hx₀'⟩ := hne
  have hP_ne : ∃ x : Fin n → ℝ, LinearProgramming.IsUnrestrictedIneqPrimalFeasible (-A) (-a) x :=
    ⟨x₀'.ofLp, (hfeas_eq x₀').mp hx₀'⟩
  have himg_P : ((fun x ↦ rlpScaledLinearObj c x) '' rlpPolyhedron A a) =
      (fun r ↦ (Real.sqrt (n : ℝ))⁻¹ * r) '' ((c.ofLp ⬝ᵥ ·) ''
        {x : Fin n → ℝ | LinearProgramming.IsUnrestrictedIneqPrimalFeasible (-A) (-a) x}) := by
    ext r
    simp only [mem_image, rlpScaledLinearObj_def, inner_eq_dotProduct]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨c.ofLp ⬝ᵥ x.ofLp, ⟨x.ofLp, (hfeas_eq x).mp hx, rfl⟩, h⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨WithLp.toLp 2 x, (hfeas_eq (WithLp.toLp 2 x)).mpr hx, h⟩⟩
  have hP_bdd : BddBelow ((c.ofLp ⬝ᵥ ·) ''
      {x : Fin n → ℝ | LinearProgramming.IsUnrestrictedIneqPrimalFeasible (-A) (-a) x}) := by
    obtain ⟨b, hb⟩ := hbdd
    refine ⟨Real.sqrt (n : ℝ) * b, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hmem : (Real.sqrt (n : ℝ))⁻¹ * (c.ofLp ⬝ᵥ x) ∈
        (fun x ↦ rlpScaledLinearObj c x) '' rlpPolyhedron A a :=
      ⟨WithLp.toLp 2 x, (hfeas_eq (WithLp.toLp 2 x)).mpr hx,
        by dsimp only; rw [rlpScaledLinearObj_def, inner_eq_dotProduct]⟩
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    calc Real.sqrt (n : ℝ) * b ≤ Real.sqrt (n : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * (c.ofLp ⬝ᵥ x)) :=
          mul_le_mul_of_nonneg_left (hb hmem) hsqrt_pos.le
      _ = c.ofLp ⬝ᵥ x := by rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
  obtain ⟨x₀, y₀, hx₀, hy₀, _⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_bddBelow
      hP_ne hP_bdd
  have hD_ne : (((-a) ⬝ᵥ ·) ''
      {y | LinearProgramming.IsUnrestrictedIneqDualFeasible (-A) c.ofLp y}).Nonempty :=
    ⟨(-a) ⬝ᵥ y₀, y₀, hy₀.isUnrestrictedIneqDualFeasible, rfl⟩
  have hD_bdd : BddAbove (((-a) ⬝ᵥ ·) ''
      {y | LinearProgramming.IsUnrestrictedIneqDualFeasible (-A) c.ofLp y}) :=
    ⟨c.ofLp ⬝ᵥ x₀, fun _ ⟨y, hy, hy'⟩ ↦
      hy' ▸ LinearProgramming.unrestrictedIneq_weak_duality
        hx₀.isUnrestrictedIneqPrimalFeasible hy⟩
  have hP_img_ne : ((c.ofLp ⬝ᵥ ·) ''
      {x : Fin n → ℝ | LinearProgramming.IsUnrestrictedIneqPrimalFeasible (-A) (-a) x}).Nonempty :=
    ⟨c.ofLp ⬝ᵥ x₀'.ofLp, ⟨x₀'.ofLp, (hfeas_eq x₀').mp hx₀', rfl⟩⟩
  rw [himg_P, real_sInf_const_mul_image hP_img_ne hP_bdd hk,
    LinearProgramming.sInf_unrestrictedIneqPrimalObj_eq_sSup_unrestrictedIneqDualObj_of_bddBelow
      hP_ne hP_bdd,
    ← real_sSup_const_mul_image hD_ne hD_bdd hk]
  congr 1; ext r; simp only [mem_image, exists_exists_and_eq_and]

/-- Joint Borel measurability of `(A, a) ↦ rlpPrimalEReal A c a`. -/
theorem measurable_rlpPrimalEReal_prod {m n : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) ↦
      rlpPrimalEReal p.1 c p.2) := by
  refine measurable_of_Iio fun t ↦ ?_
  have hclosed_exists : ∀ S : Set (EuclideanSpace ℝ (Fin n)), IsClosed S →
      ∀ R : ℕ, IsClosed {p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) |
        ∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R : ℝ) ∩ S,
          x ∈ rlpPolyhedron p.1 p.2} := by
    intro S hS R
    let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 (R : ℝ) ∩ S
    have : CompactSpace K :=
      isCompact_iff_compactSpace.mp ((isCompact_closedBall 0 (R : ℝ)).inter_right hS)
    let F : Set ((Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ)) × K) :=
      {q | ∀ i : Fin m, (q.1.1 *ᵥ q.2.1.ofLp) i ≤ q.1.2 i}
    have hF_closed : IsClosed F := by
      rw [show F = ⋂ i : Fin m, {q : (Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ)) × K |
          (q.1.1 *ᵥ q.2.1.ofLp) i ≤ q.1.2 i} by ext q; simp [F]]
      refine isClosed_iInter fun i ↦ isClosed_le ?_ (by fun_prop)
      simpa [Matrix.mulVec, dotProduct] using (by fun_prop :
        Continuous (fun q : (Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ)) × K ↦
          ∑ j : Fin n, q.1.1 i j * q.2.1 j))
    have himg : Prod.fst '' F = {p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) |
        ∃ x ∈ K, x ∈ rlpPolyhedron p.1 p.2} := by
      ext p
      constructor
      · rintro ⟨⟨p', ⟨x, hx⟩⟩, hle, rfl⟩; exact ⟨x, hx, hle⟩
      · rintro ⟨x, hx, hle⟩; exact ⟨(p, ⟨x, hx⟩), hle, rfl⟩
    rw [← himg]
    exact isClosedMap_fst_of_compactSpace F hF_closed
  cases t with
  | bot =>
      rw [show (fun p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) ↦
        rlpPrimalEReal p.1 c p.2) ⁻¹' Iio ⊥ = ∅ by ext p; simp]
      exact MeasurableSet.empty
  | top =>
      have hpre : (fun p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) ↦
          rlpPrimalEReal p.1 c p.2) ⁻¹' Iio ⊤ =
          ⋃ R : ℕ, {p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) |
            ∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R : ℝ) ∩ Set.univ,
              x ∈ rlpPolyhedron p.1 p.2} := by
        ext p
        simp only [mem_preimage, mem_Iio, mem_iUnion, inter_univ, mem_ofPred_eq, rlpPrimalEReal_def,
          sInf_lt_iff, mem_image]
        exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, _⟩ ↦
            let ⟨R, hR⟩ := exists_nat_ge ‖x‖
            ⟨R, x, Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hR), hx⟩,
          fun ⟨R, x, _, hx⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, EReal.coe_lt_top _⟩⟩
      rw [hpre]
      exact MeasurableSet.iUnion fun R ↦ (hclosed_exists Set.univ isClosed_univ R).measurableSet
  | coe r =>
      have hpre : (fun p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) ↦
          rlpPrimalEReal p.1 c p.2) ⁻¹' Iio (r : EReal) =
          ⋃ R : ℕ, ⋃ k : ℕ, {p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) |
            ∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R : ℝ) ∩
                {x | rlpScaledLinearObj c x ≤ r - 1 / ((k : ℝ) + 1)},
              x ∈ rlpPolyhedron p.1 p.2} := by
        ext p
        simp only [mem_preimage, mem_Iio, mem_iUnion, mem_inter_iff, mem_ofPred_eq,
          rlpPrimalEReal_def, sInf_lt_iff, mem_image]
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, hlt⟩
          rw [EReal.coe_lt_coe_iff] at hlt
          obtain ⟨R, hR⟩ := exists_nat_ge ‖x‖
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
          exact ⟨R, k, x,
            ⟨Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hR), by linarith⟩, hx⟩
        · rintro ⟨R, k, x, ⟨_, hle⟩, hx⟩
          have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          exact ⟨_, ⟨x, hx, rfl⟩, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      rw [hpre]
      refine MeasurableSet.iUnion fun R ↦ MeasurableSet.iUnion fun k ↦
        (hclosed_exists _ (isClosed_le ?_ continuous_const) R).measurableSet
      change Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ (Real.sqrt (n : ℝ))⁻¹ * ⟪c, x⟫_ℝ
      fun_prop

/-- Borel measurability of `A ↦ rlpPrimalEReal A c a`. -/
theorem measurable_rlpPrimalEReal {m n : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) (a : Fin m → ℝ) :
    Measurable (fun A : Matrix (Fin m) (Fin n) ℝ ↦ rlpPrimalEReal A c a) :=
  (measurable_rlpPrimalEReal_prod c).comp (measurable_id.prodMk measurable_const)

end PolyhedronAndDuality

/-! ### Positive-part vectors, sphere/ball extrema, and truncated programs -/

section PosPartAndTruncated

/-- Coordinatewise positive part `(max (v i) 0)` in `EuclideanSpace ℝ (Fin m)`. -/
def posPartVec {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ max (v i) 0)

/-- Definitional unfolding of `posPartVec`. -/
theorem posPartVec_def {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    posPartVec v = WithLp.toLp 2 (fun i ↦ max (v i) 0) := rfl

/-- Coordinate evaluation of `posPartVec`. -/
@[simp, grind =]
theorem posPartVec_apply {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    posPartVec v i = max (v i) 0 := rfl

/-- Every coordinate of `posPartVec v` is nonnegative. -/
theorem nonneg_posPartVec {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    0 ≤ posPartVec v i := le_max_right _ _

/-- `posPartVec` is `1`-Lipschitz on `EuclideanSpace ℝ (Fin m)`. -/
theorem lipschitzWith_one_posPartVec {m : ℕ} :
    LipschitzWith 1 (posPartVec (m := m)) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, posPartVec_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← sq_abs (max (u i) 0 - max (v i) 0), ← sq_abs (u i - v i)]
  refine (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr ?_
  rcases le_total (u i) 0 with hu | hu <;> rcases le_total (v i) 0 with hv | hv
  · simp [hu, hv]
  · rw [max_eq_right hu, max_eq_left hv, zero_sub, abs_neg, abs_of_nonneg hv,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hu.trans hv))]
    linarith
  · rw [max_eq_left hu, max_eq_right hv, sub_zero, abs_of_nonneg hu,
      abs_of_nonneg (sub_nonneg.mpr (hv.trans hu))]
    linarith
  · simp [hu, hv]

/-- Norm Lipschitz inequality `‖posPartVec u - posPartVec v‖ ≤ ‖u - v‖`. -/
theorem norm_posPartVec_sub_le {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    ‖posPartVec u - posPartVec v‖ ≤ ‖u - v‖ := by
  simpa [dist_eq_norm] using lipschitzWith_one_posPartVec.dist_le_mul u v

/-- Nonnegative closed Euclidean ball `{y | (∀ i, 0 ≤ y i) ∧ ‖y‖ ≤ r}` in
`EuclideanSpace ℝ (Fin m)`. -/
def nonnegClosedBall (m : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {y | (∀ i, 0 ≤ y i) ∧ ‖y‖ ≤ r}

/-- Definitional unfolding of `nonnegClosedBall`. -/
theorem nonnegClosedBall_def (m : ℕ) (r : ℝ) :
    nonnegClosedBall m r = {y | (∀ i, 0 ≤ y i) ∧ ‖y‖ ≤ r} := rfl

/-- Membership criterion for `nonnegClosedBall`. -/
@[simp, grind =]
theorem mem_nonnegClosedBall_iff {m : ℕ} {r : ℝ} {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ nonnegClosedBall m r ↔ (∀ i, 0 ≤ y i) ∧ ‖y‖ ≤ r := Iff.rfl

/-- Every `nonnegClosedBall m r` is compact. -/
theorem isCompact_nonnegClosedBall (m : ℕ) (r : ℝ) : IsCompact (nonnegClosedBall m r) := by
  rw [show nonnegClosedBall m r =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r ∩ ⋂ i : Fin m, {y | 0 ≤ y i} by
    ext y; simp [Metric.mem_closedBall, dist_zero_right, and_comm]]
  exact (isCompact_closedBall 0 r).inter_right (isClosed_iInter fun i ↦ isClosed_le continuous_const
    (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i))

/-- Every `nonnegClosedBall m r` is convex over `ℝ`. -/
theorem convex_nonnegClosedBall (m : ℕ) (r : ℝ) : Convex ℝ (nonnegClosedBall m r) := by
  rw [show nonnegClosedBall m r =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r ∩ {y | ∀ i : Fin m, 0 ≤ y i} by
    ext y; simp [Metric.mem_closedBall, dist_zero_right, and_comm]]
  exact (convex_closedBall 0 r).inter fun _ hx _ hy _ _ ha hb _ i ↦
    add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- Nonemptiness criterion for `nonnegClosedBall`. -/
@[simp, grind =]
theorem nonempty_nonnegClosedBall_iff {m : ℕ} {r : ℝ} :
    (nonnegClosedBall m r).Nonempty ↔ 0 ≤ r :=
  ⟨fun ⟨y, _, hy⟩ ↦ (norm_nonneg y).trans hy, fun hr ↦ ⟨0, fun _ ↦ le_rfl, by simpa using hr⟩⟩

/-- Nonnegative Euclidean sphere `{y | (∀ i, 0 ≤ y i) ∧ ‖y‖ = r}` in
`EuclideanSpace ℝ (Fin m)`. -/
def nonnegSphere (m : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {y | (∀ i, 0 ≤ y i) ∧ ‖y‖ = r}

/-- Definitional unfolding of `nonnegSphere`. -/
theorem nonnegSphere_def (m : ℕ) (r : ℝ) :
    nonnegSphere m r = {y | (∀ i, 0 ≤ y i) ∧ ‖y‖ = r} := rfl

/-- Membership criterion for `nonnegSphere`. -/
@[simp, grind =]
theorem mem_nonnegSphere_iff {m : ℕ} {r : ℝ} {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ nonnegSphere m r ↔ (∀ i, 0 ≤ y i) ∧ ‖y‖ = r := Iff.rfl

/-- Maximizing `⟪y, v⟫_ℝ` over `nonnegClosedBall m r` (`0 ≤ r`) gives `r * ‖posPartVec v‖`. -/
theorem sSup_inner_nonnegClosedBall_eq_mul_norm_posPartVec {m : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (v : EuclideanSpace ℝ (Fin m)) :
    sSup ((fun y ↦ ⟪y, v⟫_ℝ) '' nonnegClosedBall m r) = r * ‖posPartVec v‖ := by
  have hne : ((fun y ↦ ⟪y, v⟫_ℝ) '' nonnegClosedBall m r).Nonempty :=
    (nonempty_nonnegClosedBall_iff.mpr hr).image _
  have hub : ∀ y ∈ nonnegClosedBall m r, ⟪y, v⟫_ℝ ≤ r * ‖posPartVec v‖ := by
    rintro y ⟨hy0, hyr⟩
    have hinner_le : ⟪y, v⟫_ℝ ≤ ⟪y, posPartVec v⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
        posPartVec_apply]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [mul_comm (v i), mul_comm (max (v i) 0)]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hy0 i)
    exact hinner_le.trans ((real_inner_le_norm y (posPartVec v)).trans
      (mul_le_mul_of_nonneg_right hyr (norm_nonneg _)))
  refine le_antisymm (csSup_le hne fun _ ⟨y, hy, hyeq⟩ ↦ hyeq ▸ hub y hy) ?_
  have hbdd : BddAbove ((fun y ↦ ⟪y, v⟫_ℝ) '' nonnegClosedBall m r) :=
    ⟨r * ‖posPartVec v‖, fun _ ⟨y, hy, hyeq⟩ ↦ hyeq ▸ hub y hy⟩
  rcases eq_or_lt_of_le (norm_nonneg (posPartVec v)) with hzero | hpos
  · rw [← hzero, mul_zero]
    exact le_csSup hbdd ⟨0, ⟨fun _ ↦ le_rfl, by simpa using hr⟩, by simp⟩
  · let y₀ : EuclideanSpace ℝ (Fin m) := (r / ‖posPartVec v‖) • posPartVec v
    have hy₀_mem : y₀ ∈ nonnegClosedBall m r :=
      ⟨fun i ↦ mul_nonneg (div_nonneg hr hpos.le) (nonneg_posPartVec v i), by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr hpos.le), div_mul_cancel₀ _ hpos.ne']⟩
    have hinner_sq : ⟪posPartVec v, v⟫_ℝ = ‖posPartVec v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
        Real.norm_eq_abs, sq_abs, posPartVec_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases le_total (v i) 0 with hvi | hvi <;> simp [hvi, sq]
    have hval : ⟪y₀, v⟫_ℝ = r * ‖posPartVec v‖ := by
      dsimp only [y₀]
      rw [real_inner_smul_left, hinner_sq, sq]
      field_simp [hpos.ne']
    exact hval ▸ le_csSup hbdd ⟨y₀, hy₀_mem, rfl⟩

/-- When `0 < m`, `0 < r`, and `∀ i, v i < 0`, maximizing `⟪y, v⟫_ℝ` over the nonnegative sphere
`nonnegSphere m r` is strictly negative (whereas on `nonnegClosedBall m r` it is `0`). -/
theorem sSup_inner_nonnegSphere_lt_zero_of_neg {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 0 < r)
    {v : EuclideanSpace ℝ (Fin m)} (hv : ∀ i, v i < 0) :
    sSup ((fun y ↦ ⟪y, v⟫_ℝ) '' nonnegSphere m r) < 0 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty v
  obtain ⟨iM, _, hiM⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
  have hM_neg : M < 0 := by rw [show M = v iM from hiM]; exact hv iM
  let e₀ : EuclideanSpace ℝ (Fin m) := r • EuclideanSpace.single ⟨0, hm⟩ 1
  have he₀ : e₀ ∈ nonnegSphere m r :=
    ⟨fun i ↦ mul_nonneg hr.le (by by_cases hi : i = ⟨0, hm⟩ <;> simp [hi]),
      by simp [e₀, norm_smul, Real.norm_of_nonneg hr.le, PiLp.norm_single]⟩
  have hne : ((fun y ↦ ⟪y, v⟫_ℝ) '' nonnegSphere m r).Nonempty := ⟨⟪e₀, v⟫_ℝ, e₀, he₀, rfl⟩
  have hle : ∀ y ∈ nonnegSphere m r, ⟪y, v⟫_ℝ ≤ r * M := by
    rintro y ⟨hy0, hyr⟩
    have hsum_sq : ‖y‖ ^ 2 ≤ (∑ i : Fin m, y i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [Real.norm_eq_abs, sq_abs] using
        Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i ↦ y i) fun i _ ↦ hy0 i
    have hr_le_sum : r ≤ ∑ i : Fin m, y i :=
      (sq_le_sq₀ hr.le (Finset.sum_nonneg fun i _ ↦ hy0 i)).mp (hyr ▸ hsum_sq)
    calc ⟪y, v⟫_ℝ = ∑ i : Fin m, v i * y i := by simp [PiLp.inner_apply]
      _ ≤ ∑ i : Fin m, M * y i := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (Finset.le_sup' v (Finset.mem_univ i)) (hy0 i)
      _ = (∑ i : Fin m, y i) * M := by rw [← Finset.mul_sum, mul_comm]
      _ ≤ r * M := mul_le_mul_of_nonpos_right hr_le_sum hM_neg.le
  exact (csSup_le hne fun _ ⟨y, hy, hyeq⟩ ↦ hyeq ▸ hle y hy).trans_lt
    (mul_neg_of_pos_of_neg hr hM_neg)

/-- Minimizing `⟪x, w⟫_ℝ` over `Metric.closedBall 0 r` (`0 ≤ r`) equals `-r * ‖w‖`. -/
theorem sInf_inner_closedBall_eq_neg_mul_norm {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (w : EuclideanSpace ℝ (Fin n)) :
    sInf ((fun x ↦ ⟪x, w⟫_ℝ) '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) =
      -r * ‖w‖ := by
  have hne : ((fun x ↦ ⟪x, w⟫_ℝ) '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r).Nonempty :=
    (Metric.nonempty_closedBall.mpr hr).image _
  have hlb : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r, -r * ‖w‖ ≤ ⟪x, w⟫_ℝ := by
    intro x hx
    have hnx : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have habs : -⟪x, w⟫_ℝ ≤ ‖x‖ * ‖w‖ := (neg_le_abs _).trans (abs_real_inner_le_norm x w)
    linarith [mul_le_mul_of_nonneg_right hnx (norm_nonneg w)]
  refine le_antisymm ?_ (le_csInf hne fun _ ⟨x, hx, hxeq⟩ ↦ hxeq ▸ hlb x hx)
  have hbdd : BddBelow ((fun x ↦ ⟪x, w⟫_ℝ) '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :=
    ⟨-r * ‖w‖, fun _ ⟨x, hx, hxeq⟩ ↦ hxeq ▸ hlb x hx⟩
  rcases eq_or_ne w 0 with rfl | hw
  · simpa using csInf_le hbdd ⟨0, Metric.mem_closedBall_self hr, by simp⟩
  · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let x₀ : EuclideanSpace ℝ (Fin n) := (-(r / ‖w‖)) • w
    have hx₀ : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (div_nonneg hr hpos.le), div_mul_cancel₀ _ hpos.ne']
    have hval : ⟪x₀, w⟫_ℝ = -r * ‖w‖ := by
      dsimp only [x₀]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq]
      field_simp [hpos.ne']
    exact hval ▸ csInf_le hbdd ⟨x₀, hx₀, rfl⟩

/-- Minimizing `⟪x, w⟫_ℝ` over `Metric.sphere 0 r` (`0 < n`, `0 ≤ r`) equals `-r * ‖w‖`. -/
theorem sInf_inner_sphere_eq_neg_mul_norm {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r)
    (w : EuclideanSpace ℝ (Fin n)) :
    sInf ((fun x ↦ ⟪x, w⟫_ℝ) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r) =
      -r * ‖w‖ := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hne : ((fun x ↦ ⟪x, w⟫_ℝ) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r).Nonempty :=
    ⟨⟪r • e₀, w⟫_ℝ, r • e₀, by simp [norm_smul, Real.norm_of_nonneg hr, he₀_norm], rfl⟩
  have hlb : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r, -r * ‖w‖ ≤ ⟪x, w⟫_ℝ := by
    intro x hx
    have hnx : ‖x‖ = r := mem_sphere_zero_iff_norm.mp hx
    have habs : -⟪x, w⟫_ℝ ≤ ‖x‖ * ‖w‖ := (neg_le_abs _).trans (abs_real_inner_le_norm x w)
    rw [hnx] at habs
    linarith
  refine le_antisymm ?_ (le_csInf hne fun _ ⟨x, hx, hxeq⟩ ↦ hxeq ▸ hlb x hx)
  have hbdd : BddBelow ((fun x ↦ ⟪x, w⟫_ℝ) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r) :=
    ⟨-r * ‖w‖, fun _ ⟨x, hx, hxeq⟩ ↦ hxeq ▸ hlb x hx⟩
  rcases eq_or_ne w 0 with rfl | hw
  · simpa using csInf_le hbdd
      ⟨r • e₀, by simp [norm_smul, Real.norm_of_nonneg hr, he₀_norm], by simp⟩
  · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let x₀ : EuclideanSpace ℝ (Fin n) := (-(r / ‖w‖)) • w
    have hx₀ : x₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (div_nonneg hr hpos.le), div_mul_cancel₀ _ hpos.ne']
    have hval : ⟪x₀, w⟫_ℝ = -r * ‖w‖ := by
      dsimp only [x₀]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq]
      field_simp [hpos.ne']
    exact hval ▸ csInf_le hbdd ⟨x₀, hx₀, rfl⟩

/-- Deterministic bilinear coupling `ψ(x, y) = rlpScaledLinearObj c x - ∑ i, y i * a i` for
Gordon / CGMT comparison of the RLP Lagrangian. -/
def rlpPsi {m n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (a : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  rlpScaledLinearObj c x - ∑ i, y i * a i

/-- Definitional unfolding of `rlpPsi`. -/
theorem rlpPsi_def {m n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (a : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    rlpPsi c a x y = rlpScaledLinearObj c x - ∑ i, y i * a i := rfl

/-- Joint continuity of `rlpPsi c a`. -/
theorem continuous_rlpPsi {m n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (a : Fin m → ℝ) :
    Continuous (Function.uncurry (rlpPsi c a)) := by
  change Continuous fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
    (Real.sqrt (n : ℝ))⁻¹ * ⟪c, q.1⟫_ℝ - ∑ i : Fin m, q.2 i * a i
  fun_prop

/-- For fixed `y`, `x ↦ rlpPsi c a x y` is convex on every convex set `S`. -/
theorem convexOn_rlpPsi {m n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (a : Fin m → ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Convex ℝ S) (y : EuclideanSpace ℝ (Fin m)) :
    ConvexOn ℝ S (fun x ↦ rlpPsi c a x y) := by
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ (Real.sqrt (n : ℝ))⁻¹ * ⟪c, x⟫_ℝ
      map_add' := fun x₁ x₂ ↦ by rw [inner_add_right, mul_add]
      map_smul' := fun r x ↦ by
        rw [real_inner_smul_right, smul_eq_mul, RingHom.id_apply]; ring }
  have heq : (fun x ↦ rlpPsi c a x y) = fun x ↦ L x + (-∑ i : Fin m, y i * a i) := by
    ext x; simp [rlpPsi_def, rlpScaledLinearObj_def, L, sub_eq_add_neg]
  exact heq ▸ (L.convexOn hS).add (convexOn_const _ hS)

/-- For fixed `x`, `y ↦ rlpPsi c a x y` is concave on every convex set `S`. -/
theorem concaveOn_rlpPsi {m n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (a : Fin m → ℝ)
    {S : Set (EuclideanSpace ℝ (Fin m))} (hS : Convex ℝ S) (x : EuclideanSpace ℝ (Fin n)) :
    ConcaveOn ℝ S (fun y ↦ rlpPsi c a x y) := by
  let L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ -∑ i : Fin m, y i * a i
      map_add' := fun y₁ y₂ ↦ by simp [add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun r y ↦ by simp [smul_eq_mul, mul_assoc, ← Finset.mul_sum] }
  have heq : (fun y ↦ rlpPsi c a x y) = fun y ↦ rlpScaledLinearObj c x + L y := by
    ext y; simp [rlpPsi_def, L, sub_eq_add_neg]
  exact heq ▸ (concaveOn_const _ hS).add (L.concaveOn hS)

/-- Truncated primal Gordon min-max value on `closedBall 0 R_x` and
`nonnegClosedBall m ((Real.sqrt n)⁻¹ * R_y)`. -/
def rlpTruncPrimalVal {m n : ℕ} (R_x R_y : ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (a : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ProbabilityTheory.gordonPrimalVal (Metric.closedBall 0 R_x)
    (nonnegClosedBall m ((Real.sqrt (n : ℝ))⁻¹ * R_y)) (rlpPsi c a) A

/-- Definitional unfolding of `rlpTruncPrimalVal`. -/
theorem rlpTruncPrimalVal_def {m n : ℕ} (R_x R_y : ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (a : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    rlpTruncPrimalVal R_x R_y c a A =
      ProbabilityTheory.gordonPrimalVal (Metric.closedBall 0 R_x)
        (nonnegClosedBall m ((Real.sqrt (n : ℝ))⁻¹ * R_y)) (rlpPsi c a) A := rfl

/-- Truncated auxiliary Gordon min-max value on `closedBall 0 R_x` and
`nonnegClosedBall m ((Real.sqrt n)⁻¹ * R_y)`. -/
def rlpTruncAuxVal {m n : ℕ} (R_x R_y : ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (a : Fin m → ℝ) (g : Fin m → ℝ) (h : Fin n → ℝ) : ℝ :=
  ProbabilityTheory.gordonAuxVal (Metric.closedBall 0 R_x)
    (nonnegClosedBall m ((Real.sqrt (n : ℝ))⁻¹ * R_y)) (rlpPsi c a) g h

/-- Definitional unfolding of `rlpTruncAuxVal`. -/
theorem rlpTruncAuxVal_def {m n : ℕ} (R_x R_y : ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (a : Fin m → ℝ) (g : Fin m → ℝ) (h : Fin n → ℝ) :
    rlpTruncAuxVal R_x R_y c a g h =
      ProbabilityTheory.gordonAuxVal (Metric.closedBall 0 R_x)
        (nonnegClosedBall m ((Real.sqrt (n : ℝ))⁻¹ * R_y)) (rlpPsi c a) g h := rfl

private lemma gordonPrimalKernel_rlpPsi_eq {m n : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) (a : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ProbabilityTheory.gordonPrimalKernel (rlpPsi c a) A x y =
      rlpScaledLinearObj c x + ⟪y, WithLp.toLp 2 (A *ᵥ x.ofLp - a)⟫_ℝ := by
  rw [ProbabilityTheory.gordonPrimalKernel_def, rlpPsi_def]
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, Pi.sub_apply]
  have hsum : ∑ i : Fin m, ((A *ᵥ x.ofLp) i - a i) * y i =
      (∑ i : Fin m, (A *ᵥ x.ofLp) i * y i) - ∑ i : Fin m, y i * a i := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_comm (a _) (y _)]
  rw [hsum]
  ring

private lemma bddAbove_gordonPrimalKernel_rlpPsi {m n : ℕ} {r_y : ℝ}
    (c : EuclideanSpace ℝ (Fin n)) (a : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    BddAbove (Set.range fun y : nonnegClosedBall m r_y ↦
      ProbabilityTheory.gordonPrimalKernel (rlpPsi c a) A x y.1) := by
  refine ⟨rlpScaledLinearObj c x + r_y * ‖WithLp.toLp 2 (A *ᵥ x.ofLp - a)‖,
    Set.forall_mem_range.mpr fun y ↦ ?_⟩
  rw [gordonPrimalKernel_rlpPsi_eq]
  exact add_le_add le_rfl ((real_inner_le_norm y.1 _).trans
    (mul_le_mul_of_nonneg_right y.2.2 (norm_nonneg _)))

/-- For any `x ∈ rlpPolyhedron A a ∩ closedBall 0 R_x` and `0 ≤ R_y`, `rlpTruncPrimalVal` is
bounded above by `rlpScaledLinearObj c x`. -/
theorem rlpTruncPrimalVal_le_rlpScaledLinearObj {m n : ℕ}
    {R_x R_y : ℝ} (hRy : 0 ≤ R_y)
    {A : Matrix (Fin m) (Fin n) ℝ} {c : EuclideanSpace ℝ (Fin n)} {a : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hx_ball : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_x)
    (hx_poly : x ∈ rlpPolyhedron A a) :
    rlpTruncPrimalVal R_x R_y c a A ≤ rlpScaledLinearObj c x := by
  let S_x : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R_x
  let r_y : ℝ := (Real.sqrt (n : ℝ))⁻¹ * R_y
  let S_y : Set (EuclideanSpace ℝ (Fin m)) := nonnegClosedBall m r_y
  have hr_y : 0 ≤ r_y := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hRy
  have : Nonempty S_x := ⟨x, hx_ball⟩
  have : Nonempty S_y := (nonempty_nonnegClosedBall_iff.mpr hr_y).to_subtype
  have hbdd_outer : BddBelow (Set.range fun u : S_x ↦
      ⨆ y : S_y, ProbabilityTheory.gordonPrimalKernel (rlpPsi c a) A u.1 y.1) := by
    refine ⟨-((Real.sqrt (n : ℝ))⁻¹ * ‖c‖ * R_x), Set.forall_mem_range.mpr fun u ↦ ?_⟩
    have h0 : ProbabilityTheory.gordonPrimalKernel (rlpPsi c a) A u.1 0 ≤
        ⨆ y : S_y, ProbabilityTheory.gordonPrimalKernel (rlpPsi c a) A u.1 y.1 :=
      le_ciSup (bddAbove_gordonPrimalKernel_rlpPsi c a A u.1)
        ⟨0, fun _ ↦ le_rfl, by simpa using hr_y⟩
    refine le_trans ?_ h0
    rw [gordonPrimalKernel_rlpPsi_eq, inner_zero_left, add_zero, rlpScaledLinearObj_def]
    have hu_le : ‖u.1‖ ≤ R_x := by simpa [dist_zero_right] using Metric.mem_closedBall.mp u.2
    have habs : -⟪c, u.1⟫_ℝ ≤ ‖c‖ * ‖u.1‖ := (neg_le_abs _).trans (abs_real_inner_le_norm c u.1)
    have hlow : -(‖c‖ * R_x) ≤ ⟪c, u.1⟫_ℝ := by
      linarith [mul_le_mul_of_nonneg_left hu_le (norm_nonneg c)]
    calc -((Real.sqrt (n : ℝ))⁻¹ * ‖c‖ * R_x) = (Real.sqrt (n : ℝ))⁻¹ * -(‖c‖ * R_x) := by ring
      _ ≤ (Real.sqrt (n : ℝ))⁻¹ * ⟪c, u.1⟫_ℝ :=
          mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr (Real.sqrt_nonneg _))
  rw [rlpTruncPrimalVal_def, ProbabilityTheory.gordonPrimalVal_def,
    ProbabilityTheory.gordonMinMax_def]
  refine (ciInf_le hbdd_outer ⟨x, hx_ball⟩).trans (ciSup_le fun y ↦ ?_)
  rw [gordonPrimalKernel_rlpPsi_eq]
  have hle0 : ⟪y.1, WithLp.toLp 2 (A *ᵥ x.ofLp - a)⟫_ℝ ≤ 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, Pi.sub_apply]
    exact Finset.sum_nonpos fun i _ ↦
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hx_poly i)) (y.2.1 i)
  linarith

/-- Whenever `0 ≤ R_y` and `rlpPolyhedron A a ⊆ Metric.closedBall 0 R_x`, `rlpTruncPrimalVal`
lower-bounds `rlpPrimalEReal`. -/
theorem rlpTruncPrimalVal_le_rlpPrimalEReal_of_subset {m n : ℕ}
    {R_x R_y : ℝ} (hRy : 0 ≤ R_y)
    {A : Matrix (Fin m) (Fin n) ℝ} {c : EuclideanSpace ℝ (Fin n)} {a : Fin m → ℝ}
    (hsub : rlpPolyhedron A a ⊆ Metric.closedBall 0 R_x) :
    (rlpTruncPrimalVal R_x R_y c a A : EReal) ≤ rlpPrimalEReal A c a := by
  rw [rlpPrimalEReal_def]
  refine le_sInf fun _ ⟨x, hx, hxe⟩ ↦ hxe ▸
    EReal.coe_le_coe_iff.mpr (rlpTruncPrimalVal_le_rlpScaledLinearObj hRy (hsub hx) hx)

/-- Exact penalized-objective characterization of `rlpTruncPrimalVal` on `Metric.closedBall 0 R_x`
for `0 ≤ R_y`. -/
theorem rlpTruncPrimalVal_eq_sInf_penalized {m n : ℕ}
    {R_x R_y : ℝ} (hRy : 0 ≤ R_y)
    (c : EuclideanSpace ℝ (Fin n)) (a : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    rlpTruncPrimalVal R_x R_y c a A =
      sInf ((fun x ↦ rlpScaledLinearObj c x +
        ((Real.sqrt (n : ℝ))⁻¹ * R_y) *
          ‖posPartVec (WithLp.toLp 2 (A *ᵥ x.ofLp - a))‖) ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_x) := by
  have hr_y : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ * R_y :=
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hRy
  have hSy_ne : (nonnegClosedBall m ((Real.sqrt (n : ℝ))⁻¹ * R_y)).Nonempty :=
    nonempty_nonnegClosedBall_iff.mpr hr_y
  have : Nonempty (nonnegClosedBall m ((Real.sqrt (n : ℝ))⁻¹ * R_y)) := hSy_ne.to_subtype
  have hinner (x : EuclideanSpace ℝ (Fin n)) :
      (⨆ y : nonnegClosedBall m ((Real.sqrt (n : ℝ))⁻¹ * R_y),
          ProbabilityTheory.gordonPrimalKernel (rlpPsi c a) A x y.1) =
        rlpScaledLinearObj c x + ((Real.sqrt (n : ℝ))⁻¹ * R_y) *
          ‖posPartVec (WithLp.toLp 2 (A *ᵥ x.ofLp - a))‖ := by
    let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (A *ᵥ x.ofLp - a)
    have hbdd_inner : BddAbove ((fun y ↦ ⟪y, v⟫_ℝ) ''
        nonnegClosedBall m ((Real.sqrt (n : ℝ))⁻¹ * R_y)) :=
      ⟨((Real.sqrt (n : ℝ))⁻¹ * R_y) * ‖v‖, fun _ ⟨y, hy, hye⟩ ↦
        hye ▸ (real_inner_le_norm y v).trans (mul_le_mul_of_nonneg_right hy.2 (norm_nonneg _))⟩
    have hbdd_k := bddAbove_gordonPrimalKernel_rlpPsi
      (r_y := (Real.sqrt (n : ℝ))⁻¹ * R_y) c a A x
    rw [← sSup_inner_nonnegClosedBall_eq_mul_norm_posPartVec hr_y v]
    refine le_antisymm (ciSup_le fun y ↦ ?_) ?_
    · rw [gordonPrimalKernel_rlpPsi_eq]
      exact add_le_add le_rfl (le_csSup hbdd_inner ⟨y.1, y.2, rfl⟩)
    · rw [← le_sub_iff_add_le']
      refine csSup_le (hSy_ne.image _) fun _ ⟨y, hy, hye⟩ ↦ ?_
      rw [← hye, le_sub_iff_add_le', ← gordonPrimalKernel_rlpPsi_eq c a A x y]
      exact le_ciSup hbdd_k ⟨y, hy⟩
  rw [rlpTruncPrimalVal_def, ProbabilityTheory.gordonPrimalVal_def,
    ProbabilityTheory.gordonMinMax_def]
  simp_rw [hinner, iInf]
  congr 1; ext t; simp [mem_image]

/-- When `0 < n`, the polyhedron is nonempty and contained in `closedBall 0 R_x`, and some
unrestricted LP dual optimal multiplier has norm at most `R_y`, `rlpTruncPrimalVal` equals the
exact primal `sInf`. -/
theorem rlpTruncPrimalVal_eq_sInf_of_feas {m n : ℕ} (hn : 0 < n)
    {R_x R_y : ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {c : EuclideanSpace ℝ (Fin n)} {a : Fin m → ℝ}
    (hne : (rlpPolyhedron A a).Nonempty)
    (hsub : rlpPolyhedron A a ⊆ Metric.closedBall 0 R_x)
    (hD : ∃ y : Fin m → ℝ, LinearProgramming.IsUnrestrictedIneqDualOptimal (-A) (-a) c.ofLp y ∧
      ‖WithLp.toLp 2 y‖ ≤ R_y) :
    rlpTruncPrimalVal R_x R_y c a A =
      sInf ((fun x ↦ rlpScaledLinearObj c x) '' rlpPolyhedron A a) := by
  obtain ⟨y, hy_opt, hy_norm⟩ := hD
  have hRy : 0 ≤ R_y := (norm_nonneg _).trans hy_norm
  have hbdd : BddBelow ((fun x ↦ rlpScaledLinearObj c x) '' rlpPolyhedron A a) := by
    refine ⟨-((Real.sqrt (n : ℝ))⁻¹ * ‖c‖ * R_x), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [rlpScaledLinearObj_def]
    have hx_ball : ‖x‖ ≤ R_x := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hsub hx
    have hlow : -(‖c‖ * R_x) ≤ ⟪c, x⟫_ℝ := by
      have habs : -⟪c, x⟫_ℝ ≤ ‖c‖ * ‖x‖ := (neg_le_abs _).trans (abs_real_inner_le_norm c x)
      linarith [mul_le_mul_of_nonneg_left hx_ball (norm_nonneg c)]
    calc -((Real.sqrt (n : ℝ))⁻¹ * ‖c‖ * R_x) = (Real.sqrt (n : ℝ))⁻¹ * -(‖c‖ * R_x) := by ring
      _ ≤ (Real.sqrt (n : ℝ))⁻¹ * ⟪c, x⟫_ℝ :=
          mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr (Real.sqrt_nonneg _))
  refine le_antisymm ?_ ?_
  · have hle_ereal : (rlpTruncPrimalVal R_x R_y c a A : EReal) ≤
        ((sInf ((fun x ↦ rlpScaledLinearObj c x) '' rlpPolyhedron A a) : ℝ) : EReal) :=
      (rlpTruncPrimalVal_le_rlpPrimalEReal_of_subset (c := c) hRy hsub).trans_eq
        (rlpPrimalEReal_eq_coe_sInf_of_bddBelow hne hbdd)
    exact EReal.coe_le_coe_iff.mp hle_ereal
  · have hne' := hne
    obtain ⟨x₀, hx₀⟩ := hne
    have hRx : 0 ≤ R_x := (norm_nonneg x₀).trans
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hsub hx₀)
    have : Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_x) :=
      (Metric.nonempty_closedBall.mpr hRx).to_subtype
    let y' : EuclideanSpace ℝ (Fin m) := (Real.sqrt (n : ℝ))⁻¹ • WithLp.toLp 2 y
    have hy'_mem : y' ∈ nonnegClosedBall m ((Real.sqrt (n : ℝ))⁻¹ * R_y) := by
      have hinv_nn : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
      exact ⟨fun i ↦ mul_nonneg hinv_nn (hy_opt.isUnrestrictedIneqDualFeasible.nonneg i), by
        rw [norm_smul, Real.norm_of_nonneg hinv_nn]
        exact mul_le_mul_of_nonneg_left hy_norm hinv_nn⟩
    have hdual_val : sInf ((fun x ↦ rlpScaledLinearObj c x) '' rlpPolyhedron A a) =
        (Real.sqrt (n : ℝ))⁻¹ * ((-a) ⬝ᵥ y) := by
      rw [rlpPrimal_eq_unrestrictedDual_of_bddBelow hn hne' hbdd]
      have hk : 0 < (Real.sqrt (n : ℝ))⁻¹ :=
        inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
      let DF : Set (Fin m → ℝ) :=
        {y' | LinearProgramming.IsUnrestrictedIneqDualFeasible (-A) c.ofLp y'}
      have hne_D : (((-a) ⬝ᵥ ·) '' DF).Nonempty :=
        ⟨(-a) ⬝ᵥ y, y, hy_opt.isUnrestrictedIneqDualFeasible, rfl⟩
      have hbdd_D : BddAbove (((-a) ⬝ᵥ ·) '' DF) := by
        refine ⟨c.ofLp ⬝ᵥ x₀.ofLp, fun _ ⟨y'', hy'', hy''e⟩ ↦ ?_⟩
        rw [← hy''e]
        refine LinearProgramming.unrestrictedIneq_weak_duality ?_ hy''
        rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff]
        intro i; simpa [Matrix.neg_mulVec, neg_le_neg_iff] using hx₀ i
      rw [show ((fun y' ↦ (Real.sqrt (n : ℝ))⁻¹ * ((-a) ⬝ᵥ y')) '' DF) =
          (fun r ↦ (Real.sqrt (n : ℝ))⁻¹ * r) '' (((-a) ⬝ᵥ ·) '' DF) by ext r; simp [mem_image],
        real_sSup_const_mul_image hne_D hbdd_D hk, ← hy_opt.dotProduct_eq_sSup]
    rw [hdual_val, rlpTruncPrimalVal_def, ProbabilityTheory.gordonPrimalVal_def,
      ProbabilityTheory.gordonMinMax_def]
    refine le_ciInf fun x ↦ ?_
    have hkern_eq : ProbabilityTheory.gordonPrimalKernel (rlpPsi c a) A x.1 y' =
        (Real.sqrt (n : ℝ))⁻¹ * ((-a) ⬝ᵥ y) := by
      rw [gordonPrimalKernel_rlpPsi_eq, rlpScaledLinearObj_def, inner_eq_dotProduct]
      have h1 : ⟪y', WithLp.toLp 2 (A *ᵥ x.1.ofLp - a)⟫_ℝ =
          (Real.sqrt (n : ℝ))⁻¹ * (y ⬝ᵥ (A *ᵥ x.1.ofLp) - y ⬝ᵥ a) := by
        simp only [y', PiLp.inner_apply, RCLike.inner_apply,
          starRingEnd_apply, star_trivial, dotProduct, Pi.sub_apply, PiLp.smul_apply, smul_eq_mul]
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 : c.ofLp ⬝ᵥ x.1.ofLp + y ⬝ᵥ (A *ᵥ x.1.ofLp) = 0 := by
        rw [← hy_opt.isUnrestrictedIneqDualFeasible.1, Matrix.transpose_neg,
          Matrix.neg_mulVec, neg_dotProduct, Matrix.mulVec_transpose,
          Matrix.dotProduct_mulVec, neg_add_cancel]
      rw [h1]
      calc (Real.sqrt (n : ℝ))⁻¹ * (c.ofLp ⬝ᵥ x.1.ofLp) +
            (Real.sqrt (n : ℝ))⁻¹ * (y ⬝ᵥ (A *ᵥ x.1.ofLp) - y ⬝ᵥ a)
          = (Real.sqrt (n : ℝ))⁻¹ *
              ((c.ofLp ⬝ᵥ x.1.ofLp + y ⬝ᵥ (A *ᵥ x.1.ofLp)) - y ⬝ᵥ a) := by ring
        _ = (Real.sqrt (n : ℝ))⁻¹ * ((-a) ⬝ᵥ y) := by
            rw [h2, zero_sub, neg_dotProduct, dotProduct_comm]
    exact hkern_eq ▸ le_ciSup (bddAbove_gordonPrimalKernel_rlpPsi c a A x.1) ⟨y', hy'_mem⟩

/-- Finite-`n` Gordon lower-tail probability bound for `rlpTruncPrimalVal`. -/
theorem rlpTrunc_gordon_measureReal_lt_le {m n : ℕ}
    {R_x R_y : ℝ} (hRx : 0 ≤ R_x) (hRy : 0 ≤ R_y)
    (c : EuclideanSpace ℝ (Fin n)) (a : Fin m → ℝ) (t : ℝ) :
    (TauCeti.Probability.stdGaussianMatrix m n).real
        {A | rlpTruncPrimalVal R_x R_y c a A < t} ≤
      2 * ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)).real
        {p | rlpTruncAuxVal R_x R_y c a p.1 p.2 < t} :=
  ProbabilityTheory.gordon_compact_measureReal_lt_le
    (isCompact_closedBall 0 R_x) (Metric.nonempty_closedBall.mpr hRx)
    (isCompact_nonnegClosedBall m ((Real.sqrt (n : ℝ))⁻¹ * R_y))
    (nonempty_nonnegClosedBall_iff.mpr (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hRy))
    (continuous_rlpPsi c a).continuousOn t

/-- Finite-`n` Gordon expectation bound for `rlpTruncAuxVal` and `rlpTruncPrimalVal`. -/
theorem rlpTrunc_gordon_integral_le {m n : ℕ}
    {R_x R_y : ℝ} (hRx : 0 ≤ R_x) (hRy : 0 ≤ R_y)
    (c : EuclideanSpace ℝ (Fin n)) (a : Fin m → ℝ) :
    ∫ p, rlpTruncAuxVal R_x R_y c a p.1 p.2
        ∂((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) ≤
      (∫ A, rlpTruncPrimalVal R_x R_y c a A ∂(TauCeti.Probability.stdGaussianMatrix m n)) +
        R_x * ((Real.sqrt (n : ℝ))⁻¹ * R_y) * √(2 / Real.pi) :=
  ProbabilityTheory.gordon_compact_integral_le
    (isCompact_closedBall 0 R_x) (Metric.nonempty_closedBall.mpr hRx)
    (isCompact_nonnegClosedBall m ((Real.sqrt (n : ℝ))⁻¹ * R_y))
    (nonempty_nonnegClosedBall_iff.mpr (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hRy))
    (continuous_rlpPsi c a).continuousOn
    Subset.rfl (fun _ hy ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hy.2)

/-- Finite-`n` CGMT concentration transfer for `rlpTruncPrimalVal` around the expected
`rlpTruncAuxVal`. -/
theorem rlpTrunc_cgmt_measureReal_abs_sub_integral_gt_le {m n : ℕ} (hn : 0 < n)
    {R_x R_y : ℝ} (hRx : 0 < R_x) (hRy : 0 < R_y)
    (c : EuclideanSpace ℝ (Fin n)) (a : Fin m → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.Probability.stdGaussianMatrix m n).real
        {A | t < |rlpTruncPrimalVal R_x R_y c a A -
          ∫ p, rlpTruncAuxVal R_x R_y c a p.1 p.2
            ∂((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
              (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1))|} ≤
      4 * Real.exp (-t ^ 2 /
        (4 * R_x ^ 2 * ((Real.sqrt (n : ℝ))⁻¹ * R_y) ^ 2 +
          √2 * R_x * ((Real.sqrt (n : ℝ))⁻¹ * R_y) * t)) := by
  let rx : ℝ≥0 := ⟨R_x, hRx.le⟩
  let ry : ℝ≥0 := ⟨(Real.sqrt (n : ℝ))⁻¹ * R_y,
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hRy.le⟩
  have hry_pos : 0 < (ry : ℝ) :=
    mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))) hRy
  have hcgmt := ProbabilityTheory.cgmt_measureReal_abs_sub_integral_gt_le
    (R_x := rx) (R_y := ry)
    (isCompact_closedBall 0 (rx : ℝ)) (Metric.nonempty_closedBall.mpr hRx.le)
    (isCompact_nonnegClosedBall m (ry : ℝ)) (nonempty_nonnegClosedBall_iff.mpr hry_pos.le)
    (continuous_rlpPsi c a).continuousOn
    (fun _ _ ↦ convexOn_rlpPsi c a (convex_closedBall 0 (rx : ℝ)) _)
    (fun _ _ ↦ concaveOn_rlpPsi c a (convex_nonnegClosedBall m (ry : ℝ)) _)
    Subset.rfl (fun _ hy ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hy.2) ht
  dsimp only [rx, ry] at hcgmt
  simp_rw [rlpTruncPrimalVal_def, rlpTruncAuxVal_def]
  exact hcgmt

end PosPartAndTruncated

/-! ### Mean width and right-orthogonal invariance -/

section MeanWidthAndInvariance

/-- Mean width `2 * (rlpConvexBody hne hbdd).meanRadius` of a nonempty bounded polyhedron. -/
def polyhedronMeanWidth {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {a : Fin m → ℝ}
    (hne : (rlpPolyhedron A a).Nonempty)
    (hbdd : Bornology.IsBounded (rlpPolyhedron A a)) : ℝ :=
  2 * (rlpConvexBody hne hbdd).meanRadius

/-- Definitional unfolding of `polyhedronMeanWidth`. -/
theorem polyhedronMeanWidth_def {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {a : Fin m → ℝ}
    (hne : (rlpPolyhedron A a).Nonempty)
    (hbdd : Bornology.IsBounded (rlpPolyhedron A a)) :
    polyhedronMeanWidth hne hbdd = 2 * (rlpConvexBody hne hbdd).meanRadius := rfl

/-- Spherical integral representation of `polyhedronMeanWidth` via `ConvexBody.width`. -/
theorem polyhedronMeanWidth_eq_integral_width {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {a : Fin m → ℝ}
    (hne : (rlpPolyhedron A a).Nonempty)
    (hbdd : Bornology.IsBounded (rlpPolyhedron A a)) :
    polyhedronMeanWidth hne hbdd =
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (rlpConvexBody hne hbdd).width (InnerProductSpace.toDual ℝ _ θ.1)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  let K : ConvexBody (EuclideanSpace ℝ (Fin n)) := rlpConvexBody hne hbdd
  let σ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    Subtype.map (LinearIsometryEquiv.neg ℝ) fun x hx ↦ by simpa using hx
  have hg_mp : MeasurePreserving g σ σ :=
    ⟨(LinearIsometryEquiv.neg ℝ).continuous.measurable.subtype_map _,
      (LinearIsometryEquiv.neg ℝ).map_uniformSphereMeasure⟩
  have hint_pos : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      K.innerSupportFun θ.1) σ := K.integrable_innerSupportFun_uniformSphereMeasure
  have hint_neg : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      K.innerSupportFun (-θ.1)) σ :=
    (hg_mp.integrable_comp hint_pos.aestronglyMeasurable).mpr hint_pos
  have hwidth_eq : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      K.width (InnerProductSpace.toDual ℝ _ θ.1)) =
      fun θ ↦ K.innerSupportFun θ.1 + K.innerSupportFun (-θ.1) := by
    ext θ
    rw [ConvexBody.width_def, ConvexBody.innerSupportFun_eq_supportFun_toDual,
      ConvexBody.innerSupportFun_eq_supportFun_toDual, map_neg]
  have hint_neg_eq : ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      K.innerSupportFun (-θ.1) ∂σ = K.meanRadius := by
    rw [ConvexBody.meanRadius_def]
    have hm_int : AEStronglyMeasurable
        (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ K.innerSupportFun θ.1)
        (Measure.map g σ) := hg_mp.map_eq.symm ▸ hint_pos.aestronglyMeasurable
    have him := integral_map
      (f := fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ K.innerSupportFun θ.1)
      hg_mp.measurable.aemeasurable hm_int
    rw [hg_mp.map_eq] at him
    exact him.symm
  rw [hwidth_eq, integral_add hint_pos hint_neg, ← ConvexBody.meanRadius_def, hint_neg_eq,
    polyhedronMeanWidth_def, two_mul]

/-- The mean width of every nonempty bounded polyhedron is nonnegative. -/
theorem polyhedronMeanWidth_nonneg {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {a : Fin m → ℝ}
    (hne : (rlpPolyhedron A a).Nonempty)
    (hbdd : Bornology.IsBounded (rlpPolyhedron A a)) :
    0 ≤ polyhedronMeanWidth hne hbdd := by
  rw [polyhedronMeanWidth_eq_integral_width]
  exact integral_nonneg fun θ ↦ (rlpConvexBody hne hbdd).width_nonneg _

/-- Inner support function of `rlpConvexBody` in terms of the scaled primal infimum. -/
theorem innerSupportFun_rlpConvexBody_eq_neg_rlpPrimal {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} {a : Fin m → ℝ}
    (hne : (rlpPolyhedron A a).Nonempty)
    (hbdd : Bornology.IsBounded (rlpPolyhedron A a))
    (c : EuclideanSpace ℝ (Fin n)) :
    (rlpConvexBody hne hbdd).innerSupportFun c =
      -Real.sqrt (n : ℝ) * sInf ((fun x ↦ rlpScaledLinearObj (-c) x) '' rlpPolyhedron A a) := by
  let K : ConvexBody (EuclideanSpace ℝ (Fin n)) := rlpConvexBody hne hbdd
  have hn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  have himg_cpt : IsCompact ((fun x ↦ rlpScaledLinearObj (-c) x) '' rlpPolyhedron A a) :=
    K.isCompact.image (by change Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
      (Real.sqrt (n : ℝ))⁻¹ * ⟪-c, x⟫_ℝ; fun_prop)
  have hS_ne : ((fun x ↦ rlpScaledLinearObj (-c) x) '' rlpPolyhedron A a).Nonempty := hne.image _
  have hS_bdd : BddBelow ((fun x ↦ rlpScaledLinearObj (-c) x) '' rlpPolyhedron A a) :=
    himg_cpt.bddBelow
  have heq_img : (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, c⟫_ℝ) '' (K : Set _) =
      (fun r ↦ -(Real.sqrt (n : ℝ) * r)) ''
        ((fun x ↦ rlpScaledLinearObj (-c) x) '' rlpPolyhedron A a) := by
    ext r
    simp only [mem_image]
    have hval (x : EuclideanSpace ℝ (Fin n)) :
        -(Real.sqrt (n : ℝ) * rlpScaledLinearObj (-c) x) = ⟪x, c⟫_ℝ := by
      rw [rlpScaledLinearObj_def, inner_neg_left, real_inner_comm]
      have hne0 : Real.sqrt (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp [hne0]
    exact ⟨fun ⟨x, hx, hx'⟩ ↦ ⟨rlpScaledLinearObj (-c) x, ⟨x, hx, rfl⟩, hx' ▸ hval x⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hx'⟩ ↦ ⟨x, hx, hx' ▸ (hval x).symm⟩⟩
  rw [ConvexBody.innerSupportFun_def, heq_img]
  have hsSup_eq : sSup ((fun r ↦ -(Real.sqrt (n : ℝ) * r)) ''
      ((fun x ↦ rlpScaledLinearObj (-c) x) '' rlpPolyhedron A a)) =
      -(Real.sqrt (n : ℝ) * sInf ((fun x ↦ rlpScaledLinearObj (-c) x) '' rlpPolyhedron A a)) := by
    refine le_antisymm (csSup_le (hS_ne.image _) fun _ ⟨r, hr, hr'⟩ ↦
        hr' ▸ neg_le_neg (mul_le_mul_of_nonneg_left (csInf_le hS_bdd hr) hn_pos.le)) ?_
    obtain ⟨b, hb⟩ := hS_bdd
    have hbdd_sup : BddAbove ((fun r ↦ -(Real.sqrt (n : ℝ) * r)) ''
        ((fun x ↦ rlpScaledLinearObj (-c) x) '' rlpPolyhedron A a)) :=
      ⟨-(Real.sqrt (n : ℝ) * b), fun _ ⟨r', hr', hr''⟩ ↦
        hr'' ▸ neg_le_neg (mul_le_mul_of_nonneg_left (hb hr') hn_pos.le)⟩
    rw [neg_le, ← div_le_iff₀' hn_pos]
    exact le_csInf hS_ne fun r hr ↦ (div_le_iff₀' hn_pos).mpr
      (neg_le.mp (le_csSup hbdd_sup ⟨r, hr, rfl⟩))
  rw [hsSup_eq, neg_mul]

private lemma orthReflection_apply_eq_of_norm_eq {n : ℕ}
    {c₁ c₂ : EuclideanSpace ℝ (Fin n)} (hnorm : ‖c₁‖ = ‖c₂‖) :
    EuclideanGeometry.orthReflection (c₁ - c₂) c₁ = c₂ := by
  by_cases h : c₁ = c₂
  · subst h; simp
  · have hu_sq : ‖c₁ - c₂‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
    have hinner : 2 * ⟪c₁ - c₂, c₁⟫_ℝ = ‖c₁ - c₂‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, hnorm,
        real_inner_comm c₂ c₁]
      ring
    rw [EuclideanGeometry.orthReflection_apply, hinner, div_self hu_sq, one_smul]
    abel

private def orthReflectionMatrix {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ EuclideanGeometry.orthReflection u (EuclideanSpace.single j 1) i

private lemma orthReflectionMatrix_mulVec {n : ℕ} (u x : EuclideanSpace ℝ (Fin n)) :
    WithLp.toLp 2 (orthReflectionMatrix u *ᵥ x.ofLp) = EuclideanGeometry.orthReflection u x := by
  let R := EuclideanGeometry.orthReflection u
  ext i
  change ∑ j : Fin n, R (EuclideanSpace.single j 1) i * x j = (R x) i
  have h1 (j : Fin n) : R (EuclideanSpace.single j 1) i = R (EuclideanSpace.single i 1) j := by
    have hs1 : R (EuclideanSpace.single j 1) i =
        ⟪R (EuclideanSpace.single j 1), EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
      simp [EuclideanSpace.inner_single_right]
    have hs2 : R (EuclideanSpace.single i 1) j =
        ⟪EuclideanSpace.single j (1 : ℝ), R (EuclideanSpace.single i 1)⟫_ℝ := by
      rw [real_inner_comm]; simp [EuclideanSpace.inner_single_right]
    rw [hs1, hs2]
    exact EuclideanGeometry.inner_orthReflection_left u _ _
  simp_rw [h1]
  rw [← show ⟪R (EuclideanSpace.single i 1), x⟫_ℝ =
      ∑ j : Fin n, R (EuclideanSpace.single i 1) j * x j by
    simp [PiLp.inner_apply, mul_comm]]
  dsimp only [R]
  rw [EuclideanGeometry.inner_orthReflection_left, EuclideanSpace.inner_single_left]
  simp

private lemma orthReflectionMatrix_transpose_mul_self {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    (orthReflectionMatrix u)ᵀ * orthReflectionMatrix u = 1 := by
  ext i j
  let R := EuclideanGeometry.orthReflection u
  have hinner : ∑ k : Fin n, orthReflectionMatrix u k i * orthReflectionMatrix u k j =
      ⟪R (EuclideanSpace.single i 1), R (EuclideanSpace.single j 1)⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      orthReflectionMatrix, Matrix.of_apply, mul_comm]
    rfl
  rw [Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply]
  rw [hinner, R.inner_map_map]
  simp [EuclideanSpace.inner_single_right, PiLp.single_apply, Matrix.one_apply, eq_comm]

private lemma rlpPrimalEReal_mul_orthReflectionMatrix {m n : ℕ}
    {c₁ c₂ : EuclideanSpace ℝ (Fin n)} (hnorm : ‖c₁‖ = ‖c₂‖)
    (a : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    rlpPrimalEReal (A * orthReflectionMatrix (c₁ - c₂)) c₂ a = rlpPrimalEReal A c₁ a := by
  let R := EuclideanGeometry.orthReflection (c₁ - c₂)
  let Q := orthReflectionMatrix (c₁ - c₂)
  have hRc₁ : R c₁ = c₂ := orthReflection_apply_eq_of_norm_eq hnorm
  have hRx (x : EuclideanSpace ℝ (Fin n)) : Q *ᵥ x.ofLp = (R x).ofLp := by
    simpa [Q, R] using congrArg WithLp.ofLp (orthReflectionMatrix_mulVec (c₁ - c₂) x)
  have hpoly (x : EuclideanSpace ℝ (Fin n)) :
      x ∈ rlpPolyhedron (A * Q) a ↔ R x ∈ rlpPolyhedron A a := by
    simp only [mem_rlpPolyhedron_iff, ← Matrix.mulVec_mulVec, hRx]
  have hobj (x : EuclideanSpace ℝ (Fin n)) :
      rlpScaledLinearObj c₂ x = rlpScaledLinearObj c₁ (R x) := by
    rw [rlpScaledLinearObj_def, rlpScaledLinearObj_def, ← hRc₁]
    dsimp only [R]
    rw [EuclideanGeometry.inner_orthReflection_left]
  have himg : (fun x ↦ (rlpScaledLinearObj c₂ x : EReal)) '' rlpPolyhedron (A * Q) a =
      (fun u ↦ (rlpScaledLinearObj c₁ u : EReal)) '' rlpPolyhedron A a := by
    ext t
    simp only [mem_image]
    refine ⟨fun ⟨x, hx, hx'⟩ ↦ ⟨R x, (hpoly x).mp hx, by rw [← hx', hobj x]⟩,
      fun ⟨u, hu, hu'⟩ ↦ ⟨R u, (hpoly (R u)).mpr ?_, ?_⟩⟩
    · dsimp only [R]; simpa [EuclideanGeometry.orthReflection_orthReflection] using hu
    · rw [← hu', hobj (R u)]
      dsimp only [R]; simp [EuclideanGeometry.orthReflection_orthReflection]
  rw [rlpPrimalEReal_def, rlpPrimalEReal_def, himg]

private lemma rlpTruncPrimalVal_mul_orthReflectionMatrix {m n : ℕ} (R_x R_y : ℝ)
    {c₁ c₂ : EuclideanSpace ℝ (Fin n)} (hnorm : ‖c₁‖ = ‖c₂‖)
    (a : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    rlpTruncPrimalVal R_x R_y c₂ a (A * orthReflectionMatrix (c₁ - c₂)) =
      rlpTruncPrimalVal R_x R_y c₁ a A := by
  let R := EuclideanGeometry.orthReflection (c₁ - c₂)
  let Q := orthReflectionMatrix (c₁ - c₂)
  have hRc₁ : R c₁ = c₂ := orthReflection_apply_eq_of_norm_eq hnorm
  have hRx (x : EuclideanSpace ℝ (Fin n)) : Q *ᵥ x.ofLp = (R x).ofLp := by
    simpa [Q, R] using congrArg WithLp.ofLp (orthReflectionMatrix_mulVec (c₁ - c₂) x)
  have hkern (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
      ProbabilityTheory.gordonPrimalKernel (rlpPsi c₂ a) (A * Q) x y =
        ProbabilityTheory.gordonPrimalKernel (rlpPsi c₁ a) A (R x) y := by
    rw [gordonPrimalKernel_rlpPsi_eq, gordonPrimalKernel_rlpPsi_eq, ← Matrix.mulVec_mulVec, hRx,
      rlpScaledLinearObj_def, rlpScaledLinearObj_def, ← hRc₁]
    dsimp only [R]
    rw [EuclideanGeometry.inner_orthReflection_left]
  let S_x : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R_x
  let S_y : Set (EuclideanSpace ℝ (Fin m)) := nonnegClosedBall m ((Real.sqrt (n : ℝ))⁻¹ * R_y)
  have hsup_eq (x : EuclideanSpace ℝ (Fin n)) :
      (⨆ y : S_y, ProbabilityTheory.gordonPrimalKernel (rlpPsi c₂ a) (A * Q) x y.1) =
        ⨆ y : S_y, ProbabilityTheory.gordonPrimalKernel (rlpPsi c₁ a) A (R x) y.1 := by
    congr 1; ext y; exact hkern x y.1
  rw [rlpTruncPrimalVal_def, rlpTruncPrimalVal_def, ProbabilityTheory.gordonPrimalVal_def,
    ProbabilityTheory.gordonPrimalVal_def, ProbabilityTheory.gordonMinMax_def,
    ProbabilityTheory.gordonMinMax_def, iInf, iInf]
  congr 1; ext t
  simp only [mem_range, Subtype.exists]
  refine ⟨fun ⟨x, hx, htx⟩ ↦ ⟨R x, by simpa [S_x, R.norm_map] using hx, (hsup_eq x).symm.trans htx⟩,
    fun ⟨u, hu, htu⟩ ↦ ⟨R u, by simpa [S_x, R.norm_map] using hu, ?_⟩⟩
  rw [hsup_eq (R u)]
  dsimp only [R]
  simpa [EuclideanGeometry.orthReflection_orthReflection] using htu

/-- Orthogonal invariance of `rlpPrimalEReal` under standard Gaussian `A`: equal-norm
objective vectors `c₁` and `c₂` induce the same law. -/
theorem rlpPrimalEReal_measureReal_eq_of_norm_eq {m n : ℕ}
    {c₁ c₂ : EuclideanSpace ℝ (Fin n)} (hnorm : ‖c₁‖ = ‖c₂‖)
    (a : Fin m → ℝ) {S : Set EReal} (hS : MeasurableSet S) :
    (TauCeti.Probability.stdGaussianMatrix m n).real {A | rlpPrimalEReal A c₁ a ∈ S} =
      (TauCeti.Probability.stdGaussianMatrix m n).real {A | rlpPrimalEReal A c₂ a ∈ S} := by
  have hmp := TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix (m := m)
    (orthReflectionMatrix_transpose_mul_self (c₁ - c₂))
  have hpre : {A : Matrix (Fin m) (Fin n) ℝ | rlpPrimalEReal A c₁ a ∈ S} =
      (fun A ↦ A * orthReflectionMatrix (c₁ - c₂)) ⁻¹'
        {A : Matrix (Fin m) (Fin n) ℝ | rlpPrimalEReal A c₂ a ∈ S} := by
    ext A; simp only [mem_preimage, mem_ofPred_eq, rlpPrimalEReal_mul_orthReflectionMatrix hnorm]
  rw [hpre]
  exact hmp.measureReal_preimage (measurable_rlpPrimalEReal c₂ a hS).nullMeasurableSet

private lemma measurable_rlpTruncPrimalVal {m n : ℕ} (R_x R_y : ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (a : Fin m → ℝ) :
    Measurable (rlpTruncPrimalVal R_x R_y c a) := by
  by_cases hRx : 0 ≤ R_x
  · by_cases hRy : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ * R_y
    · exact (ProbabilityTheory.continuous_gordonPrimalVal_of_isCompact
        (isCompact_closedBall 0 R_x) (Metric.nonempty_closedBall.mpr hRx)
        (isCompact_nonnegClosedBall m ((Real.sqrt (n : ℝ))⁻¹ * R_y))
        (nonempty_nonnegClosedBall_iff.mpr hRy)
        (continuous_rlpPsi c a).continuousOn).measurable
    · have : IsEmpty (nonnegClosedBall m ((Real.sqrt (n : ℝ))⁻¹ * R_y)) := by
        rw [isEmpty_coe_sort]
        exact Set.not_nonempty_iff_eq_empty.mp (by rwa [nonempty_nonnegClosedBall_iff])
      have : Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_x) :=
        (Metric.nonempty_closedBall.mpr hRx).to_subtype
      rw [show rlpTruncPrimalVal R_x R_y c a = fun _ ↦ 0 by
        ext A; rw [rlpTruncPrimalVal_def, ProbabilityTheory.gordonPrimalVal_def,
          ProbabilityTheory.gordonMinMax_def]; simp [Real.sSup_empty]]
      exact measurable_const
  · have : IsEmpty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_x) := by
      rw [isEmpty_coe_sort]
      exact Set.not_nonempty_iff_eq_empty.mp (by simpa [Metric.nonempty_closedBall] using hRx)
    rw [show rlpTruncPrimalVal R_x R_y c a = fun _ ↦ 0 by
      ext A; rw [rlpTruncPrimalVal_def, ProbabilityTheory.gordonPrimalVal_def,
        ProbabilityTheory.gordonMinMax_def]; simp [Real.sInf_empty]]
    exact measurable_const

/-- Orthogonal invariance in distribution of `rlpTruncPrimalVal` under standard Gaussian `A`. -/
theorem rlpTruncPrimalVal_measureReal_eq_of_norm_eq {m n : ℕ} (R_x R_y : ℝ)
    {c₁ c₂ : EuclideanSpace ℝ (Fin n)} (hnorm : ‖c₁‖ = ‖c₂‖)
    (a : Fin m → ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    (TauCeti.Probability.stdGaussianMatrix m n).real
        {A | rlpTruncPrimalVal R_x R_y c₁ a A ∈ S} =
      (TauCeti.Probability.stdGaussianMatrix m n).real
        {A | rlpTruncPrimalVal R_x R_y c₂ a A ∈ S} := by
  have hmp := TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix (m := m)
    (orthReflectionMatrix_transpose_mul_self (c₁ - c₂))
  have hpre : {A : Matrix (Fin m) (Fin n) ℝ | rlpTruncPrimalVal R_x R_y c₁ a A ∈ S} =
      (fun A ↦ A * orthReflectionMatrix (c₁ - c₂)) ⁻¹'
        {A : Matrix (Fin m) (Fin n) ℝ | rlpTruncPrimalVal R_x R_y c₂ a A ∈ S} := by
    ext A
    simp only [mem_preimage, mem_ofPred_eq,
      rlpTruncPrimalVal_mul_orthReflectionMatrix R_x R_y hnorm a A]
  rw [hpre]
  exact hmp.measureReal_preimage (measurable_rlpTruncPrimalVal R_x R_y c₂ a hS).nullMeasurableSet

/-- Orthogonal invariance of the expectation of `rlpTruncPrimalVal` under standard Gaussian `A`. -/
theorem integral_rlpTruncPrimalVal_eq_of_norm_eq {m n : ℕ} (R_x R_y : ℝ)
    {c₁ c₂ : EuclideanSpace ℝ (Fin n)} (hnorm : ‖c₁‖ = ‖c₂‖) (a : Fin m → ℝ) :
    ∫ A, rlpTruncPrimalVal R_x R_y c₁ a A ∂(TauCeti.Probability.stdGaussianMatrix m n) =
      ∫ A, rlpTruncPrimalVal R_x R_y c₂ a A ∂(TauCeti.Probability.stdGaussianMatrix m n) := by
  have hmp := TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix (m := m)
    (orthReflectionMatrix_transpose_mul_self (c₁ - c₂))
  have heq : (fun A : Matrix (Fin m) (Fin n) ℝ ↦ rlpTruncPrimalVal R_x R_y c₁ a A) =
      fun A ↦ rlpTruncPrimalVal R_x R_y c₂ a (A * orthReflectionMatrix (c₁ - c₂)) :=
    funext fun A ↦ (rlpTruncPrimalVal_mul_orthReflectionMatrix R_x R_y hnorm a A).symm
  rw [heq, ← integral_map hmp.measurable.aemeasurable
    (hmp.map_eq.symm ▸ (measurable_rlpTruncPrimalVal R_x R_y c₂ a).aestronglyMeasurable),
    hmp.map_eq]

end MeanWidthAndInvariance

/-! ### Feasibility containment and finite-dimensional unboundedness witness -/

section FeasibilityAndWitness

/-- Feasibility-cone radial minimum `min_{‖u‖=1} max_{y≥0, ‖y‖≤n⁻¹/²} ⟪y, A u⟫_ℝ`. -/
def rlpFeasVal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ProbabilityTheory.gordonPrimalVal (Metric.sphere 0 1)
    (nonnegClosedBall m (Real.sqrt (n : ℝ))⁻¹) (fun _ _ ↦ 0) A

/-- Definitional unfolding of `rlpFeasVal`. -/
theorem rlpFeasVal_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    rlpFeasVal A = ProbabilityTheory.gordonPrimalVal (Metric.sphere 0 1)
      (nonnegClosedBall m (Real.sqrt (n : ℝ))⁻¹) (fun _ _ ↦ 0) A := rfl

/-- Auxiliary separable feasibility value corresponding to `rlpFeasVal`. -/
def rlpFeasAuxVal {m n : ℕ} (g : Fin m → ℝ) (h : Fin n → ℝ) : ℝ :=
  ProbabilityTheory.gordonAuxVal (Metric.sphere 0 1)
    (nonnegClosedBall m (Real.sqrt (n : ℝ))⁻¹) (fun _ _ ↦ 0) g h

/-- Definitional unfolding of `rlpFeasAuxVal`. -/
theorem rlpFeasAuxVal_def {m n : ℕ} (g : Fin m → ℝ) (h : Fin n → ℝ) :
    rlpFeasAuxVal g h = ProbabilityTheory.gordonAuxVal (Metric.sphere 0 1)
      (nonnegClosedBall m (Real.sqrt (n : ℝ))⁻¹) (fun _ _ ↦ 0) g h := rfl

/-- If `rlpFeasVal A ≥ δ > 0` (`0 < n`), then every `x ∈ rlpPolyhedron A a` satisfies
`‖x‖ ≤ (Real.sqrt n)⁻¹ * ‖posPartVec (WithLp.toLp 2 a)‖ / δ`. -/
theorem rlpPolyhedron_subset_closedBall_of_feas {m n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} {a : Fin m → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hfeas : δ ≤ rlpFeasVal A) :
    ∀ x ∈ rlpPolyhedron A a,
      ‖x‖ ≤ (Real.sqrt (n : ℝ))⁻¹ * ‖posPartVec (WithLp.toLp 2 a)‖ / δ := by
  intro x hx
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [norm_zero]; positivity
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let u : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
    have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
        inv_mul_cancel₀ hx_pos.ne']
    let S_x : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
    let r_y : ℝ := (Real.sqrt (n : ℝ))⁻¹
    let S_y : Set (EuclideanSpace ℝ (Fin m)) := nonnegClosedBall m r_y
    have hr_y : 0 ≤ r_y := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have : Nonempty S_x := ⟨u, hu_mem⟩
    have : Nonempty S_y := (nonempty_nonnegClosedBall_iff.mpr hr_y).to_subtype
    have hsup_u (w : EuclideanSpace ℝ (Fin n)) :
        (⨆ y : S_y, ProbabilityTheory.gordonPrimalKernel (fun _ _ ↦ 0) A w y.1) =
          r_y * ‖posPartVec (WithLp.toLp 2 (A *ᵥ w.ofLp))‖ := by
      have hfun : (fun y : S_y ↦ ProbabilityTheory.gordonPrimalKernel (fun _ _ ↦ 0) A w y.1) =
          fun y : S_y ↦ ⟪y.1, WithLp.toLp 2 (A *ᵥ w.ofLp)⟫_ℝ := by
        ext y; simp [ProbabilityTheory.gordonPrimalKernel_def]
      rw [hfun, iSup, show Set.range (fun y : S_y ↦ ⟪y.1, WithLp.toLp 2 (A *ᵥ w.ofLp)⟫_ℝ) =
          (fun y ↦ ⟪y, WithLp.toLp 2 (A *ᵥ w.ofLp)⟫_ℝ) '' S_y by ext t; simp,
        sSup_inner_nonnegClosedBall_eq_mul_norm_posPartVec hr_y]
    have hbdd : BddBelow (Set.range fun w : S_x ↦
        ⨆ y : S_y, ProbabilityTheory.gordonPrimalKernel (fun _ _ ↦ 0) A w.1 y.1) :=
      ⟨0, Set.forall_mem_range.mpr fun w ↦
        (hsup_u w.1).symm ▸ mul_nonneg hr_y (norm_nonneg _)⟩
    have hfeas_u : δ ≤ r_y * ‖posPartVec (WithLp.toLp 2 (A *ᵥ u.ofLp))‖ := by
      calc δ ≤ rlpFeasVal A := hfeas
        _ = ⨅ w : S_x, ⨆ y : S_y,
              ProbabilityTheory.gordonPrimalKernel (fun _ _ ↦ 0) A w.1 y.1 := by
            rw [rlpFeasVal_def, ProbabilityTheory.gordonPrimalVal_def,
              ProbabilityTheory.gordonMinMax_def]
        _ ≤ ⨆ y : S_y, ProbabilityTheory.gordonPrimalKernel (fun _ _ ↦ 0) A u y.1 :=
            ciInf_le hbdd ⟨u, hu_mem⟩
        _ = r_y * ‖posPartVec (WithLp.toLp 2 (A *ᵥ u.ofLp))‖ := hsup_u u
    have hpos_scale : ‖x‖ * ‖posPartVec (WithLp.toLp 2 (A *ᵥ u.ofLp))‖ =
        ‖posPartVec (WithLp.toLp 2 (A *ᵥ x.ofLp))‖ := by
      rw [← Real.norm_of_nonneg hx_pos.le, ← norm_smul]
      congr 1; ext i
      simp only [PiLp.smul_apply, smul_eq_mul, posPartVec_apply]
      have hAu : (A *ᵥ u.ofLp) i = ‖x‖⁻¹ * (A *ᵥ x.ofLp) i := by
        simp [u, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      rw [hAu, mul_max_of_nonneg _ _ hx_pos.le, mul_zero, ← mul_assoc,
        mul_inv_cancel₀ hx_pos.ne', one_mul]
    have hpos_le : ‖posPartVec (WithLp.toLp 2 (A *ᵥ x.ofLp))‖ ≤
        ‖posPartVec (WithLp.toLp 2 a)‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, posPartVec_apply]
      exact Finset.sum_le_sum fun i _ ↦
        (sq_le_sq₀ (le_max_right _ _) (le_max_right _ _)).mpr (max_le_max_right 0 (hx i))
    have hmul := mul_le_mul_of_nonneg_left hfeas_u hx_pos.le
    rw [mul_left_comm, hpos_scale, mul_comm ‖x‖ δ] at hmul
    exact (le_div_iff₀' hδ).mpr (hmul.trans (mul_le_mul_of_nonneg_left hpos_le hr_y))

/-- Gordon lower-tail probability bound on `rlpFeasVal A` for `0 < n`. -/
theorem rlpFeas_gordon_measureReal_lt_le {m n : ℕ} (hn : 0 < n) (t : ℝ) :
    (TauCeti.Probability.stdGaussianMatrix m n).real {A | rlpFeasVal A < t} ≤
      2 * ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)).real
        {p | rlpFeasAuxVal p.1 p.2 < t} := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  exact ProbabilityTheory.gordon_compact_measureReal_lt_le
    (isCompact_sphere 0 1) ⟨e₀, by simp [e₀, PiLp.norm_single]⟩
    (isCompact_nonnegClosedBall m (Real.sqrt (n : ℝ))⁻¹)
    (nonempty_nonnegClosedBall_iff.mpr (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    continuousOn_const t

/-- Finite-dimensional unboundedness witness: whenever `0 < n`, `c ≠ 0`, and `∀ i, 0 ≤ a i`,
the extended-real primal LP value is `⊥` with probability at least `(1 / 2) ^ m`. -/
theorem measureReal_rlpPrimalEReal_eq_bot_ge {m n : ℕ} (hn : 0 < n)
    {c : EuclideanSpace ℝ (Fin n)} (hc : c ≠ 0) {a : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (1 / 2 : ℝ) ^ m ≤
      (TauCeti.Probability.stdGaussianMatrix m n).real {A | rlpPrimalEReal A c a = ⊥} := by
  let E : Set (Matrix (Fin m) (Fin n) ℝ) := {A | ∀ i : Fin m, (A *ᵥ (-c).ofLp) i ≤ 0}
  have hE_sub : E ⊆ {A | rlpPrimalEReal A c a = ⊥} := by
    intro A hA
    rw [mem_ofPred_eq, rlpPrimalEReal_def]
    refine le_antisymm (le_bot_iff.mpr ?_) bot_le
    by_contra hnbot
    have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ rlpPolyhedron A a := fun i ↦ by simpa using ha i
    have hne_top : sInf ((fun x ↦ (rlpScaledLinearObj c x : EReal)) '' rlpPolyhedron A a) ≠ ⊤ :=
      fun htop ↦ (EReal.coe_lt_top _).not_ge (htop ▸
        sInf_le (s := (fun x ↦ (rlpScaledLinearObj c x : EReal)) '' rlpPolyhedron A a)
          ⟨0, h0_mem, rfl⟩)
    lift sInf ((fun x ↦ (rlpScaledLinearObj c x : EReal)) '' rlpPolyhedron A a) to ℝ
      using ⟨hne_top, hnbot⟩ with M hM
    have hcoeff_pos : 0 < (Real.sqrt (n : ℝ))⁻¹ * ‖c‖ ^ 2 :=
      mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)))
        (sq_pos_of_pos (norm_pos_iff.mpr hc))
    let t : ℝ := max 0 ((1 - M) / ((Real.sqrt (n : ℝ))⁻¹ * ‖c‖ ^ 2))
    have hxt_mem : t • (-c) ∈ rlpPolyhedron A a := fun i ↦ by
      rw [WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact (mul_nonpos_of_nonneg_of_nonpos (le_max_left _ _) (hA i)).trans (ha i)
    have hle := sInf_le (s := (fun x ↦ (rlpScaledLinearObj c x : EReal)) '' rlpPolyhedron A a)
      ⟨t • (-c), hxt_mem, rfl⟩
    rw [← hM, EReal.coe_le_coe_iff, rlpScaledLinearObj_def, real_inner_smul_right,
      inner_neg_right, real_inner_self_eq_norm_sq] at hle
    have ht_ge : (1 - M) / ((Real.sqrt (n : ℝ))⁻¹ * ‖c‖ ^ 2) ≤ t :=
      le_max_right 0 ((1 - M) / ((Real.sqrt (n : ℝ))⁻¹ * ‖c‖ ^ 2))
    have hmul := mul_le_mul_of_nonneg_right ht_ge hcoeff_pos.le
    rw [div_mul_cancel₀ _ hcoeff_pos.ne'] at hmul
    linarith
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let u : EuclideanSpace ℝ (Fin n) := ‖c‖⁻¹ • (-c)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), norm_neg,
      inv_mul_cancel₀ hc_pos.ne']
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let Q : Matrix (Fin n) (Fin n) ℝ := orthReflectionMatrix (e₀ - u)
  have hQe₀ : Q *ᵥ e₀.ofLp = u.ofLp := by
    simpa [Q, orthReflection_apply_eq_of_norm_eq (he₀_norm.trans hu_norm.symm)] using
      congrArg WithLp.ofLp (orthReflectionMatrix_mulVec (e₀ - u) e₀)
  have hE_pre : E = (fun A : Matrix (Fin m) (Fin n) ℝ ↦ A * Q) ⁻¹'
      {B : Matrix (Fin m) (Fin n) ℝ | ∀ i : Fin m, B i ⟨0, hn⟩ ≤ 0} := by
    ext A
    simp only [E, mem_preimage, mem_ofPred_eq]
    refine forall_congr' fun i ↦ ?_
    have hcol : ((A * Q) i ⟨0, hn⟩) = ‖c‖⁻¹ * (A *ᵥ (-c).ofLp) i := by
      have hmul : ((A * Q) *ᵥ e₀.ofLp) i = (A * Q) i ⟨0, hn⟩ := by
        simp [e₀, Matrix.mulVec, dotProduct, PiLp.single_apply]
      rw [← hmul, ← Matrix.mulVec_mulVec, hQe₀, WithLp.ofLp_smul, Matrix.mulVec_smul,
        Pi.smul_apply, smul_eq_mul]
    rw [hcol]
    have hinv_pos : 0 < ‖c‖⁻¹ := inv_pos.mpr hc_pos
    exact ⟨fun h ↦ mul_nonpos_of_nonneg_of_nonpos hinv_pos.le h,
      fun h ↦ nonpos_of_mul_nonpos_right h hinv_pos⟩
  have hmpQ := TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix (m := m)
    (orthReflectionMatrix_transpose_mul_self (e₀ - u))
  let T : Set (Matrix (Fin m) (Fin n) ℝ) := {B | ∀ i : Fin m, B i ⟨0, hn⟩ ≤ 0}
  have hT_meas : MeasurableSet T := by
    rw [show T = ⋂ i : Fin m, (fun B : Matrix (Fin m) (Fin n) ℝ ↦ B i ⟨0, hn⟩) ⁻¹' Set.Iic 0 by
      ext B; simp [T]]
    exact MeasurableSet.iInter fun i ↦ Matrix.measurable_apply measurableSet_Iic
  have hT_pre : T = (fun B : Matrix (Fin m) (Fin n) ℝ ↦ fun p : Fin m × Fin n ↦ B p.1 p.2) ⁻¹'
      (Set.univ.pi fun p : Fin m × Fin n ↦ if p.2 = ⟨0, hn⟩ then Set.Iic 0 else Set.univ) := by
    ext B; simp only [T, mem_preimage, mem_univ_pi, mem_ofPred_eq]
    exact ⟨fun hB ⟨i, j⟩ ↦ by by_cases hj : j = ⟨0, hn⟩ <;> simp [hj, hB i],
      fun hB i ↦ by simpa using hB (i, ⟨0, hn⟩)⟩
  have hprob_T : (TauCeti.Probability.stdGaussianMatrix m n).real T = (1 / 2 : ℝ) ^ m := by
    have hmp_ent := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix m n
    rw [hT_pre, hmp_ent.measureReal_preimage
        ((MeasurableSet.univ_pi fun p ↦ by split_ifs <;> simp).nullMeasurableSet),
      Measure.real_def, Measure.pi_pi, Fintype.prod_prod_type]
    have hrow : (∏ j : Fin n, (gaussianReal 0 1)
        (if j = ⟨0, hn⟩ then Set.Iic 0 else Set.univ)) = (gaussianReal 0 1) (Set.Iic 0) :=
      Finset.prod_eq_single (⟨0, hn⟩ : Fin n) (fun j _ hj ↦ by simp [hj])
        (fun h ↦ absurd (Finset.mem_univ _) h)
    simp_rw [hrow, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
    have hhalf : ((gaussianReal 0 1) (Set.Iic 0)).toReal = 1 / 2 := by
      rw [← Measure.real_def, ← Set.compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
        ← gaussianQ_eq_measureReal_Ioi, gaussianQ_zero]
      norm_num
    rw [hhalf]
  exact ((hE_pre ▸ hmpQ.measureReal_preimage hT_meas.nullMeasurableSet).trans
    hprob_T).symm.trans_le (measureReal_mono hE_sub)

end FeasibilityAndWitness

end Papers.arxiv_2403_03637

end
