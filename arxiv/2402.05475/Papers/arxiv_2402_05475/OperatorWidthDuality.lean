module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kushpel, "Optimal linear
   approximation and isometric extensions", arXiv:2402.05475v1, https://arxiv.org/abs/2402.05475.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.05475/README.md.
-/

public import PaperLib.Analysis.Approximation.KolmogorovWidth
public import PaperLib.Analysis.Approximation.GelfandLinearWidth
public import PaperLib.Analysis.Approximation.AbsoluteLinearWidth
public import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Duality
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Module.Dual.LocalReflexivity

/-!
# Operator Widths, Adjoint Duality, Universal Extension, and Linear Cowidths

Formalization of Section 1 (`main.tex:82-177`) of Alexander Kushpel, *"Optimal linear
approximation and isometric extensions"* (`arXiv:2402.05475v1`), proved under standard Lean axioms
on canonical shared normed-space and approximation-width carriers:

1. **Operator widths**: `operatorKolmogorovWidth`, `operatorGelfandWidth`, and
   `operatorLinearWidth`, together with their bridges to `ContinuousLinearMap.kolmogorovNumber`,
   `gelfandNumber`, and `singularValue`.
2. **Adjoint duality `\label{dl1}` (`main.tex:105-113`)**:
   - `gelfandNumber_adjoint_eq_operatorKolmogorovWidth` and `singularValue_adjoint_eq` under
     `IsCompactOperator u ∨ Z reflexive` (plus `_of_reflexive` specializations).
   - Set-width forms `operatorGelfandWidth_adjoint_eq_operatorKolmogorovWidth` (under
     `(IsCompactOperator u ∨ Z reflexive) ∧ DenseRange u`),
     `operatorGelfandWidth_eq_operatorKolmogorovWidth_adjoint`, and `operatorLinearWidth_eq_adjoint`
     (under `(IsCompactOperator u ∨ Z reflexive) ∧ DenseRange u ∧ DenseRange (precomp ℝ u)`).
3. **Ismagilov's identity, universal extension, and linear cowidths (`main.tex:133-177`)**:
   `absoluteLinearWidth_eq_gelfandWidth_paper`,
   `linearWidth_universalExtension_eq_absoluteLinearWidth_paper`, and
   `linearCowidth_eq_two_mul_gelfandWidth_paper`.
-/

public section

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_05475

section OperatorWidthsAndDuality

universe u v

private lemma opNorm_le_of_unit_closedBall {E : Type*} {F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ y ∈ Metric.closedBall (0 : E) 1, ‖T y‖ ≤ C) : ‖T‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound T hC fun x ↦ ?_
  by_cases hx0 : ‖x‖ = 0
  · have hle := T.le_opNorm x; rw [hx0, mul_zero] at hle ⊢; exact hle
  · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
    let y : E := ‖x‖⁻¹ • x
    have hy_mem : y ∈ Metric.closedBall (0 : E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hx0]
    have hx_eq : x = ‖x‖ • y := by simp [y, smul_smul, mul_inv_cancel₀ hx0]
    calc ‖T x‖ = ‖x‖ * ‖T y‖ := by
          conv_lhs => rw [hx_eq]
          rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hxpos]
      _ ≤ ‖x‖ * C := mul_le_mul_of_nonneg_left (h y hy_mem) hxpos.le
      _ = C * ‖x‖ := mul_comm _ _

section SeminormedOperatorWidths

variable {X : Type u} {Z : Type v}
  [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Kolmogorov $n$-width of a continuous linear operator $u : X \to Z$, defined as the Kolmogorov
$n$-width of the image of the closed unit ball of $X$ inside $Z$. -/
noncomputable def operatorKolmogorovWidth (u : X →L[ℝ] Z) (n : ℕ) : ℝ :=
  Metric.kolmogorovWidth ℝ (u '' Metric.closedBall (0 : X) 1) n

/-- Unapplied definitional formula for `operatorKolmogorovWidth`. -/
theorem operatorKolmogorovWidth_def (u : X →L[ℝ] Z) :
    operatorKolmogorovWidth u =
      fun n ↦ Metric.kolmogorovWidth ℝ (u '' Metric.closedBall (0 : X) 1) n := by rfl

@[simp]
theorem operatorKolmogorovWidth_apply (u : X →L[ℝ] Z) (n : ℕ) :
    operatorKolmogorovWidth u n =
      Metric.kolmogorovWidth ℝ (u '' Metric.closedBall (0 : X) 1) n := by rfl

/-- Gelfand $n$-width of a continuous linear operator $u : X \to Z$, defined as the Gelfand
$n$-width of the image of the closed unit ball of $X$ inside $Z$. -/
noncomputable def operatorGelfandWidth (u : X →L[ℝ] Z) (n : ℕ) : ℝ :=
  Metric.setGelfandWidth ℝ (u '' Metric.closedBall (0 : X) 1) n

/-- Unapplied definitional formula for `operatorGelfandWidth`. -/
theorem operatorGelfandWidth_def (u : X →L[ℝ] Z) :
    operatorGelfandWidth u =
      fun n ↦ Metric.setGelfandWidth ℝ (u '' Metric.closedBall (0 : X) 1) n := by rfl

@[simp]
theorem operatorGelfandWidth_apply (u : X →L[ℝ] Z) (n : ℕ) :
    operatorGelfandWidth u n =
      Metric.setGelfandWidth ℝ (u '' Metric.closedBall (0 : X) 1) n := by rfl

/-- Linear $n$-width of a continuous linear operator $u : X \to Z$, defined as the linear
$n$-width of the image of the closed unit ball of $X$ inside $Z$. -/
noncomputable def operatorLinearWidth (u : X →L[ℝ] Z) (n : ℕ) : ℝ :=
  Metric.linearWidth ℝ (u '' Metric.closedBall (0 : X) 1) n

/-- Unapplied definitional formula for `operatorLinearWidth`. -/
theorem operatorLinearWidth_def (u : X →L[ℝ] Z) :
    operatorLinearWidth u =
      fun n ↦ Metric.linearWidth ℝ (u '' Metric.closedBall (0 : X) 1) n := by rfl

@[simp]
theorem operatorLinearWidth_apply (u : X →L[ℝ] Z) (n : ℕ) :
    operatorLinearWidth u n =
      Metric.linearWidth ℝ (u '' Metric.closedBall (0 : X) 1) n := by rfl

/-- `operatorKolmogorovWidth` coincides unconditionally with the operator Kolmogorov number. -/
theorem operatorKolmogorovWidth_eq_kolmogorovNumber (u : X →L[ℝ] Z) (n : ℕ) :
    operatorKolmogorovWidth u n = (u.kolmogorovNumber n : ℝ) :=
  Metric.kolmogorovWidth_image_closedBall_eq_kolmogorovNumber u n

/-- The operator Gelfand number bounds `operatorGelfandWidth` from below unconditionally. -/
theorem gelfandNumber_le_operatorGelfandWidth (u : X →L[ℝ] Z) (n : ℕ) :
    (u.gelfandNumber n : ℝ) ≤ operatorGelfandWidth u n :=
  Metric.gelfandNumber_le_setGelfandWidth_image_closedBall u n

/-- Whenever the Banach-space adjoint of $u$ has dense range, `operatorGelfandWidth u n` equals
the operator Gelfand number `(u.gelfandNumber n : ℝ)`. -/
theorem operatorGelfandWidth_eq_gelfandNumber {u : X →L[ℝ] Z}
    (hu : DenseRange (ContinuousLinearMap.precomp ℝ u : StrongDual ℝ Z →L[ℝ] StrongDual ℝ X))
    (n : ℕ) : operatorGelfandWidth u n = (u.gelfandNumber n : ℝ) :=
  Metric.setGelfandWidth_image_closedBall_eq_gelfandNumber hu n

/-- Dual-direction Gelfand–Kolmogorov identity: whenever $u^*$ has dense range,
`operatorGelfandWidth u n = operatorKolmogorovWidth (precomp ℝ u) n`. -/
theorem operatorGelfandWidth_eq_operatorKolmogorovWidth_adjoint {u : X →L[ℝ] Z}
    (hdense : DenseRange (ContinuousLinearMap.precomp ℝ u : StrongDual ℝ Z →L[ℝ] StrongDual ℝ X))
    (n : ℕ) :
    operatorGelfandWidth u n =
      operatorKolmogorovWidth (ContinuousLinearMap.precomp ℝ u :
        StrongDual ℝ Z →L[ℝ] StrongDual ℝ X) n := by
  rw [operatorGelfandWidth_eq_gelfandNumber hdense, operatorKolmogorovWidth_eq_kolmogorovNumber,
    ContinuousLinearMap.kolmogorovNumber_precomp]

/-- Unconditional lower bound `(u.singularValue n : ℝ) ≤ operatorLinearWidth u n`. -/
theorem singularValue_le_operatorLinearWidth (u : X →L[ℝ] Z) (n : ℕ) :
    (u.singularValue n : ℝ) ≤ operatorLinearWidth u n := by
  have hTS : Bornology.IsBounded (u '' Metric.closedBall (0 : X) 1) :=
    u.lipschitzWith.isBounded_image Metric.isBounded_closedBall
  rw [operatorLinearWidth_apply]; refine (Metric.le_linearWidth_iff hTS).mpr fun P hP ↦ ?_
  let R : X →L[ℝ] Z := P.comp u
  have hR_sub : LinearMap.range (R : X →ₗ[ℝ] Z) ≤ LinearMap.range (P : Z →ₗ[ℝ] Z) := by
    rintro _ ⟨x, rfl⟩; exact ⟨u x, rfl⟩
  have hR_rank : R.rank ≤ n := (Submodule.rank_mono hR_sub).trans hP
  have hnorm_le : ‖u - R‖ ≤ Metric.linearOperatorError P (u '' Metric.closedBall (0 : X) 1) :=
    opNorm_le_of_unit_closedBall (u - R) (Metric.linearOperatorError_nonneg P _) fun y hy_mem ↦
      Metric.norm_sub_le_linearOperatorError
        (Metric.bddAbove_image_norm_sub_of_isBounded P hTS) ⟨y, hy_mem, rfl⟩
  exact (NNReal.coe_le_coe.mpr (u.singularValue_le_nnnorm_sub hR_rank)).trans hnorm_le

end SeminormedOperatorWidths

private lemma exists_fin_decomp_of_rank_le {E : Type u} {F : Type v}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (R : E →L[ℝ] F) (hR : R.rank ≤ n) :
    ∃ (d : ℕ) (_ : d ≤ n) (φ : Fin d → StrongDual ℝ E) (v : Fin d → F),
      ∀ x : E, R x = ∑ i : Fin d, φ i x • v i := by
  let W : Submodule ℝ F := LinearMap.range (R : E →ₗ[ℝ] F)
  have : Module.Finite ℝ W :=
    Module.rank_lt_aleph0_iff.mp (hR.trans_lt Cardinal.natCast_lt_aleph0)
  let d : ℕ := Module.finrank ℝ W
  have hd_le : d ≤ n := by
    have hfr : (d : Cardinal) ≤ n := by dsimp [d]; rwa [Module.finrank_eq_rank]
    exact_mod_cast hfr
  let b : Module.Basis (Fin d) ℝ W := Module.finBasis ℝ W
  let coordCLM (i : Fin d) : StrongDual ℝ W :=
    ⟨b.coord i, (b.coord i).continuous_of_finiteDimensional⟩
  let R_W : E →L[ℝ] W := R.codRestrict W (fun x ↦ LinearMap.mem_range_self _ x)
  refine ⟨d, hd_le, fun i ↦ (coordCLM i).comp R_W, fun i ↦ (b i : F), fun x ↦ ?_⟩
  calc R x = (R_W x : F) := rfl
    _ = ↑(∑ i : Fin d, b.repr (R_W x) i • b i) := congrArg Subtype.val (b.sum_repr (R_W x)).symm
    _ = _ := by rw [Submodule.coe_sum]; exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Whenever $u^*$ has dense range, `operatorLinearWidth u n` coincides with the operator
approximation number `(u.singularValue n : ℝ)`. -/
theorem operatorLinearWidth_eq_singularValue {X : Type u} {Z : Type v}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {u : X →L[ℝ] Z}
    (hu : DenseRange (ContinuousLinearMap.precomp ℝ u : StrongDual ℝ Z →L[ℝ] StrongDual ℝ X))
    (n : ℕ) : operatorLinearWidth u n = (u.singularValue n : ℝ) := by
  refine le_antisymm ?_ (singularValue_le_operatorLinearWidth u n)
  rw [operatorLinearWidth_apply]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let c : ℝ≥0 := ⟨(u.singularValue n : ℝ) + ε / 2, by positivity⟩
  have hlt : u.singularValue n < c := by
    rw [← NNReal.coe_lt_coe]; change (u.singularValue n : ℝ) < _ + ε / 2; linarith
  obtain ⟨R, hR_rank, hR_norm⟩ := ContinuousLinearMap.exists_rank_le_nnnorm_sub_lt hlt
  have hR_le : ‖u - R‖ ≤ (u.singularValue n : ℝ) + ε / 2 := le_of_lt (by exact_mod_cast hR_norm)
  obtain ⟨d, hd_le, φ, v, hR_decomp⟩ := exists_fin_decomp_of_rank_le R hR_rank
  let Bsum : ℝ := (∑ i : Fin d, ‖v i‖) + 1
  have hBsum_pos : 0 < Bsum :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_lt_one
  let δ : ℝ := ε / (2 * Bsum); have hδ_pos : 0 < δ := by positivity
  choose ψ hψ using fun i : Fin d ↦ hu.exists_dist_lt (φ i) hδ_pos
  let P : Z →L[ℝ] Z := ∑ i : Fin d, (ψ i).smulRight (v i)
  have hP_rank : Module.rank ℝ (LinearMap.range (P : Z →ₗ[ℝ] Z)) ≤ n :=
    (Metric.rank_range_sum_smulRight_le ψ v).trans (by exact_mod_cast hd_le)
  refine Metric.linearWidth_le_of_forall_norm_sub_le hP_rank
    (add_nonneg (u.singularValue n).2 hε.le) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hPux : P (u x) = ∑ i : Fin d, (ContinuousLinearMap.precomp ℝ u (ψ i)) x • v i := by
    simp [P, ContinuousLinearMap.precomp_apply]
  have hdiff_R : ‖R x - P (u x)‖ ≤ ε / 2 := by
    rw [hR_decomp x, hPux, ← Finset.sum_sub_distrib]
    calc ‖∑ i : Fin d, (φ i x • v i - (ContinuousLinearMap.precomp ℝ u (ψ i)) x • v i)‖
        ≤ ∑ i : Fin d, ‖(φ i - ContinuousLinearMap.precomp ℝ u (ψ i)) x • v i‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by rw [← sub_smul]; rfl)
      _ ≤ ∑ i : Fin d, δ * ‖v i‖ := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_smul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact ((φ i - ContinuousLinearMap.precomp ℝ u (ψ i)).le_opNorm x).trans
            ((mul_le_mul (dist_eq_norm (φ i) _ ▸ (hψ i).le) hx1
              (norm_nonneg _) hδ_pos.le).trans_eq (mul_one δ))
      _ = δ * (∑ i : Fin d, ‖v i‖) := (Finset.mul_sum _ _ _).symm
      _ ≤ δ * Bsum := mul_le_mul_of_nonneg_left (by dsimp [Bsum]; linarith) hδ_pos.le
      _ = ε / 2 := by dsimp [δ]; field_simp [hBsum_pos.ne']
  calc ‖u x - P (u x)‖
      ≤ ‖(u - R) x‖ + ‖R x - P (u x)‖ := by
        simpa [sub_apply] using norm_sub_le_norm_sub_add_norm_sub (u x) (R x) (P (u x))
    _ ≤ ‖u - R‖ * ‖x‖ + ε / 2 := add_le_add ((u - R).le_opNorm x) hdiff_R
    _ ≤ ((u.singularValue n : ℝ) + ε / 2) * 1 + ε / 2 :=
        add_le_add (mul_le_mul hR_le hx1 (norm_nonneg x) (by positivity)) le_rfl
    _ = (u.singularValue n : ℝ) + ε := by ring

private lemma singularValue_precomp_le {E : Type u} {F : Type v}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (n : ℕ) :
    ((ContinuousLinearMap.precomp ℝ T : StrongDual ℝ F →L[ℝ] StrongDual ℝ E).singularValue n : ℝ) ≤
      (T.singularValue n : ℝ) := by
  rw [NNReal.coe_le_coe, ContinuousLinearMap.le_singularValue_iff]; intro R hR
  obtain ⟨d, hd_le, φ, v, hR_decomp⟩ := exists_fin_decomp_of_rank_le R hR
  have hR_sub : LinearMap.range
      ((ContinuousLinearMap.precomp ℝ R : StrongDual ℝ F →L[ℝ] StrongDual ℝ E) :
        StrongDual ℝ F →ₗ[ℝ] StrongDual ℝ E) ≤ Submodule.span ℝ (Set.range φ) := by
    rintro _ ⟨ψ, rfl⟩
    have hdecomp : ContinuousLinearMap.precomp ℝ R ψ = ∑ i : Fin d, ψ (v i) • φ i := by
      ext x; rw [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, sum_apply,
        hR_decomp x, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    change ContinuousLinearMap.precomp ℝ R ψ ∈ Submodule.span ℝ (Set.range φ)
    rw [hdecomp]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hR'_rank : (ContinuousLinearMap.precomp ℝ R :
      StrongDual ℝ F →L[ℝ] StrongDual ℝ E).rank ≤ n := by
    refine (Submodule.rank_mono hR_sub).trans ((rank_span_le (Set.range φ)).trans ?_)
    exact (by simpa using Cardinal.mk_range_le_lift (f := φ) :
      Cardinal.mk (Set.range φ) ≤ d).trans (by exact_mod_cast hd_le)
  refine ((ContinuousLinearMap.precomp ℝ T :
    StrongDual ℝ F →L[ℝ] StrongDual ℝ E).singularValue_le_nnnorm_sub hR'_rank).trans ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
  have hsub : (ContinuousLinearMap.precomp ℝ T : StrongDual ℝ F →L[ℝ] StrongDual ℝ E) -
      ContinuousLinearMap.precomp ℝ R = ContinuousLinearMap.precomp ℝ (T - R) := by ext ψ x; simp
  rw [hsub]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (T - R)) fun ψ ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun x ↦
      (ψ.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left ((T - R).le_opNorm x) (norm_nonneg ψ)).trans_eq (by ring))

section NormedOperatorWidths

variable {X : Type u} {Z : Type v}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- For an injective continuous linear operator from a reflexive normed space into a normed space,
the Banach-space adjoint has norm-dense range. -/
theorem denseRange_precomp_of_reflexive_injective {u : X →L[ℝ] Z}
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) (hu : Function.Injective u) :
    DenseRange (ContinuousLinearMap.precomp ℝ u : StrongDual ℝ Z →L[ℝ] StrongDual ℝ X) := by
  let S : StrongDual ℝ Z →L[ℝ] StrongDual ℝ X := ContinuousLinearMap.precomp ℝ u
  let R : Submodule ℝ (StrongDual ℝ X) := LinearMap.range (S : StrongDual ℝ Z →ₗ[ℝ] StrongDual ℝ X)
  change Dense (R : Set (StrongDual ℝ X)); by_contra hnot
  have hne_top : R.topologicalClosure ≠ ⊤ := fun htop ↦
    hnot (by rw [dense_iff_closure_eq]; exact congrArg SetLike.coe htop)
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀ : StrongDual ℝ X, φ₀ ∉ R.topologicalClosure := by
    by_contra hall; push Not at hall; exact hne_top (Submodule.eq_top_iff'.mpr hall)
  let q₀ : StrongDual ℝ X ⧸ R.topologicalClosure := R.topologicalClosure.mkQ φ₀
  have hq₀_norm : ‖q₀‖ ≠ 0 := fun h0 ↦ hφ₀ <| by
    change φ₀ ∈ (R.topologicalClosure : Set (StrongDual ℝ X))
    rw [← R.isClosed_topologicalClosure.closure_eq, Metric.mem_closure_iff]; intro ε hε
    obtain ⟨y, hy_eq, hy_lt⟩ := Submodule.Quotient.norm_mk_lt q₀ hε
    have hmem : φ₀ - y ∈ R.topologicalClosure := (Submodule.Quotient.mk_eq_zero _).mp (by
      change R.topologicalClosure.mkQ (φ₀ - y) = 0; rw [map_sub]; exact sub_eq_zero.mpr hy_eq.symm)
    refine ⟨φ₀ - y, hmem, ?_⟩; rw [dist_eq_norm, sub_sub_cancel]; linarith [h0, hy_lt]
  obtain ⟨G, -, hGq₀⟩ := exists_dual_vector ℝ q₀ hq₀_norm
  let F : StrongDual ℝ (StrongDual ℝ X) := G.comp R.topologicalClosure.mkQL
  obtain ⟨x, hx⟩ := hX F
  have hux_zero : u x = 0 := by
    by_contra hux
    obtain ⟨ψ, -, hψux⟩ := exists_dual_vector ℝ (u x) (norm_ne_zero_iff.mpr hux)
    have hmem : S ψ ∈ R.topologicalClosure :=
      R.le_topologicalClosure (LinearMap.mem_range_self _ ψ)
    have hF_zero : F (S ψ) = 0 := by
      change G (Submodule.Quotient.mk (S ψ)) = 0
      rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero]
    have hF_eval : F (S ψ) = ψ (u x) := by rw [← hx]; rfl
    rw [hF_eval, hψux] at hF_zero; exact norm_ne_zero_iff.mpr hux hF_zero
  have hx0 : x = 0 := hu (by rw [hux_zero, map_zero])
  have hFφ₀ : F φ₀ = 0 := by rw [← hx, hx0, map_zero]; rfl
  have hGq₀' : F φ₀ = G q₀ := rfl
  rw [hGq₀', hGq₀] at hFφ₀; exact hq₀_norm hFφ₀

/-- For any compact linear operator $u : X \to Z$ between normed spaces, the operator Gelfand
number of $u^*$ equals `operatorKolmogorovWidth u n`. -/
theorem gelfandNumber_adjoint_eq_operatorKolmogorovWidth_of_compact {u : X →L[ℝ] Z}
    (hu : IsCompactOperator u) (n : ℕ) :
    ((ContinuousLinearMap.precomp ℝ u : StrongDual ℝ Z →L[ℝ] StrongDual ℝ X).gelfandNumber n : ℝ) =
      operatorKolmogorovWidth u n := by
  rw [operatorKolmogorovWidth_eq_kolmogorovNumber]
  refine le_antisymm
    (NNReal.coe_le_coe.mpr (u.gelfandNumber_precomp_le_kolmogorovNumber n)) ?_
  rw [← Metric.kolmogorovWidth_image_closedBall_eq_kolmogorovNumber]
  let u' : StrongDual ℝ Z →L[ℝ] StrongDual ℝ X := ContinuousLinearMap.precomp ℝ u
  let u'' : StrongDual ℝ (StrongDual ℝ X) →L[ℝ] StrongDual ℝ (StrongDual ℝ Z) :=
    ContinuousLinearMap.precomp ℝ u'
  let r : ℝ := (u'.gelfandNumber n : ℝ); have hr_nonneg : 0 ≤ r := (u'.gelfandNumber n).2
  have hu''_eq : (u''.kolmogorovNumber n : ℝ) = r := by
    dsimp [r]; rw [← ContinuousLinearMap.kolmogorovNumber_precomp u' n]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let M : ℝ := r + ‖u‖ + 1; have hM_pos : 0 < M := by positivity
  let δ : ℝ := min (ε / (8 * M)) (1 / 2); have hδ_pos : 0 < δ := by positivity
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδM : 8 * M * δ ≤ ε := (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq
    (by field_simp [hM_pos.ne'])
  let c_nn : ℝ≥0 := ⟨r + δ, by positivity⟩
  have hlt_kol : u''.kolmogorovNumber n < c_nn := by
    rw [← NNReal.coe_lt_coe]; change (u''.kolmogorovNumber n : ℝ) < r + δ; linarith [hu''_eq]
  obtain ⟨W', hW'_rank, hW'_norm⟩ := u''.exists_nnnorm_mkQL_comp_lt_of_kolmogorovNumber_lt hlt_kol
  have hW'_le : ‖W'.mkQL ∘L u''‖ ≤ r + δ := le_of_lt (by exact_mod_cast hW'_norm)
  obtain ⟨K, hK, huK⟩ := hu.image_closedBall_subset_compact 1
  obtain ⟨t₀, -, ht₀_fin, hcover⟩ := hK.finite_cover_balls hδ_pos
  classical
  let S_img : Set Z := u '' Metric.closedBall (0 : X) 1
  let Active := { z : t₀ // (S_img ∩ Metric.ball z.1 δ).Nonempty }
  have : Finite t₀ := ht₀_fin.to_subtype; have : Finite Active := Subtype.finite
  choose pNet hpNet using fun a : Active ↦ a.2
  let JZ : Z →L[ℝ] StrongDual ℝ (StrongDual ℝ Z) := NormedSpace.inclusionInDoubleDual ℝ Z
  let JX : X →L[ℝ] StrongDual ℝ (StrongDual ℝ X) := NormedSpace.inclusionInDoubleDual ℝ X
  have hp_quot (a : Active) : ‖W'.mkQL (JZ (pNet a))‖ ≤ r + δ := by
    obtain ⟨x, hx, hux⟩ := (hpNet a).1
    have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hcomm : u'' (JX x) = JZ (u x) := by ext ψ; rfl
    calc ‖W'.mkQL (JZ (pNet a))‖
        = ‖(W'.mkQL ∘L u'') (JX x)‖ := by rw [ContinuousLinearMap.comp_apply, hcomm, hux]
      _ ≤ ‖W'.mkQL ∘L u''‖ * ‖JX x‖ := (W'.mkQL ∘L u'').le_opNorm _
      _ ≤ (r + δ) * 1 := mul_le_mul hW'_le
          ((NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).norm_map x ▸ hx1)
          (norm_nonneg _) (by positivity)
      _ = r + δ := mul_one _
  have hex_w (a : Active) : ∃ w' ∈ W', ‖JZ (pNet a) - w'‖ < r + 2 * δ := by
    obtain ⟨w, hw_eq, hw_lt⟩ := Submodule.Quotient.norm_mk_lt (W'.mkQL (JZ (pNet a))) hδ_pos
    have hmem : JZ (pNet a) - w ∈ W' := (Submodule.Quotient.mk_eq_zero W').mp (by
      change W'.mkQ (JZ (pNet a) - w) = 0; rw [map_sub]; exact sub_eq_zero.mpr hw_eq.symm)
    refine ⟨JZ (pNet a) - w, hmem, ?_⟩
    rw [sub_sub_cancel]; linarith [hp_quot a, hw_lt]
  choose wNet hwNet_mem hwNet_lt using hex_w
  let V : Submodule ℝ (StrongDual ℝ (StrongDual ℝ Z)) :=
    W' ⊔ Submodule.span ℝ (Set.range fun a : Active ↦ JZ (pNet a))
  have : FiniteDimensional ℝ W' :=
    Module.rank_lt_aleph0_iff.mp (hW'_rank.trans_lt Cardinal.natCast_lt_aleph0)
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range fun a : Active ↦ JZ (pNet a))) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have : FiniteDimensional ℝ V := Submodule.finiteDimensional_sup W' _
  obtain ⟨T, hT_norm, -, hT_inv⟩ :=
    LinearIsometry.exists_continuousLinearMap_of_doubleDual
      (𝕜 := ℝ) (E := Z) (V := V) V.subtypeₗᵢ (⊥ : Submodule ℝ (StrongDual ℝ Z)) hδ_pos
  let W : Submodule ℝ Z :=
    LinearMap.range ((T : V →ₗ[ℝ] Z).comp (Submodule.inclusion le_sup_left))
  have hW_rank : Module.rank ℝ W ≤ n := (rank_range_le _).trans hW'_rank
  refine Metric.kolmogorovWidth_le_of_forall_infDist_le hW_rank (add_nonneg hr_nonneg hε.le) ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨z₀, hz₀_mem, hxz₀⟩ := Set.mem_iUnion₂.mp (hcover (huK ⟨x, hx, rfl⟩))
  let a₀ : Active := ⟨⟨z₀, hz₀_mem⟩, ⟨u x, ⟨x, hx, rfl⟩, hxz₀⟩⟩
  have hdist_net : dist (u x) (pNet a₀) ≤ 2 * δ :=
    (dist_triangle _ z₀ _).trans ((add_le_add (Metric.mem_ball.mp hxz₀).le
      (dist_comm (pNet a₀) z₀ ▸ (Metric.mem_ball.mp (hpNet a₀).2).le)).trans_eq (by ring))
  let v₁ : V := ⟨JZ (pNet a₀), Submodule.mem_sup_right (Submodule.subset_span ⟨a₀, rfl⟩)⟩
  let v₂ : V := ⟨wNet a₀, Submodule.mem_sup_left (hwNet_mem a₀)⟩
  have hTv₁ : T v₁ = pNet a₀ := hT_inv v₁ (pNet a₀) rfl
  have hinf_net : Metric.infDist (pNet a₀) (W : Set Z) ≤ (1 + δ) * (r + 2 * δ) := by
    calc Metric.infDist (pNet a₀) (W : Set Z)
        ≤ dist (pNet a₀) (T v₂) := Metric.infDist_le_dist_of_mem ⟨⟨wNet a₀, hwNet_mem a₀⟩, rfl⟩
      _ = ‖T (v₁ - v₂)‖ := by rw [dist_eq_norm, ← hTv₁, map_sub]
      _ ≤ (1 + δ) * ‖JZ (pNet a₀) - wNet a₀‖ := (hT_norm (v₁ - v₂)).2
      _ ≤ (1 + δ) * (r + 2 * δ) := mul_le_mul_of_nonneg_left (hwNet_lt a₀).le (by positivity)
  calc Metric.infDist (u x) (W : Set Z)
      ≤ Metric.infDist (pNet a₀) (W : Set Z) + dist (u x) (pNet a₀) :=
        Metric.infDist_le_infDist_add_dist
    _ ≤ (1 + δ) * (r + 2 * δ) + 2 * δ := add_le_add hinf_net hdist_net
    _ ≤ r + 8 * M * δ := by
        have hrM : r ≤ M - 1 := by dsimp [M]; linarith [norm_nonneg u]
        nlinarith [hδ_pos, hδ_le_half, hr_nonneg]
    _ ≤ r + ε := by linarith

/-- Operator Gelfand–Kolmogorov adjoint duality: if $u : X \to Z$ is compact or $Z$ is reflexive,
the operator Gelfand number of $u^*$ equals `operatorKolmogorovWidth u n`. -/
theorem gelfandNumber_adjoint_eq_operatorKolmogorovWidth {u : X →L[ℝ] Z}
    (h : IsCompactOperator u ∨ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (n : ℕ) :
    ((ContinuousLinearMap.precomp ℝ u : StrongDual ℝ Z →L[ℝ] StrongDual ℝ X).gelfandNumber n : ℝ) =
      operatorKolmogorovWidth u n := by
  rcases h with hcomp | hrefl
  · exact gelfandNumber_adjoint_eq_operatorKolmogorovWidth_of_compact hcomp n
  · rw [operatorKolmogorovWidth_eq_kolmogorovNumber]
    exact_mod_cast u.gelfandNumber_precomp_eq_kolmogorovNumber hrefl n

private lemma operatorGelfandWidth_precomp_le_operatorKolmogorovWidth {u : X →L[ℝ] Z}
    (hdense : DenseRange u) (n : ℕ) :
    operatorGelfandWidth (ContinuousLinearMap.precomp ℝ u :
      StrongDual ℝ Z →L[ℝ] StrongDual ℝ X) n ≤ operatorKolmogorovWidth u n := by
  let S_img : Set Z := u '' Metric.closedBall (0 : X) 1
  have hS_bdd : Bornology.IsBounded S_img :=
    u.lipschitzWith.isBounded_image Metric.isBounded_closedBall
  let r : ℝ := operatorKolmogorovWidth u n
  have hr_nonneg : 0 ≤ r := Metric.kolmogorovWidth_nonneg ℝ S_img n
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt : Metric.kolmogorovWidth ℝ S_img n < r + ε / 4 := by
    dsimp [r, S_img]; rw [operatorKolmogorovWidth_apply]; linarith
  rw [Metric.kolmogorovWidth_def] at hlt
  have hne_kol : { s : ℝ | ∃ V : Submodule ℝ Z, Module.rank ℝ V ≤ n ∧
      BddAbove ((fun z ↦ Metric.infDist z (V : Set Z)) '' S_img) ∧
      Metric.worstApproxError S_img V = s }.Nonempty :=
    ⟨_, ⊥, by simp, Metric.bddAbove_image_infDist_of_isBounded hS_bdd ⊥, rfl⟩
  obtain ⟨s, ⟨V, hV_rank, hbdd_V, rfl⟩, hV_lt⟩ := exists_lt_of_csInf_lt hne_kol hlt
  have : Module.Finite ℝ V :=
    Module.rank_lt_aleph0_iff.mp (hV_rank.trans_lt Cardinal.natCast_lt_aleph0)
  let d : ℕ := Module.finrank ℝ V
  have hd_le : d ≤ n := by
    have hfr : (d : Cardinal) ≤ n := by dsimp [d]; rwa [Module.finrank_eq_rank]
    exact_mod_cast hfr
  let b : Module.Basis (Fin d) ℝ V := Module.finBasis ℝ V
  let coordCLM (i : Fin d) : StrongDual ℝ V :=
    ⟨b.coord i, (b.coord i).continuous_of_finiteDimensional⟩
  let C_b : ℝ := ∑ i : Fin d, ‖coordCLM i‖
  have hCb_nn : 0 ≤ C_b := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let M : ℝ := r + ‖u‖ + ε / 4 + 1
  have hM_pos : 0 < M := by dsimp [M]; linarith [hr_nonneg, norm_nonneg u]
  let δ : ℝ := ε / (4 * (C_b * M + 1))
  have hden_pos : 0 < 4 * (C_b * M + 1) :=
    mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (mul_nonneg hCb_nn hM_pos.le) zero_lt_one)
  have hδ_pos : 0 < δ := div_pos hε hden_pos
  choose x_d hx_d using fun i : Fin d ↦ hdense.exists_dist_lt (b i : Z) hδ_pos
  let xVec : Fin n → X := fun j ↦ if hj : j.1 < d then x_d ⟨j.1, hj⟩ else 0
  let φ : Fin n → StrongDual ℝ (StrongDual ℝ X) :=
    fun j ↦ NormedSpace.inclusionInDoubleDual ℝ X (xVec j)
  let u' : StrongDual ℝ Z →L[ℝ] StrongDual ℝ X := ContinuousLinearMap.precomp ℝ u
  let S_dual : Set (StrongDual ℝ X) :=
    (u' '' Metric.closedBall (0 : StrongDual ℝ Z) 1) ∩ { ξ | ∀ j : Fin n, φ j ξ = 0 }
  have hξ_norm : ∀ ξ ∈ S_dual, ‖ξ‖ ≤ r + ε / 2 := by
    rintro ξ ⟨⟨ψ, hψ, rfl⟩, hker⟩
    have hψ1 : ‖ψ‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hψ
    refine opNorm_le_of_unit_closedBall (u' ψ) (by positivity) fun y hy_mem ↦ ?_
    have hy1 : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy_mem
    have hinf_lt : Metric.infDist (u y) (V : Set Z) < r + ε / 4 :=
      (Metric.infDist_le_worstApproxError hbdd_V ⟨y, hy_mem, rfl⟩).trans_lt hV_lt
    obtain ⟨w, hwV, hw_dist⟩ :=
      (Metric.infDist_lt_iff (⟨(0 : Z), zero_mem V⟩ : (V : Set Z).Nonempty)).mp hinf_lt
    have hw_norm : ‖w‖ ≤ M := by
      have h1 : ‖u y‖ ≤ ‖u‖ := (u.le_opNorm y).trans
        ((mul_le_mul_of_nonneg_left hy1 (norm_nonneg u)).trans_eq (mul_one _))
      have h2 : ‖w - u y‖ < r + ε / 4 := by rwa [← dist_eq_norm, dist_comm]
      calc ‖w‖ = ‖(w - u y) + u y‖ := by rw [sub_add_cancel]
        _ ≤ ‖w - u y‖ + ‖u y‖ := norm_add_le _ _
        _ ≤ (r + ε / 4) + ‖u‖ := add_le_add h2.le h1
        _ ≤ M := by dsimp [M]; linarith
    have hw_repr : w = ∑ i : Fin d, coordCLM i ⟨w, hwV⟩ • (b i : Z) := by
      have h1 : (⟨w, hwV⟩ : V) = ∑ i : Fin d, coordCLM i ⟨w, hwV⟩ • b i :=
        (b.sum_repr ⟨w, hwV⟩).symm
      simpa [Submodule.coe_sum] using congrArg Subtype.val h1
    have hvanish (i : Fin d) : ψ (u (x_d i)) = 0 := by
      let j : Fin n := ⟨i.1, i.2.trans_le hd_le⟩
      have hj_eq : xVec j = x_d i := by dsimp [xVec, j]; simp [i.2]
      have hker_j : (u' ψ) (xVec j) = 0 := hker j
      simpa [u', ContinuousLinearMap.precomp_apply, hj_eq] using hker_j
    have hdecomp : (u' ψ) y = ψ (u y - w) +
        ∑ i : Fin d, coordCLM i ⟨w, hwV⟩ * ψ ((b i : Z) - u (x_d i)) := by
      have hsum0 : (∑ i : Fin d, coordCLM i ⟨w, hwV⟩ * ψ (u (x_d i))) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hvanish i, mul_zero]
      calc (u' ψ) y = ψ (u y) := rfl
        _ = (ψ (u y) - ψ w) + ψ w - 0 := by ring
        _ = ψ (u y - w) + ψ (∑ i : Fin d, coordCLM i ⟨w, hwV⟩ • (b i : Z)) -
            ∑ i : Fin d, coordCLM i ⟨w, hwV⟩ * ψ (u (x_d i)) := by
            rw [map_sub, ← hw_repr, hsum0]
        _ = ψ (u y - w) +
            (∑ i : Fin d, coordCLM i ⟨w, hwV⟩ * ψ (b i : Z) -
              ∑ i : Fin d, coordCLM i ⟨w, hwV⟩ * ψ (u (x_d i))) := by
            rw [map_sum, add_sub_assoc]
            congr 1; congr 1
            exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
        _ = ψ (u y - w) +
            ∑ i : Fin d, coordCLM i ⟨w, hwV⟩ * (ψ (b i : Z) - ψ (u (x_d i))) := by
            rw [← Finset.sum_sub_distrib]
            congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ψ (u y - w) + ∑ i : Fin d, coordCLM i ⟨w, hwV⟩ * ψ ((b i : Z) - u (x_d i)) := by
            congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_sub]
    rw [hdecomp]
    have hterm1 : ‖ψ (u y - w)‖ ≤ r + ε / 4 := by
      calc ‖ψ (u y - w)‖ ≤ ‖ψ‖ * ‖u y - w‖ := ψ.le_opNorm _
        _ ≤ 1 * (r + ε / 4) := mul_le_mul hψ1 (dist_eq_norm (u y) w ▸ hw_dist.le)
            (norm_nonneg _) zero_le_one
        _ = r + ε / 4 := one_mul _
    have hterm2 : ‖∑ i : Fin d, coordCLM i ⟨w, hwV⟩ * ψ ((b i : Z) - u (x_d i))‖ ≤ ε / 4 := by
      calc ‖∑ i : Fin d, coordCLM i ⟨w, hwV⟩ * ψ ((b i : Z) - u (x_d i))‖
          ≤ ∑ i : Fin d, ‖coordCLM i ⟨w, hwV⟩ * ψ ((b i : Z) - u (x_d i))‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin d, (‖coordCLM i‖ * M) * δ := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_mul]
            have hc_le : ‖coordCLM i ⟨w, hwV⟩‖ ≤ ‖coordCLM i‖ * M :=
              ((coordCLM i).le_opNorm ⟨w, hwV⟩).trans
                (mul_le_mul_of_nonneg_left hw_norm (norm_nonneg _))
            have hψd : ‖ψ ((b i : Z) - u (x_d i))‖ ≤ δ := by
              calc ‖ψ ((b i : Z) - u (x_d i))‖ ≤ ‖ψ‖ * ‖(b i : Z) - u (x_d i)‖ :=
                    ψ.le_opNorm _
                _ ≤ 1 * δ := mul_le_mul hψ1
                    ((dist_eq_norm (b i : Z) _ ▸ dist_comm (u (x_d i)) (b i : Z) ▸
                      (hx_d i).le)) (norm_nonneg _) zero_le_one
                _ = δ := one_mul _
            exact mul_le_mul hc_le hψd (norm_nonneg _) (by positivity)
        _ = C_b * M * δ := by
            dsimp [C_b]; rw [← Finset.sum_mul, ← Finset.sum_mul]
        _ ≤ ε / 4 := by
            dsimp [δ]
            rw [mul_div_assoc', div_le_div_iff₀ hden_pos (by norm_num)]
            nlinarith [mul_nonneg hCb_nn hM_pos.le]
    exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))
  have hbdd_S : BddAbove ((norm : StrongDual ℝ X → ℝ) '' S_dual) :=
    ⟨r + ε / 2, by rintro _ ⟨ξ, hξ, rfl⟩; exact hξ_norm ξ hξ⟩
  have hsSup_le : sSup ((norm : StrongDual ℝ X → ℝ) '' S_dual) ≤ r + ε / 2 :=
    Real.sSup_le (by rintro _ ⟨ξ, hξ, rfl⟩; exact hξ_norm ξ hξ) (by positivity)
  rw [operatorGelfandWidth_apply, Metric.setGelfandWidth_eq_sInf_strongDual]
  have hmem_sInf : sSup ((norm : StrongDual ℝ X → ℝ) '' S_dual) ∈
      { t : ℝ | ∃ φ : Fin n → StrongDual ℝ (StrongDual ℝ X),
        BddAbove ((norm : StrongDual ℝ X → ℝ) ''
          ((u' '' Metric.closedBall (0 : StrongDual ℝ Z) 1) ∩
            {ξ : StrongDual ℝ X | ∀ i : Fin n, φ i ξ = 0})) ∧
        sSup ((norm : StrongDual ℝ X → ℝ) ''
          ((u' '' Metric.closedBall (0 : StrongDual ℝ Z) 1) ∩
            {ξ : StrongDual ℝ X | ∀ i : Fin n, φ i ξ = 0})) = t } :=
    ⟨φ, hbdd_S, rfl⟩
  have hbddBelow : BddBelow { t : ℝ | ∃ φ : Fin n → StrongDual ℝ (StrongDual ℝ X),
      BddAbove ((norm : StrongDual ℝ X → ℝ) ''
        ((u' '' Metric.closedBall (0 : StrongDual ℝ Z) 1) ∩
          {ξ : StrongDual ℝ X | ∀ i : Fin n, φ i ξ = 0})) ∧
      sSup ((norm : StrongDual ℝ X → ℝ) ''
        ((u' '' Metric.closedBall (0 : StrongDual ℝ Z) 1) ∩
          {ξ : StrongDual ℝ X | ∀ i : Fin n, φ i ξ = 0})) = t } :=
    ⟨0, by
      rintro _ ⟨_, _, rfl⟩
      exact Real.sSup_nonneg (by rintro _ ⟨ξ, -, rfl⟩; exact norm_nonneg _)⟩
  exact (csInf_le hbddBelow hmem_sInf).trans (hsSup_le.trans (by linarith))

/-- Set-level Gelfand–Kolmogorov adjoint duality (`\label{dl1}`): if $u : X \to Z$ is compact or
$Z$ is reflexive and $u$ has dense range,
`operatorGelfandWidth (precomp ℝ u) n = operatorKolmogorovWidth u n`. -/
theorem operatorGelfandWidth_adjoint_eq_operatorKolmogorovWidth {u : X →L[ℝ] Z}
    (h : IsCompactOperator u ∨ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hdense : DenseRange u) (n : ℕ) :
    operatorGelfandWidth (ContinuousLinearMap.precomp ℝ u :
      StrongDual ℝ Z →L[ℝ] StrongDual ℝ X) n = operatorKolmogorovWidth u n := by
  refine le_antisymm (operatorGelfandWidth_precomp_le_operatorKolmogorovWidth hdense n) ?_
  calc operatorKolmogorovWidth u n
      = ((ContinuousLinearMap.precomp ℝ u : StrongDual ℝ Z →L[ℝ] StrongDual ℝ X).gelfandNumber n :
          ℝ) := (gelfandNumber_adjoint_eq_operatorKolmogorovWidth h n).symm
    _ ≤ operatorGelfandWidth (ContinuousLinearMap.precomp ℝ u :
          StrongDual ℝ Z →L[ℝ] StrongDual ℝ X) n := gelfandNumber_le_operatorGelfandWidth _ n

/-- Reflexive-domain Gelfand–Kolmogorov identity: if $X$ is reflexive and $u : X \to Z$ is
injective, `operatorGelfandWidth u n = operatorKolmogorovWidth (precomp ℝ u) n`. -/
theorem operatorGelfandWidth_eq_operatorKolmogorovWidth_adjoint_of_reflexive {u : X →L[ℝ] Z}
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hu : Function.Injective u) (n : ℕ) :
    operatorGelfandWidth u n =
      operatorKolmogorovWidth (ContinuousLinearMap.precomp ℝ u :
        StrongDual ℝ Z →L[ℝ] StrongDual ℝ X) n :=
  operatorGelfandWidth_eq_operatorKolmogorovWidth_adjoint
    (denseRange_precomp_of_reflexive_injective hX hu) n

private lemma singularValue_le_singularValue_precomp_of_compact {u : X →L[ℝ] Z}
    (hu : IsCompactOperator u) (n : ℕ) :
    (u.singularValue n : ℝ) ≤
      ((ContinuousLinearMap.precomp ℝ u : StrongDual ℝ Z →L[ℝ] StrongDual ℝ X).singularValue n :
        ℝ) := by
  let u' : StrongDual ℝ Z →L[ℝ] StrongDual ℝ X := ContinuousLinearMap.precomp ℝ u
  let u'' : StrongDual ℝ (StrongDual ℝ X) →L[ℝ] StrongDual ℝ (StrongDual ℝ Z) :=
    ContinuousLinearMap.precomp ℝ u'
  let r : ℝ := (u'.singularValue n : ℝ); have hr_nonneg : 0 ≤ r := (u'.singularValue n).2
  have hu''_le : (u''.singularValue n : ℝ) ≤ r := singularValue_precomp_le u' n
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let M : ℝ := r + 1; have hM_pos : 0 < M := by positivity
  let δ : ℝ := min (ε / (4 * M + 4)) (1 / 2); have hδ_pos : 0 < δ := by positivity
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδM : (4 * M + 4) * δ ≤ ε :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq
      (by field_simp [(by positivity : 0 < 4 * M + 4).ne'])
  let c_nn : ℝ≥0 := ⟨r + δ, by positivity⟩
  have hlt_sv : u''.singularValue n < c_nn := by
    rw [← NNReal.coe_lt_coe]; change (u''.singularValue n : ℝ) < r + δ; linarith [hu''_le]
  obtain ⟨S, hS_rank, hS_norm⟩ := ContinuousLinearMap.exists_rank_le_nnnorm_sub_lt hlt_sv
  have hS_le : ‖u'' - S‖ ≤ r + δ := le_of_lt (by exact_mod_cast hS_norm)
  obtain ⟨K, hK, huK⟩ := hu.image_closedBall_subset_compact 1
  obtain ⟨t₀, -, ht₀_fin, hcover⟩ := hK.finite_cover_balls hδ_pos
  classical
  let S_img : Set Z := u '' Metric.closedBall (0 : X) 1
  let Active := { z : t₀ // (S_img ∩ Metric.ball z.1 δ).Nonempty }
  have : Finite t₀ := ht₀_fin.to_subtype; have : Finite Active := Subtype.finite
  choose pNet hpNet using fun a : Active ↦ a.2
  let JZ : Z →L[ℝ] StrongDual ℝ (StrongDual ℝ Z) := NormedSpace.inclusionInDoubleDual ℝ Z
  let JX : X →L[ℝ] StrongDual ℝ (StrongDual ℝ X) := NormedSpace.inclusionInDoubleDual ℝ X
  let W_S : Submodule ℝ (StrongDual ℝ (StrongDual ℝ Z)) :=
    LinearMap.range (S : StrongDual ℝ (StrongDual ℝ X) →ₗ[ℝ] StrongDual ℝ (StrongDual ℝ Z))
  let V : Submodule ℝ (StrongDual ℝ (StrongDual ℝ Z)) :=
    W_S ⊔ Submodule.span ℝ (Set.range fun a : Active ↦ JZ (pNet a))
  have : FiniteDimensional ℝ W_S :=
    Module.rank_lt_aleph0_iff.mp (hS_rank.trans_lt Cardinal.natCast_lt_aleph0)
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range fun a : Active ↦ JZ (pNet a))) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have : FiniteDimensional ℝ V := Submodule.finiteDimensional_sup W_S _
  obtain ⟨T, hT_norm, -, hT_inv⟩ :=
    LinearIsometry.exists_continuousLinearMap_of_doubleDual
      (𝕜 := ℝ) (E := Z) (V := V) V.subtypeₗᵢ (⊥ : Submodule ℝ (StrongDual ℝ Z)) hδ_pos
  let S_V : StrongDual ℝ (StrongDual ℝ X) →L[ℝ] V :=
    S.codRestrict V fun x'' ↦ Submodule.mem_sup_left ⟨x'', rfl⟩
  let R : X →L[ℝ] Z := T.comp (S_V.comp JX)
  have hR_rank : R.rank ≤ n := by
    have hSV_rank :
        Module.rank ℝ (LinearMap.range (S_V : StrongDual ℝ (StrongDual ℝ X) →ₗ[ℝ] V)) ≤ n := by
      have hmap : (LinearMap.range (S_V : StrongDual ℝ (StrongDual ℝ X) →ₗ[ℝ] V)).map
          V.subtype = W_S := by
        ext z''; simp [W_S, S_V]
      have h_eq :
          Module.rank ℝ (LinearMap.range (S_V : StrongDual ℝ (StrongDual ℝ X) →ₗ[ℝ] V)) =
            Module.rank ℝ W_S := by
        rw [← hmap, LinearEquiv.rank_eq (Submodule.equivMapOfInjective V.subtype
          V.subtype_injective (LinearMap.range (S_V : StrongDual ℝ (StrongDual ℝ X) →ₗ[ℝ] V)))]
      exact h_eq ▸ hS_rank
    have hsub : LinearMap.range (R : X →ₗ[ℝ] Z) ≤
        LinearMap.range ((T : V →ₗ[ℝ] Z).comp
          (LinearMap.range (S_V : StrongDual ℝ (StrongDual ℝ X) →ₗ[ℝ] V)).subtype) := by
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨S_V (JX x), ⟨JX x, rfl⟩⟩, rfl⟩
    exact (Submodule.rank_mono hsub).trans ((rank_range_le _).trans hSV_rank)
  have hnorm_le : ‖u - R‖ ≤ r + ε := by
    refine opNorm_le_of_unit_closedBall (u - R) (add_nonneg hr_nonneg hε.le) fun y hy_mem ↦ ?_
    obtain ⟨z₀, hz₀_mem, hxz₀⟩ := Set.mem_iUnion₂.mp (hcover (huK ⟨y, hy_mem, rfl⟩))
    let a₀ : Active := ⟨⟨z₀, hz₀_mem⟩, ⟨u y, ⟨y, hy_mem, rfl⟩, hxz₀⟩⟩
    have hdist_net : dist (u y) (pNet a₀) ≤ 2 * δ :=
      (dist_triangle _ z₀ _).trans ((add_le_add (Metric.mem_ball.mp hxz₀).le
        (dist_comm (pNet a₀) z₀ ▸ (Metric.mem_ball.mp (hpNet a₀).2).le)).trans_eq (by ring))
    let v₁ : V := ⟨JZ (pNet a₀), Submodule.mem_sup_right (Submodule.subset_span ⟨a₀, rfl⟩)⟩
    let v₂ : V := S_V (JX y)
    have hTv₁ : T v₁ = pNet a₀ := hT_inv v₁ (pNet a₀) rfl
    have hcomm : u'' (JX y) = JZ (u y) := by ext ψ; rfl
    have hdiff_net : ‖JZ (pNet a₀) - S (JX y)‖ ≤ 2 * δ + (r + δ) := by
      have h1 : ‖JZ (pNet a₀) - JZ (u y)‖ ≤ 2 * δ := by
        rw [← map_sub]
        change ‖(NormedSpace.inclusionInDoubleDualLi ℝ (E := Z)) (pNet a₀ - u y)‖ ≤ 2 * δ
        rw [(NormedSpace.inclusionInDoubleDualLi ℝ (E := Z)).norm_map,
          ← dist_eq_norm, dist_comm]
        exact hdist_net
      have h2 : ‖u'' (JX y) - S (JX y)‖ ≤ r + δ := by
        change ‖(u'' - S) (JX y)‖ ≤ r + δ
        refine ((u'' - S).le_opNorm _).trans ?_
        have hJX1 : ‖JX y‖ ≤ 1 := by
          change ‖(NormedSpace.inclusionInDoubleDualLi ℝ (E := X)) y‖ ≤ 1
          rw [(NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).norm_map]
          simpa [Metric.mem_closedBall, dist_zero_right] using hy_mem
        exact (mul_le_mul hS_le hJX1 (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
      calc ‖JZ (pNet a₀) - S (JX y)‖
          ≤ ‖JZ (pNet a₀) - JZ (u y)‖ + ‖u'' (JX y) - S (JX y)‖ := by
            rw [hcomm]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 2 * δ + (r + δ) := add_le_add h1 h2
    have hT_bd : ‖pNet a₀ - R y‖ ≤ (1 + δ) * (r + 3 * δ) := by
      calc ‖pNet a₀ - R y‖ = ‖T (v₁ - v₂)‖ := by rw [← hTv₁, map_sub]; rfl
        _ ≤ (1 + δ) * ‖(v₁ - v₂ : StrongDual ℝ (StrongDual ℝ Z))‖ := (hT_norm (v₁ - v₂)).2
        _ = (1 + δ) * ‖JZ (pNet a₀) - S (JX y)‖ := rfl
        _ ≤ (1 + δ) * (r + 3 * δ) :=
            mul_le_mul_of_nonneg_left (hdiff_net.trans_eq (by ring)) (by positivity)
    calc ‖(u - R) y‖ = ‖u y - R y‖ := rfl
      _ ≤ ‖u y - pNet a₀‖ + ‖pNet a₀ - R y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * δ + (1 + δ) * (r + 3 * δ) :=
          add_le_add (dist_eq_norm (u y) _ ▸ hdist_net) hT_bd
      _ ≤ r + (4 * M + 4) * δ := by
          have hle_M : r ≤ M - 1 := by dsimp [M]; linarith
          nlinarith [hδ_pos, hδ_le_half, hr_nonneg]
      _ ≤ r + ε := by linarith [hδM]
  have hnn_le : u.singularValue n ≤ ⟨r + ε, add_nonneg hr_nonneg hε.le⟩ :=
    u.singularValue_le_nnnorm_sub hR_rank |>.trans (by exact_mod_cast hnorm_le)
  exact_mod_cast hnn_le

/-- If $u : X \to Z$ is compact or $Z$ is reflexive, the approximation numbers of $u$ and $u^*$
coincide (`(precomp ℝ u).singularValue n = u.singularValue n`). -/
theorem singularValue_adjoint_eq {u : X →L[ℝ] Z}
    (h : IsCompactOperator u ∨ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (n : ℕ) :
    ((ContinuousLinearMap.precomp ℝ u : StrongDual ℝ Z →L[ℝ] StrongDual ℝ X).singularValue n : ℝ) =
      (u.singularValue n : ℝ) := by
  refine le_antisymm (singularValue_precomp_le u n) ?_
  rcases h with hcomp | hZ
  · exact singularValue_le_singularValue_precomp_of_compact hcomp n
  · let u' : StrongDual ℝ Z →L[ℝ] StrongDual ℝ X := ContinuousLinearMap.precomp ℝ u
    let u'' : StrongDual ℝ (StrongDual ℝ X) →L[ℝ] StrongDual ℝ (StrongDual ℝ Z) :=
      ContinuousLinearMap.precomp ℝ u'
    let eZ : Z ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ Z) :=
      LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℝ (E := Z)) hZ
    let invCLM : StrongDual ℝ (StrongDual ℝ Z) →L[ℝ] Z :=
      eZ.symm.toLinearIsometry.toContinuousLinearMap
    let JX : X →L[ℝ] StrongDual ℝ (StrongDual ℝ X) :=
      (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).toContinuousLinearMap
    have hfac : u = invCLM.comp (u''.comp JX) := by
      ext x; have hcomm : u'' (JX x) = eZ (u x) := by ext ψ; rfl
      simp [invCLM, hcomm]
    have hle_bidual : (u.singularValue n : ℝ) ≤ (u''.singularValue n : ℝ) := by
      conv_lhs => rw [hfac]
      have hcomp := ContinuousLinearMap.singularValue_comp_comp_le invCLM u'' JX n
      have hinv_le : ‖invCLM‖ ≤ 1 := eZ.symm.toLinearIsometry.norm_toContinuousLinearMap_le
      have hJX_le : ‖JX‖ ≤ 1 :=
        (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).norm_toContinuousLinearMap_le
      exact (NNReal.coe_le_coe.mpr hcomp).trans
        ((mul_le_of_le_one_right (mul_nonneg (norm_nonneg invCLM) (u''.singularValue n).2) hJX_le)
          |>.trans (mul_le_of_le_one_left (u''.singularValue n).2 hinv_le))
    exact hle_bidual.trans
      (singularValue_precomp_le (E := StrongDual ℝ Z) (F := StrongDual ℝ X) u' n)

/-- Reflexive-codomain specialization of `singularValue_adjoint_eq`. -/
theorem singularValue_adjoint_eq_of_reflexive {u : X →L[ℝ] Z}
    (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z)) (n : ℕ) :
    ((ContinuousLinearMap.precomp ℝ u : StrongDual ℝ Z →L[ℝ] StrongDual ℝ X).singularValue n : ℝ) =
      (u.singularValue n : ℝ) :=
  singularValue_adjoint_eq (Or.inr hZ) n

private lemma operatorLinearWidth_precomp_le_singularValue {u : X →L[ℝ] Z}
    (hdense : DenseRange u) (n : ℕ) :
    operatorLinearWidth (ContinuousLinearMap.precomp ℝ u :
      StrongDual ℝ Z →L[ℝ] StrongDual ℝ X) n ≤ (u.singularValue n : ℝ) := by
  let u' : StrongDual ℝ Z →L[ℝ] StrongDual ℝ X := ContinuousLinearMap.precomp ℝ u
  rw [operatorLinearWidth_apply]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let c : ℝ≥0 := ⟨(u.singularValue n : ℝ) + ε / 2, by positivity⟩
  have hlt : u.singularValue n < c := by
    rw [← NNReal.coe_lt_coe]; change (u.singularValue n : ℝ) < _ + ε / 2; linarith
  obtain ⟨R, hR_rank, hR_norm⟩ := ContinuousLinearMap.exists_rank_le_nnnorm_sub_lt hlt
  have hR_le : ‖u - R‖ ≤ (u.singularValue n : ℝ) + ε / 2 := le_of_lt (by exact_mod_cast hR_norm)
  obtain ⟨d, hd_le, φ, v, hR_decomp⟩ := exists_fin_decomp_of_rank_le R hR_rank
  let Bsum : ℝ := (∑ i : Fin d, ‖φ i‖) + 1
  have hBsum_pos : 0 < Bsum :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_lt_one
  let δ : ℝ := ε / (2 * Bsum); have hδ_pos : 0 < δ := by positivity
  choose x_d hx_d using fun i : Fin d ↦ hdense.exists_dist_lt (v i) hδ_pos
  let P : StrongDual ℝ X →L[ℝ] StrongDual ℝ X :=
    ∑ i : Fin d, (NormedSpace.inclusionInDoubleDual ℝ X (x_d i)).smulRight (φ i)
  have hP_rank : Module.rank ℝ (LinearMap.range (P : StrongDual ℝ X →ₗ[ℝ] StrongDual ℝ X)) ≤ n :=
    (Metric.rank_range_sum_smulRight_le _ φ).trans (by exact_mod_cast hd_le)
  refine Metric.linearWidth_le_of_forall_norm_sub_le hP_rank
    (add_nonneg (u.singularValue n).2 hε.le) ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  have hψ1 : ‖ψ‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hψ
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (u.singularValue n).2 hε.le) fun x ↦ ?_
  have hdiff_eval : (u' ψ - P (u' ψ)) x =
      ψ (u x - R x) + ∑ i : Fin d, φ i x * ψ (v i - u (x_d i)) := by
    have hPux : P (u' ψ) x = ∑ i : Fin d, ψ (u (x_d i)) * φ i x := by
      simp [P, u', ContinuousLinearMap.precomp_apply]
    calc (u' ψ - P (u' ψ)) x
        = ψ (u x) - ∑ i : Fin d, ψ (u (x_d i)) * φ i x := by rw [sub_apply, hPux]; rfl
      _ = (ψ (u x) - ψ (R x)) + (ψ (R x) - ∑ i : Fin d, ψ (u (x_d i)) * φ i x) := by ring
      _ = ψ (u x - R x) +
          (∑ i : Fin d, φ i x * ψ (v i) - ∑ i : Fin d, φ i x * ψ (u (x_d i))) := by
          rw [map_sub, hR_decomp x, map_sum]
          congr 1; congr 1
          · exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
          · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      _ = ψ (u x - R x) + ∑ i : Fin d, φ i x * ψ (v i - u (x_d i)) := by
          rw [← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_sub, mul_sub]
  rw [hdiff_eval]
  have h1 : ‖ψ (u x - R x)‖ ≤ ((u.singularValue n : ℝ) + ε / 2) * ‖x‖ := by
    calc ‖ψ (u x - R x)‖ ≤ ‖ψ‖ * ‖(u - R) x‖ := ψ.le_opNorm _
      _ ≤ 1 * (‖u - R‖ * ‖x‖) := mul_le_mul hψ1 ((u - R).le_opNorm x) (norm_nonneg _) zero_le_one
      _ ≤ ((u.singularValue n : ℝ) + ε / 2) * ‖x‖ := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right hR_le (norm_nonneg x)
  have h2 : ‖∑ i : Fin d, φ i x * ψ (v i - u (x_d i))‖ ≤ (ε / 2) * ‖x‖ := by
    calc ‖∑ i : Fin d, φ i x * ψ (v i - u (x_d i))‖
        ≤ ∑ i : Fin d, ‖φ i x * ψ (v i - u (x_d i))‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin d, (‖φ i‖ * ‖x‖) * δ := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_mul]
          have hψd : ‖ψ (v i - u (x_d i))‖ ≤ δ := by
            calc ‖ψ (v i - u (x_d i))‖ ≤ ‖ψ‖ * ‖v i - u (x_d i)‖ := ψ.le_opNorm _
              _ ≤ 1 * δ := mul_le_mul hψ1 (dist_eq_norm (v i) _ ▸ dist_comm (u (x_d i)) (v i) ▸
                  (hx_d i).le) (norm_nonneg _) zero_le_one
              _ = δ := one_mul _
          exact mul_le_mul ((φ i).le_opNorm x) hψd (norm_nonneg _) (by positivity)
      _ = (δ * ∑ i : Fin d, ‖φ i‖) * ‖x‖ := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
      _ ≤ (δ * Bsum) * ‖x‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by dsimp [Bsum]; linarith) hδ_pos.le) (norm_nonneg x)
      _ = (ε / 2) * ‖x‖ := by dsimp [δ]; field_simp [hBsum_pos.ne']
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Set-level linear $n$-width adjoint identity (`\label{dl1}`): if $u : X \to Z$ is compact or $Z$
is reflexive, $u$ has dense range, and $u^*$ has dense range, then
`operatorLinearWidth u n = operatorLinearWidth (precomp ℝ u) n`. -/
theorem operatorLinearWidth_eq_adjoint {u : X →L[ℝ] Z}
    (h : IsCompactOperator u ∨ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hdense : DenseRange u)
    (hdense' : DenseRange (ContinuousLinearMap.precomp ℝ u : StrongDual ℝ Z →L[ℝ] StrongDual ℝ X))
    (n : ℕ) :
    operatorLinearWidth u n =
      operatorLinearWidth (ContinuousLinearMap.precomp ℝ u :
        StrongDual ℝ Z →L[ℝ] StrongDual ℝ X) n := by
  rw [operatorLinearWidth_eq_singularValue hdense' n]
  exact le_antisymm
    (by rw [← singularValue_adjoint_eq h n]; exact singularValue_le_operatorLinearWidth _ n)
    (operatorLinearWidth_precomp_le_singularValue hdense n)

/-- Reflexive specialization of `operatorLinearWidth_eq_adjoint`: if $X$ and $Z$ are reflexive
and $u : X \to Z$ is injective with dense range,
`operatorLinearWidth u n = operatorLinearWidth (precomp ℝ u) n`. -/
theorem operatorLinearWidth_eq_adjoint_of_reflexive {u : X →L[ℝ] Z}
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hinj : Function.Injective u) (hdense : DenseRange u) (n : ℕ) :
    operatorLinearWidth u n =
      operatorLinearWidth (ContinuousLinearMap.precomp ℝ u :
        StrongDual ℝ Z →L[ℝ] StrongDual ℝ X) n :=
  operatorLinearWidth_eq_adjoint (Or.inr hZ) hdense
    (denseRange_precomp_of_reflexive_injective hX hinj) n

end NormedOperatorWidths

section NormedSetIdentities

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {A : Set X}

/-- Ismagilov's identity on compact, convex, origin-symmetric subsets of a real normed space:
the absolute linear $n$-width equals the Gelfand $n$-width. -/
theorem absoluteLinearWidth_eq_gelfandWidth_paper
    (hA_compact : IsCompact A) (hA_conv : Convex ℝ A) (hA_symm : ∀ x ∈ A, -x ∈ A) (n : ℕ) :
    Metric.absoluteLinearWidth ℝ A n = Metric.setGelfandWidth ℝ A n :=
  Metric.absoluteLinearWidth_eq_setGelfandWidth_real hA_compact.isBounded hA_conv hA_symm n

/-- Realization of the absolute linear $n$-width inside the universal isometric extension
`NormedSpace.DualBallBoundedSpace ℝ X` for compact, convex, origin-symmetric sets. -/
theorem linearWidth_universalExtension_eq_absoluteLinearWidth_paper
    (hA_compact : IsCompact A) (hA_conv : Convex ℝ A) (hA_symm : ∀ x ∈ A, -x ∈ A) (n : ℕ) :
    Metric.linearWidth ℝ (NormedSpace.universalIsometricExtension ℝ X '' A) n =
      Metric.absoluteLinearWidth ℝ A n := by
  rw [Metric.linearWidth_universalIsometricExtension_eq_setGelfandWidth_real
    hA_compact.isBounded hA_conv hA_symm n,
    Metric.absoluteLinearWidth_eq_setGelfandWidth_real hA_compact.isBounded hA_conv hA_symm n]

/-- Linear cowidth duality for compact, convex, origin-symmetric subsets of a real normed space:
`Metric.linearCowidth ℝ A n = 2 * Metric.setGelfandWidth ℝ A n`. -/
theorem linearCowidth_eq_two_mul_gelfandWidth_paper
    (hA_compact : IsCompact A) (hA_conv : Convex ℝ A) (hA_symm : ∀ x ∈ A, -x ∈ A) (n : ℕ) :
    Metric.linearCowidth ℝ A n = 2 * Metric.setGelfandWidth ℝ A n :=
  Metric.linearCowidth_eq_two_mul_setGelfandWidth hA_compact.isBounded hA_conv hA_symm n

end NormedSetIdentities

end OperatorWidthsAndDuality

end Papers.arxiv_2402_05475
