module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yunhi Cho and Hyounggyu Choi, "Uniqueness of non-Euclidean Mass Center System and Generalized
Pappus' Centroid Theorems in Three Geometries", arXiv:2412.03080 (v1),
https://arxiv.org/abs/2412.03080. Original paper copyright (c) 2024 Yunhi Cho and Hyounggyu Choi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2412_03080/README.md.
-/

public import Papers.arxiv_2412_03080.BallMass
public import Papers.arxiv_2412_03080.PappusEuclidean

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Straight-Axis Moving Frame, Leaf Coordinates, Null Graphs, and Cone Triangle Laws

Shared straight-axis curve `coneAxisCurve`, adapted frame `coneAxisFrame` / `coneAxisFrameDeriv`
in $\mathbb{E}^{m+1}, \mathbb{S}^{m+1}, \mathbb{H}^{m+1}$, leaf coordinates, point involutions,
solid-parametrization injectivity, measurable-graph null sets, and geodesic right-triangle slice
laws from `arXiv:2412.03080v1` Subsections 5.4.2–5.4.4 under standard Lean
axioms. Source discrepancies: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2412_03080

open Filter Function Matrix MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Straight-Axis Curve and Adapted Orthonormal Frame -/

/-- Straight-axis geodesic starting at `ModelSpace.basePoint G (m + 1)` along the
$(m + 1)$-st axis in $\mathbb{E}^{m+1}$, $\mathbb{S}^{m+1}$, or $\mathbb{H}^{m+1}$. -/
def coneAxisCurve (G : GeometryKind) (m : ℕ) (t : ℝ) : ModelSpace G (m + 1) where
  val := WithLp.toLp 2 (Fin.snoc (Pi.single (Fin.last m) (sinX G t)) (cosX G t))
  property := by
    have hs (x : ℝ) : ∑ i : Fin (m + 1), (Pi.single (Fin.last m) x i) ^ 2 = x ^ 2 := by
      rw [Finset.sum_eq_single (Fin.last m) (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h]) (by simp)]
      simp
    cases G
    · rw [mem_modelSet_euclidean]; simp
    · simp only [mem_modelSet_spherical, ambientBilin_apply, deltaSign_spherical, one_mul,
        Fin.snoc_castSucc, Fin.snoc_last, sinX_spherical, cosX_spherical, ← pow_two]
      rw [hs, Real.sin_sq_add_cos_sq]
    · simp only [mem_modelSet_hyperbolic, ambientBilin_apply, deltaSign_hyperbolic,
        Fin.snoc_castSucc, Fin.snoc_last, sinX_hyperbolic, cosX_hyperbolic, ← pow_two]
      rw [hs]; exact ⟨by linarith [Real.cosh_sq_sub_sinh_sq t], Real.cosh_pos t⟩
theorem val_coneAxisCurve (G : GeometryKind) (m : ℕ) (t : ℝ) : (coneAxisCurve G m t).val =
    WithLp.toLp 2 (Fin.snoc (Pi.single (Fin.last m) (sinX G t)) (cosX G t)) := by rfl
theorem val_coneAxisCurve_apply_castSucc (G : GeometryKind) (m : ℕ) (t : ℝ) (i : Fin (m + 1)) :
    (coneAxisCurve G m t).val i.castSucc =
      (Pi.single (Fin.last m) (sinX G t) : Fin (m + 1) → ℝ) i := by
  rw [val_coneAxisCurve]; exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) _ _ i
@[simp, grind =] theorem val_coneAxisCurve_castSucc_castSucc (G : GeometryKind) {m : ℕ} (t : ℝ)
    (k : Fin m) : (coneAxisCurve G m t).val k.castSucc.castSucc = 0 := by
  rw [val_coneAxisCurve_apply_castSucc, Pi.single_eq_of_ne (Fin.castSucc_ne_last k)]
@[simp, grind =] theorem val_coneAxisCurve_last_castSucc (G : GeometryKind) (m : ℕ) (t : ℝ) :
    (coneAxisCurve G m t).val (Fin.last m).castSucc = sinX G t := by
  rw [val_coneAxisCurve_apply_castSucc, Pi.single_eq_same]
@[simp, grind =] theorem val_coneAxisCurve_last (G : GeometryKind) (m : ℕ) (t : ℝ) :
    (coneAxisCurve G m t).val (Fin.last (m + 1)) = cosX G t := by
  rw [val_coneAxisCurve]; exact Fin.snoc_last (α := fun _ ↦ ℝ) _ _
@[simp, grind =] theorem coneAxisCurve_zero (G : GeometryKind) (m : ℕ) :
    coneAxisCurve G m 0 = ModelSpace.basePoint G (m + 1) := by
  ext i; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun k ↦ ?_) i <;> simp [Fin.castSucc_ne_last]
theorem dist_basePoint_coneAxisCurve_euclidean (m : ℕ) (t : ℝ) :
    dist (ModelSpace.basePoint .euclidean (m + 1)) (coneAxisCurve .euclidean m t) = |t| := by
  rw [ModelSpace.dist_euclidean_eq, norm_eq_sqrt_real_inner, real_inner_self_eq_norm_sq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp [Real.sqrt_sq_eq_abs]
/-- Unified distance along `coneAxisCurve G m` from `ModelSpace.basePoint G (m + 1)`. -/
theorem dist_basePoint_coneAxisCurve {G : GeometryKind} (m : ℕ) {t : ℝ}
    (ht : (G = .spherical ∧ t ∈ Icc 0 Real.pi) ∨ (G ≠ .spherical ∧ 0 ≤ t)) :
    dist (ModelSpace.basePoint G (m + 1)) (coneAxisCurve G m t) = t := by
  rcases ht with ⟨rfl, hI⟩ | ⟨hns, ht0⟩
  · exact Real.injOn_cos (ModelSpace.dist_spherical_mem_Icc _ _) hI <| by
      rw [dist_comm, ← cosX_spherical, cosX_dist_basePoint_eq_last (by decide)]; simp
  · cases G; exacts [by rw [dist_basePoint_coneAxisCurve_euclidean, abs_of_nonneg ht0],
      (hns rfl).elim, by rw [← Real.arcosh_cosh dist_nonneg, ← cosX_hyperbolic, dist_comm,
        cosX_dist_basePoint_eq_last (by decide)]; simp [Real.arcosh_cosh ht0]]
/-- Injectivity of `coneAxisCurve G m` on any subset `I ⊆ ℝ` (`⊆ [0, π]` when spherical). -/
theorem injOn_coneAxisCurve {G : GeometryKind} (m : ℕ) {I : Set ℝ}
    (hI : G = .spherical → I ⊆ Icc 0 Real.pi) : InjOn (coneAxisCurve G m) I := by
  intro s hs t ht hst
  have hc (j) := congrArg (fun v : Ambient (m + 1) ↦ v j) (congrArg ModelSpace.val hst)
  cases G; exacts [by simpa [sinX_euclidean] using hc (Fin.last m).castSucc,
    Real.injOn_cos (hI rfl hs) (hI rfl ht) (by simpa [cosX_spherical] using hc (Fin.last _)),
    Real.sinh_injective (by simpa [sinX_hyperbolic] using hc (Fin.last m).castSucc)]

/-- Unit normal / axis velocity vector $\mathbf{n}(t) = \mathbf{c}'(t)$ along
`coneAxisCurve G m t`. -/
def coneAxisNormal (G : GeometryKind) (m : ℕ) (t : ℝ) : Ambient (m + 1) :=
  WithLp.toLp 2 (Fin.snoc (Pi.single (Fin.last m) (cosX G t))
    (if G = .euclidean then 0 else -deltaSign G * sinX G t))
theorem coneAxisNormal_def (G : GeometryKind) (m : ℕ) (t : ℝ) : coneAxisNormal G m t =
    WithLp.toLp 2 (Fin.snoc (Pi.single (Fin.last m) (cosX G t))
      (if G = .euclidean then 0 else -deltaSign G * sinX G t)) := by rfl
@[simp, grind =] theorem coneAxisNormal_castSucc_castSucc (G : GeometryKind) {m : ℕ} (t : ℝ)
    (k : Fin m) : coneAxisNormal G m t k.castSucc.castSucc = 0 := by
  rw [coneAxisNormal_def]; simp [Fin.castSucc_ne_last]
@[simp, grind =] theorem coneAxisNormal_last_castSucc (G : GeometryKind) (m : ℕ) (t : ℝ) :
    coneAxisNormal G m t (Fin.last m).castSucc = cosX G t := by rw [coneAxisNormal_def]; simp
@[simp, grind =] theorem coneAxisNormal_last (G : GeometryKind) (m : ℕ) (t : ℝ) :
    coneAxisNormal G m t (Fin.last (m + 1)) =
      if G = .euclidean then 0 else -deltaSign G * sinX G t := by
  rw [coneAxisNormal_def]; exact Fin.snoc_last (α := fun _ ↦ ℝ) _ _
theorem ambientBilin_coneAxisNormal_self (G : GeometryKind) (m : ℕ) (t : ℝ) :
    ambientBilin G (m + 1) (coneAxisNormal G m t) (coneAxisNormal G m t) = 1 := by
  rw [ambientBilin_apply, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun _ _ ↦ by simp, zero_add]
  cases G; exacts [by simp, by simp [← pow_two], by
    simp [cosX_hyperbolic, deltaSign_hyperbolic, sinX_hyperbolic]
    linarith [Real.cosh_sq_sub_sinh_sq t]]
private lemma ambientBilin_coneAxisNormal_val_of_ne {G : GeometryKind} (hG : G ≠ .euclidean)
    (m : ℕ) (t : ℝ) :
    ambientBilin G (m + 1) (coneAxisNormal G m t) (coneAxisCurve G m t).val = 0 := by
  rw [ambientBilin_apply, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun _ _ ↦ by simp, zero_add,
    coneAxisNormal_last_castSucc, val_coneAxisCurve_last_castSucc, coneAxisNormal_last,
    val_coneAxisCurve_last, ite_eq_right_iff.mpr fun h ↦ (hG h).elim]
  linear_combination -sinX G t * cosX G t * deltaSign_mul_self G
theorem coneAxisNormal_mem_tangentSpaceAt (G : GeometryKind) (m : ℕ) (t : ℝ) :
    coneAxisNormal G m t ∈ tangentSpaceAt (coneAxisCurve G m t) := by
  cases G; exacts [by simp [mem_tangentSpaceAt_euclidean],
    (mem_tangentSpaceAt_spherical _ _).mpr (ambientBilin_coneAxisNormal_val_of_ne (by decide) m t),
    (mem_tangentSpaceAt_hyperbolic _ _).mpr (ambientBilin_coneAxisNormal_val_of_ne (by decide) m t)]
private lemma toLp_snoc_single (m : ℕ) (a b : ℝ) :
    (WithLp.toLp 2 (Fin.snoc (Pi.single (Fin.last m) a) b) : Ambient (m + 1)) =
      a • EuclideanSpace.single (Fin.last m).castSucc (1 : ℝ) +
        b • EuclideanSpace.single (Fin.last (m + 1)) (1 : ℝ) := by
  ext i; refine Fin.lastCases (by simp [(Fin.castSucc_ne_last (Fin.last m)).symm])
    (Fin.lastCases (by simp) fun k ↦ by
      have hk := k.isLt
      simp only [Fin.snoc_castSucc, ne_eq, Fin.castSucc_ne_last, not_false_eq_true,
        Pi.single_eq_of_ne, PiLp.add_apply, PiLp.smul_apply, Fin.castSucc_inj,
        PiLp.single_eq_of_ne, smul_eq_mul, mul_zero, add_zero]) i
private lemma hasDerivAt_toLp_snoc_single {f g : ℝ → ℝ} {f' g' t : ℝ} (m : ℕ)
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 (Fin.snoc (Pi.single (Fin.last m) (f s)) (g s)) :
      Ambient (m + 1))) (WithLp.toLp 2 (Fin.snoc (Pi.single (Fin.last m) f') g')) t := by
  rw [toLp_snoc_single]; exact ((hf.smul_const _).add (hg.smul_const _)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ toLp_snoc_single m _ _)
theorem hasDerivAt_coneAxisCurve_val (G : GeometryKind) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ (coneAxisCurve G m s).val) (coneAxisNormal G m t) t := by
  refine hasDerivAt_toLp_snoc_single m (hasDerivAt_sinX G t) ?_
  cases G
  · simpa using (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall cosX_euclidean)
  · exact hasDerivAt_cosX_of_ne_euclidean (by decide) t
  · exact hasDerivAt_cosX_of_ne_euclidean (by decide) t
private lemma hasDerivAt_coneAxisNormal {G : GeometryKind} (hG : G ≠ .euclidean) (m : ℕ) (t : ℝ) :
    HasDerivAt (coneAxisNormal G m) ((-deltaSign G) • (coneAxisCurve G m t).val) t := by
  have h := hasDerivAt_toLp_snoc_single m (hasDerivAt_cosX_of_ne_euclidean hG t)
    ((hasDerivAt_sinX G t).const_mul (-deltaSign G))
  rw [val_coneAxisCurve, toLp_snoc_single, smul_add, smul_smul, smul_smul, ← toLp_snoc_single]
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    rw [coneAxisNormal_def, ite_eq_right_iff.mpr fun h ↦ (hG h).elim])
theorem hasDerivWithinAt_coneAxisCurve_euclidean (m : ℕ) (I : Set ℝ) (t : ℝ) :
    HasDerivWithinAt (fun s ↦ (coneAxisCurve .euclidean m s).val)
      (coneAxisNormal .euclidean m t) I t :=
  (hasDerivAt_coneAxisCurve_val .euclidean m t).hasDerivWithinAt

/-- Adapted $J_{m+2}$-orthonormal moving frame along `coneAxisCurve G m t`. -/
def coneAxisFrame (G : GeometryKind) (m : ℕ) (t : ℝ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  matrixOfCols (Fin.cases (coneAxisNormal G m t)
    (Fin.lastCases (if G = .euclidean then eucLastBasis m else (coneAxisCurve G m t).val)
      (fun k : Fin m ↦ WithLp.toLp 2 (Pi.single k.castSucc.castSucc 1))))
theorem coneAxisFrame_def (G : GeometryKind) (m : ℕ) (t : ℝ) : coneAxisFrame G m t =
    matrixOfCols (Fin.cases (coneAxisNormal G m t)
      (Fin.lastCases (if G = .euclidean then eucLastBasis m else (coneAxisCurve G m t).val)
        (fun k : Fin m ↦ WithLp.toLp 2 (Pi.single k.castSucc.castSucc 1)))) := by rfl
@[simp, grind =] theorem colVec_coneAxisFrame_zero (G : GeometryKind) (m : ℕ) (t : ℝ) :
    colVec (coneAxisFrame G m t) 0 = coneAxisNormal G m t := by simp [coneAxisFrame_def]
@[simp, grind =] theorem colVec_coneAxisFrame_castSucc_succ (G : GeometryKind) {m : ℕ} (t : ℝ)
    (k : Fin m) : colVec (coneAxisFrame G m t) k.castSucc.succ =
      WithLp.toLp 2 (Pi.single k.castSucc.castSucc 1) := by simp [coneAxisFrame_def]
theorem colVec_coneAxisFrame_last (G : GeometryKind) (m : ℕ) (t : ℝ) :
    colVec (coneAxisFrame G m t) (Fin.last (m + 1)) =
      if G = .euclidean then eucLastBasis m else (coneAxisCurve G m t).val := by
  rw [coneAxisFrame_def, colVec_matrixOfCols, ← Fin.succ_last, Fin.cases_succ, Fin.lastCases_last]
@[simp, grind =] theorem colVec_coneAxisFrame_last_euclidean (m : ℕ) (t : ℝ) :
    colVec (coneAxisFrame .euclidean m t) (Fin.last (m + 1)) = eucLastBasis m := by
  simp [colVec_coneAxisFrame_last]
theorem colVec_coneAxisFrame_last_of_ne_euclidean {G : GeometryKind} (hG : G ≠ .euclidean)
    (m : ℕ) (t : ℝ) : colVec (coneAxisFrame G m t) (Fin.last (m + 1)) = (coneAxisCurve G m t).val :=
  by rw [colVec_coneAxisFrame_last, ite_eq_right_iff.mpr fun h ↦ (hG h).elim]
private lemma ambientBilin_single {G : GeometryKind} {m : ℕ} (v : Ambient (m + 1)) (k : Fin m) :
    ambientBilin G (m + 1) v (WithLp.toLp 2 (Pi.single k.castSucc.castSucc 1)) =
      v k.castSucc.castSucc := by
  rw [ambientBilin_apply, Fin.sum_univ_castSucc,
    Finset.sum_eq_single k (fun i _ hi ↦ by simp [Fin.castSucc_inj, hi]) (by simp)]
  simp [(Fin.castSucc_ne_last k.castSucc).symm, (Fin.castSucc_ne_last k).symm, Fin.castSucc_inj]
theorem isJOrthonormal_coneAxisFrame (G : GeometryKind) (m : ℕ) (t : ℝ) :
    IsJOrthonormal G (coneAxisFrame G m t) := by
  rw [isJOrthonormal_iff_cols]; intro i j
  set v := colVec (coneAxisFrame G m t) (Fin.last (m + 1))
  have hv : ambientBilin G (m + 1) (coneAxisNormal G m t) v = 0 ∧
      ambientBilin G (m + 1) v v = deltaSign G ∧ ∀ k : Fin m, v k.castSucc.castSucc = 0 := by
    by_cases hG : G = .euclidean
    · subst hG; simp [v, ambientBilin_apply, Finset.sum_eq_zero, eucLastBasis_def]
    · simp only [v, colVec_coneAxisFrame_last_of_ne_euclidean hG]
      exact ⟨ambientBilin_coneAxisNormal_val_of_ne hG m t,
        (coneAxisCurve G m t).ambientBilin_val_self_of_ne_euclidean hG,
        val_coneAxisCurve_castSucc_castSucc G t⟩
  have hne {a b : Fin (m + 2)} (hab : a ≠ b) := gramMatrix_apply_of_ne G hab
  have hl (l : Fin m) : Fin.last (m + 1) ≠ l.castSucc.succ :=
    fun h ↦ Fin.castSucc_ne_last l (Fin.succ_inj.mp h.symm)
  refine Fin.cases ?_ (Fin.lastCases ?_ fun k ↦ ?_) i <;>
    refine Fin.cases ?_ (Fin.lastCases ?_ fun l ↦ ?_) j <;>
    simp only [colVec_coneAxisFrame_zero, Fin.succ_last, colVec_coneAxisFrame_castSucc_succ]
  · rw [ambientBilin_coneAxisNormal_self, ← Fin.castSucc_zero, gramMatrix_apply_castSucc_castSucc]
  · rw [hv.1, ← Fin.castSucc_zero, hne (Fin.castSucc_ne_last 0)]
  · rw [ambientBilin_single, coneAxisNormal_castSucc_castSucc, hne (Fin.succ_ne_zero _).symm]
  · rw [ambientBilin_comm, hv.1, ← Fin.castSucc_zero, hne (Fin.castSucc_ne_last 0).symm]
  · rw [hv.2.1, gramMatrix_apply_last_last]
  · rw [ambientBilin_single, hv.2.2, hne (hl l)]
  · rw [ambientBilin_comm, ambientBilin_single, coneAxisNormal_castSucc_castSucc,
      hne (Fin.succ_ne_zero _)]
  · rw [ambientBilin_comm, ambientBilin_single, hv.2.2, hne (hl k).symm]
  · rw [ambientBilin_single]; by_cases hkl : k = l <;> simp [hkl, ← Fin.castSucc_succ]

/-- Entrywise derivative matrix $F_t'$ of `coneAxisFrame G m t`. -/
def coneAxisFrameDeriv (G : GeometryKind) (m : ℕ) (t : ℝ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  if G = .euclidean then 0
  else matrixOfCols (Fin.cases ((-deltaSign G) • (coneAxisCurve G m t).val)
    (Fin.lastCases (coneAxisNormal G m t) (fun _ : Fin m ↦ 0)))
theorem coneAxisFrameDeriv_def (G : GeometryKind) (m : ℕ) (t : ℝ) : coneAxisFrameDeriv G m t =
    if G = .euclidean then 0
    else matrixOfCols (Fin.cases ((-deltaSign G) • (coneAxisCurve G m t).val)
      (Fin.lastCases (coneAxisNormal G m t) (fun _ : Fin m ↦ 0))) := by rfl
@[simp, grind =] theorem coneAxisFrameDeriv_euclidean (m : ℕ) (t : ℝ) :
    coneAxisFrameDeriv .euclidean m t = 0 := by simp [coneAxisFrameDeriv_def]
private lemma colVec_coneAxisFrameDeriv_zero_of_ne {G : GeometryKind} (hG : G ≠ .euclidean)
    (m : ℕ) (t : ℝ) :
    colVec (coneAxisFrameDeriv G m t) 0 = (-deltaSign G) • (coneAxisCurve G m t).val := by
  rw [coneAxisFrameDeriv_def, ite_eq_right_iff.mpr fun h ↦ (hG h).elim]; simp
theorem colVec_coneAxisFrameDeriv_last_of_ne_euclidean {G : GeometryKind} (hG : G ≠ .euclidean)
    (m : ℕ) (t : ℝ) : colVec (coneAxisFrameDeriv G m t) (Fin.last (m + 1)) = coneAxisNormal G m t :=
  by rw [coneAxisFrameDeriv_def, ite_eq_right_iff.mpr fun h ↦ (hG h).elim, colVec_matrixOfCols,
    ← Fin.succ_last, Fin.cases_succ, Fin.lastCases_last]
@[simp, grind =] theorem colVec_coneAxisFrameDeriv_castSucc_succ (G : GeometryKind) {m : ℕ}
    (t : ℝ) (k : Fin m) : colVec (coneAxisFrameDeriv G m t) k.castSucc.succ = 0 := by
  by_cases hG : G = .euclidean
  · subst hG; ext i; simp [coneAxisFrameDeriv_euclidean]
  · rw [coneAxisFrameDeriv_def, ite_eq_right_iff.mpr fun h ↦ (hG h).elim]; simp
theorem hasDerivAt_coneAxisFrame (G : GeometryKind) (m : ℕ) (t : ℝ) (i j : Fin (m + 2)) :
    HasDerivAt (fun s ↦ coneAxisFrame G m s i j) (coneAxisFrameDeriv G m t i j) t := by
  by_cases hG : G = .euclidean
  · subst hG; simp only [coneAxisFrameDeriv_euclidean, Matrix.zero_apply]
    exact (hasDerivAt_const t (coneAxisFrame .euclidean m 0 i j)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [coneAxisFrame_def, coneAxisNormal_def])
  simp only [← colVec_apply (coneAxisFrame G m _) j i,
    ← colVec_apply (coneAxisFrameDeriv G m t) j i]
  let π : Ambient (m + 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  refine Fin.cases ?_ (Fin.lastCases ?_ fun k ↦ ?_) j
  · rw [colVec_coneAxisFrameDeriv_zero_of_ne hG]
    exact (π.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_coneAxisNormal hG m t)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp only [colVec_coneAxisFrame_zero]; rfl)
  · simp_rw [Fin.succ_last, colVec_coneAxisFrameDeriv_last_of_ne_euclidean hG]
    exact (π.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_coneAxisCurve_val G m t)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by
        simp only [colVec_coneAxisFrame_last_of_ne_euclidean hG]; rfl)
  · simp [hasDerivAt_const]
theorem hasDerivWithinAt_coneAxisFrame (G : GeometryKind) (m : ℕ) (I : Set ℝ) (t : ℝ)
    (i j : Fin (m + 2)) :
    HasDerivWithinAt (fun s ↦ coneAxisFrame G m s i j) (coneAxisFrameDeriv G m t i j) I t :=
  (hasDerivAt_coneAxisFrame G m t i j).hasDerivWithinAt
theorem continuousOn_coneAxisFrameDeriv (G : GeometryKind) (m : ℕ) (I : Set ℝ) :
    ContinuousOn (coneAxisFrameDeriv G m) I := by
  refine Continuous.continuousOn <| continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  by_cases hG : G = .euclidean
  · subst hG; simp [coneAxisFrameDeriv_euclidean, continuous_const]
  simp only [← colVec_apply (coneAxisFrameDeriv G m _) j i]
  let π : Ambient (m + 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  refine Fin.cases ?_ (Fin.lastCases ?_ fun k ↦ ?_) j
  · simp_rw [colVec_coneAxisFrameDeriv_zero_of_ne hG]
    exact π.continuous.comp ((continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_coneAxisCurve_val G m s).continuousAt).const_smul (-deltaSign G))
  · simp_rw [Fin.succ_last, colVec_coneAxisFrameDeriv_last_of_ne_euclidean hG]
    exact π.continuous.comp (continuous_iff_continuousAt.mpr
      fun s ↦ (hasDerivAt_coneAxisNormal hG m s).continuousAt)
  · simp [continuous_const]
theorem ambientBilin_coneAxisNormal_tangent (G : GeometryKind) (m : ℕ) (t : ℝ) :
    ambientBilin G (m + 1) (coneAxisNormal G m t) (colVec (coneAxisFrame G m t) 0) = 1 ∧
      coneAxisNormal G m t ∈ tangentSpaceAt (coneAxisCurve G m t) :=
  ⟨by rw [colVec_coneAxisFrame_zero, ambientBilin_coneAxisNormal_self],
    coneAxisNormal_mem_tangentSpaceAt G m t⟩
theorem cosSlant_coneAxisFrame_eq_one {G : GeometryKind} (hG : G ≠ .euclidean) (m : ℕ) (t : ℝ) :
    ambientBilin G (m + 1) (colVec (coneAxisFrameDeriv G m t) (Fin.last (m + 1)))
      (colVec (coneAxisFrame G m t) 0) = 1 := by
  rw [colVec_coneAxisFrameDeriv_last_of_ne_euclidean hG, colVec_coneAxisFrame_zero,
    ambientBilin_coneAxisNormal_self]
theorem frameAlpha_coneAxisFrame_eq_zero (G : GeometryKind) (m : ℕ) (t : ℝ) (i : Fin m) :
    frameAlpha G (coneAxisFrame G m t) (coneAxisFrameDeriv G m t) i = 0 := by
  rw [frameAlpha_eq_ambientBilin, colVec_coneAxisFrameDeriv_castSucc_succ, map_zero]; rfl
theorem eucNormalSpeed_coneAxisFrame_eq_one (m : ℕ) (t : ℝ) (x : Fin m → ℝ) :
    eucNormalSpeed (coneAxisNormal .euclidean m t) (coneAxisFrame .euclidean m t)
      (coneAxisFrameDeriv .euclidean m t) x = 1 := by
  rw [eucNormalSpeed_def, ← ambientBilin_euclidean,
    (ambientBilin_coneAxisNormal_tangent .euclidean m t).1,
    Finset.sum_eq_zero fun i _ ↦ by rw [frameAlpha_coneAxisFrame_eq_zero, zero_mul], add_zero]
theorem frameNormalSpeed_coneAxisFrame_eq {G : GeometryKind} (hG : G ≠ .euclidean) {k : ℕ}
    (t : ℝ) (φ : Fin (k + 1) → ℝ) :
    frameNormalSpeed G (coneAxisFrame G (k + 1) t) (coneAxisFrameDeriv G (k + 1) t) φ =
      cosX G (φ 0) := by
  rw [frameNormalSpeed_def,
    Finset.sum_eq_zero fun i _ ↦ by rw [frameAlpha_coneAxisFrame_eq_zero, zero_mul],
    zero_add, cosSlant_coneAxisFrame_eq_one hG, one_mul, stdParam_ne_euclidean_last hG]

/-! ### 2. Leaf Coordinates, Point Involution, and Joint Solid Injectivity -/

private lemma coneAxisFrame_mulVec_eq (G : GeometryKind) (m : ℕ) (t : ℝ) (v : Fin (m + 2) → ℝ) :
    coneAxisFrame G m t *ᵥ v =
      Fin.snoc (Fin.snoc (fun i : Fin m ↦ v i.castSucc.succ)
        (cosX G t * v 0 + (if G = .euclidean then 0 else sinX G t) * v (Fin.last (m + 1))))
        ((if G = .euclidean then 0 else -deltaSign G * sinX G t) * v 0 +
          cosX G t * v (Fin.last (m + 1))) := by
  ext a; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp_rw [← colVec_apply (coneAxisFrame G m t)]
  refine Fin.lastCases ?_ (Fin.lastCases ?_ fun i ↦ ?_) a
  · rw [Finset.sum_eq_zero fun k _ ↦ by simp [(Fin.castSucc_ne_last k.castSucc).symm]]
    by_cases hG : G = .euclidean <;> simp [colVec_coneAxisFrame_last, eucLastBasis_def, hG]
  · rw [Finset.sum_eq_zero fun k _ ↦ by
      simp [(Fin.castSucc_inj.ne.mpr (Fin.castSucc_ne_last k)).symm]]
    by_cases hG : G = .euclidean <;> simp [colVec_coneAxisFrame_last, eucLastBasis_def, hG]
  · rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Fin.castSucc_inj, hki.symm]) (by simp)]
    by_cases hG : G = .euclidean <;> simp [colVec_coneAxisFrame_last, eucLastBasis_def, hG]
theorem val_eucLeafParam_coneAxisFrame (m : ℕ) (t : ℝ) (x : Fin m → ℝ) :
    (eucLeafParam (coneAxisCurve .euclidean m t) (coneAxisFrame .euclidean m t) x).val =
      WithLp.toLp 2 (Fin.snoc (Fin.snoc x t) 1) := by
  rw [val_eucLeafParam_of_isJOrthonormal _ (isJOrthonormal_coneAxisFrame .euclidean m t)
    (colVec_coneAxisFrame_last_euclidean m t), eucLeafAmbientParam_def, coneAxisFrame_mulVec_eq]
  ext i; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun k ↦ ?_) i <;> simp
theorem val_pappusLeafParam_coneAxisFrame {G : GeometryKind} (hG : G ≠ .euclidean) {k : ℕ}
    (t : ℝ) (φ : Fin (k + 1) → ℝ) :
    (pappusLeafParam hG (coneAxisFrame G (k + 1) t) φ).val =
      WithLp.toLp 2 (Fin.snoc (Fin.snoc (fun i : Fin (k + 1) ↦ stdParam G (k + 1) φ i.castSucc)
        (cosX G (φ 0) * sinX G t)) (cosX G (φ 0) * cosX G t)) := by
  rw [val_pappusLeafParam_of_isJOrthonormal hG (isJOrthonormal_coneAxisFrame G (k + 1) t)
    (colVec_coneAxisFrame_last_of_ne_euclidean hG (k + 1) t ▸ (coneAxisCurve G (k + 1) t).property),
    hyperplaneParam_def, coneAxisFrame_mulVec_eq]
  ext i; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun r ↦ ?_) i <;>
    simp [hG, stdParam_ne_euclidean_last hG, mul_comm]
theorem pointInvolution_eucLeafParam_coneAxisFrame (m : ℕ) (t : ℝ) (x : Fin m → ℝ) :
    pointInvolution (coneAxisCurve .euclidean m t)
      (eucLeafParam (coneAxisCurve .euclidean m t) (coneAxisFrame .euclidean m t) x) =
      eucLeafParam (coneAxisCurve .euclidean m t) (coneAxisFrame .euclidean m t) (-x) := by
  apply ModelSpace.ext
  rw [val_pointInvolution_euclidean, val_eucLeafParam_coneAxisFrame, val_eucLeafParam_coneAxisFrame]
  ext i; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun r ↦ ?_) i <;> simp [sinX_euclidean] <;> ring

private lemma ambientBilin_coneAxisCurve_pappusLeafParam {G : GeometryKind} (hG : G ≠ .euclidean)
    {k : ℕ} (t : ℝ) (φ : Fin (k + 1) → ℝ) :
    ambientBilin G (k + 2) (pappusLeafParam hG (coneAxisFrame G (k + 1) t) φ).val
      (coneAxisCurve G (k + 1) t).val = deltaSign G * cosX G (φ 0) := by
  rw [val_pappusLeafParam_coneAxisFrame hG, ambientBilin_apply, Fin.sum_univ_castSucc,
    Finset.sum_eq_zero fun _ _ ↦ by simp, zero_add]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, val_coneAxisCurve_last_castSucc,
    val_coneAxisCurve_last]
  linear_combination deltaSign G * cosX G (φ 0) * cosX_sq_add_deltaSign_mul_sinX_sq hG t -
    cosX G (φ 0) * sinX G t ^ 2 * deltaSign_mul_self G
theorem cosX_dist_coneAxisCurve_pappusLeafParam {G : GeometryKind} (hG : G ≠ .euclidean) {k : ℕ}
    (t : ℝ) (φ : Fin (k + 1) → ℝ) :
    cosX G (dist (coneAxisCurve G (k + 1) t)
      (pappusLeafParam hG (coneAxisFrame G (k + 1) t) φ)) = cosX G (φ 0) := by
  rw [ModelSpace.cosX_dist_of_ne_euclidean hG, ambientBilin_comm,
    ambientBilin_coneAxisCurve_pappusLeafParam hG, ← mul_assoc, deltaSign_mul_self, one_mul]
theorem dist_coneAxisCurve_pappusLeafParam {G : GeometryKind} (hG : G ≠ .euclidean) {k : ℕ}
    (t : ℝ) {φ : Fin (k + 1) → ℝ}
    (hφ : (G = .spherical ∧ φ 0 ∈ Icc 0 Real.pi) ∨ (G = .hyperbolic ∧ 0 ≤ φ 0)) :
    dist (coneAxisCurve G (k + 1) t) (pappusLeafParam hG (coneAxisFrame G (k + 1) t) φ) = φ 0 := by
  have hcos := cosX_dist_coneAxisCurve_pappusLeafParam hG t φ
  rcases hφ with ⟨rfl, hI⟩ | ⟨rfl, h0⟩
  · exact Real.injOn_cos (ModelSpace.dist_spherical_mem_Icc _ _) hI (by simpa using hcos)
  · simp only [cosX_hyperbolic] at hcos
    rw [← Real.arcosh_cosh dist_nonneg, hcos, Real.arcosh_cosh h0]
private lemma val_pointInvolution_ne {G : GeometryKind} (hG : G ≠ .euclidean) {n : ℕ}
    (c q : ModelSpace G n) : (pointInvolution c q).val =
      (2 * deltaSign G * ambientBilin G n q.val c.val) • c.val - q.val := by
  cases G; exacts [(hG rfl).elim, by simp [val_pointInvolution_spherical],
    by simp [val_pointInvolution_hyperbolic]]
theorem pointInvolution_pappusLeafParam_coneAxisFrame {G : GeometryKind} (hG : G ≠ .euclidean)
    {k : ℕ} (t : ℝ) (φ : Fin (k + 1) → ℝ) :
    (pointInvolution (coneAxisCurve G (k + 1) t)
      (pappusLeafParam hG (coneAxisFrame G (k + 1) t) φ)).val =
      WithLp.toLp 2 (Fin.snoc (Fin.snoc (fun i : Fin (k + 1) ↦ -stdParam G (k + 1) φ i.castSucc)
        (cosX G (φ 0) * sinX G t)) (cosX G (φ 0) * cosX G t)) := by
  rw [val_pointInvolution_ne hG, ambientBilin_coneAxisCurve_pappusLeafParam hG,
    val_pappusLeafParam_coneAxisFrame hG, ← mul_assoc, mul_assoc 2, deltaSign_mul_self, mul_one]
  ext i; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun r ↦ ?_) i <;> simp <;> ring
theorem pointInvolution_pappusLeafParam_coneAxisFrame_of_basePoint {G : GeometryKind}
    (hG : G ≠ .euclidean) {k : ℕ} (t : ℝ) {φ φ' : Fin (k + 1) → ℝ}
    (hpt : stdParamModel G (k + 1) φ' =
      pointInvolution (ModelSpace.basePoint G (k + 1)) (stdParamModel G (k + 1) φ)) :
    pappusLeafParam hG (coneAxisFrame G (k + 1) t) φ' =
      pointInvolution (coneAxisCurve G (k + 1) t)
        (pappusLeafParam hG (coneAxisFrame G (k + 1) t) φ) := by
  have hval := congrArg ModelSpace.val hpt
  have hbilin : ambientBilin G (k + 1) (stdParam G (k + 1) φ)
      (ModelSpace.basePoint G (k + 1)).val = deltaSign G * cosX G (φ 0) := by
    rw [ambientBilin_apply]; simp [Fin.castSucc_ne_last, stdParam_ne_euclidean_last hG]
  rw [val_pointInvolution_ne hG, val_stdParamModel, val_stdParamModel, hbilin, ← mul_assoc,
    mul_assoc 2, deltaSign_mul_self, mul_one] at hval
  have hc (j) := congrArg (fun v : Ambient (k + 1) ↦ v j) hval
  have hcos : cosX G (φ' 0) = cosX G (φ 0) := by
    have hl := hc (Fin.last (k + 1))
    simp [stdParam_ne_euclidean_last hG, ModelSpace.val_basePoint] at hl; linarith
  apply ModelSpace.ext
  rw [val_pappusLeafParam_coneAxisFrame hG, pointInvolution_pappusLeafParam_coneAxisFrame hG, hcos]
  simp_rw [fun i : Fin (k + 1) ↦ by simpa [Fin.castSucc_ne_last i] using hc i.castSucc]

theorem injOn_eucPappusSolidParam_coneAxisFrame (m : ℕ) (a b : ℝ) (S : ℝ → Set (Fin m → ℝ)) :
    InjOn (eucPappusSolidParam (coneAxisCurve .euclidean m) (coneAxisFrame .euclidean m))
      {u : Fin (m + 1) → ℝ | u 0 ∈ Ioo a b ∧ (fun i ↦ u i.succ) ∈ S (u 0)} := by
  intro u₁ _ u₂ _ heq; have hv := congrArg ModelSpace.val heq
  rw [eucPappusSolidParam_def, eucPappusSolidParam_def,
    val_eucLeafParam_coneAxisFrame, val_eucLeafParam_coneAxisFrame] at hv
  have hc (j) := congrArg (fun v : Ambient (m + 1) ↦ v j) hv
  ext j; refine Fin.cases (by simpa using hc (Fin.last m).castSucc)
    (fun i ↦ by simpa using hc i.castSucc.castSucc) j
theorem injOn_pappusSolidParam_coneAxisFrame {G : GeometryKind} (hG : G ≠ .euclidean) {k : ℕ}
    {a b : ℝ} {S : ℝ → Set (Fin (k + 1) → ℝ)} (hdom : G = .spherical → Ioo a b ⊆ Icc 0 Real.pi)
    (hcos : ∀ t ∈ Ioo a b, ∀ φ ∈ S t, 0 < cosX G (φ 0))
    (hinj : ∀ t ∈ Ioo a b, InjOn (stdParamModel G (k + 1)) (S t)) :
    InjOn (pappusSolidParam hG (coneAxisFrame G (k + 1)))
      {u : Fin (k + 2) → ℝ | u 0 ∈ Ioo a b ∧ (fun i ↦ u i.succ) ∈ S (u 0)} := by
  intro u₁ hu₁ u₂ hu₂ heq
  have hc₁ := hcos _ hu₁.1 _ hu₁.2; have hc₂ := hcos _ hu₂.1 _ hu₂.2
  simp only [Fin.succ_zero_eq_one] at hc₁ hc₂
  have hv := congrArg ModelSpace.val heq
  rw [pappusSolidParam_def, pappusSolidParam_def,
    val_pappusLeafParam_coneAxisFrame hG, val_pappusLeafParam_coneAxisFrame hG] at hv
  have hc (j) := congrArg (fun v : Ambient (k + 2) ↦ v j) hv
  have hsin : cosX G (u₁ 1) * sinX G (u₁ 0) = cosX G (u₂ 1) * sinX G (u₂ 0) := by
    simpa using hc (Fin.last (k + 1)).castSucc
  have hcos_eq : cosX G (u₁ 1) * cosX G (u₁ 0) = cosX G (u₂ 1) * cosX G (u₂ 0) := by
    simpa using hc (Fin.last (k + 2))
  have hc_eq : cosX G (u₁ 1) = cosX G (u₂ 1) := (sq_eq_sq₀ hc₁.le hc₂.le).mp <| by
    have hmul := congrArg₂ (fun a b ↦ a ^ 2 + deltaSign G * b ^ 2) hcos_eq hsin
    linear_combination hmul - cosX G (u₁ 1) ^ 2 * cosX_sq_add_deltaSign_mul_sinX_sq hG (u₁ 0) +
      cosX G (u₂ 1) ^ 2 * cosX_sq_add_deltaSign_mul_sinX_sq hG (u₂ 0)
  have ht_eq : u₁ 0 = u₂ 0 := by
    cases G; exacts [(hG rfl).elim, by
      rw [hc_eq] at hcos_eq; exact Real.injOn_cos (hdom rfl hu₁.1) (hdom rfl hu₂.1)
        (by simpa [cosX_spherical] using mul_left_cancel₀ hc₂.ne' hcos_eq), by
      rw [hc_eq] at hsin; exact Real.sinh_injective
        (by simpa [sinX_hyperbolic] using mul_left_cancel₀ hc₂.ne' hsin)]
  have hφ_eq : (fun i : Fin (k + 1) ↦ u₁ i.succ) = fun i ↦ u₂ i.succ := by
    refine hinj (u₁ 0) hu₁.1 hu₁.2 (ht_eq ▸ hu₂.2) (ModelSpace.ext ?_); ext i
    exact Fin.lastCases (by simpa [val_stdParamModel, stdParam_ne_euclidean_last hG] using hc_eq)
      (fun r ↦ by simpa [val_stdParamModel] using hc r.castSucc.castSucc) i
  ext j; exact Fin.cases ht_eq (fun i ↦ congrFun hφ_eq i) j

/-! ### 3. Measurable-Graph Null Sets and Right-Cone Triangle Laws -/

private lemma volume_graph_coord_eq_zero {n : ℕ} (j : Fin (n + 1)) {h : (Fin n → ℝ) → ℝ}
    (hh : Measurable h) :
    volume {u : Fin (n + 1) → ℝ | u j = h (fun i ↦ u (j.succAbove i))} = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j
  have hmp := MeasurePreserving.symm e (volume_preserving_piFinSuccAbove _ j)
  have hpre : e.symm ⁻¹' {u : Fin (n + 1) → ℝ | u j = h (fun i ↦ u (j.succAbove i))} =
      {p : ℝ × (Fin n → ℝ) | p.1 = h p.2} := by
    ext ⟨x, y⟩; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hmeas : MeasurableSet {p : ℝ × (Fin n → ℝ) | p.1 = h p.2} :=
    measurableSet_eq_fun measurable_fst (hh.comp measurable_snd)
  rw [← hmp.measure_preimage_equiv, hpre, Measure.volume_eq_prod, Measure.prod_apply_symm hmeas]
  simp [show ∀ y : Fin n → ℝ, {x : ℝ | x = h y} = {h y} from fun _ ↦ rfl]
theorem volume_coord_eq_zero {k : ℕ} (j : Fin k) (c : ℝ) :
    volume {u : Fin k → ℝ | u j = c} = 0 := match k with
  | 0 => Fin.elim0 j
  | _ + 1 => volume_graph_coord_eq_zero j (measurable_const (a := c))
theorem volume_graph_coord_one_eq_zero {m : ℕ} {f : ℝ → ℝ} (hf : Measurable f) :
    volume {u : Fin (m + 2) → ℝ | u 1 = f (u 0)} = 0 :=
  volume_graph_coord_eq_zero (1 : Fin (m + 2)) (hf.comp (measurable_pi_apply 0))
theorem volume_graph_coord_one_two_eq_zero {m : ℕ} {g : ℝ → ℝ → ℝ}
    (hg : Measurable (uncurry g)) : volume {u : Fin (m + 3) → ℝ | u 1 = g (u 0) (u 2)} = 0 :=
  volume_graph_coord_eq_zero (1 : Fin (m + 3))
    (hg.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)))

/-- Half-apex angle $\varphi \in (0, \pi/2)$ of a right cone with base radius $r$ and height $h$
satisfying $\cot \varphi = \cot_X r \cdot \sin_X h$. -/
def coneApexAngle (G : GeometryKind) (r h : ℝ) : ℝ := match G with
  | .euclidean => Real.arctan (r / h) | .spherical => Real.arctan (Real.tan r / Real.sin h)
  | .hyperbolic => Real.arctan (Real.tanh r / Real.sinh h)
theorem coneApexAngle_def (G : GeometryKind) (r h : ℝ) : coneApexAngle G r h = match G with
    | .euclidean => Real.arctan (r / h) | .spherical => Real.arctan (Real.tan r / Real.sin h)
    | .hyperbolic => Real.arctan (Real.tanh r / Real.sinh h) := by rfl
@[simp, grind =] theorem coneApexAngle_euclidean (r h : ℝ) :
    coneApexAngle .euclidean r h = Real.arctan (r / h) := by rfl
@[simp, grind =] theorem coneApexAngle_spherical (r h : ℝ) :
    coneApexAngle .spherical r h = Real.arctan (Real.tan r / Real.sin h) := by rfl
@[simp, grind =] theorem coneApexAngle_hyperbolic (r h : ℝ) :
    coneApexAngle .hyperbolic r h = Real.arctan (Real.tanh r / Real.sinh h) := by rfl

/-- Slice radius $\alpha(t)$ at height $t$ of a right cone of base radius $r$ and height $h$,
satisfying $\tan_X \alpha(t) = (\tan_X r / \sin_X h) \sin_X t$. -/
def coneSliceRadius (G : GeometryKind) (r h t : ℝ) : ℝ := match G with
  | .euclidean => r / h * t | .spherical => Real.arctan (Real.tan r / Real.sin h * Real.sin t)
  | .hyperbolic => Real.artanh (Real.tanh r / Real.sinh h * Real.sinh t)
theorem coneSliceRadius_def (G : GeometryKind) (r h t : ℝ) : coneSliceRadius G r h t = match G with
    | .euclidean => r / h * t | .spherical => Real.arctan (Real.tan r / Real.sin h * Real.sin t)
    | .hyperbolic => Real.artanh (Real.tanh r / Real.sinh h * Real.sinh t) := by rfl
@[simp, grind =] theorem coneSliceRadius_euclidean (r h t : ℝ) :
    coneSliceRadius .euclidean r h t = r / h * t := by rfl
@[simp, grind =] theorem coneSliceRadius_spherical (r h t : ℝ) :
    coneSliceRadius .spherical r h t = Real.arctan (Real.tan r / Real.sin h * Real.sin t) := by rfl
@[simp, grind =] theorem coneSliceRadius_hyperbolic (r h t : ℝ) :
    coneSliceRadius .hyperbolic r h t =
      Real.artanh (Real.tanh r / Real.sinh h * Real.sinh t) := by rfl
@[simp, grind =] theorem coneSliceRadius_zero (G : GeometryKind) (r h : ℝ) :
    coneSliceRadius G r h 0 = 0 := by cases G <;> simp
theorem coneSliceRadius_self {G : GeometryKind} {r h : ℝ}
    (hr : G = .spherical → r ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hh : G = .spherical → h ∈ Ioo 0 Real.pi) (hh0 : h ≠ 0) : coneSliceRadius G r h h = r := by
  cases G; exacts [by simp [div_mul_cancel₀ _ hh0], by
      rw [coneSliceRadius_spherical,
        div_mul_cancel₀ _ (Real.sin_pos_of_pos_of_lt_pi (hh rfl).1 (hh rfl).2).ne']
      exact Real.arctan_tan (hr rfl).1 (hr rfl).2, by
      rw [coneSliceRadius_hyperbolic, div_mul_cancel₀ _ (Real.sinh_eq_zero.not.mpr hh0)]
      exact Real.artanh_tanh r]

private lemma tanh_nonneg_of {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr hx) (Real.cosh_pos x).le
private lemma hyperbolic_ratio_mem_Ico {r h t : ℝ} (hr : 0 ≤ r) (hh : 0 < h) (ht0 : 0 ≤ t)
    (hth : t ≤ h) : Real.tanh r / Real.sinh h * Real.sinh t ∈ Ico 0 1 := by
  have hsh := Real.sinh_pos_iff.mpr hh; have htr := tanh_nonneg_of hr
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact ⟨mul_nonneg htr (div_nonneg (Real.sinh_nonneg_iff.mpr ht0) hsh.le),
    (mul_le_of_le_one_right htr ((div_le_one hsh).mpr (Real.sinh_le_sinh.mpr hth))).trans_lt
      (Real.tanh_lt_one r)⟩
theorem continuousOn_coneSliceRadius {G : GeometryKind} {r h : ℝ} (hr : 0 ≤ r) (hh : 0 < h) :
    ContinuousOn (coneSliceRadius G r h) (Icc 0 h) := by
  cases G; exacts [(continuous_const.mul continuous_id).continuousOn,
    (Real.continuous_arctan.comp (continuous_const.mul Real.continuous_sin)).continuousOn,
    Real.continuousOn_artanh.comp (continuous_const.mul Real.continuous_sinh).continuousOn
      fun t ht ↦ let hI := hyperbolic_ratio_mem_Ico hr hh ht.1 ht.2; ⟨by linarith [hI.1], hI.2⟩]
theorem coneSliceRadius_pos_of_pos {G : GeometryKind} {r h t : ℝ} (hr : 0 < r)
    (hr_lt : G = .spherical → r < Real.pi / 2) (hh : 0 < h)
    (hh_lt : G = .spherical → h < Real.pi) (ht0 : 0 < t) (hth : t ≤ h) :
    0 < coneSliceRadius G r h t := by
  cases G; exacts [mul_pos (div_pos hr hh) ht0,
    Real.arctan_pos.mpr <| mul_pos (div_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hr
      (hr_lt rfl)) (Real.sin_pos_of_pos_of_lt_pi hh (hh_lt rfl)))
      (Real.sin_pos_of_pos_of_lt_pi ht0 (hth.trans_lt (hh_lt rfl))), by
    have htr : 0 < Real.tanh r := by rw [Real.tanh_eq_sinh_div_cosh]; positivity
    exact Real.artanh_pos ⟨mul_pos (div_pos htr (Real.sinh_pos_iff.mpr hh))
      (Real.sinh_pos_iff.mpr ht0), (hyperbolic_ratio_mem_Ico hr.le hh ht0.le hth).2⟩]
theorem coneSliceRadius_nonneg {G : GeometryKind} {r h t : ℝ} (hr : 0 ≤ r)
    (hr_lt : G = .spherical → r < Real.pi / 2) (hh : 0 < h)
    (hh_lt : G = .spherical → h < Real.pi) (ht0 : 0 ≤ t) (hth : t ≤ h) :
    0 ≤ coneSliceRadius G r h t := by
  rcases eq_or_lt_of_le hr with rfl | hr0; · cases G <;> simp [coneSliceRadius_def]
  rcases eq_or_lt_of_le ht0 with rfl | ht; · simp
  exact (coneSliceRadius_pos_of_pos hr0 hr_lt hh hh_lt ht hth).le
theorem coneSliceRadius_le {G : GeometryKind} {r h t : ℝ} (hr : 0 ≤ r)
    (hr_lt : G = .spherical → r < Real.pi / 2) (hh : 0 < h)
    (hh_le : G = .spherical → h ≤ Real.pi / 2) (ht0 : 0 ≤ t) (hth : t ≤ h) :
    coneSliceRadius G r h t ≤ r := by
  cases G
  · rw [coneSliceRadius_euclidean, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_of_le_one_right hr ((div_le_one hh).mpr hth)
  · have hpi := Real.pi_pos
    refine (Real.arctan_mono ?_).trans_eq (Real.arctan_tan (by linarith [hr_lt rfl]) (hr_lt rfl))
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_of_le_one_right (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hr (hr_lt rfl).le)
      ((div_le_one (Real.sin_pos_of_pos_of_lt_pi hh (by linarith [hh_le rfl]))).mpr
        (Real.strictMonoOn_sin.monotoneOn ⟨by linarith, hth.trans (hh_le rfl)⟩
          ⟨by linarith, hh_le rfl⟩ hth))
  · have hI := hyperbolic_ratio_mem_Ico hr hh ht0 hth
    refine (Real.artanh_le_artanh (by linarith [(abs_lt.mp (Real.abs_tanh_lt_one r)).1, hI.1])
      (abs_lt.mp (Real.abs_tanh_lt_one r)).2 ?_).trans_eq (Real.artanh_tanh r)
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_of_le_one_right (tanh_nonneg_of hr)
      ((div_le_one (Real.sinh_pos_iff.mpr hh)).mpr (Real.sinh_le_sinh.mpr hth))
theorem sin_sq_coneSliceRadius_spherical {r h t : ℝ} (hr0 : 0 < r) (hr_lt : r < Real.pi / 2)
    (hh0 : 0 < h) (hh_lt : h < Real.pi) : Real.sin (coneSliceRadius .spherical r h t) ^ 2 =
      Real.sin t ^ 2 / (Real.sin t ^ 2 + ((Real.tan r)⁻¹ * Real.sin h) ^ 2) := by
  have htan := (Real.tan_pos_of_pos_of_lt_pi_div_two hr0 hr_lt).ne'
  have hsin := (Real.sin_pos_of_pos_of_lt_pi hh0 hh_lt).ne'
  have hden : Real.sin t ^ 2 + ((Real.tan r)⁻¹ * Real.sin h) ^ 2 ≠ 0 := by positivity
  rw [coneSliceRadius_spherical, Real.sin_arctan, div_pow, Real.sq_sqrt (by positivity)]
  field_simp [htan, hsin, hden]; ring
theorem sinh_sq_coneSliceRadius_hyperbolic {r h t : ℝ} (hr0 : 0 < r) (hh0 : 0 < h)
    (ht0 : 0 ≤ t) (hth : t ≤ h) : Real.sinh (coneSliceRadius .hyperbolic r h t) ^ 2 =
      Real.sinh t ^ 2 / (((Real.tanh r)⁻¹ * Real.sinh h) ^ 2 - Real.sinh t ^ 2) := by
  have htanh : Real.tanh r ≠ 0 := by rw [Real.tanh_eq_sinh_div_cosh]; positivity
  have hsh := (Real.sinh_pos_iff.mpr hh0).ne'
  have hI := hyperbolic_ratio_mem_Ico hr0.le hh0 ht0 hth
  have h1u : 0 < 1 - (Real.tanh r / Real.sinh h * Real.sinh t) ^ 2 := by nlinarith [hI.1, hI.2]
  have hden : ((Real.tanh r)⁻¹ * Real.sinh h) ^ 2 - Real.sinh t ^ 2 ≠ 0 := fun h0 ↦ by
    rw [mul_pow, inv_pow] at h0; field_simp [htanh] at h0
    have : (Real.tanh r / Real.sinh h * Real.sinh t) ^ 2 = 1 := by field_simp [htanh, hsh]; linarith
    linarith
  rw [coneSliceRadius_hyperbolic, Real.sinh_artanh ⟨by linarith [hI.1], hI.2⟩, div_pow,
    Real.sq_sqrt h1u.le]; field_simp [htanh, hsh, hden]

private lemma geodesicTangentVec_coneAxisCurve_zero {G : GeometryKind} (hG : G ≠ .euclidean)
    (m : ℕ) {t : ℝ} (ht : (G = .spherical ∧ t ∈ Icc 0 Real.pi) ∨ (G = .hyperbolic ∧ 0 ≤ t)) :
    geodesicTangentVec (coneAxisCurve G m t) (coneAxisCurve G m 0) =
      (-sinX G t) • coneAxisNormal G m t := by
  have hd : dist (coneAxisCurve G m t) (coneAxisCurve G m 0) = t := by
    rw [dist_comm, coneAxisCurve_zero]
    exact dist_basePoint_coneAxisCurve m (ht.imp id fun ⟨h, h0⟩ ↦ ⟨h ▸ by decide, h0⟩)
  rw [geodesicTangentVec_def, hd, coneAxisCurve_zero]
  have hsq := cosX_sq_add_deltaSign_mul_sinX_sq hG t
  ext i; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun k ↦ ?_) i <;>
    simp [ModelSpace.val_basePoint, ite_eq_right_iff.mpr fun h ↦ (hG h).elim]
  · linear_combination -hsq
  · ring
theorem isRightAngleAt_coneAxisCurve_leafPoint {G : GeometryKind} (hG : G ≠ .euclidean) (m : ℕ)
    {t : ℝ} (ht : (G = .spherical ∧ t ∈ Icc 0 Real.pi) ∨ (G = .hyperbolic ∧ 0 ≤ t))
    (φ : Fin m → ℝ) : IsRightAngleAt (coneAxisCurve G m 0) (coneAxisCurve G m t)
      (pappusLeafParam hG (coneAxisFrame G m t) φ) := by
  have hmem := colVec_coneAxisFrame_last_of_ne_euclidean hG m t ▸ (coneAxisCurve G m t).property
  have horth_c := ambientBilin_coneAxisNormal_val_of_ne hG m t
  have horth_b : ambientBilin G (m + 1) (coneAxisNormal G m t)
      (pappusLeafParam hG (coneAxisFrame G m t) φ).val = 0 := by
    rw [val_pappusLeafParam_of_isJOrthonormal hG (isJOrthonormal_coneAxisFrame G m t) hmem,
      ambientBilin_comm, ← colVec_coneAxisFrame_zero G m t]
    exact (hyperplaneParam_mem_modelSet hG (isJOrthonormal_coneAxisFrame G m t) hmem φ).2
  rw [isRightAngleAt_def, geodesicTangentVec_coneAxisCurve_zero hG m ht, geodesicTangentVec_def]
  simp only [map_smul, map_sub, LinearMap.smul_apply, smul_eq_mul, horth_c, horth_b, mul_zero,
    sub_zero]
private lemma eq_coneApexAngle_of_tan_inv {φ α₀ : ℝ} (hφ : φ ∈ Ioo 0 (Real.pi / 2))
    (hα₀ : α₀ ∈ Ioo 0 (Real.pi / 2)) (htan : (Real.tan φ)⁻¹ = (Real.tan α₀)⁻¹) : φ = α₀ :=
  Real.strictMonoOn_tan.injOn ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
    ⟨by linarith [hα₀.1, Real.pi_pos], hα₀.2⟩ (by rw [← inv_inv (Real.tan φ), htan, inv_inv])
private lemma cone_slice_facts {G : GeometryKind} (hG : G ≠ .euclidean) {k : ℕ} {t₀ α₀ φ : ℝ}
    (ht0 : 0 < t₀) (ht_lt : G = .spherical → t₀ < Real.pi / 2) (hα0 : 0 < α₀)
    (hα_lt : G = .spherical → α₀ < Real.pi / 2) (hφ : φ ∈ Ioo 0 (Real.pi / 2))
    (hcot : (Real.tan φ)⁻¹ = if G = .spherical then (Real.tan α₀)⁻¹ * Real.sin t₀
      else (Real.tanh α₀)⁻¹ * Real.sinh t₀) (ψ : Fin k → ℝ) :
    let A := coneAxisCurve G (k + 1) 0; let C := coneAxisCurve G (k + 1) t₀
    let B := pappusLeafParam hG (coneAxisFrame G (k + 1) t₀) (Fin.cons α₀ ψ)
    IsRightAngleAt A C B ∧ dist B C = α₀ ∧ dist A C = t₀ ∧ geodesicAngle B A C = φ := by
  have hpi := Real.pi_pos
  have ht_dom : (G = .spherical ∧ t₀ ∈ Icc 0 Real.pi) ∨ (G = .hyperbolic ∧ 0 ≤ t₀) := by
    cases G; exacts [(hG rfl).elim, Or.inl ⟨rfl, ht0.le, by linarith [ht_lt rfl]⟩,
      Or.inr ⟨rfl, ht0.le⟩]
  have hα_dom : (G = .spherical ∧ α₀ ∈ Icc 0 Real.pi) ∨ (G = .hyperbolic ∧ 0 ≤ α₀) := by
    cases G; exacts [(hG rfl).elim, Or.inl ⟨rfl, hα0.le, by linarith [hα_lt rfl]⟩,
      Or.inr ⟨rfl, hα0.le⟩]
  have hC := isRightAngleAt_coneAxisCurve_leafPoint hG (k + 1) ht_dom (Fin.cons α₀ ψ)
  have hdBC : dist (pappusLeafParam hG (coneAxisFrame G (k + 1) t₀) (Fin.cons α₀ ψ))
      (coneAxisCurve G (k + 1) t₀) = α₀ :=
    (dist_comm _ _).trans <| dist_coneAxisCurve_pappusLeafParam hG t₀ (by simpa using hα_dom)
  have hdAC : dist (coneAxisCurve G (k + 1) 0) (coneAxisCurve G (k + 1) t₀) = t₀ := by
    rw [coneAxisCurve_zero]; exact dist_basePoint_coneAxisCurve (k + 1) (ht_dom.imp id
      fun ⟨h, h0⟩ ↦ ⟨h ▸ by decide, h0⟩)
  refine ⟨hC, hdBC, hdAC, ?_⟩
  cases G; exacts [(hG rfl).elim, by
      have htri := spherical_right_triangle_laws hC (by rw [hdBC]; exact hα0)
        (by rw [hdBC]; exact hα_lt rfl) (by rw [hdAC]; exact ht0) (by rw [hdAC]; exact ht_lt rfl)
      exact eq_coneApexAngle_of_tan_inv htri.2.1 hφ
        (by rw [htri.2.2.2.2.2, hdBC, hdAC, hcot]; simp), by
      have htri := hyperbolic_right_triangle_laws hC (by rwa [hdBC]) (by rwa [hdAC])
      exact eq_coneApexAngle_of_tan_inv htri.2.1 hφ
        (by rw [htri.2.2.2.2.2, hdBC, hdAC, hcot]; simp)]

/-- Geodesic right-triangle slice laws for a spherical right cone of base
radius $r \in (0, \pi/2)$ and height $h \in (0, \pi/2)$, proved from
`spherical_right_triangle_laws`. -/
theorem right_cone_triangle_laws_spherical {k : ℕ} {r h t : ℝ} (hr0 : 0 < r)
    (hr_lt : r < Real.pi / 2) (hh0 : 0 < h) (hh_lt : h < Real.pi / 2) (ht0 : 0 < t) (hth : t ≤ h)
    (ψ : Fin k → ℝ) :
    let A := coneAxisCurve .spherical (k + 1) 0; let C := coneAxisCurve .spherical (k + 1) t
    let B := pappusLeafParam (G := .spherical) (by decide)
      (coneAxisFrame .spherical (k + 1) t) (Fin.cons (coneSliceRadius .spherical r h t) ψ)
    let C_h := coneAxisCurve .spherical (k + 1) h
    let B_h := pappusLeafParam (G := .spherical) (by decide)
      (coneAxisFrame .spherical (k + 1) h) (Fin.cons r ψ)
    let α := coneSliceRadius .spherical r h t; let φ := coneApexAngle .spherical r h
    IsRightAngleAt A C B ∧ IsRightAngleAt A C_h B_h ∧ dist B C = α ∧ dist A C = t ∧
    dist B_h C_h = r ∧ dist A C_h = h ∧ (0 < φ ∧ φ < Real.pi / 2) ∧ geodesicAngle B A C = φ ∧
    geodesicAngle B_h A C_h = φ ∧ (Real.tan φ)⁻¹ = (Real.tan r)⁻¹ * Real.sin h ∧
    (Real.tan φ)⁻¹ = (Real.tan α)⁻¹ * Real.sin t := by
  dsimp only; have hpi := Real.pi_pos
  have hα0 := coneSliceRadius_pos_of_pos (G := .spherical) hr0 (fun _ ↦ hr_lt) hh0
    (fun _ ↦ by linarith) ht0 hth
  have hα_lt := (coneSliceRadius_le (G := .spherical) hr0.le (fun _ ↦ hr_lt) hh0
    (fun _ ↦ hh_lt.le) ht0.le hth).trans_lt hr_lt
  have hφ : coneApexAngle .spherical r h ∈ Ioo 0 (Real.pi / 2) :=
    ⟨Real.arctan_pos.mpr (div_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hr0 hr_lt)
      (Real.sin_pos_of_pos_of_lt_pi hh0 (by linarith))), Real.arctan_lt_pi_div_two _⟩
  have hcot_r : (Real.tan (coneApexAngle .spherical r h))⁻¹ = (Real.tan r)⁻¹ * Real.sin h := by
    rw [coneApexAngle_spherical, Real.tan_arctan, inv_div, div_eq_mul_inv, mul_comm]
  have hcot_α : (Real.tan (coneApexAngle .spherical r h))⁻¹ =
      (Real.tan (coneSliceRadius .spherical r h t))⁻¹ * Real.sin t := by
    rw [hcot_r, coneSliceRadius_spherical, Real.tan_arctan, mul_inv, inv_div, mul_assoc,
      div_eq_mul_inv, inv_mul_cancel₀ (Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith)).ne',
      mul_one, mul_comm]
  have ht_f := cone_slice_facts (G := .spherical) (by decide) ht0
    (fun _ ↦ hth.trans_lt hh_lt) hα0 (fun _ ↦ hα_lt) hφ (by simpa using hcot_α) ψ
  have hh_f := cone_slice_facts (G := .spherical) (by decide) hh0 (fun _ ↦ hh_lt) hr0
    (fun _ ↦ hr_lt) hφ (by simpa using hcot_r) ψ
  exact ⟨ht_f.1, hh_f.1, ht_f.2.1, ht_f.2.2.1, hh_f.2.1, hh_f.2.2.1, hφ, ht_f.2.2.2,
    hh_f.2.2.2, hcot_r, hcot_α⟩

/-- Geodesic right-triangle slice laws for a hyperbolic right cone of base
radius $r > 0$ and height $h > 0$, proved from `hyperbolic_right_triangle_laws`. -/
theorem right_cone_triangle_laws_hyperbolic {k : ℕ} {r h t : ℝ} (hr0 : 0 < r) (hh0 : 0 < h)
    (ht0 : 0 < t) (hth : t ≤ h) (ψ : Fin k → ℝ) :
    let A := coneAxisCurve .hyperbolic (k + 1) 0; let C := coneAxisCurve .hyperbolic (k + 1) t
    let B := pappusLeafParam (G := .hyperbolic) (by decide)
      (coneAxisFrame .hyperbolic (k + 1) t) (Fin.cons (coneSliceRadius .hyperbolic r h t) ψ)
    let C_h := coneAxisCurve .hyperbolic (k + 1) h
    let B_h := pappusLeafParam (G := .hyperbolic) (by decide)
      (coneAxisFrame .hyperbolic (k + 1) h) (Fin.cons r ψ)
    let α := coneSliceRadius .hyperbolic r h t; let φ := coneApexAngle .hyperbolic r h
    IsRightAngleAt A C B ∧ IsRightAngleAt A C_h B_h ∧ dist B C = α ∧ dist A C = t ∧
    dist B_h C_h = r ∧ dist A C_h = h ∧ (0 < φ ∧ φ < Real.pi / 2) ∧ geodesicAngle B A C = φ ∧
    geodesicAngle B_h A C_h = φ ∧ (Real.tan φ)⁻¹ = (Real.tanh r)⁻¹ * Real.sinh h ∧
    (Real.tan φ)⁻¹ = (Real.tanh α)⁻¹ * Real.sinh t := by
  dsimp only
  have hα0 := coneSliceRadius_pos_of_pos (G := .hyperbolic) hr0 (fun hc ↦ by cases hc) hh0
    (fun hc ↦ by cases hc) ht0 hth
  have htr : 0 < Real.tanh r := by rw [Real.tanh_eq_sinh_div_cosh]; positivity
  have hφ : coneApexAngle .hyperbolic r h ∈ Ioo 0 (Real.pi / 2) :=
    ⟨Real.arctan_pos.mpr (div_pos htr (Real.sinh_pos_iff.mpr hh0)), Real.arctan_lt_pi_div_two _⟩
  have hcot_r : (Real.tan (coneApexAngle .hyperbolic r h))⁻¹ = (Real.tanh r)⁻¹ * Real.sinh h := by
    rw [coneApexAngle_hyperbolic, Real.tan_arctan, inv_div, div_eq_mul_inv, mul_comm]
  have hcot_α : (Real.tan (coneApexAngle .hyperbolic r h))⁻¹ =
      (Real.tanh (coneSliceRadius .hyperbolic r h t))⁻¹ * Real.sinh t := by
    have hI := hyperbolic_ratio_mem_Ico hr0.le hh0 ht0.le hth
    rw [hcot_r, coneSliceRadius_hyperbolic, Real.tanh_artanh ⟨by linarith [hI.1], hI.2⟩,
      mul_inv, inv_div, mul_assoc, div_eq_mul_inv, inv_mul_cancel₀ (Real.sinh_pos_iff.mpr ht0).ne',
      mul_one, mul_comm]
  have ht_f := cone_slice_facts (G := .hyperbolic) (by decide) ht0 (fun hc ↦ by cases hc)
    hα0 (fun hc ↦ by cases hc) hφ (by simpa using hcot_α) ψ
  have hh_f := cone_slice_facts (G := .hyperbolic) (by decide) hh0 (fun hc ↦ by cases hc)
    hr0 (fun hc ↦ by cases hc) hφ (by simpa using hcot_r) ψ
  exact ⟨ht_f.1, hh_f.1, ht_f.2.1, ht_f.2.2.1, hh_f.2.1, hh_f.2.2.1, hφ, ht_f.2.2.2,
    hh_f.2.2.2, hcot_r, hcot_α⟩

end Papers.arxiv_2412_03080
