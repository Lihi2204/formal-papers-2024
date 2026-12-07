module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahar Mendelson, Grigoris Paouris, Roman
   Vershynin, "Can we spot a fake?", arXiv:2410.18880 (v2), https://arxiv.org/abs/2410.18880.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2410_18880.Defs

import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Sign-Flipping Symmetry and Undetectability Lower Bound (`arXiv:2410.18880v2`)

This module formalizes Section 3 and Part 2 of the main theorem of Mendelson, Paouris, and
Vershynin, *Can we spot a fake?* (`arXiv:2410.18880v2`):

- Support decomposition of highly symmetric sets (`supportFamily`, `supportMinNorm`) and
  exact representations of the scaled width and inradius.
- `sign_flipping_same_law`: invariance of the law of a coordinatewise symmetric independent
  random vector under coordinate sign flips measurable with respect to coordinate magnitudes.
- `undetectable_lower`: non-asymptotic lower bound
  $\gamma_n(A - rT) \ge \gamma_n(A) - \exp(-u^2/8)$ for highly symmetric sets $T$ when
  $0 \le r \le 2\bar{w}(T) - u/\rho(T)$.
- `undetectability_error_sum_ge`, `undetectability_max_error_ge`,
  `not_undetectability_min_error_ge`, and `detectabilityRadius_ge`: error trade-offs in
  Section 3.1 and the lower bound on the detectability radius $r(T)$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Pointwise

namespace Papers.arxiv_2410_18880

/-! ### Support Decomposition of Highly Symmetric Sets -/

section SupportDecomposition

variable {n : ℕ}

/-- The finite family `S` of coordinate supports realized by elements of `T ⊆ ℝⁿ`. -/
def supportFamily (T : Set (EuclideanSpace ℝ (Fin n))) : Finset (Finset (Fin n)) :=
  let _ : DecidablePred (fun I : Finset (Fin n) ↦ ∃ x ∈ T, supportSet x = I) :=
    Classical.decPred _
  (Finset.univ : Finset (Finset (Fin n))).filter fun I ↦ ∃ x ∈ T, supportSet x = I

/-- The infimum Euclidean norm `ν(I)` among elements of `T` having coordinate support `I`. -/
@[expose] def supportMinNorm (T : Set (EuclideanSpace ℝ (Fin n))) (I : Finset (Fin n)) : ℝ :=
  sInf {r : ℝ | ∃ x ∈ T, supportSet x = I ∧ r = ‖x‖}

theorem supportMinNorm_def (T : Set (EuclideanSpace ℝ (Fin n))) (I : Finset (Fin n)) :
    supportMinNorm T I = sInf {r : ℝ | ∃ x ∈ T, supportSet x = I ∧ r = ‖x‖} :=
  rfl

/-- The restriction of a vector `x ∈ ℝⁿ` to the coordinate subset `I`, zero-padded outside `I`. -/
def restrictVec (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ if i ∈ I then x.ofLp i else 0

/-- The Euclidean norm `‖x_I‖₂` of the restriction of `x ∈ ℝⁿ` to the coordinates in `I`. -/
def restrictNorm (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (∑ i ∈ I, x.ofLp i ^ 2)

@[simp]
theorem mem_supportFamily_iff {T : Set (EuclideanSpace ℝ (Fin n))} {I : Finset (Fin n)} :
    I ∈ supportFamily T ↔ ∃ x ∈ T, supportSet x = I := by
  classical
  simp [supportFamily]

theorem supportFamily_nonempty {T : Set (EuclideanSpace ℝ (Fin n))} (hT : T.Nonempty) :
    (supportFamily T).Nonempty := by
  rcases hT with ⟨x, hx⟩
  exact ⟨supportSet x, mem_supportFamily_iff.mpr ⟨x, hx, rfl⟩⟩

theorem supportMinNorm_nonneg (T : Set (EuclideanSpace ℝ (Fin n))) (I : Finset (Fin n)) :
    0 ≤ supportMinNorm T I := by
  by_cases hI : I ∈ supportFamily T
  · rcases mem_supportFamily_iff.mp hI with ⟨x, hx, hxI⟩
    exact le_csInf ⟨‖x‖, x, hx, hxI, rfl⟩ fun _ ⟨_, _, _, h⟩ ↦ h ▸ norm_nonneg _
  · have hemp : {r : ℝ | ∃ x ∈ T, supportSet x = I ∧ r = ‖x‖} = ∅ := by
      ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      exact fun x hx hxI _ ↦ hI (mem_supportFamily_iff.mpr ⟨x, hx, hxI⟩)
    simp [supportMinNorm, hemp]

theorem inradius_le_supportMinNorm {T : Set (EuclideanSpace ℝ (Fin n))} {I : Finset (Fin n)}
    (hI : I ∈ supportFamily T) : inradius T ≤ supportMinNorm T I := by
  rcases mem_supportFamily_iff.mp hI with ⟨x, hx, hxI⟩
  exact le_csInf ⟨‖x‖, x, hx, hxI, rfl⟩ fun _ ⟨y, hy, _, h⟩ ↦ h ▸ inradius_le hy

theorem supportMinNorm_pos {T : Set (EuclideanSpace ℝ (Fin n))} (hρ : 0 < inradius T)
    {I : Finset (Fin n)} (hI : I ∈ supportFamily T) : 0 < supportMinNorm T I :=
  lt_of_lt_of_le hρ (inradius_le_supportMinNorm hI)

theorem supportMinNorm_le {T : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ T) : supportMinNorm T (supportSet x) ≤ ‖x‖ :=
  csInf_le ⟨0, fun _ ⟨_, _, _, h⟩ ↦ h ▸ norm_nonneg _⟩ ⟨x, hx, rfl, rfl⟩

/-- Any vector `y` with `supp(y) = I ∈ supportFamily T` and `‖y‖ ≥ supportMinNorm T I` belongs to
a closed highly symmetric set `T`. -/
theorem mem_of_supportSet_eq_of_supportMinNorm_le {T : Set (EuclideanSpace ℝ (Fin n))}
    (hT_closed : IsClosed T) (hT_sym : IsHighlySymmetric T) {I : Finset (Fin n)}
    (hI : I ∈ supportFamily T) {y : EuclideanSpace ℝ (Fin n)}
    (hy_supp : supportSet y = I) (hy_norm : supportMinNorm T I ≤ ‖y‖) : y ∈ T := by
  by_cases hy0 : ‖y‖ = 0
  · have hy_eq : y = 0 := norm_eq_zero.mp hy0
    rcases mem_supportFamily_iff.mp hI with ⟨x₀, hx₀, hx₀I⟩
    have hx₀0 : x₀ = 0 := by
      ext i; by_contra hi
      have hmem : i ∈ supportSet x₀ := (mem_supportSet_iff _ _).mpr hi
      rw [hx₀I, ← hy_supp, hy_eq, supportSet_zero] at hmem
      exact Finset.notMem_empty i hmem
    rwa [hy_eq, ← hx₀0]
  · have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
    have hbdd : BddBelow {r : ℝ | ∃ x ∈ T, supportSet x = I ∧ r = ‖x‖} :=
      ⟨0, fun _ ⟨_, _, _, h⟩ ↦ h ▸ norm_nonneg _⟩
    have hne : {r : ℝ | ∃ x ∈ T, supportSet x = I ∧ r = ‖x‖}.Nonempty := by
      rcases mem_supportFamily_iff.mp hI with ⟨x₀, hx₀, hx₀I⟩
      exact ⟨‖x₀‖, x₀, hx₀, hx₀I, rfl⟩
    let c : ℕ → ℝ := fun m ↦ 1 + 1 / (m + 1 : ℝ)
    have hmem_seq : ∀ m : ℕ, c m • y ∈ T := by
      intro m
      have hc_gt : 1 < c m := by
        dsimp [c]
        have : 0 < 1 / (m + 1 : ℝ) := by positivity
        linarith
      have hc_pos : 0 < c m := zero_lt_one.trans hc_gt
      have hlt : supportMinNorm T I < ‖c m • y‖ := by
        rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
        exact lt_of_le_of_lt hy_norm (lt_mul_of_one_lt_left hy_pos hc_gt)
      rcases (csInf_lt_iff hbdd hne).mp hlt with ⟨_, ⟨xm, hxm, hxmI, rfl⟩, hxm_lt⟩
      refine hT_sym xm hxm (c m • y) ?_ hxm_lt.le
      rw [supportSet_smul hc_pos.ne', hy_supp, hxmI]
    have htend_c : Filter.Tendsto c Filter.atTop (nhds 1) := by
      simpa [c] using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact hT_closed.mem_of_tendsto (by simpa using htend_c.smul_const y)
      (Filter.Eventually.of_forall hmem_seq)

/-- Any vector `y` with `supp(y) ⊆ I ∈ supportFamily T` and `‖y‖ ≥ supportMinNorm T I` belongs to
a closed highly symmetric set `T`. -/
theorem mem_of_supportSet_subset_of_supportMinNorm_le {T : Set (EuclideanSpace ℝ (Fin n))}
    (hT_closed : IsClosed T) (hT_sym : IsHighlySymmetric T) {I : Finset (Fin n)}
    (hI : I ∈ supportFamily T) {y : EuclideanSpace ℝ (Fin n)}
    (hy_supp : supportSet y ⊆ I) (hy_norm : supportMinNorm T I ≤ ‖y‖) : y ∈ T := by
  let z : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i ↦ if i ∈ I then (if 0 ≤ y.ofLp i then 1 else -1) else 0
  let ym : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ y + (1 / (m + 1 : ℝ)) • z
  have hym_mem : ∀ m : ℕ, ym m ∈ T := by
    intro m
    have hm_pos : 0 < (1 / (m + 1 : ℝ)) := by positivity
    have hsupp : supportSet (ym m) = I := by
      ext i; simp only [mem_supportSet_iff, ym, z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      by_cases hi : i ∈ I
      · simp only [hi, ↓reduceIte, iff_true]
        by_cases hyi : 0 ≤ y.ofLp i
        · simp only [hyi, ↓reduceIte, mul_one]; linarith
        · simp only [hyi, ↓reduceIte, mul_neg, mul_one]; linarith
      · have hyi0 : y.ofLp i = 0 :=
          Classical.not_not.mp fun hne ↦ hi (hy_supp ((mem_supportSet_iff y i).mpr hne))
        simp [hi, hyi0]
    have hnorm_le : ‖y‖ ≤ ‖ym m‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [Real.norm_eq_abs, sq_abs, ym, z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      by_cases hi : i ∈ I
      · simp only [hi, ↓reduceIte]
        by_cases hyi : 0 ≤ y.ofLp i
        · simp only [hyi, ↓reduceIte, mul_one]; nlinarith
        · simp only [hyi, ↓reduceIte, mul_neg, mul_one]; nlinarith
      · simp [hi]
    exact mem_of_supportSet_eq_of_supportMinNorm_le hT_closed hT_sym hI hsupp
      (hy_norm.trans hnorm_le)
  have htend : Filter.Tendsto ym Filter.atTop (nhds y) := by
    have h0 : Filter.Tendsto (fun m : ℕ ↦ (1 / (m + 1 : ℝ)) • z) Filter.atTop (nhds 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const z
    simpa [ym] using (tendsto_const_nhds (x := y)).add h0
  exact hT_closed.mem_of_tendsto htend (Filter.Eventually.of_forall hym_mem)

@[simp]
theorem restrictVec_apply (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (restrictVec I x).ofLp i = if i ∈ I then x.ofLp i else 0 := by
  simp [restrictVec]

@[simp]
theorem norm_restrictVec (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ‖restrictVec I x‖ = restrictNorm I x := by
  rw [EuclideanSpace.norm_eq, restrictNorm]; congr 1
  simp only [restrictVec, Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_subset (Finset.subset_univ I)]
  · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  · exact fun i _ hi ↦ by simp [hi]

theorem restrictNorm_nonneg (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ restrictNorm I x := Real.sqrt_nonneg _

theorem restrictNorm_sq (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    restrictNorm I x ^ 2 = ∑ i ∈ I, x.ofLp i ^ 2 := by
  rw [restrictNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

theorem restrictNorm_le_norm (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    restrictNorm I x ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (restrictNorm_nonneg I x) (norm_nonneg x), restrictNorm_sq,
    EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun _ _ _ ↦ sq_nonneg _

theorem convexOn_restrictNorm (I : Finset (Fin n)) : ConvexOn ℝ Set.univ (restrictNorm I) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hlin : restrictVec I (a • x + b • y) = a • restrictVec I x + b • restrictVec I y := by
    ext i; by_cases hi : i ∈ I <;> simp [restrictVec, hi]
  rw [← norm_restrictVec, hlin]
  calc ‖a • restrictVec I x + b • restrictVec I y‖
      ≤ ‖a • restrictVec I x‖ + ‖b • restrictVec I y‖ := norm_add_le _ _
    _ = a * restrictNorm I x + b * restrictNorm I y := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
          norm_restrictVec, norm_restrictVec]

theorem lipschitzWith_restrictNorm (I : Finset (Fin n)) : LipschitzWith 1 (restrictNorm I) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, ← norm_restrictVec, ← norm_restrictVec]
  have hsub : restrictVec I x - restrictVec I y = restrictVec I (x - y) := by
    ext i; by_cases hi : i ∈ I <;> simp [restrictVec, hi]
  calc |‖restrictVec I x‖ - ‖restrictVec I y‖|
      ≤ ‖restrictVec I x - restrictVec I y‖ := abs_norm_sub_norm_le _ _
    _ = restrictNorm I (x - y) := by rw [hsub, norm_restrictVec]
    _ ≤ ‖x - y‖ := restrictNorm_le_norm I (x - y)

theorem isOriginSymmetric_of_isHighlySymmetric {T : Set (EuclideanSpace ℝ (Fin n))}
    (hT_sym : IsHighlySymmetric T) : isOriginSymmetric T := by
  intro t ht
  refine hT_sym t ht (-t) ?_ (by simp)
  ext i; simp

theorem supportSet_restrictVec_subset (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    supportSet (restrictVec I x) ⊆ I := by
  intro i hi
  simp only [mem_supportSet_iff, restrictVec, ne_eq, ite_eq_right_iff, Classical.not_imp] at hi
  exact hi.1

theorem inner_restrictVec_self (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (restrictVec I x) = restrictNorm I x ^ 2 := by
  rw [PiLp.inner_apply, restrictNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [← Finset.sum_subset (Finset.subset_univ I)]
  · exact Finset.sum_congr rfl fun i hi ↦ by simp [restrictVec, hi, sq]
  · exact fun i _ hi ↦ by simp [restrictVec, hi]

theorem inner_eq_inner_restrictVec {I : Finset (Fin n)} {t : EuclideanSpace ℝ (Fin n)}
    (ht : supportSet t ⊆ I) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x t = inner ℝ (restrictVec I x) t := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ I
  · simp [restrictVec, hi]
  · have hti : t.ofLp i = 0 :=
      Classical.not_not.mp fun hne ↦ hi (ht ((mem_supportSet_iff t i).mpr hne))
    simp [restrictVec, hi, hti]

theorem restrictNorm_eq_of_abs_eq {x y : EuclideanSpace ℝ (Fin n)}
    (h : ∀ i, |x.ofLp i| = |y.ofLp i|) (I : Finset (Fin n)) :
    restrictNorm I x = restrictNorm I y := by
  simp only [restrictNorm]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : |x.ofLp i| ^ 2 = |y.ofLp i| ^ 2 := by rw [h i]
  simpa only [sq_abs] using hi

/-- **Section 3 (Eqs. (3.2)–(3.3) decomposition)**: for any highly symmetric set `T` with
`0 < ρ(T)` and any `x ∈ ℝⁿ`, `sup_{t ∈ T} ⟪x, t / ‖t‖₂²⟫ = max_{I ∈ S} ‖x_I‖₂ / ν(I)`. -/
theorem sSup_scaledInner_eq_sSup_supportFamily {T : Set (EuclideanSpace ℝ (Fin n))}
    (hT_sym : IsHighlySymmetric T) (hρ : 0 < inradius T)
    (x : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun t ↦ inner ℝ x t / ‖t‖ ^ 2) '' T) =
      sSup ((fun I : Finset (Fin n) ↦ restrictNorm I x / supportMinNorm T I) ''
        (supportFamily T : Set (Finset (Fin n)))) := by
  have hT_ne : T.Nonempty := nonempty_of_inradius_pos hρ
  have hSF_ne : (supportFamily T : Set (Finset (Fin n))).Nonempty :=
    Finset.coe_nonempty.mpr (supportFamily_nonempty hT_ne)
  have hSF_bdd : BddAbove ((fun I : Finset (Fin n) ↦
      restrictNorm I x / supportMinNorm T I) '' (supportFamily T : Set (Finset (Fin n)))) :=
    ((supportFamily T).finite_toSet.image _).bddAbove
  have hT_bdd : BddAbove ((fun t ↦ inner ℝ x t / ‖t‖ ^ 2) '' T) := by
    refine ⟨‖x‖ / inradius T, fun _ ⟨t, ht, h⟩ ↦ h ▸ ?_⟩
    have ht_pos : 0 < ‖t‖ := norm_pos_of_inradius_pos hρ ht
    calc inner ℝ x t / ‖t‖ ^ 2 ≤ (‖x‖ * ‖t‖) / ‖t‖ ^ 2 :=
          div_le_div_of_nonneg_right (real_inner_le_norm x t) (sq_nonneg _)
      _ = ‖x‖ / ‖t‖ := by field_simp [ht_pos.ne']
      _ ≤ ‖x‖ / inradius T := div_le_div_of_nonneg_left (norm_nonneg _) hρ (inradius_le ht)
  apply le_antisymm
  · refine csSup_le (hT_ne.image _) fun _ ⟨t, ht, h⟩ ↦ h ▸ ?_
    dsimp only; set I := supportSet t
    have hI : I ∈ supportFamily T := mem_supportFamily_iff.mpr ⟨t, ht, rfl⟩
    have hν_pos : 0 < supportMinNorm T I := supportMinNorm_pos hρ hI
    have hν_le : supportMinNorm T I ≤ ‖t‖ := supportMinNorm_le ht
    have ht_pos : 0 < ‖t‖ := lt_of_lt_of_le hν_pos hν_le
    have h_inner : inner ℝ x t ≤ restrictNorm I x * ‖t‖ := by
      rw [inner_eq_inner_restrictVec (subset_rfl : supportSet t ⊆ I) x, ← norm_restrictVec I x]
      exact real_inner_le_norm (restrictVec I x) t
    have h_bound : inner ℝ x t / ‖t‖ ^ 2 ≤ restrictNorm I x / supportMinNorm T I := by
      calc inner ℝ x t / ‖t‖ ^ 2 ≤ (restrictNorm I x * ‖t‖) / ‖t‖ ^ 2 :=
            div_le_div_of_nonneg_right h_inner (sq_nonneg _)
        _ = restrictNorm I x / ‖t‖ := by field_simp [ht_pos.ne']
        _ ≤ restrictNorm I x / supportMinNorm T I :=
            div_le_div_of_nonneg_left (restrictNorm_nonneg I x) hν_pos hν_le
    exact h_bound.trans (le_csSup hSF_bdd ⟨I, hI, rfl⟩)
  · refine csSup_le (hSF_ne.image _) fun _ ⟨I, hI, h⟩ ↦ h ▸ ?_
    dsimp only; have hν_pos : 0 < supportMinNorm T I := supportMinNorm_pos hρ hI
    by_cases hxI : restrictNorm I x = 0
    · rw [hxI, zero_div]; rcases mem_supportFamily_iff.mp hI with ⟨y₀, hy₀, _⟩
      have hny₀ : -y₀ ∈ T := hT_sym y₀ hy₀ (-y₀) (by ext i; simp) (by simp)
      by_cases hsign : 0 ≤ inner ℝ x y₀
      · exact (div_nonneg hsign (sq_nonneg _)).trans (le_csSup hT_bdd ⟨y₀, hy₀, rfl⟩)
      · push Not at hsign
        have hneg_nonneg : 0 ≤ inner ℝ x (-y₀) := by rw [inner_neg_right]; linarith
        exact (div_nonneg hneg_nonneg (sq_nonneg _)).trans (le_csSup hT_bdd ⟨-y₀, hny₀, rfl⟩)
    · have hxI_pos : 0 < restrictNorm I x :=
        lt_of_le_of_ne (restrictNorm_nonneg I x) (Ne.symm hxI)
      let c : ℕ → ℝ := fun m ↦ 1 + 1 / (m + 1 : ℝ)
      have hc_bound : ∀ m : ℕ, restrictNorm I x / (c m ^ 2 * supportMinNorm T I) ≤
          sSup ((fun t ↦ inner ℝ x t / ‖t‖ ^ 2) '' T) := by
        intro m
        have hc_gt : 1 < c m := by
          dsimp [c]
          have : 0 < 1 / (m + 1 : ℝ) := by positivity
          linarith
        have hc_pos : 0 < c m := zero_lt_one.trans hc_gt
        let z₀ : EuclideanSpace ℝ (Fin n) := restrictVec I x
        let J : Finset (Fin n) := I \ supportSet z₀
        let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ if i ∈ J then 1 else 0
        let η : ℝ := ((c m - 1) * restrictNorm I x) / (‖w‖ + 1)
        have hη_pos : 0 < η := div_pos (mul_pos (sub_pos.mpr hc_gt) hxI_pos)
          (add_pos_of_nonneg_of_pos (norm_nonneg w) zero_lt_one)
        let z : EuclideanSpace ℝ (Fin n) := z₀ + η • w
        have hz_supp : supportSet z = I := by
          ext i
          simp only [mem_supportSet_iff, z, z₀, w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            restrictVec_apply, J, Finset.mem_sdiff]
          by_cases hi : i ∈ I
          · by_cases hxi : x.ofLp i = 0
            · simp [hi, hxi, hη_pos.ne']
            · simp [hi, hxi]
          · simp [hi]
        have hx_w : inner ℝ x w = 0 := by
          rw [PiLp.inner_apply]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hiJ : i ∈ J
          · have hiI : i ∈ I := (Finset.mem_sdiff.mp hiJ).1
            have hi_not : i ∉ supportSet z₀ := (Finset.mem_sdiff.mp hiJ).2
            have hxi : x.ofLp i = 0 := by
              simpa [mem_supportSet_iff, z₀, restrictVec_apply, hiI] using hi_not
            simp [hxi]
          · simp [w, hiJ]
        have hz_inner : inner ℝ x z = restrictNorm I x ^ 2 := by
          rw [inner_add_right, inner_smul_right, hx_w, mul_zero, add_zero,
            inner_restrictVec_self]
        have hz_norm_ge : restrictNorm I x ≤ ‖z‖ := by
          rw [← norm_restrictVec I x, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
            EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simp only [Real.norm_eq_abs, sq_abs, z, z₀, w, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, restrictVec_apply, J, Finset.mem_sdiff]
          by_cases hi : i ∈ I <;> by_cases hxi : x.ofLp i = 0 <;> simp [hi, hxi, sq_nonneg]
        have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hxI_pos hz_norm_ge
        have hz_norm_le : ‖z‖ ≤ c m * restrictNorm I x := by
          calc ‖z‖ ≤ ‖z₀‖ + ‖η • w‖ := norm_add_le z₀ (η • w)
            _ = restrictNorm I x + η * ‖w‖ := by
                rw [norm_restrictVec, norm_smul, Real.norm_of_nonneg hη_pos.le]
            _ ≤ restrictNorm I x + (c m - 1) * restrictNorm I x := by
                refine add_le_add le_rfl ?_
                rw [show η * ‖w‖ = ((c m - 1) * restrictNorm I x) * (‖w‖ / (‖w‖ + 1)) by
                  dsimp [η]; ring]
                refine mul_le_of_le_one_right (mul_nonneg (sub_pos.mpr hc_gt).le hxI_pos.le) ?_
                exact (div_le_one (by linarith [norm_nonneg w])).mpr (by linarith)
            _ = c m * restrictNorm I x := by ring
        let y : EuclideanSpace ℝ (Fin n) := (c m * supportMinNorm T I / ‖z‖) • z
        have hscale_pos : 0 < c m * supportMinNorm T I / ‖z‖ :=
          div_pos (mul_pos hc_pos hν_pos) hz_pos
        have hy_supp : supportSet y = I := by
          rw [supportSet_smul hscale_pos.ne', hz_supp]
        have hy_norm : ‖y‖ = c m * supportMinNorm T I := by
          rw [norm_smul, Real.norm_of_nonneg hscale_pos.le, div_mul_cancel₀ _ hz_pos.ne']
        have hy_gt : supportMinNorm T I < ‖y‖ := by
          rw [hy_norm]
          exact lt_mul_of_one_lt_left hν_pos hc_gt
        have hbdd_I : BddBelow {r : ℝ | ∃ t ∈ T, supportSet t = I ∧ r = ‖t‖} :=
          ⟨0, fun _ ⟨_, _, _, ht⟩ ↦ ht ▸ norm_nonneg _⟩
        have hne_I : {r : ℝ | ∃ t ∈ T, supportSet t = I ∧ r = ‖t‖}.Nonempty := by
          rcases mem_supportFamily_iff.mp hI with ⟨t₀, ht₀, ht₀I⟩
          exact ⟨‖t₀‖, t₀, ht₀, ht₀I, rfl⟩
        obtain ⟨_, ⟨t₀, ht₀, ht₀I, rfl⟩, ht₀_lt⟩ := (csInf_lt_iff hbdd_I hne_I).mp hy_gt
        have hy_mem : y ∈ T := hT_sym t₀ ht₀ y (by rw [hy_supp, ht₀I]) ht₀_lt.le
        have hy_val : inner ℝ x y / ‖y‖ ^ 2 =
            restrictNorm I x ^ 2 / (c m * supportMinNorm T I * ‖z‖) := by
          rw [inner_smul_right, hz_inner, hy_norm]
          field_simp [hc_pos.ne', hν_pos.ne', hz_pos.ne']
        have hle_val : restrictNorm I x / (c m ^ 2 * supportMinNorm T I) ≤
            inner ℝ x y / ‖y‖ ^ 2 := by
          rw [hy_val]
          have hden_pos : 0 < c m * supportMinNorm T I * ‖z‖ :=
            mul_pos (mul_pos hc_pos hν_pos) hz_pos
          have hden_le : c m * supportMinNorm T I * ‖z‖ ≤
              c m ^ 2 * supportMinNorm T I * restrictNorm I x := by
            calc c m * supportMinNorm T I * ‖z‖
                ≤ c m * supportMinNorm T I * (c m * restrictNorm I x) :=
                  mul_le_mul_of_nonneg_left hz_norm_le (mul_pos hc_pos hν_pos).le
              _ = c m ^ 2 * supportMinNorm T I * restrictNorm I x := by ring
          calc restrictNorm I x / (c m ^ 2 * supportMinNorm T I)
              = restrictNorm I x ^ 2 / (c m ^ 2 * supportMinNorm T I * restrictNorm I x) := by
                field_simp [hxI_pos.ne', hc_pos.ne', hν_pos.ne']
            _ ≤ restrictNorm I x ^ 2 / (c m * supportMinNorm T I * ‖z‖) :=
                div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
        exact hle_val.trans (le_csSup hT_bdd ⟨y, hy_mem, rfl⟩)
      have htend_c : Filter.Tendsto c Filter.atTop (nhds 1) := by
        simpa [c] using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have htend_lhs : Filter.Tendsto
          (fun m : ℕ ↦ restrictNorm I x / (c m ^ 2 * supportMinNorm T I)) Filter.atTop
          (nhds (restrictNorm I x / supportMinNorm T I)) := by
        simpa [Pi.div_def] using (tendsto_const_nhds (x := restrictNorm I x)).div
          ((htend_c.pow 2).mul tendsto_const_nhds) (by simp [hν_pos.ne'])
      exact le_of_tendsto htend_lhs (Filter.Eventually.of_forall hc_bound)

/-- **Section 3 (Eqs. (3.2)–(3.3) decomposition, integrated)**: representation of
`scaledWidth X P T` for highly symmetric `T`. -/
theorem scaledWidth_eq_integral_sSup_supportFamily {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin n)}
    {T : Set (EuclideanSpace ℝ (Fin n))}
    (hT_sym : IsHighlySymmetric T) (hρ : 0 < inradius T) :
    scaledWidth X P T =
      ∫ ω, sSup ((fun I : Finset (Fin n) ↦ restrictNorm I (X ω) / supportMinNorm T I) ''
        (supportFamily T : Set (Finset (Fin n)))) ∂P := by
  rw [scaledWidth_def]
  exact integral_congr_ae (Filter.Eventually.of_forall
    fun ω ↦ sSup_scaledInner_eq_sSup_supportFamily hT_sym hρ _)

/-- **Section 3 (inradius decomposition)**: `ρ(T) = min_{I ∈ S} ν(I)` for nonempty `T`. -/
theorem inradius_eq_sInf_supportMinNorm {T : Set (EuclideanSpace ℝ (Fin n))} (hT : T.Nonempty) :
    inradius T =
      sInf ((supportMinNorm T) '' (supportFamily T : Set (Finset (Fin n)))) := by
  have hSF_ne : (supportFamily T : Set (Finset (Fin n))).Nonempty :=
    Finset.coe_nonempty.mpr (supportFamily_nonempty hT)
  apply le_antisymm
  · exact le_csInf (hSF_ne.image _) fun _ ⟨I, hI, h⟩ ↦ h ▸ inradius_le_supportMinNorm hI
  · refine le_csInf (hT.image norm) fun _ ⟨t, ht, h⟩ ↦ h ▸ ?_
    have hI : supportSet t ∈ supportFamily T := mem_supportFamily_iff.mpr ⟨t, ht, rfl⟩
    have hbdd : BddBelow ((supportMinNorm T) '' (supportFamily T : Set (Finset (Fin n)))) :=
      ⟨0, fun _ ⟨I, _, h'⟩ ↦ h' ▸ supportMinNorm_nonneg T I⟩
    exact (csInf_le hbdd ⟨supportSet t, hI, rfl⟩).trans (supportMinNorm_le ht)

/-- For highly symmetric `T` with `0 < ρ(T)`, the function
`x ↦ max_{I ∈ S} ‖x_I‖₂ / ν(I)` is `(1 / ρ(T))`-Lipschitz. -/
theorem lipschitzWith_sSup_supportFamily {T : Set (EuclideanSpace ℝ (Fin n))}
    (hT_sym : IsHighlySymmetric T) (hρ : 0 < inradius T) :
    LipschitzWith ⟨1 / inradius T, by positivity⟩
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        sSup ((fun I : Finset (Fin n) ↦ restrictNorm I x / supportMinNorm T I) ''
          (supportFamily T : Set (Finset (Fin n))))) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦
      sSup ((fun I : Finset (Fin n) ↦ restrictNorm I x / supportMinNorm T I) ''
        (supportFamily T : Set (Finset (Fin n))))) =
      fun x : EuclideanSpace ℝ (Fin n) ↦
        sSup ((fun t : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x t / ‖t‖ ^ 2) '' T) :=
    funext fun x ↦ (sSup_scaledInner_eq_sSup_supportFamily hT_sym hρ x).symm
  rw [heq]; exact lipschitzWith_scaledSup hρ

end SupportDecomposition

/-! ### Lemma 3.3: Sign-Flipping Invariance -/

section SignFlipping

private def flipCoords {n : ℕ} (ε : Fin n → Bool) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if ε i then x i else -x i

private def xorSign {n : ℕ} (s : Fin n → ℝ) (ε : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ if s i = 1 then ε i else !ε i

private theorem measurable_flipCoords {n : ℕ} (ε : Fin n → Bool) :
    Measurable (flipCoords ε) := by
  refine Measurable.of_eval fun i ↦ ?_
  by_cases hi : ε i <;> simp [flipCoords, hi, measurable_pi_apply]

private theorem xorSign_involutive {n : ℕ} (s : Fin n → ℝ) :
    Function.Involutive (xorSign s) := by
  intro ε; ext i; simp only [xorSign]; split_ifs <;> simp

private theorem lintegral_sum_finset {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Lemma 3.3**: if `X = (X₁, …, Xₙ)` has independent
symmetric real coordinates and `θ : ℝⁿ → {-1, 1}ⁿ` is measurable and depends only on the
coordinate absolute values `(|x₁|, …, |xₙ|)`, then `(θ₁(X) X₁, …, θₙ(X) Xₙ)` has the same law as
`X`. -/
theorem sign_flipping_same_law {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P)
    (hsym : ∀ i, (P.map (X i)).map Neg.neg = P.map (X i))
    {θ : (Fin n → ℝ) → (Fin n → ℝ)} (hθ_meas : Measurable θ)
    (hθ_sign : ∀ y i, θ y i = 1 ∨ θ y i = -1)
    (hθ_abs : ∀ y z : Fin n → ℝ, (∀ i, |y i| = |z i|) → θ y = θ z) :
    P.map (fun ω i ↦ θ (fun j ↦ X j ω) i * X i ω) = P.map (fun ω i ↦ X i ω) := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun i ↦ P.map (X i)
  have hprob : ∀ i, IsProbabilityMeasure (P.map (X i)) := fun i ↦
    ⟨by rw [Measure.map_apply (hX_meas i) MeasurableSet.univ]; simp⟩
  have hX_law : P.map (fun ω i ↦ X i ω) = μ :=
    (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hX_meas i).aemeasurable).mp hindep
  let F : (Fin n → ℝ) → (Fin n → ℝ) := fun x i ↦ θ x i * x i
  have hF_meas : Measurable F := Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).comp hθ_meas).mul (measurable_pi_apply i)
  have hX_vec_meas : Measurable (fun ω i ↦ X i ω) := Measurable.of_eval hX_meas
  have hLHS : P.map (fun ω i ↦ θ (fun j ↦ X j ω) i * X i ω) = μ.map F := by
    change P.map (F ∘ fun ω i ↦ X i ω) = μ.map F
    rw [← Measure.map_map hF_meas hX_vec_meas, hX_law]
  rw [hLHS, hX_law]
  have hμ_flip : ∀ ε : Fin n → Bool, μ.map (flipCoords ε) = μ := by
    intro ε
    have hcoord_meas : ∀ i : Fin n, Measurable fun t : ℝ ↦ if ε i then t else -t := by
      intro i; by_cases hi : ε i
      · simp only [hi, ↓reduceIte]; exact measurable_id
      · simp only [hi, Bool.false_eq_true, ↓reduceIte]; exact measurable_neg
    have hpi := Measure.pi_map_pi (μ := fun i ↦ P.map (X i))
      (f := fun (i : Fin n) (t : ℝ) ↦ if ε i then t else -t)
      (fun i ↦ (hcoord_meas i).aemeasurable)
    change μ.map (fun x i ↦ if ε i then x i else -x i) = μ
    rw [hpi]; congr 1; funext i
    by_cases hi : ε i
    · simp [hi]
    · simp only [hi, Bool.false_eq_true, ↓reduceIte]; exact hsym i
  have hF_flip : ∀ (ε : Fin n → Bool) (x : Fin n → ℝ),
      F (flipCoords ε x) = flipCoords (xorSign (θ x) ε) x := by
    intro ε x
    have habs : ∀ i, |flipCoords ε x i| = |x i| := fun i ↦ by
      by_cases hi : ε i <;> simp [flipCoords, hi]
    have hθ_eq : θ (flipCoords ε x) = θ x := hθ_abs _ _ habs
    ext i; simp only [F, hθ_eq, flipCoords, xorSign]
    rcases hθ_sign x i with h1 | hm1
    · simp [h1]
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp only [hm1, hne, ↓reduceIte]; cases ε i <;> simp
  refine Measure.ext_of_lintegral μ fun g hg ↦ ?_
  rw [lintegral_map hg hF_meas]
  have h2n_ne_zero : (2 ^ n : ℝ≥0∞) ≠ 0 := pow_ne_zero n (by norm_num)
  have h2n_ne_top : (2 ^ n : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  apply (ENNReal.mul_right_inj h2n_ne_zero h2n_ne_top).mp
  have hcard : ((Finset.univ : Finset (Fin n → Bool)).card : ℝ≥0∞) = 2 ^ n := by simp
  calc (2 ^ n : ℝ≥0∞) * ∫⁻ x, g (F x) ∂μ
      = ∑ _ε : Fin n → Bool, ∫⁻ x, g (F x) ∂μ := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
    _ = ∑ ε : Fin n → Bool, ∫⁻ x, g (F (flipCoords ε x)) ∂μ := by
          refine Finset.sum_congr rfl fun ε _ ↦ ?_
          change ∫⁻ x, (g ∘ F) x ∂μ = ∫⁻ x, (g ∘ F) (flipCoords ε x) ∂μ
          rw [← lintegral_map (hg.comp hF_meas) (measurable_flipCoords ε), hμ_flip ε]
    _ = ∫⁻ x, ∑ ε : Fin n → Bool, g (F (flipCoords ε x)) ∂μ :=
          (lintegral_sum_finset μ _ _ fun ε _ ↦
            hg.comp (hF_meas.comp (measurable_flipCoords ε))).symm
    _ = ∫⁻ x, ∑ ε : Fin n → Bool, g (flipCoords ε x) ∂μ := by
          refine lintegral_congr fun x ↦ ?_; simp_rw [hF_flip]
          exact (xorSign_involutive (θ x)).bijective.sum_comp fun ε ↦ g (flipCoords ε x)
    _ = ∑ ε : Fin n → Bool, ∫⁻ x, g (flipCoords ε x) ∂μ :=
          lintegral_sum_finset μ _ _ fun ε _ ↦ hg.comp (measurable_flipCoords ε)
    _ = ∑ _ε : Fin n → Bool, ∫⁻ x, g x ∂μ := by
          refine Finset.sum_congr rfl fun ε _ ↦ ?_
          rw [← lintegral_map hg (measurable_flipCoords ε), hμ_flip ε]
    _ = (2 ^ n : ℝ≥0∞) * ∫⁻ x, g x ∂μ := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]

end SignFlipping

/-! ### Theorem 3.2, Section 3.1, and Theorem 1.2 Part 2 -/

section UndetectableLower

variable {n : ℕ}

private def validSupports (T : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Finset (Finset (Fin n)) :=
  (supportFamily T).filter fun I ↦ r / 2 < restrictNorm I x / supportMinNorm T I

private theorem measurable_validSupports (T : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    Measurable (validSupports T r) := by
  have hofLp : Continuous (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) :=
    PiLp.continuous_ofLp 2 _
  have hres_cont : ∀ I : Finset (Fin n), Continuous (restrictNorm I) := by
    intro I
    rw [show restrictNorm I = fun x ↦ ‖restrictVec I x‖ from
      funext fun x ↦ (norm_restrictVec I x).symm]
    refine Continuous.norm ((PiLp.continuous_toLp 2 fun _ : Fin n ↦ ℝ).comp
      (continuous_pi fun i ↦ ?_))
    have hcoord : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i :=
      (continuous_apply i).comp hofLp
    by_cases hi : i ∈ I
    · simpa [hi] using hcoord
    · simp [hi, continuous_const]
  have hsing : ∀ S : Finset (Finset (Fin n)), MeasurableSet (validSupports T r ⁻¹' {S}) := by
    intro S
    by_cases hS : S ⊆ supportFamily T
    · have hpre : validSupports T r ⁻¹' {S} =
          ⋂ I ∈ supportFamily T,
            if I ∈ S then {x | r / 2 < restrictNorm I x / supportMinNorm T I}
            else {x | r / 2 < restrictNorm I x / supportMinNorm T I}ᶜ := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, mem_iInter, validSupports, Finset.ext_iff,
          Finset.mem_filter]
        refine ⟨fun h I hI ↦ ?_, fun h I ↦ ?_⟩
        · by_cases hIS : I ∈ S
          · simp only [hIS, ↓reduceIte, mem_ofPred_eq]; exact ((h I).mpr hIS).2
          · simp only [hIS, ↓reduceIte, mem_compl_iff, mem_ofPred_eq]
            exact fun hle ↦ hIS ((h I).mp ⟨hI, hle⟩)
        · refine ⟨?_, fun hIS ↦ ?_⟩
          · rintro ⟨hI, hle⟩
            have hI' := h I hI
            by_cases hIS : I ∈ S
            · exact hIS
            · simp only [hIS, ↓reduceIte, mem_compl_iff, mem_ofPred_eq] at hI'
              exact False.elim (hI' hle)
          · have hI' := h I (hS hIS)
            simp only [hIS, ↓reduceIte, mem_ofPred_eq] at hI'
            exact ⟨hS hIS, hI'⟩
      rw [hpre]
      refine MeasurableSet.biInter (supportFamily T).countable_toSet fun I _ ↦ ?_
      have hmeas_set : MeasurableSet {x : EuclideanSpace ℝ (Fin n) |
          r / 2 < restrictNorm I x / supportMinNorm T I} :=
        (isOpen_lt continuous_const ((hres_cont I).div_const _)).measurableSet
      by_cases hIS : I ∈ S <;> simp [hIS, hmeas_set, hmeas_set.compl]
    · have hemp : validSupports T r ⁻¹' {S} = ∅ := by
        ext x; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        exact fun h ↦ hS (h ▸ Finset.filter_subset _ _)
      rw [hemp]; exact MeasurableSet.empty
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion (Set.to_countable s) fun S _ ↦ hsing S

private def pickSupport (I₀ : Finset (Fin n)) (S : Finset (Finset (Fin n))) : Finset (Fin n) :=
  if h : ∃ I, I ∈ S then Classical.choose h else I₀

private theorem pickSupport_mem {T : Set (EuclideanSpace ℝ (Fin n))} {I₀ : Finset (Fin n)}
    (hI₀ : I₀ ∈ supportFamily T) {S : Finset (Finset (Fin n))} (hS : S ⊆ supportFamily T) :
    pickSupport I₀ S ∈ supportFamily T := by
  dsimp [pickSupport]; split_ifs with h
  · exact hS (Classical.choose_spec h)
  · exact hI₀

/-- **Theorem 3.2**: for a highly symmetric set `T ⊆ ℝⁿ` with
`0 < ρ(T)`, any `u > 0`, and `0 ≤ r ≤ 2 w̄(T) - u / ρ(T)`, every measurable set `A ⊆ ℝⁿ`
satisfies `γₙ(A - rT) ≥ γₙ(A) - exp(-u² / 8)`. -/
theorem undetectable_lower {n : ℕ} {T : Set (EuclideanSpace ℝ (Fin n))}
    (hT_sym : IsHighlySymmetric T) (hρ : 0 < inradius T)
    {u r : ℝ} (hu : 0 < u) (hr0 : 0 ≤ r)
    (hr : r ≤ 2 * scaledGaussianWidth n T - u / inradius T)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A - r • T) ≥
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real A - Real.exp (-u ^ 2 / 8) := by
  let γ : Measure (EuclideanSpace ℝ (Fin n)) := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hT_ne : T.Nonempty := nonempty_of_inradius_pos hρ
  by_cases hr_zero : r = 0
  · subst hr_zero
    have hsub_eq : A - (0 : ℝ) • T = A := by
      ext x; simp only [Set.mem_sub, Set.mem_smul_set, zero_smul]
      refine ⟨?_, fun hx ↦ ?_⟩
      · rintro ⟨a, ha, _, ⟨_, _, rfl⟩, rfl⟩; simpa using ha
      · rcases hT_ne with ⟨t₀, ht₀⟩; exact ⟨x, hx, 0, ⟨t₀, ht₀, rfl⟩, sub_zero x⟩
    rw [hsub_eq]; linarith [Real.exp_nonneg (-u ^ 2 / 8)]
  have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    sSup ((fun I : Finset (Fin n) ↦ restrictNorm I x / supportMinNorm T I) ''
      (supportFamily T : Set (Finset (Fin n))))
  let K : ℝ≥0 := ⟨1 / inradius T, by positivity⟩
  have hf_lip : LipschitzWith K f := lipschitzWith_sSup_supportFamily hT_sym hρ
  have hf_int : ∫ x, f x ∂γ = scaledGaussianWidth n T := by
    rw [scaledGaussianWidth_def]
    exact (scaledWidth_eq_integral_sSup_supportFamily hT_sym hρ).symm
  have hconc := ProbabilityTheory.measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith
    hf_lip.neg (by positivity : 0 ≤ u / (2 * inradius T))
  dsimp only [Pi.neg_apply] at hconc
  have hK_val : (K : ℝ) = 1 / inradius T := rfl
  have hexp_eq : -(u / (2 * inradius T)) ^ 2 / (2 * (K : ℝ) ^ 2) = -u ^ 2 / 8 := by
    rw [hK_val]; field_simp [hρ.ne']; ring
  rw [integral_neg, hf_int, hexp_eq] at hconc
  let E_zero : Set (EuclideanSpace ℝ (Fin n)) := {x | ∃ i : Fin n, x.ofLp i = 0}
  let E_good : Set (EuclideanSpace ℝ (Fin n)) := {x | r / 2 < f x ∧ ∀ i : Fin n, x.ofLp i ≠ 0}
  have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    (PiLp.continuous_toLp 2 fun _ : Fin n ↦ ℝ).measurable
  have hofLp_meas : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) :=
    (PiLp.continuous_ofLp 2 _).measurable
  let μπ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hE_zero_null : γ E_zero = 0 := by
    have hE_eq : E_zero = ⋃ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) ⁻¹' {0} := by
      ext x; simp [E_zero]
    rw [hE_eq]
    refine measure_iUnion_null fun i ↦ ?_
    have hcoord_meas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) :=
      (measurable_pi_apply i).comp hofLp_meas
    have hmap_coord : γ.map (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) = gaussianReal 0 1 := by
      dsimp [γ]
      rw [← map_pi_eq_stdGaussian (ι := Fin n), Measure.map_map hcoord_meas htoLp_meas]
      exact (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).map_eq
    rw [← Measure.map_apply hcoord_meas (MeasurableSet.singleton 0), hmap_coord,
      gaussianReal_of_var_ne_zero 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0),
      withDensity_apply _ (MeasurableSet.singleton 0)]
    exact setLIntegral_measure_zero _ _ Real.volume_singleton
  have hE_sub : E_goodᶜ ⊆
      {x : EuclideanSpace ℝ (Fin n) | u / (2 * inradius T) ≤ -f x - -scaledGaussianWidth n T} ∪
        E_zero := by
    intro x hx
    simp only [E_good, mem_compl_iff, mem_ofPred_eq, not_and] at hx
    by_cases hfx : r / 2 < f x
    · right
      have hnot := hx hfx
      push Not at hnot
      exact hnot
    · left
      change u / (2 * inradius T) ≤ -f x - -scaledGaussianWidth n T
      have hfx_le : f x ≤ r / 2 := le_of_not_gt hfx
      have hdiv : r / 2 ≤ scaledGaussianWidth n T - u / (2 * inradius T) := by
        linarith [show u / inradius T = 2 * (u / (2 * inradius T)) by ring]
      linarith
  have hE_compl_le : γ.real E_goodᶜ ≤ Real.exp (-u ^ 2 / 8) := by
    calc γ.real E_goodᶜ
        ≤ γ.real ({x : EuclideanSpace ℝ (Fin n) |
            u / (2 * inradius T) ≤ -f x - -scaledGaussianWidth n T} ∪ E_zero) :=
          measureReal_mono hE_sub
      _ ≤ γ.real {x : EuclideanSpace ℝ (Fin n) |
            u / (2 * inradius T) ≤ -f x - -scaledGaussianWidth n T} + γ.real E_zero :=
          measureReal_union_le _ _
      _ = γ.real {x : EuclideanSpace ℝ (Fin n) |
            u / (2 * inradius T) ≤ -f x - -scaledGaussianWidth n T} := by
          simp [Measure.real, hE_zero_null]
      _ ≤ Real.exp (-u ^ 2 / 8) := hconc
  have hSF_ne : (supportFamily T).Nonempty := supportFamily_nonempty hT_ne
  let I₀ := hSF_ne.choose
  have hI₀ : I₀ ∈ supportFamily T := hSF_ne.choose_spec
  let chooseI : EuclideanSpace ℝ (Fin n) → Finset (Fin n) :=
    fun x ↦ pickSupport I₀ (validSupports T r x)
  have hchooseI_meas : Measurable chooseI :=
    (measurable_of_countable (pickSupport I₀)).comp (measurable_validSupports T r)
  have hchooseI_mem : ∀ x, chooseI x ∈ supportFamily T :=
    fun x ↦ pickSupport_mem hI₀ (Finset.filter_subset _ _)
  have hchooseI_spec : ∀ x ∈ E_good,
      r / 2 < restrictNorm (chooseI x) x / supportMinNorm T (chooseI x) := by
    intro x hx
    have hval_ne : (validSupports T r x).Nonempty := by
      rcases Finset.exists_max_image (supportFamily T)
        (fun I ↦ restrictNorm I x / supportMinNorm T I) hSF_ne with ⟨Imax, hImax, hmax⟩
      have hf_le : f x ≤ restrictNorm Imax x / supportMinNorm T Imax := by
        refine csSup_le ((Finset.coe_nonempty.mpr hSF_ne).image _) ?_
        rintro _ ⟨I, hI, rfl⟩
        exact hmax I hI
      exact ⟨Imax, Finset.mem_filter.mpr ⟨hImax, lt_of_lt_of_le hx.1 hf_le⟩⟩
    have hpick : chooseI x ∈ validSupports T r x := by
      dsimp [chooseI, pickSupport]
      split_ifs with h
      · exact Classical.choose_spec h
      · exact False.elim (h hval_ne)
    exact (Finset.mem_filter.mp hpick).2
  let θ : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun y i ↦ if i ∈ chooseI (WithLp.toLp 2 y) then -1 else 1
  have hθ_meas : Measurable θ := by
    refine Measurable.of_eval fun i ↦ ?_
    have hset : MeasurableSet {y : Fin n → ℝ | i ∈ chooseI (WithLp.toLp 2 y)} :=
      (hchooseI_meas.comp htoLp_meas) (Set.toFinite {I : Finset (Fin n) | i ∈ I}).measurableSet
    exact Measurable.ite hset measurable_const measurable_const
  have hθ_sign : ∀ y i, θ y i = 1 ∨ θ y i = -1 := fun y i ↦ by dsimp [θ]; split_ifs <;> simp
  have hθ_abs : ∀ y z : Fin n → ℝ, (∀ i, |y i| = |z i|) → θ y = θ z := by
    intro y z hyz
    have hval_eq : validSupports T r (WithLp.toLp 2 y) = validSupports T r (WithLp.toLp 2 z) := by
      ext I; simp only [validSupports, Finset.mem_filter]
      rw [restrictNorm_eq_of_abs_eq (fun i ↦ hyz i) I]
    ext i; simp only [θ, chooseI, hval_eq]
  have hflip_pi : μπ.map (fun y i ↦ θ y i * y i) = μπ := by
    have hlaw := sign_flipping_same_law (P := μπ) (X := fun i (y : Fin n → ℝ) ↦ y i)
      (fun i ↦ measurable_pi_apply i)
      (iIndepFun_pi (μ := fun _ : Fin n ↦ gaussianReal 0 1) fun _ ↦ measurable_id.aemeasurable)
      (fun i ↦ ?_) hθ_meas hθ_sign hθ_abs
    · exact hlaw.trans Measure.map_id
    · have heval : μπ.map (fun y : Fin n → ℝ ↦ y i) = gaussianReal 0 1 :=
        (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).map_eq
      rw [heval, gaussianReal_map_neg, neg_zero]
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ WithLp.toLp 2 fun i ↦ θ x.ofLp i * x.ofLp i
  have hΦ_meas : Measurable Φ := htoLp_meas.comp (Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).comp (hθ_meas.comp hofLp_meas)).mul
      ((measurable_pi_apply i).comp hofLp_meas))
  have hγ_Φ : γ.map Φ = γ := by
    have hγ_eq : γ = μπ.map (WithLp.toLp 2) := (map_pi_eq_stdGaussian (ι := Fin n)).symm
    rw [hγ_eq, Measure.map_map hΦ_meas htoLp_meas]
    have hcomp_eq : Φ ∘ (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) =
        (WithLp.toLp 2) ∘ fun y i ↦ θ y i * y i := rfl
    rw [hcomp_eq, ← Measure.map_map htoLp_meas (by fun_prop), hflip_pi]
  have hpre_sub : Φ ⁻¹' A ⊆ (A - r • T) ∪ E_goodᶜ := by
    intro x hxA
    by_cases hx : x ∈ E_good
    · left; set I := chooseI x
      have hI : I ∈ supportFamily T := hchooseI_mem x
      have hν_pos : 0 < supportMinNorm T I := supportMinNorm_pos hρ hI
      have hr2 : r / 2 < restrictNorm I x / supportMinNorm T I := hchooseI_spec x hx
      let t : EuclideanSpace ℝ (Fin n) := (-2 / r) • restrictVec I x
      have ht_supp : supportSet t = I := by
        rw [supportSet_smul (div_ne_zero (by norm_num) hr_pos.ne')]
        ext i
        simp only [mem_supportSet_iff, restrictVec_apply]
        by_cases hi : i ∈ I
        · simp [hi, hx.2 i]
        · simp [hi]
      have ht_norm : supportMinNorm T I < ‖t‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos hr_pos, norm_restrictVec, div_mul_eq_mul_div]
        have hcross : r * supportMinNorm T I < 2 * restrictNorm I x := by
          linarith [(div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hν_pos).mp hr2]
        refine (lt_div_iff₀ (a := supportMinNorm T I) (b := 2 * restrictNorm I x)
          (c := r) hr_pos).mpr ?_
        linarith [mul_comm (supportMinNorm T I) r]
      have hbdd_I : BddBelow {r : ℝ | ∃ z ∈ T, supportSet z = I ∧ r = ‖z‖} :=
        ⟨0, fun _ ⟨_, _, _, hz⟩ ↦ hz ▸ norm_nonneg _⟩
      have hne_I : {r : ℝ | ∃ z ∈ T, supportSet z = I ∧ r = ‖z‖}.Nonempty := by
        rcases mem_supportFamily_iff.mp hI with ⟨z₀, hz₀, hz₀I⟩
        exact ⟨‖z₀‖, z₀, hz₀, hz₀I, rfl⟩
      obtain ⟨_, ⟨z₀, hz₀, hz₀I, rfl⟩, hz₀_lt⟩ := (csInf_lt_iff hbdd_I hne_I).mp ht_norm
      have ht_mem : t ∈ T := hT_sym z₀ hz₀ t (by rw [ht_supp, hz₀I]) hz₀_lt.le
      have hΦ_eq : Φ x - r • t = x := by
        ext i; simp only [Φ, θ, t, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, restrictVec]
        change (if i ∈ I then (-1 : ℝ) else 1) * x.ofLp i -
          r * ((-2 / r) * if i ∈ I then x.ofLp i else 0) = x.ofLp i
        by_cases hi : i ∈ I
        · simp only [hi, ↓reduceIte]; field_simp [hr_pos.ne']; ring
        · simp [hi]
      exact ⟨Φ x, hxA, r • t, ⟨t, ht_mem, rfl⟩, hΦ_eq⟩
    · exact Or.inr hx
  have hA_eq : γ.real A = γ.real (Φ ⁻¹' A) := by
    conv_lhs => rw [← hγ_Φ]
    rw [map_measureReal_apply hΦ_meas hA]
  have hbound : γ.real A ≤ γ.real (A - r • T) + Real.exp (-u ^ 2 / 8) := by
    calc γ.real A = γ.real (Φ ⁻¹' A) := hA_eq
      _ ≤ γ.real ((A - r • T) ∪ E_goodᶜ) := measureReal_mono hpre_sub
      _ ≤ γ.real (A - r • T) + γ.real E_goodᶜ := measureReal_union_le _ _
      _ ≤ γ.real (A - r • T) + Real.exp (-u ^ 2 / 8) := add_le_add_right hE_compl_le _
  linarith

/-- **Section 3.1**: sum of false-positive and false-negative probabilities satisfies
`γₙ(Aᶜ) + γₙ(A - rT) ≥ 1 - exp(-u² / 8)`. -/
theorem undetectability_error_sum_ge {n : ℕ} {T : Set (EuclideanSpace ℝ (Fin n))}
    (hT_sym : IsHighlySymmetric T) (hρ : 0 < inradius T)
    {u r : ℝ} (hu : 0 < u) (hr0 : 0 ≤ r)
    (hr : r ≤ 2 * scaledGaussianWidth n T - u / inradius T)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real Aᶜ +
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A - r • T) ≥
      1 - Real.exp (-u ^ 2 / 8) := by
  have hlow := undetectable_lower hT_sym hρ hu hr0 hr hA
  have hcompl : (stdGaussian (EuclideanSpace ℝ (Fin n))).real Aᶜ =
      1 - (stdGaussian (EuclideanSpace ℝ (Fin n))).real A := by
    rw [measureReal_compl hA, probReal_univ]
  linarith

/-- **Section 3.1 (corrected max bound)**: at least one of the false-positive rate `γₙ(Aᶜ)` or the
false-negative rate `γₙ(A - rT)` satisfies `max(γₙ(Aᶜ), γₙ(A - rT)) ≥ 1/2 - (1/2) exp(-u² / 8)`. -/
theorem undetectability_max_error_ge {n : ℕ} {T : Set (EuclideanSpace ℝ (Fin n))}
    (hT_sym : IsHighlySymmetric T) (hρ : 0 < inradius T)
    {u r : ℝ} (hu : 0 < u) (hr0 : 0 ≤ r)
    (hr : r ≤ 2 * scaledGaussianWidth n T - u / inradius T)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    max ((stdGaussian (EuclideanSpace ℝ (Fin n))).real Aᶜ)
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).real (A - r • T)) ≥
      1 / 2 - (1 / 2) * Real.exp (-u ^ 2 / 8) := by
  have hsum := undetectability_error_sum_ge hT_sym hρ hu hr0 hr hA
  have h1 := le_max_left ((stdGaussian (EuclideanSpace ℝ (Fin n))).real Aᶜ)
    ((stdGaussian (EuclideanSpace ℝ (Fin n))).real (A - r • T))
  have h2 := le_max_right ((stdGaussian (EuclideanSpace ℝ (Fin n))).real Aᶜ)
    ((stdGaussian (EuclideanSpace ℝ (Fin n))).real (A - r • T))
  linarith

/-- Counterexample to the literal `min` display in Section 3.1: for `A = univ`,
`min(γₙ(Aᶜ), γₙ(A - rT)) = 0 < 1/2 - (1/2) exp(-u² / 8)` for every `u > 0`. -/
theorem not_undetectability_min_error_ge {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin n)))
    {u : ℝ} (hu : 0 < u) (r : ℝ) :
    min ((stdGaussian (EuclideanSpace ℝ (Fin n))).real (Set.univ)ᶜ)
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).real (Set.univ - r • T)) <
      1 / 2 - (1 / 2) * Real.exp (-u ^ 2 / 8) := by
  have hmin_le : min ((stdGaussian (EuclideanSpace ℝ (Fin n))).real (Set.univ)ᶜ)
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).real (Set.univ - r • T)) ≤ 0 := by simp
  have hexp_lt : Real.exp (-u ^ 2 / 8) < 1 := by
    rw [Real.exp_lt_one_iff]; have : 0 < u ^ 2 := sq_pos_of_pos hu; linarith
  linarith

/-- **Theorem 1.2 (Part 2)**: for any highly
symmetric set `T ⊆ ℝⁿ` with `0 < ρ(T)`, the detectability radius satisfies
`r(T) ≥ 2 w̄(T) - √(8 log(5/4)) / ρ(T)`. -/
theorem detectabilityRadius_ge {n : ℕ} {T : Set (EuclideanSpace ℝ (Fin n))}
    (hT_sym : IsHighlySymmetric T) (hρ : 0 < inradius T) :
    2 * scaledGaussianWidth n T - Real.sqrt (8 * Real.log (5 / 4)) / inradius T ≤
      detectabilityRadius n T := by
  let γ : Measure (EuclideanSpace ℝ (Fin n)) := stdGaussian (EuclideanSpace ℝ (Fin n))
  let L : ℝ := 2 * scaledGaussianWidth n T - Real.sqrt (8 * Real.log (5 / 4)) / inradius T
  let S : Set ℝ := {r : ℝ | 0 < r ∧ ¬ IsDetectable id γ T r (1 / 10) (1 / 10)}
  change L ≤ sSup S
  by_cases hL0 : L ≤ 0
  · exact hL0.trans (Real.sSup_nonneg fun r hr ↦ hr.1.le)
  have hL_pos : 0 < L := lt_of_not_ge hL0
  have hbdd : BddAbove S := by
    have hunion : (⋃ k : ℕ, Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) k) = Set.univ := by
      ext x; simp only [mem_iUnion, Metric.mem_closedBall, dist_zero_right, mem_univ, iff_true]
      exact exists_nat_ge ‖x‖
    have htend_enn : Filter.Tendsto
        (fun k : ℕ ↦ γ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) k))
        Filter.atTop (nhds (γ Set.univ)) := by
      rw [← hunion]
      exact tendsto_measure_iUnion_atTop fun k l hkl ↦
        Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hkl)
    have htend : Filter.Tendsto
        (fun k : ℕ ↦ γ.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) k))
        Filter.atTop (nhds 1) := by
      have huniv1 : γ.real Set.univ = 1 := by dsimp [γ]; exact probReal_univ
      rw [← huniv1]
      exact (ENNReal.tendsto_toReal (measure_ne_top γ Set.univ)).comp htend_enn
    rcases (Metric.tendsto_atTop.mp htend (1 / 10) (by norm_num)) with ⟨K, hK⟩
    have hK_ge : 9 / 10 ≤ γ.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) K) := by
      have hdist := hK K le_rfl; rw [Real.dist_eq, abs_lt] at hdist; linarith
    let R : ℝ := (K : ℝ) + 1
    have hR_pos : 0 < R := by positivity
    have hball_meas : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
      Metric.isClosed_closedBall.measurableSet
    have hball_ge : 9 / 10 ≤ γ.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
      hK_ge.trans (measureReal_mono (Metric.closedBall_subset_closedBall (by dsimp [R]; linarith)))
    refine ⟨2 * R / inradius T, fun r hr ↦ ?_⟩
    by_contra hgt; push Not at hgt; apply hr.2
    refine ⟨Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, hball_meas, ?_, ?_⟩
    · simp only [id_eq, Set.ofPred_mem_eq]; linarith
    · simp only [id_eq, Set.ofPred_mem_eq]
      have hsub_compl : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R - r • T ⊆
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ := by
        rintro x ⟨a, ha, _, ⟨t, ht, rfl⟩, rfl⟩
        simp only [Metric.mem_closedBall, dist_zero_right, mem_compl_iff, not_le] at ha ⊢
        have ht_ge : inradius T ≤ ‖t‖ := inradius_le ht
        have hrt : 2 * R < r * ‖t‖ := by
          have h1 : 2 * R < r * inradius T := (div_lt_iff₀ hρ).mp hgt
          nlinarith [hr.1]
        have htri : ‖r • t‖ ≤ ‖a - r • t‖ + ‖a‖ := by
          rw [← norm_sub_rev (r • t) a]
          simpa [sub_add_cancel] using norm_add_le (r • t - a) a
        rw [norm_smul, Real.norm_of_nonneg hr.1.le] at htri
        linarith
      have hcompl_le : γ.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ≤ 1 / 10 := by
        rw [measureReal_compl hball_meas, probReal_univ]; linarith
      exact (measureReal_mono hsub_compl).trans hcompl_le
  have hsub_S : Set.Ioo 0 L ⊆ S := by
    rintro r ⟨hr_pos, hr_lt⟩
    refine ⟨hr_pos, ?_⟩
    rintro ⟨A, hA, hA_fp, hA_fn⟩
    simp only [id_eq, Set.ofPred_mem_eq] at hA_fp hA_fn
    let u : ℝ := inradius T * (2 * scaledGaussianWidth n T - r)
    have hu0 : Real.sqrt (8 * Real.log (5 / 4)) < u := by
      dsimp [L, u] at hr_lt ⊢
      have h1 : Real.sqrt (8 * Real.log (5 / 4)) / inradius T <
          2 * scaledGaussianWidth n T - r := by linarith
      linarith [(div_lt_iff₀ hρ).mp h1, mul_comm (2 * scaledGaussianWidth n T - r) (inradius T)]
    have hlog_pos : 0 < 8 * Real.log (5 / 4) := by
      have : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num); positivity
    have hu_pos : 0 < u := lt_trans (Real.sqrt_pos.mpr hlog_pos) hu0
    have hr_le : r ≤ 2 * scaledGaussianWidth n T - u / inradius T := by
      dsimp [u]; rw [mul_div_cancel_left₀ _ hρ.ne']; linarith
    have hsum := undetectability_error_sum_ge hT_sym hρ hu_pos hr_pos.le hr_le hA
    have hcompl : γ.real Aᶜ ≤ 1 / 10 := by rw [measureReal_compl hA, probReal_univ]; linarith
    have hu_sq : 8 * Real.log (5 / 4) < u ^ 2 := by
      calc 8 * Real.log (5 / 4) = Real.sqrt (8 * Real.log (5 / 4)) ^ 2 :=
            (Real.sq_sqrt hlog_pos.le).symm
        _ < u ^ 2 := (sq_lt_sq₀ (Real.sqrt_nonneg _) hu_pos.le).mpr hu0
    have hexp_lt : Real.exp (-u ^ 2 / 8) < 4 / 5 := by
      calc Real.exp (-u ^ 2 / 8) < Real.exp (-Real.log (5 / 4)) :=
            Real.exp_lt_exp.mpr (by linarith)
        _ = (Real.exp (Real.log (5 / 4)))⁻¹ := Real.exp_neg _
        _ = (5 / 4 : ℝ)⁻¹ := by rw [Real.exp_log (by norm_num)]
        _ = 4 / 5 := by norm_num
    linarith
  by_contra hlt; push Not at hlt
  let r₀ : ℝ := max (L / 2) ((sSup S + L) / 2)
  have hr₀_mem : r₀ ∈ Set.Ioo 0 L :=
    ⟨lt_of_lt_of_le (half_pos hL_pos) (le_max_left _ _), max_lt (half_lt_self hL_pos) (by linarith)⟩
  have hr₀_le : r₀ ≤ sSup S := le_csSup hbdd (hsub_S hr₀_mem)
  have hr₀_gt : sSup S < r₀ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  linarith

end UndetectableLower

end Papers.arxiv_2410_18880
