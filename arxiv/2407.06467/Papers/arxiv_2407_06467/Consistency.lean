module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningchen Ying, Kwunlun Chu, Shingyu Leung,
   "A Constrained Least-Squares Ghost Sample Points (CLS-GSP) Method for Differential Operators
   on Point Clouds", arXiv:2407.06467, https://arxiv.org/abs/2407.06467. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Taylor
public import Papers.arxiv_2407_06467.WeightScaling

/-!
# Order-$k$ Consistency Definition and $(k - 1)$-th Order Consistency of CLS-GSP

This module formalizes the definition of order-$k$ consistency (Definition 1,
), the multivariate degree-$k$ Taylor polynomial and remainder
bound, and the repaired $(k - 1)$-th order pointwise Laplacian consistency theorem for `CLS-GSP`
around both `0` and arbitrary centers `x₀` (Ying, Chu, and Leung, `arXiv:2407.06467`,
Section 3.2  and Section 4.2 ).

## Main declarations

* `IsConsistentOfOrder`, `isConsistentOfOrder_def`, `isConsistentOfOrder_iff`,
  `isConsistentOfOrder_iff_isBigO` (Definition 1): order-$k$ consistency
  $|\theta_h - \theta| = O(h^k)$ as $h \to 0^+$ and its equivalence with Mathlib's
  `Asymptotics.IsBigO (𝓝[>] 0)`.
* `taylorPolySubspace`, `taylorPolySubspace_mem`, `taylorPolySubspace_zero`,
  `laplacian_taylorPolySubspace_zero`, `norm_sub_taylorPolySubspace_le`: multivariate degree-$k$
  Taylor polynomial in `RadialBasis.euclideanPolySubspace D k` with exact center Laplacian
  for $k \ge 2$ and $O(h^{k+1})$ pointwise remainder bound.
* `clsLaplacianApprox_scaled_sub_laplacian_eq`: exact Taylor-remainder error identity
  $\Delta_{\mathrm{CLS}}^{(h)} u(0) - \Delta u(0) = \sum_i w_{A,i}(h)(u(h x_i) - T_k u(h x_i))$
  for $k \ge 2$.
* `clsLaplacianApprox_scaled_consistency`, `isConsistentOfOrder_clsLaplacianApprox_scaled`,
  `isConsistentOfOrder_clsLaplacianApproxAt_scaled` (repaired Theorem 3.1): for every $k \ge 1$
  and $u \in C^{k+1}$ around `0` (or `x₀`),
  $|\Delta_{\mathrm{CLS}}^{(h)} u(x_0) - \Delta u(x_0)| = O(h^{k-1})$ as $h \to 0^+$.
* `iteratedFDeriv_eq_zero_of_even`, `isConsistentOfOrder_succ_of_iteratedFDeriv_eq_zero`,
  `isConsistentOfOrder_succ_of_even`: Section 4.2 extra consistency order when $(k+1)$-th
  derivatives vanish at the origin (in particular for even functions at even $k$).

## Source correspondence

`yinchuleu24_NoFormat.tex`:
*  (lines 588–590): `IsConsistentOfOrder`,
  `isConsistentOfOrder_iff_isBigO`.
*  (repaired, lines 594–597, 776–815):
  `clsLaplacianApprox_scaled_sub_laplacian_eq`, `clsLaplacianApprox_scaled_consistency`,
  `isConsistentOfOrder_clsLaplacianApprox_scaled`,
  `isConsistentOfOrder_clsLaplacianApproxAt_scaled`.
*  (lines 1012–1017):
  `iteratedFDeriv_eq_zero_of_even`, `isConsistentOfOrder_succ_of_iteratedFDeriv_eq_zero`,
  `isConsistentOfOrder_succ_of_even`.

## Formalization Notes

Theorem 3.1 (, lines 594–597) in `arXiv:2407.06467` omits the
full-column-rank assumption on `[Ψ  P]`. See `Papers/arxiv_2407_06467/Errata.lean` and
`README.md#formalization-notes` for an explicit counterexample when `[Ψ  P]` is rank-deficient.
-/

public section

open Function Matrix Set Filter Topology InnerProductSpace Laplacian
open scoped Matrix InnerProductSpace BigOperators

namespace Papers.arxiv_2407_06467

/-! ### 1. Definition 1: Order-$k$ Consistency -/

section ConsistencyDef

/-- **Definition 1**: an approximation $\theta_h$ of a quantity
$\theta$ is *consistent of order $k$* if $|\theta_h - \theta| = O(h^k)$ as $h \to 0^+$. -/
def IsConsistentOfOrder (θ : ℝ → ℝ) (θ₀ : ℝ) (k : ℕ) : Prop :=
  ∃ C > 0, ∃ δ > 0, ∀ h ∈ Set.Ioo (0 : ℝ) δ, |θ h - θ₀| ≤ C * h ^ k

/-- Definitional characterization of `IsConsistentOfOrder`. -/
theorem isConsistentOfOrder_def (θ : ℝ → ℝ) (θ₀ : ℝ) (k : ℕ) :
    IsConsistentOfOrder θ θ₀ k ↔
      ∃ C > 0, ∃ δ > 0, ∀ h ∈ Set.Ioo (0 : ℝ) δ, |θ h - θ₀| ≤ C * h ^ k := Iff.rfl

/-- Simp characterization of `IsConsistentOfOrder`. -/
@[simp, grind =] theorem isConsistentOfOrder_iff {θ : ℝ → ℝ} {θ₀ : ℝ} {k : ℕ} :
    IsConsistentOfOrder θ θ₀ k ↔
      ∃ C > 0, ∃ δ > 0, ∀ h ∈ Set.Ioo (0 : ℝ) δ, |θ h - θ₀| ≤ C * h ^ k := Iff.rfl

/-- Equivalence between `IsConsistentOfOrder θ θ₀ k` and Mathlib's asymptotic `IsBigO`
along the right punctured neighborhood `𝓝[>] (0 : ℝ)`. -/
theorem isConsistentOfOrder_iff_isBigO {θ : ℝ → ℝ} {θ₀ : ℝ} {k : ℕ} :
    IsConsistentOfOrder θ θ₀ k ↔
      (fun h : ℝ ↦ θ h - θ₀) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ k) := by
  constructor
  · rintro ⟨C, hC_pos, δ, hδ_pos, hbound⟩
    refine Asymptotics.isBigO_iff.mpr
      ⟨C, eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, ?_⟩)⟩
    intro h hh_dist hh_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos] at hh_dist
    have hle := hbound h ⟨hh_pos, hh_dist⟩
    simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh_pos.le k)]
    exact hle
  · intro hO
    obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hO
    obtain ⟨δ, hδ_pos, hbound⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hc)
    refine ⟨max c 1, by positivity, δ, hδ_pos, fun h hh ↦ ?_⟩
    have hle := hbound (by simpa [Real.dist_eq, abs_of_pos hh.1] using hh.2) hh.1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh.1.le k)] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left c 1) (pow_nonneg hh.1.le k))

end ConsistencyDef

/-! ### 2. Multivariate Taylor Polynomial and Repaired Theorem 3.1 -/

section ConsistencyTheorem

/-- Multivariate degree-`k` Taylor polynomial of `u : EuclideanSpace ℝ (Fin D) → ℝ` centered
at `0`. -/
noncomputable def taylorPolySubspace {D : ℕ} (u : EuclideanSpace ℝ (Fin D) → ℝ) (k : ℕ)
    (z : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ m ∈ Finset.range (k + 1),
    (m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m u 0 (fun _i : Fin m ↦ z)

/-- Definitional formula for `taylorPolySubspace`. -/
theorem taylorPolySubspace_def {D : ℕ} (u : EuclideanSpace ℝ (Fin D) → ℝ) (k : ℕ)
    (z : EuclideanSpace ℝ (Fin D)) :
    taylorPolySubspace u k z =
      ∑ m ∈ Finset.range (k + 1),
        (m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m u 0 (fun _i : Fin m ↦ z) := by rfl

private lemma homogeneousTaylorTerm_eq_sum {D : ℕ} (u : EuclideanSpace ℝ (Fin D) → ℝ)
    (m : ℕ) (z : EuclideanSpace ℝ (Fin D)) :
    iteratedFDeriv ℝ m u 0 (fun _i : Fin m ↦ z) =
      ∑ σ : Fin m → Fin D,
        iteratedFDeriv ℝ m u 0 (fun i ↦ EuclideanSpace.basisFun (Fin D) ℝ (σ i)) *
          ∏ i : Fin m, z (σ i) := by
  let e := EuclideanSpace.basisFun (Fin D) ℝ
  have hz : ∀ _i : Fin m, z = ∑ j : Fin D, z j • e j := fun _ ↦ (e.sum_repr z).symm
  conv_lhs =>
    arg 2; ext i; rw [hz i]
  rw [ContinuousMultilinearMap.map_sum_finset]
  refine Finset.sum_bij (fun σ _ ↦ σ)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ h)
    (fun σ _ ↦ ⟨σ, Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_univ _, rfl⟩)
    (fun σ _ ↦ ?_)
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]

private lemma homogeneousTaylorTerm_mem {D k m : ℕ} (hm : m ≤ k)
    (u : EuclideanSpace ℝ (Fin D) → ℝ) :
    (fun z : EuclideanSpace ℝ (Fin D) ↦ iteratedFDeriv ℝ m u 0 (fun _i : Fin m ↦ z)) ∈
      RadialBasis.euclideanPolySubspace D k := by
  rw [show (fun z : EuclideanSpace ℝ (Fin D) ↦ iteratedFDeriv ℝ m u 0 (fun _i : Fin m ↦ z)) =
      ∑ σ : Fin m → Fin D,
        (iteratedFDeriv ℝ m u 0 (fun i ↦ EuclideanSpace.basisFun (Fin D) ℝ (σ i))) •
          (fun z : EuclideanSpace ℝ (Fin D) ↦ ∏ i : Fin m, z (σ i)) by
    ext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact homogeneousTaylorTerm_eq_sum u m z]
  refine (RadialBasis.euclideanPolySubspace D k).sum_mem fun σ _ ↦
    (RadialBasis.euclideanPolySubspace D k).smul_mem _ ?_
  let mono : Fin D → ℕ := fun j ↦ (Finset.univ.filter fun i : Fin m ↦ σ i = j).card
  have hmono : ∑ j : Fin D, mono j ≤ k := by
    have hcard := Finset.card_eq_sum_card_fiberwise (f := σ)
      (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset (Fin D)))
      (fun _ _ ↦ Finset.mem_univ _)
    have hsum : ∑ j : Fin D, mono j = m := by simpa [mono] using hcard.symm
    omega
  have hfun : (fun z : EuclideanSpace ℝ (Fin D) ↦ ∏ i : Fin m, z (σ i)) =
      RadialBasis.euclideanMonomial D mono := by
    ext z
    rw [RadialBasis.euclideanMonomial_def]
    have hpart := Finset.prod_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset (Fin D))) (g := σ)
      (fun _ _ ↦ Finset.mem_univ _) (fun i : Fin m ↦ z (σ i))
    refine hpart.symm.trans (Finset.prod_congr rfl fun j _ ↦ ?_)
    have hfilter : (∏ x ∈ Finset.univ.filter (fun i : Fin m ↦ σ i = j), z (σ x)) =
        ∏ _x ∈ Finset.univ.filter (fun i : Fin m ↦ σ i = j), z j :=
      Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    rw [hfilter, Finset.prod_const]
  rw [hfun]
  exact RadialBasis.euclideanMonomial_mem_euclideanPolySubspace hmono

/-- The degree-`k` multivariate Taylor polynomial of `u` at `0` belongs to
`RadialBasis.euclideanPolySubspace D k`. -/
theorem taylorPolySubspace_mem {D : ℕ} (u : EuclideanSpace ℝ (Fin D) → ℝ) (k : ℕ) :
    taylorPolySubspace u k ∈ RadialBasis.euclideanPolySubspace D k := by
  rw [show taylorPolySubspace u k =
      ∑ m ∈ Finset.range (k + 1),
        (m.factorial : ℝ)⁻¹ • (fun z : EuclideanSpace ℝ (Fin D) ↦
          iteratedFDeriv ℝ m u 0 (fun _i : Fin m ↦ z)) by
    ext z
    simp only [taylorPolySubspace_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]]
  refine (RadialBasis.euclideanPolySubspace D k).sum_mem fun m hm ↦
    (RadialBasis.euclideanPolySubspace D k).smul_mem _
      (homogeneousTaylorTerm_mem (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) u)

/-- `taylorPolySubspace u k` agrees with `u` at `0`. -/
@[simp]
theorem taylorPolySubspace_zero {D : ℕ} (u : EuclideanSpace ℝ (Fin D) → ℝ) (k : ℕ) :
    taylorPolySubspace u k 0 = u 0 := by
  rw [taylorPolySubspace_def, Finset.sum_range_succ']
  have hrest : (∑ m ∈ Finset.range k,
      ((m + 1).factorial : ℝ)⁻¹ *
        iteratedFDeriv ℝ (m + 1) u 0 (fun _i : Fin (m + 1) ↦ 0)) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [ContinuousMultilinearMap.map_coord_zero _ (0 : Fin (m + 1)) rfl, mul_zero]
  rw [hrest, zero_add]
  simp [iteratedFDeriv_zero_apply]

/-- For `2 ≤ k`, the Euclidean Laplacian of `taylorPolySubspace u k` at `0` equals `Δ u 0`. -/
theorem laplacian_taylorPolySubspace_zero {D : ℕ} (u : EuclideanSpace ℝ (Fin D) → ℝ)
    {k : ℕ} (hk : 2 ≤ k) :
    Δ (taylorPolySubspace u k) 0 = Δ u 0 := by
  let term : ℕ → EuclideanSpace ℝ (Fin D) → ℝ := fun m z ↦
    (m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m u 0 (fun _i : Fin m ↦ z)
  have hcd : ∀ m ∈ Finset.range (k + 1), ContDiffAt ℝ 2 (term m) 0 := fun m hm ↦
    (contDiff_const.mul (RadialBasis.contDiff_of_mem_euclideanPolySubspace
      (homogeneousTaylorTerm_mem (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) u) 2)).contDiffAt
  have hfun : taylorPolySubspace u k = ∑ m ∈ Finset.range (k + 1), term m := by
    ext z; simp [taylorPolySubspace_def, term]
  obtain ⟨_, hlap⟩ := laplacian_finset_sum (Finset.range (k + 1)) term 0 hcd
  rw [hfun, hlap]
  have h2_mem : 2 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase (Finset.range (k + 1)) (fun m ↦ Δ (term m) 0) h2_mem]
  have hother : (∑ m ∈ (Finset.range (k + 1)).erase 2, Δ (term m) 0) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm2 : m ≠ 2 := (Finset.mem_erase.mp hm).1
    let e := EuclideanSpace.basisFun (Fin D) ℝ
    let mono : (Fin m → Fin D) → (Fin D → ℕ) :=
      fun σ j ↦ (Finset.univ.filter fun i : Fin m ↦ σ i = j).card
    have hterm_eq : term m = ∑ σ : Fin m → Fin D,
        ((m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m u 0 (fun i ↦ e (σ i))) •
          RadialBasis.euclideanMonomial D (mono σ) := by
      ext z
      simp only [term, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        RadialBasis.euclideanMonomial_def, mono]
      rw [homogeneousTaylorTerm_eq_sum u m z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [mul_assoc]
      congr 1
      have hpart := Finset.prod_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset (Fin D))) (g := σ)
        (fun _ _ ↦ Finset.mem_univ _) (fun i : Fin m ↦ z (σ i))
      congr 1
      refine hpart.symm.trans (Finset.prod_congr rfl fun j _ ↦ ?_)
      have hfilter : (∏ x ∈ Finset.univ.filter (fun i : Fin m ↦ σ i = j), z (σ x)) =
          ∏ _x ∈ Finset.univ.filter (fun i : Fin m ↦ σ i = j), z j :=
        Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      rw [hfilter, Finset.prod_const]
    obtain ⟨_, hlap_m⟩ := laplacian_finset_sum Finset.univ
      (fun σ : Fin m → Fin D ↦ ((m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m u 0 (fun i ↦ e (σ i))) •
        RadialBasis.euclideanMonomial D (mono σ)) 0 fun σ _ ↦
        (contDiff_const.smul (RadialBasis.contDiff_euclideanMonomial D (mono σ) 2)).contDiffAt
    rw [hterm_eq, hlap_m]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rw [laplacian_smul ((m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m u 0 (fun i ↦ e (σ i)))
      (RadialBasis.contDiff_euclideanMonomial D (mono σ) 2).contDiffAt, smul_eq_mul]
    have hdeg_m : ∑ j : Fin D, mono σ j = m := by
      simp only [mono]
      have hcard := Finset.card_eq_sum_card_fiberwise (f := σ)
        (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset (Fin D)))
        (fun _ _ ↦ Finset.mem_univ _)
      simpa using hcard.symm
    rw [RadialBasis.laplacian_euclideanMonomial_zero (hdeg_m.symm ▸ hm2), mul_zero]
  rw [hother, add_zero]
  let e := EuclideanSpace.basisFun (Fin D) ℝ
  have h2_eq : term 2 = ∑ p : Fin D, ∑ q : Fin D,
      (((2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 u 0 ![e p, e q]) •
        fun z : EuclideanSpace ℝ (Fin D) ↦ z p * z q) := by
    ext z
    simp only [term, Nat.factorial_two, Nat.cast_ofNat, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [homogeneousTaylorTerm_eq_sum u 2 z, Finset.mul_sum]
    let e1 : (Fin 1 → Fin D) ≃ Fin D := Equiv.funUnique (Fin 1) (Fin D)
    let e2 : Fin D × (Fin 1 → Fin D) ≃ (Fin 2 → Fin D) :=
      Fin.consEquiv (fun _ : Fin 2 ↦ Fin D)
    rw [← Fintype.sum_equiv e2 _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Fintype.sum_equiv e1.symm _ _ (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hvec : (fun i : Fin 2 ↦ e (e2 (p, e1.symm q) i)) = ![e p, e q] := by
      ext i; fin_cases i <;> simp [e2, e1]
    have hprod2 : (∏ i : Fin 2, z (e2 (p, e1.symm q) i)) = z p * z q := by
      rw [Fin.prod_univ_two]; simp [e2, e1]
    rw [hvec, hprod2]
    ring
  have hcd_pq : ∀ p q : Fin D, ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin D) ↦ z p * z q) :=
    fun p q ↦ ((EuclideanSpace.proj (𝕜 := ℝ) p).contDiff (n := 2)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) q).contDiff (n := 2))
  obtain ⟨_, hlap2⟩ := laplacian_finset_sum Finset.univ (fun p : Fin D ↦ ∑ q : Fin D,
      (((2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 u 0 ![e p, e q]) •
        fun z : EuclideanSpace ℝ (Fin D) ↦ z p * z q)) 0 fun p _ ↦ by
    rw [show (∑ q : Fin D, (((2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 u 0 ![e p, e q]) •
          fun z : EuclideanSpace ℝ (Fin D) ↦ z p * z q)) =
          fun z ↦ ∑ q : Fin D, ((2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 u 0 ![e p, e q]) *
            (z p * z q) by ext z; simp [smul_eq_mul]]
    exact (ContDiff.sum fun q _ ↦ contDiff_const.mul (hcd_pq p q)).contDiffAt
  rw [h2_eq, hlap2]
  have hsum_pq : (∑ p : Fin D, Δ (∑ q : Fin D,
      (((2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 u 0 ![e p, e q]) •
        fun z : EuclideanSpace ℝ (Fin D) ↦ z p * z q)) 0) =
      ∑ p : Fin D, iteratedFDeriv ℝ 2 u 0 ![e p, e p] := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    obtain ⟨_, hlap_q⟩ := laplacian_finset_sum Finset.univ (fun q : Fin D ↦
      (((2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 u 0 ![e p, e q]) •
        fun z : EuclideanSpace ℝ (Fin D) ↦ z p * z q)) 0 fun q _ ↦
      (contDiff_const.smul (hcd_pq p q)).contDiffAt
    rw [hlap_q]
    have hterm_q : ∀ q : Fin D, Δ (((2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 u 0 ![e p, e q]) •
        fun z : EuclideanSpace ℝ (Fin D) ↦ z p * z q) 0 =
        if p = q then iteratedFDeriv ℝ 2 u 0 ![e p, e p] else 0 := fun q ↦ by
      rw [laplacian_smul ((2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 u 0 ![e p, e q]) (hcd_pq p q).contDiffAt,
        smul_eq_mul, laplacian_coord_mul_coord_zero p q]
      split_ifs with hpq
      · subst hpq; ring
      · simp
    simp_rw [hterm_q, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hsum_pq, ← congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (f := u) e) 0]

/-- Pointwise $O(h^{k+1})$ multivariate Taylor remainder bound along scaled rays `h • x i` for any
function `u` that is $C^{k+1}$ in a neighborhood of `0`. -/
theorem norm_sub_taylorPolySubspace_le {D : ℕ} (u : EuclideanSpace ℝ (Fin D) → ℝ) (k : ℕ)
    (hu : ContDiffAt ℝ (k + 1) u 0) {ι : Type*} [Finite ι]
    (x : ι → EuclideanSpace ℝ (Fin D)) :
    ∃ C > 0, ∃ δ > 0, ∀ h ∈ Set.Ioo (0 : ℝ) δ, ∀ i : ι,
      |u (h • x i) - taylorPolySubspace u k (h • x i)| ≤ C * h ^ (k + 1) := by
  let _ := Fintype.ofFinite ι
  obtain ⟨s, hs_nhds, hs_cd⟩ := hu.contDiffOn (m := k + 1) le_rfl (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs_nhds
  let s₀ := Metric.ball (0 : EuclideanSpace ℝ (Fin D)) (r / 2)
  have hs₀_open : IsOpen s₀ := Metric.isOpen_ball
  have hs₀_sub : s₀ ⊆ Metric.closedBall 0 r := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hz' : ‖z‖ < r / 2 := by simpa [s₀, Metric.mem_ball, dist_zero_right] using hz
    linarith
  have hs₀_cd : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) u s₀ :=
    hs_cd.mono (hs₀_sub.trans hr_sub)
  have hK_cont : ContinuousOn (fun z ↦ ‖iteratedFDeriv ℝ (k + 1) u z‖)
      (Metric.closedBall 0 (r / 4)) := by
    have hsub2 : Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) (r / 4) ⊆ s₀ :=
      fun z hz ↦ by
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        rw [Metric.mem_ball, dist_zero_right]
        linarith
    have hcd2 : ContinuousOn (iteratedFDeriv ℝ (k + 1) u) s₀ :=
      (hs₀_cd.continuousOn_iteratedFDerivWithin (by simp) hs₀_open.uniqueDiffOn).congr
        fun z hz ↦ (iteratedFDerivWithin_of_isOpen (k + 1) hs₀_open hz).symm
    exact (hcd2.mono hsub2).norm
  obtain ⟨z₀, _, hz₀⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin D)) (r / 4)).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self (by positivity)⟩ hK_cont
  set M : ℝ := ‖iteratedFDeriv ℝ (k + 1) u z₀‖
  have hM_nonneg : 0 ≤ M := norm_nonneg _
  set Rx : ℝ := 1 + ∑ i : ι, ‖x i‖
  have hRx_pos : 0 < Rx := by positivity
  have hx_le_Rx : ∀ i : ι, ‖x i‖ ≤ Rx := fun i ↦
    le_trans (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)) (by linarith)
  set δ : ℝ := min 1 ((r / 4) / Rx)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (by linarith) hRx_pos)
  set C : ℝ := 1 + M * Rx ^ (k + 1) / (k.factorial : ℝ)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, δ, hδ_pos, fun h hh i ↦ ?_⟩
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin D) := (ContinuousLinearMap.id ℝ ℝ).smulRight (x i)
  have hL_apply : ∀ t : ℝ, L t = t • x i := fun _ ↦ rfl
  have hIcc_sub : ∀ t ∈ uIcc 0 h, L t ∈ s₀ := fun t ht ↦ by
    rw [Set.uIcc_of_le hh.1.le, Set.mem_Icc] at ht
    rw [Metric.mem_ball, dist_zero_right, hL_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc t * ‖x i‖ ≤ h * Rx := mul_le_mul ht.2 (hx_le_Rx i) (norm_nonneg _) hh.1.le
      _ ≤ ((r / 4) / Rx) * Rx :=
        mul_le_mul_of_nonneg_right (hh.2.trans_le (min_le_right _ _)).le hRx_pos.le
      _ = r / 4 := div_mul_cancel₀ _ hRx_pos.ne'
      _ < r / 2 := by linarith
  have huL_cd : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (u ∘ L) (uIcc 0 h) :=
    hs₀_cd.comp L.contDiff.contDiffOn (fun t ht ↦ hIcc_sub t ht)
  have htay := taylor_integral_remainder huL_cd
  have hchain : ∀ m ≤ k + 1, ∀ t ∈ uIcc 0 h,
      iteratedDerivWithin m (u ∘ L) (uIcc 0 h) t =
        iteratedFDeriv ℝ m u (t • x i) (fun _i : Fin m ↦ x i) := by
    intro m hm t ht
    have hpre_open : IsOpen (L ⁻¹' s₀) := hs₀_open.preimage L.continuous
    have ht_pre : t ∈ L ⁻¹' s₀ := hIcc_sub t ht
    have huL_open_cd : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (u ∘ L) (L ⁻¹' s₀) :=
      hs₀_cd.comp L.contDiff.contDiffOn (fun _ hmem ↦ hmem)
    have huL_at : ContDiffAt ℝ m (u ∘ L) t :=
      (huL_open_cd.contDiffAt (hpre_open.mem_nhds ht_pre)).of_le (by exact_mod_cast hm)
    have ht_icc : t ∈ Set.Icc 0 h := by rwa [Set.uIcc_of_le hh.1.le] at ht
    rw [Set.uIcc_of_le hh.1.le,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hh.1) huL_at ht_icc,
      iteratedDeriv_eq_iteratedFDeriv]
    have hcomp := L.iteratedFDerivWithin_comp_right hs₀_cd hs₀_open.uniqueDiffOn
      hpre_open.uniqueDiffOn ht_pre (i := m) (by exact_mod_cast hm)
    rw [iteratedFDerivWithin_of_isOpen m hpre_open ht_pre,
      iteratedFDerivWithin_of_isOpen m hs₀_open (hIcc_sub t ht)] at hcomp
    simp [hcomp, hL_apply]
  have htay_poly : taylorWithinEval (u ∘ L) k (uIcc 0 h) 0 h =
      taylorPolySubspace u k (h • x i) := by
    rw [taylor_within_apply]
    simp only [sub_zero, smul_eq_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [hchain m (Nat.le_succ_of_le hm_le) 0 Set.left_mem_uIcc, zero_smul]
    have hsmul : (fun _i : Fin m ↦ h • x i) =
        fun a : Fin m ↦ h • (fun _i : Fin m ↦ x i) a := rfl
    simp [hsmul, ContinuousMultilinearMap.map_smul_univ]
    ring
  rw [htay_poly, Function.comp_apply, hL_apply] at htay
  rw [htay]
  have hint_le : ∀ t ∈ uIoc 0 h,
      ‖((h - t) ^ k / (k.factorial : ℝ)) • iteratedDerivWithin (k + 1) (u ∘ L) (uIcc 0 h) t‖ ≤
        (h ^ k / (k.factorial : ℝ)) * (M * Rx ^ (k + 1)) := fun t ht ↦ by
    rw [Set.uIoc_of_le hh.1.le, Set.mem_Ioc] at ht
    have ht_icc : t ∈ uIcc 0 h := by rw [Set.uIcc_of_le hh.1.le]; exact Set.Ioc_subset_Icc_self ht
    rw [hchain (k + 1) le_rfl t ht_icc]
    have hsub_nonneg : 0 ≤ h - t := sub_nonneg.mpr ht.2
    rw [Real.norm_eq_abs, smul_eq_mul, abs_mul,
      abs_of_nonneg (div_nonneg (pow_nonneg hsub_nonneg _) (Nat.cast_nonneg _))]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (div_nonneg (pow_nonneg hh.1.le _) (Nat.cast_nonneg _))
    · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hsub_nonneg (by linarith) k)
        (Nat.cast_nonneg _)
    · have ht_ball : t • x i ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) (r / 4) := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg ht.1.le]
        calc t * ‖x i‖ ≤ h * Rx := mul_le_mul ht.2 (hx_le_Rx i) (norm_nonneg _) hh.1.le
          _ ≤ ((r / 4) / Rx) * Rx :=
            mul_le_mul_of_nonneg_right (hh.2.trans_le (min_le_right _ _)).le hRx_pos.le
          _ = r / 4 := div_mul_cancel₀ _ hRx_pos.ne'
      have hnorm_op : ‖iteratedFDeriv ℝ (k + 1) u (t • x i)‖ ≤ M := hz₀ ht_ball
      have hmap := ContinuousMultilinearMap.le_opNorm
        (iteratedFDeriv ℝ (k + 1) u (t • x i)) (fun _i : Fin (k + 1) ↦ x i)
      rw [Finset.prod_const, Finset.card_fin] at hmap
      have hpow : ‖x i‖ ^ (k + 1) ≤ Rx ^ (k + 1) :=
        pow_le_pow_left₀ (norm_nonneg _) (hx_le_Rx i) _
      calc |iteratedFDeriv ℝ (k + 1) u (t • x i) (fun _i : Fin (k + 1) ↦ x i)|
          = ‖iteratedFDeriv ℝ (k + 1) u (t • x i) (fun _i : Fin (k + 1) ↦ x i)‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ‖iteratedFDeriv ℝ (k + 1) u (t • x i)‖ * ‖x i‖ ^ (k + 1) := hmap
        _ ≤ M * Rx ^ (k + 1) :=
          mul_le_mul hnorm_op hpow (pow_nonneg (norm_nonneg _) _) hM_nonneg
  have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const hint_le
  rw [Real.norm_eq_abs] at hnorm_int
  refine hnorm_int.trans ?_
  have habs_h : |h - 0| = h := by rw [sub_zero, abs_of_pos hh.1]
  rw [habs_h]
  calc ((h ^ k / (k.factorial : ℝ)) * (M * Rx ^ (k + 1))) * h
      = (M * Rx ^ (k + 1) / (k.factorial : ℝ)) * h ^ (k + 1) := by rw [pow_succ]; ring
    _ ≤ C * h ^ (k + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hh.1.le _)

/-- **Exact Taylor-remainder error identity** (Section 3.2, lines 794–799): for `2 ≤ k` and
`h ≠ 0`, under full column rank of `[Ψ  P]`,
$$\Delta_{\mathrm{CLS}}^{(h)} u(\mathbf{0}) - \Delta u(\mathbf{0}) =
\sum_{i \in \iota} w_{A, i}(h) \left(u(h \mathbf{x}_i) - T_k u(h \mathbf{x}_i)\right).$$ -/
theorem clsLaplacianApprox_scaled_sub_laplacian_eq {D k : ℕ} (hk : 2 ≤ k) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (hB : Function.Injective
      (Matrix.fromCols (clsPsiMatrix f c₀ x xHat) (clsPolyMatrix D k x)).mulVec)
    (u : EuclideanSpace ℝ (Fin D) → ℝ) {h : ℝ} (hh : h ≠ 0) :
    clsLaplacianApprox f (c₀ / h ^ 2) k (fun i ↦ h • x i) (fun m ↦ h • xHat m) u - Δ u 0 =
      ∑ i : ι, clsLaplacianWeightsA f (c₀ / h ^ 2) k
        (fun j ↦ h • x j) (fun m ↦ h • xHat m) i *
        (u (h • x i) - taylorPolySubspace u k (h • x i)) := by
  let P := taylorPolySubspace u k
  have hM_inj := injective_mulVec_scaledSaddle hB hh
  have hc_nonneg : 0 ≤ c₀ / h ^ 2 := div_nonneg hc₀ (sq_nonneg h)
  have hP_exact := clsLaplacianApprox_eq_of_mem_euclideanPolySubspace hf hc_nonneg k hM_inj
    (taylorPolySubspace_mem u k)
  rw [← laplacian_taylorPolySubspace_zero u hk, ← hP_exact,
    clsLaplacianApprox_def, clsLaplacianApprox_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [taylorPolySubspace_zero u k]
  ring

/-- **Repaired Theorem 3.1 ( — $(k - 1)$-th Order Laplacian Consistency)**:
for any polynomial degree `1 ≤ k`, any $C^2$ radial profile `f` with `0 ≤ c₀`, any sample and
ghost point configuration whose unscaled sample block
`Matrix.fromCols (clsPsiMatrix f c₀ x xHat) (clsPolyMatrix D k x)` has full column rank, and
any `u` that is $C^{k+1}$ around `0`, the `CLS-GSP` Laplacian approximation under scaling
$x_i^{(h)} = h x_i$, $\hat{x}_m^{(h)} = h \hat{x}_m$, $c_h = c_0 / h^2$ satisfies
$\left|\Delta_{\mathrm{CLS}}^{(h)} u(0) - \Delta u(0)\right| = O(h^{k-1})$ as $h \to 0^+$. -/
theorem clsLaplacianApprox_scaled_consistency {D k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (hB : Function.Injective
      (Matrix.fromCols (clsPsiMatrix f c₀ x xHat) (clsPolyMatrix D k x)).mulVec)
    {u : EuclideanSpace ℝ (Fin D) → ℝ} (hu : ContDiffAt ℝ (k + 1) u 0) :
    ∃ C > 0, ∃ δ > 0, ∀ h ∈ Set.Ioo (0 : ℝ) δ,
      |clsLaplacianApprox f (c₀ / h ^ 2) k (fun i ↦ h • x i) (fun m ↦ h • xHat m) u -
        Δ u 0| ≤ C * h ^ (k - 1) := by
  obtain ⟨Cw, hCw_pos, δw, hδw_pos, hw_bound⟩ :=
    clsLaplacianWeightsA_scaled_bound hf hc₀ k x xHat hB
  obtain ⟨Cr, hCr_pos, δr, hδr_pos, hr_bound⟩ :=
    norm_sub_taylorPolySubspace_le u k hu x
  let P := taylorPolySubspace u k
  have hP_mem : P ∈ RadialBasis.euclideanPolySubspace D k := taylorPolySubspace_mem u k
  have hP_zero : P 0 = u 0 := taylorPolySubspace_zero u k
  let C_rem : ℝ := (Fintype.card ι : ℝ) * Cw * Cr
  have hC_rem_nonneg : 0 ≤ C_rem := by positivity
  have herr_P : ∀ h ∈ Set.Ioo (0 : ℝ) (min δw δr),
      |clsLaplacianApprox f (c₀ / h ^ 2) k (fun i ↦ h • x i) (fun m ↦ h • xHat m) u - Δ P 0| ≤
        C_rem * h ^ (k - 1) := fun h hh ↦ by
    have hh_pos : 0 < h := hh.1
    have hM_inj := injective_mulVec_scaledSaddle hB hh_pos.ne'
    have hc_nonneg : 0 ≤ c₀ / h ^ 2 := div_nonneg hc₀ (sq_nonneg h)
    have hP_exact := clsLaplacianApprox_eq_of_mem_euclideanPolySubspace hf hc_nonneg k hM_inj hP_mem
    have hdiff : clsLaplacianApprox f (c₀ / h ^ 2) k
        (fun i ↦ h • x i) (fun m ↦ h • xHat m) u - Δ P 0 =
        ∑ i : ι, clsLaplacianWeightsA f (c₀ / h ^ 2) k
          (fun j ↦ h • x j) (fun m ↦ h • xHat m) i *
          (u (h • x i) - P (h • x i)) := by
      rw [← hP_exact, clsLaplacianApprox_def, clsLaplacianApprox_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hP_zero]
      ring
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i : ι,
        |clsLaplacianWeightsA f (c₀ / h ^ 2) k (fun j ↦ h • x j) (fun m ↦ h • xHat m) i *
          (u (h • x i) - P (h • x i))| ≤ Cw * Cr * h ^ (k - 1) := fun i ↦ by
      rw [abs_mul]
      have hw_i := hw_bound h ⟨hh.1, lt_of_lt_of_le hh.2 (min_le_left _ _)⟩ i
      have hr_i := hr_bound h ⟨hh.1, lt_of_lt_of_le hh.2 (min_le_right _ _)⟩ i
      calc |clsLaplacianWeightsA f (c₀ / h ^ 2) k
              (fun j ↦ h • x j) (fun m ↦ h • xHat m) i| * |u (h • x i) - P (h • x i)|
          ≤ (Cw * (h⁻¹) ^ 2) * (Cr * h ^ (k + 1)) :=
            mul_le_mul hw_i hr_i (abs_nonneg _) (by positivity)
        _ = Cw * Cr * ((h⁻¹) ^ 2 * h ^ (k + 1)) := by ring
        _ = Cw * Cr * h ^ (k - 1) := by
          congr 1
          obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
          simp only [Nat.add_sub_cancel]
          field_simp [hh_pos.ne']
          rw [← pow_add]
          ring
    calc (∑ i : ι, |clsLaplacianWeightsA f (c₀ / h ^ 2) k
            (fun j ↦ h • x j) (fun m ↦ h • xHat m) i * (u (h • x i) - P (h • x i))|)
        ≤ ∑ _ : ι, Cw * Cr * h ^ (k - 1) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = C_rem * h ^ (k - 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  by_cases hk2 : 2 ≤ k
  · refine ⟨1 + C_rem, by positivity, min δw δr, lt_min hδw_pos hδr_pos, fun h hh ↦ ?_⟩
    rw [← laplacian_taylorPolySubspace_zero u hk2]
    exact (herr_P h hh).trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hh.1.le _))
  · have hk1 : k = 1 := by omega
    subst hk1
    let C : ℝ := 1 + C_rem + |Δ P 0 - Δ u 0|
    refine ⟨C, by positivity, min δw δr, lt_min hδw_pos hδr_pos, fun h hh ↦ ?_⟩
    have htri : |clsLaplacianApprox f (c₀ / h ^ 2) 1
        (fun i ↦ h • x i) (fun m ↦ h • xHat m) u - Δ u 0| ≤
        |clsLaplacianApprox f (c₀ / h ^ 2) 1
          (fun i ↦ h • x i) (fun m ↦ h • xHat m) u - Δ P 0| + |Δ P 0 - Δ u 0| :=
      abs_sub_le _ (Δ P 0) (Δ u 0)
    have h1 := herr_P h hh
    simp only [Nat.sub_self, pow_zero, mul_one] at h1 ⊢
    linarith

/-- **Repaired Theorem 3.1 in `IsConsistentOfOrder` form**: under the hypotheses of
`clsLaplacianApprox_scaled_consistency`, the `CLS-GSP` Laplacian approximation at `0` is
consistent of order `k - 1`. -/
theorem isConsistentOfOrder_clsLaplacianApprox_scaled {D k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (hB : Function.Injective
      (Matrix.fromCols (clsPsiMatrix f c₀ x xHat) (clsPolyMatrix D k x)).mulVec)
    {u : EuclideanSpace ℝ (Fin D) → ℝ} (hu : ContDiffAt ℝ (k + 1) u 0) :
    IsConsistentOfOrder
      (fun h ↦ clsLaplacianApprox f (c₀ / h ^ 2) k (fun i ↦ h • x i) (fun m ↦ h • xHat m) u)
      (Δ u 0) (k - 1) :=
  clsLaplacianApprox_scaled_consistency hk hf hc₀ x xHat hB hu

/-- **General-center Repaired Theorem 3.1**: around any center `x₀ : EuclideanSpace ℝ (Fin D)`,
scaling sample points `x₀ + h • dx i` and ghost points `x₀ + h • dxHat m` with `c_h = c₀ / h ^ 2`
yields a Laplacian approximation consistent of order `k - 1` whenever `u` is $C^{k+1}$ around
`x₀` and `[Ψ  P]` on `(dx, dxHat)` has full column rank. -/
theorem isConsistentOfOrder_clsLaplacianApproxAt_scaled {D k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x₀ : EuclideanSpace ℝ (Fin D)) (dx : ι → EuclideanSpace ℝ (Fin D))
    (dxHat : κ → EuclideanSpace ℝ (Fin D))
    (hB : Function.Injective
      (Matrix.fromCols (clsPsiMatrix f c₀ dx dxHat) (clsPolyMatrix D k dx)).mulVec)
    {u : EuclideanSpace ℝ (Fin D) → ℝ} (hu : ContDiffAt ℝ (k + 1) u x₀) :
    IsConsistentOfOrder
      (fun h ↦ clsLaplacianApproxAt f (c₀ / h ^ 2) k x₀
        (fun i ↦ x₀ + h • dx i) (fun m ↦ x₀ + h • dxHat m) u)
      (Δ u x₀) (k - 1) := by
  let v : EuclideanSpace ℝ (Fin D) → ℝ := fun z ↦ u (z + x₀)
  have hv : ContDiffAt ℝ (k + 1) v 0 := by
    have hcomp : v = u ∘ fun z ↦ z + x₀ := rfl
    have hu0 : ContDiffAt ℝ (k + 1) u ((fun z : EuclideanSpace ℝ (Fin D) ↦ z + x₀) 0) := by
      simpa using hu
    rw [hcomp]
    exact hu0.comp 0 (contDiff_id.add contDiff_const).contDiffAt
  have hlap : Δ v 0 = Δ u x₀ := by
    have h := congrFun (TauCeti.laplacian_comp_add_right u x₀) 0
    simpa [v] using h
  have heq : (fun h ↦ clsLaplacianApproxAt f (c₀ / h ^ 2) k x₀
      (fun i ↦ x₀ + h • dx i) (fun m ↦ x₀ + h • dxHat m) u) =
      fun h ↦ clsLaplacianApprox f (c₀ / h ^ 2) k (fun i ↦ h • dx i) (fun m ↦ h • dxHat m) v := by
    ext h
    rw [clsLaplacianApproxAt_eq_shift]
    simp [v]
  rw [heq, ← hlap]
  exact isConsistentOfOrder_clsLaplacianApprox_scaled hk hf hc₀ dx dxHat hB hv

/-! ### 3. Section 4.2 Superconvergence and Exact Test-Function Laplacians -/

/-- **Extra consistency order for vanishing $(k+1)$-th derivatives** (Section 4.2,
): if `1 ≤ k`, `u` is $C^{k+2}$ around `0`, and
`iteratedFDeriv ℝ (k + 1) u 0 = 0` (as holds for even functions such as
$u_1(x, y) = \exp(-x^2 - y^2)$ when $k$ is even), then `taylorPolySubspace u (k + 1) =
taylorPolySubspace u k` and the `CLS-GSP` Laplacian approximation achieves consistency of order
`k` (one full order higher than `k - 1`). -/
theorem isConsistentOfOrder_succ_of_iteratedFDeriv_eq_zero {D k : ℕ} (hk : 1 ≤ k)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (hB : Function.Injective
      (Matrix.fromCols (clsPsiMatrix f c₀ x xHat) (clsPolyMatrix D k x)).mulVec)
    {u : EuclideanSpace ℝ (Fin D) → ℝ} (hu : ContDiffAt ℝ (k + 2) u 0)
    (hvan : iteratedFDeriv ℝ (k + 1) u 0 = 0) :
    IsConsistentOfOrder
      (fun h ↦ clsLaplacianApprox f (c₀ / h ^ 2) k (fun i ↦ h • x i) (fun m ↦ h • xHat m) u)
      (Δ u 0) k := by
  obtain ⟨Cw, hCw_pos, δw, hδw_pos, hw_bound⟩ :=
    clsLaplacianWeightsA_scaled_bound hf hc₀ k x xHat hB
  obtain ⟨Cr, hCr_pos, δr, hδr_pos, hr_bound⟩ :=
    norm_sub_taylorPolySubspace_le u (k + 1) hu x
  have htay_eq : taylorPolySubspace u (k + 1) = taylorPolySubspace u k := by
    ext z
    rw [taylorPolySubspace_def, Finset.sum_range_succ, hvan]
    simp [taylorPolySubspace_def]
  let P := taylorPolySubspace u k
  have hP_mem : P ∈ RadialBasis.euclideanPolySubspace D k := taylorPolySubspace_mem u k
  have hP_zero : P 0 = u 0 := taylorPolySubspace_zero u k
  let C_rem : ℝ := (Fintype.card ι : ℝ) * Cw * Cr
  have herr_P : ∀ h ∈ Set.Ioo (0 : ℝ) (min δw δr),
      |clsLaplacianApprox f (c₀ / h ^ 2) k (fun i ↦ h • x i) (fun m ↦ h • xHat m) u - Δ P 0| ≤
        C_rem * h ^ k := fun h hh ↦ by
    have hh_pos : 0 < h := hh.1
    have hM_inj := injective_mulVec_scaledSaddle hB hh_pos.ne'
    have hc_nonneg : 0 ≤ c₀ / h ^ 2 := div_nonneg hc₀ (sq_nonneg h)
    have hP_exact := clsLaplacianApprox_eq_of_mem_euclideanPolySubspace hf hc_nonneg k hM_inj hP_mem
    have hdiff : clsLaplacianApprox f (c₀ / h ^ 2) k
        (fun i ↦ h • x i) (fun m ↦ h • xHat m) u - Δ P 0 =
        ∑ i : ι, clsLaplacianWeightsA f (c₀ / h ^ 2) k
          (fun j ↦ h • x j) (fun m ↦ h • xHat m) i *
          (u (h • x i) - P (h • x i)) := by
      rw [← hP_exact, clsLaplacianApprox_def, clsLaplacianApprox_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hP_zero]
      ring
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i : ι,
        |clsLaplacianWeightsA f (c₀ / h ^ 2) k (fun j ↦ h • x j) (fun m ↦ h • xHat m) i *
          (u (h • x i) - P (h • x i))| ≤ Cw * Cr * h ^ k := fun i ↦ by
      rw [abs_mul]
      have hw_i := hw_bound h ⟨hh.1, lt_of_lt_of_le hh.2 (min_le_left _ _)⟩ i
      have hr_i := hr_bound h ⟨hh.1, lt_of_lt_of_le hh.2 (min_le_right _ _)⟩ i
      rw [htay_eq] at hr_i
      calc |clsLaplacianWeightsA f (c₀ / h ^ 2) k
              (fun j ↦ h • x j) (fun m ↦ h • xHat m) i| * |u (h • x i) - P (h • x i)|
          ≤ (Cw * (h⁻¹) ^ 2) * (Cr * h ^ (k + 1 + 1)) :=
            mul_le_mul hw_i hr_i (abs_nonneg _) (by positivity)
        _ = Cw * Cr * ((h⁻¹) ^ 2 * h ^ (k + 2)) := by ring
        _ = Cw * Cr * h ^ k := by
          field_simp [hh_pos.ne']
          rw [← pow_add]
          ring
    calc (∑ i : ι, |clsLaplacianWeightsA f (c₀ / h ^ 2) k
            (fun j ↦ h • x j) (fun m ↦ h • xHat m) i * (u (h • x i) - P (h • x i))|)
        ≤ ∑ _ : ι, Cw * Cr * h ^ k := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = C_rem * h ^ k := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  by_cases hk2 : 2 ≤ k
  · refine ⟨1 + C_rem, by positivity, min δw δr, lt_min hδw_pos hδr_pos, fun h hh ↦ ?_⟩
    rw [← laplacian_taylorPolySubspace_zero u hk2]
    exact (herr_P h hh).trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hh.1.le _))
  · have hk1 : k = 1 := by omega
    subst hk1
    have hP2 : Δ (taylorPolySubspace u 2) 0 = Δ u 0 := laplacian_taylorPolySubspace_zero u le_rfl
    have hP_eq : Δ P 0 = Δ u 0 := by
      have h12 : taylorPolySubspace u 2 = P := htay_eq
      rwa [h12] at hP2
    refine ⟨1 + C_rem, by positivity, min δw δr, lt_min hδw_pos hδr_pos, fun h hh ↦ ?_⟩
    rw [← hP_eq]
    exact (herr_P h hh).trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hh.1.le _))

/-- Every odd-order Fréchet derivative of an even function `u : E → F` (`∀ z, u (-z) = u z`)
vanishes at the origin `0`. -/
theorem iteratedFDeriv_eq_zero_of_even {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F} (heven : ∀ z : E, u (-z) = u z)
    {m : ℕ} (hm : Odd m) : iteratedFDeriv ℝ m u 0 = 0 := by
  let g : E ≃L[ℝ] E := ContinuousLinearEquiv.neg ℝ
  have hcomp : u ∘ g = u := funext fun z ↦ heven z
  have hderiv := g.iteratedFDerivWithin_comp_right u uniqueDiffOn_univ
    (x := (0 : E)) (Set.mem_univ (g 0)) m
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ, hcomp] at hderiv
  simp only [g, ContinuousLinearEquiv.neg_apply, neg_zero] at hderiv
  ext v
  have hv := DFunLike.congr_fun hderiv v
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.neg_apply] at hv
  have hneg : (fun i : Fin m ↦ -v i) = fun i : Fin m ↦ (-1 : ℝ) • v i := by
    ext i; simp
  rw [hneg, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_fin,
    hm.neg_one_pow, neg_one_smul] at hv
  simp only [zero_apply]
  have h2 : (2 : ℝ) • (iteratedFDeriv ℝ m u 0 v) = 0 := by
    rw [two_smul]
    calc iteratedFDeriv ℝ m u 0 v + iteratedFDeriv ℝ m u 0 v
        = -iteratedFDeriv ℝ m u 0 v + iteratedFDeriv ℝ m u 0 v := by rw [← hv]
      _ = 0 := neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Extra consistency order for even functions at even polynomial degree `k`** (Section 4.2,
): if `1 ≤ k` is even, `u` is $C^{k+2}$ around `0`, and
`∀ z, u (-z) = u z`, then `CLS-GSP` achieves consistency of order `k`. -/
theorem isConsistentOfOrder_succ_of_even {D k : ℕ} (hk : 1 ≤ k) (hkeven : Even k)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xHat : κ → EuclideanSpace ℝ (Fin D))
    (hB : Function.Injective
      (Matrix.fromCols (clsPsiMatrix f c₀ x xHat) (clsPolyMatrix D k x)).mulVec)
    {u : EuclideanSpace ℝ (Fin D) → ℝ} (hu : ContDiffAt ℝ (k + 2) u 0)
    (heven : ∀ z, u (-z) = u z) :
    IsConsistentOfOrder
      (fun h ↦ clsLaplacianApprox f (c₀ / h ^ 2) k (fun i ↦ h • x i) (fun m ↦ h • xHat m) u)
      (Δ u 0) k :=
  isConsistentOfOrder_succ_of_iteratedFDeriv_eq_zero hk hf hc₀ x xHat hB hu
    (iteratedFDeriv_eq_zero_of_even heven hkeven.add_one)

end ConsistencyTheorem

end Papers.arxiv_2407_06467
