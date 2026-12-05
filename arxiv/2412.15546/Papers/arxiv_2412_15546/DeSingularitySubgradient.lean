module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Zhao-Rong Lai, Xiaotian Wu, Liangda Fang, Ziliang Chen, and Cheng Li,
   "De-singularity Subgradient for the $q$-th-Powered $\ell_p$-Norm Weber Location Problem",
   arXiv:2412.15546 (v1), https://arxiv.org/abs/2412.15546.
   Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_15546.WeberProperties

import Mathlib.Analysis.Calculus.Deriv.Abs
import TauCeti.Analysis.Convex.Differentiability

/-!
# De-singularity Subgradient Characterization and Fermat Optimality

Characterization of the convex subdifferential $\partial C_{p,q}(y)$ of the $q$-th-powered
$\ell_p$-norm Weber objective `weberCost` across all parameter regimes, the resulting Fermat
optimality criteria at singular and nonsingular points, and one-sided right directional derivatives
at $q = 1$ on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

- `Papers.arxiv_2412_15546.hasDerivWithinAt_weberCost_one_one_Ici`,
  `Papers.arxiv_2412_15546.hasDerivWithinAt_weberCost_one_at_dataPoint_Ici`: one-sided right
  directional derivatives along rays on `Set.Ici 0` when $q = 1$.
- `Papers.arxiv_2412_15546.subdifferential_weberCost_one_one`,
  `Papers.arxiv_2412_15546.subdifferential_weberCost_one_of_notMem_range`,
  `Papers.arxiv_2412_15546.subdifferential_weberCost_one_at_dataPoint`,
  `Papers.arxiv_2412_15546.subdifferential_weberCost_of_one_lt_q`: exact characterization of
  `TauCeti.subdifferential` for `weberCost p q x ξ` across $p = q = 1$, $1 < p$ away from data
  points, $1 < p$ at a data point, and $1 < p, 1 < q$.
- `Papers.arxiv_2412_15546.isMinOn_weberCost_one_one_iff`,
  `Papers.arxiv_2412_15546.isMinOn_weberCost_one_of_notMem_range_iff`,
  `Papers.arxiv_2412_15546.isMinOn_weberCost_one_at_dataPoint_iff`,
  `Papers.arxiv_2412_15546.isMinOn_weberCost_of_one_lt_q_iff`: Fermat optimality
  characterizations of global minimizers of `weberCost`.

## Source correspondence

- `arXiv:2412.15546v1` (`AAAI_qppnwaws.tex`):
  - Section 3.2 & Supplementary Section B.3: `subdifferential_weberCost_*` and
    `isMinOn_weberCost_*_iff`.
  - Supplementary Section B.4:
    `hasDerivWithinAt_weberCost_*_Ici`.

## Formalization Notes

None (see `Papers.arxiv_2412_15546.SingularDescent` for the Theorem 5 $p = q = 1$ singular
descent direction erratum).
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2412_15546

/-! ### Auxiliary Subdifferential and Directional Calculus Helpers -/

section Helpers

private lemma subdifferential_eq_singleton_of_convexOn_hasGradientAt {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g y : EuclideanSpace ℝ (Fin d)}
    (hconv : ConvexOn ℝ Set.univ f) (hg : HasGradientAt f g y) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ (f z : EReal)) y = {g} := by
  ext v
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hv
    have hdom : ∀ᶠ x' in 𝓝 y, (f x' : EReal) ≠ ⊤ :=
      Eventually.of_forall fun _ ↦ EReal.coe_ne_top _
    have hdiff : DifferentiableAt ℝ (fun x' ↦ (f x' : EReal).toReal) y := by
      simpa only [EReal.toReal_coe] using hg.differentiableAt
    have hgv := TauCeti.hasGradientAt_toReal_of_mem_subdifferential hv hdom hdiff
    have hgv' : HasGradientAt f v y := by simpa only [EReal.toReal_coe] using hgv
    exact hgv'.unique hg
  · rintro rfl
    have hepi : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | (f p.1 : EReal) ≤ p.2} := by
      simpa only [Set.mem_univ, ite_true] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hconv
    have hdiff : DifferentiableAt ℝ (fun x' ↦ (f x' : EReal).toReal) y := by
      simpa only [EReal.toReal_coe] using hg.differentiableAt
    have hmem := TauCeti.gradient_toReal_mem_subdifferential hepi
      (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _) hdiff
    simpa only [EReal.toReal_coe, hg.gradient] using hmem

/-- Coordinate formula for `desingSubgrad 1 1 x ξ y t` as a sign sum over nonsingular points. -/
theorem desingSubgrad_one_one_apply {m d : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (ξ : Fin m → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (t : Fin d) :
    desingSubgrad 1 1 x ξ y t =
      ∑ i ∈ (singularPoints x y t)ᶜ, ξ i * (SignType.sign (y t - x i t) : ℝ) := by
  rw [desingSubgrad_apply]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hne : y t - x i t ≠ 0 := sub_ne_zero.2 <| by
    simpa [mem_singularPoints_iff] using hi
  have habs : 0 < |y t - x i t| := abs_pos.2 hne
  rw [sub_self, Real.rpow_zero, one_mul, mul_one, show (1 - 2 : ℝ) = -1 by norm_num,
    Real.rpow_neg_one, mul_assoc]
  congr 1
  calc |y t - x i t|⁻¹ * (y t - x i t)
      = |y t - x i t|⁻¹ * (|y t - x i t| * (SignType.sign (y t - x i t) : ℝ)) := by
        rw [abs_mul_sign]
    _ = (|y t - x i t|⁻¹ * |y t - x i t|) * (SignType.sign (y t - x i t) : ℝ) := by ring
    _ = (SignType.sign (y t - x i t) : ℝ) := by rw [inv_mul_cancel₀ habs.ne', one_mul]

/-- Coordinate decomposition of `weberCost 1 1 x ξ z`. -/
theorem weberCost_one_one_eq_sum_coords {m d : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (ξ : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    weberCost 1 1 x ξ z = ∑ t : Fin d, ∑ i : Fin m, ξ i * |z t - x i t| := by
  rw [weberCost_def]
  simp_rw [Real.rpow_one, lpNorm_one, PiLp.sub_apply, Finset.mul_sum]
  exact Finset.sum_comm

private noncomputable def weberCostExcl {m d : ℕ} (p : ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (ξ : Fin m → ℝ) (l : Fin m)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i ∈ ({l} : Finset (Fin m))ᶜ, ξ i * lpNorm p (z - x i)

private lemma weberCost_one_eq_excl_add {m d : ℕ} (p : ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (ξ : Fin m → ℝ) (l : Fin m)
    (z : EuclideanSpace ℝ (Fin d)) :
    weberCost p 1 x ξ z = weberCostExcl p x ξ l z + ξ l * lpNorm p (z - x l) := by
  rw [weberCost_def, weberCostExcl]
  simp_rw [Real.rpow_one]
  rw [← Finset.sum_add_sum_compl ({l} : Finset (Fin m))]
  simp only [Finset.sum_singleton]
  ring

private lemma convexOn_weberCostExcl {m d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) {ξ : Fin m → ℝ} (hξ : ∀ i, 0 ≤ ξ i) (l : Fin m) :
    ConvexOn ℝ Set.univ (weberCostExcl p x ξ l) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [weberCostExcl, smul_eq_mul]
  calc ∑ i ∈ ({l} : Finset (Fin m))ᶜ, ξ i * lpNorm p ((a • u + b • v) - x i)
      ≤ ∑ i ∈ ({l} : Finset (Fin m))ᶜ,
          ξ i * (a * lpNorm p (u - x i) + b * lpNorm p (v - x i)) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hξ i)
        have hsub : (a • u + b • v) - x i = a • (u - x i) + b • (v - x i) := by
          calc (a • u + b • v) - x i = (a • u + b • v) - (a + b) • x i := by rw [hab, one_smul]
            _ = a • (u - x i) + b • (v - x i) := by rw [add_smul, smul_sub, smul_sub]; abel
        rw [hsub]
        simpa only [smul_eq_mul] using
          (convexOn_lpNorm hp).2 (mem_univ (u - x i)) (mem_univ (v - x i)) ha hb hab
    _ = a * ∑ i ∈ ({l} : Finset (Fin m))ᶜ, ξ i * lpNorm p (u - x i) +
          b * ∑ i ∈ ({l} : Finset (Fin m))ᶜ, ξ i * lpNorm p (v - x i) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hasGradientAt_weberCostExcl {m d : ℕ} {p : ℝ} (hp : 1 < p)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (hinj : Function.Injective x)
    (ξ : Fin m → ℝ) (l : Fin m) :
    HasGradientAt (weberCostExcl p x ξ l) (desingSubgrad p 1 x ξ (x l)) (x l) := by
  let g' : Fin m → EuclideanSpace ℝ (Fin d) := fun i ↦
    WithLp.toLp 2 fun t ↦
      if x l t = x i t then 0
      else 1 * lpNorm p (x l - x i) ^ (1 - p) * |x l t - x i t| ^ (p - 2) * (x l t - x i t)
  have hterm : ∀ i ∈ ({l} : Finset (Fin m))ᶜ,
      HasGradientAt (fun z ↦ lpNorm p (z - x i)) (g' i) (x l) := by
    intro i hi
    have hne_idx : i ≠ l := by simpa using hi
    have hne : x l ≠ x i := fun heq ↦ hne_idx (hinj heq.symm)
    simpa only [Real.rpow_one] using
      hasGradientAt_lpNorm_rpow_of_ne hp.le le_rfl (Or.inl ⟨hp, hne⟩)
  have hsum_fderiv :
      HasFDerivAt (weberCostExcl p x ξ l)
        (∑ i ∈ ({l} : Finset (Fin m))ᶜ,
          ξ i • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (g' i)) (x l) := by
    convert HasFDerivAt.sum fun i hi ↦ (hterm i hi).hasFDerivAt.const_smul (ξ i) using 1
    ext z
    simp [weberCostExcl, smul_eq_mul]
  have hgrad_eq : ∑ i ∈ ({l} : Finset (Fin m))ᶜ, ξ i • g' i = desingSubgrad p 1 x ξ (x l) := by
    ext t
    rw [WithLp.ofLp_sum, Finset.sum_apply, desingSubgrad_apply]
    have hsub : (singularPoints x (x l) t)ᶜ ⊆ ({l} : Finset (Fin m))ᶜ := by
      intro i hi
      simp only [Finset.mem_compl, Finset.mem_singleton, mem_singularPoints_iff] at hi ⊢
      rintro rfl
      exact hi rfl
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : x l t ≠ x i t := by simpa [mem_singularPoints_iff] using hi
      simp only [PiLp.smul_apply, smul_eq_mul, g', hne, ↓reduceIte]
      ring
    · intro i _ hi'
      have heq : x l t = x i t := by
        by_contra hne
        exact hi' (Finset.mem_compl.2 (by simpa [mem_singularPoints_iff] using hne))
      simp [g', heq]
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hsum_fderiv.congr_fderiv ?_
  rw [← hgrad_eq, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm

end Helpers

/-! ### One-Sided Directional Derivatives -/

section DirectionalDerivatives

/-- Right directional derivative of `lam ↦ weberCost 1 1 x ξ (y + lam • dir)` at `lam = 0` on
`Ici 0`. -/
theorem hasDerivWithinAt_weberCost_one_one_Ici {m d : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (ξ : Fin m → ℝ)
    (y dir : EuclideanSpace ℝ (Fin d)) :
    HasDerivWithinAt (fun lam : ℝ ↦ weberCost 1 1 x ξ (y + lam • dir))
      (⟪desingSubgrad 1 1 x ξ y, dir⟫_ℝ + ∑ t : Fin d, singularWeightSum 1 x ξ y t * |dir t|)
      (Ici 0) 0 := by
  have hterm : ∀ (t : Fin d) (i : Fin m),
      HasDerivWithinAt (fun lam : ℝ ↦ ξ i * |y t + lam * dir t - x i t|)
        (if y t = x i t then ξ i * |dir t|
         else ξ i * (SignType.sign (y t - x i t) : ℝ) * dir t) (Ici 0) 0 := by
    intro t i
    by_cases heq : y t = x i t
    · simp only [heq, ↓reduceIte]
      have hd : HasDerivWithinAt (fun lam : ℝ ↦ ξ i * (lam * |dir t|)) (ξ i * |dir t|)
          (Ici 0) 0 := by
        convert ((hasDerivAt_id' (0 : ℝ)).const_mul (ξ i * |dir t|)).hasDerivWithinAt using 1
        · ext lam; ring
        · ring
      refine hd.congr (fun lam hlam ↦ ?_) (by simp)
      rw [show (x i t + lam * dir t - x i t) = lam * dir t by ring, abs_mul, abs_of_nonneg hlam]
    · simp only [heq, ↓reduceIte]
      have hne : y t - x i t ≠ 0 := sub_ne_zero.2 heq
      have hlin : HasDerivAt (fun lam : ℝ ↦ y t + lam * dir t - x i t) (dir t) 0 := by
        convert ((hasDerivAt_id' (0 : ℝ)).const_mul (dir t)).const_add (y t - x i t) using 1
        · ext lam; ring
        · ring
      have habs : HasDerivAt (fun lam : ℝ ↦ |y t + lam * dir t - x i t|)
          ((SignType.sign (y t - x i t) : ℝ) * dir t) 0 := by
        have h0 : y t + 0 * dir t - x i t = y t - x i t := by ring
        convert (h0 ▸ hasDerivAt_abs hne).comp 0 hlin using 1
        · rfl
        · rw [h0]
      refine (habs.const_mul (ξ i)).hasDerivWithinAt.congr_deriv ?_
      ring
  have hsum : HasDerivWithinAt
      (fun lam : ℝ ↦ ∑ t : Fin d, ∑ i : Fin m, ξ i * |y t + lam * dir t - x i t|)
      (∑ t : Fin d, ∑ i : Fin m,
        if y t = x i t then ξ i * |dir t|
        else ξ i * (SignType.sign (y t - x i t) : ℝ) * dir t) (Ici 0) 0 := by
    have ht : ∀ t ∈ (Finset.univ : Finset (Fin d)),
        HasDerivWithinAt (fun lam : ℝ ↦ ∑ i : Fin m, ξ i * |y t + lam * dir t - x i t|)
          (∑ i : Fin m,
            if y t = x i t then ξ i * |dir t|
            else ξ i * (SignType.sign (y t - x i t) : ℝ) * dir t) (Ici 0) 0 := by
      intro t _
      convert HasDerivWithinAt.sum fun i (_ : i ∈ Finset.univ) ↦ hterm t i using 1
      ext lam; simp
    convert HasDerivWithinAt.sum ht using 1
    ext lam; simp
  have hfn : (fun lam : ℝ ↦ weberCost 1 1 x ξ (y + lam • dir)) =
      fun lam : ℝ ↦ ∑ t : Fin d, ∑ i : Fin m, ξ i * |y t + lam * dir t - x i t| := by
    ext lam
    rw [weberCost_one_one_eq_sum_coords]
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hfn]
  refine hsum.congr_deriv ?_
  rw [PiLp.inner_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.sum_add_sum_compl (singularPoints x y t)]
  have hs1 : ∑ i ∈ singularPoints x y t,
      (if y t = x i t then ξ i * |dir t|
       else ξ i * (SignType.sign (y t - x i t) : ℝ) * dir t) =
      singularWeightSum 1 x ξ y t * |dir t| := by
    rw [singularWeightSum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mem_singularPoints_iff] at hi; simp [hi]
  have hs2 : ∑ i ∈ (singularPoints x y t)ᶜ,
      (if y t = x i t then ξ i * |dir t|
       else ξ i * (SignType.sign (y t - x i t) : ℝ) * dir t) =
      ⟪desingSubgrad 1 1 x ξ y t, dir t⟫_ℝ := by
    rw [RCLike.inner_apply, conj_trivial, desingSubgrad_one_one_apply, mul_comm (dir t),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : y t ≠ x i t := by simpa [mem_singularPoints_iff] using hi
    simp [hne]
  rw [hs1, hs2, add_comm]

/-- Right directional derivative of `lam ↦ weberCost p 1 x ξ (x l + lam • dir)` at `lam = 0` on
`Ici 0` when `1 < p` and `x` is injective. -/
theorem hasDerivWithinAt_weberCost_one_at_dataPoint_Ici {m d : ℕ} {p : ℝ} (hp : 1 < p)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (hinj : Function.Injective x) (ξ : Fin m → ℝ)
    (l : Fin m) (dir : EuclideanSpace ℝ (Fin d)) :
    HasDerivWithinAt (fun lam : ℝ ↦ weberCost p 1 x ξ (x l + lam • dir))
      (⟪desingSubgrad p 1 x ξ (x l), dir⟫_ℝ + ξ l * lpNorm p dir) (Ici 0) 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hgradR := hasGradientAt_weberCostExcl hp x hinj ξ l
  have hlineR : HasDerivWithinAt (fun lam : ℝ ↦ weberCostExcl p x ξ l (x l + lam • dir))
      ⟪desingSubgrad p 1 x ξ (x l), dir⟫_ℝ (Ici 0) 0 := by
    have hd := hgradR.hasFDerivAt.hasLineDerivAt dir
    dsimp only [HasLineDerivAt] at hd
    have hd' : HasDerivAt (fun lam : ℝ ↦ weberCostExcl p x ξ l (x l + lam • dir))
        ⟪desingSubgrad p 1 x ξ (x l), dir⟫_ℝ 0 := by
      simpa only [InnerProductSpace.toDual_apply_apply] using hd
    exact hd'.hasDerivWithinAt
  have hlineL : HasDerivWithinAt (fun lam : ℝ ↦ ξ l * (lam * lpNorm p dir))
      (ξ l * lpNorm p dir) (Ici 0) 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).const_mul (ξ l * lpNorm p dir)).hasDerivWithinAt using 1
    · ext lam; ring
    · ring
  refine (hlineR.fun_add hlineL).congr (fun lam hlam ↦ ?_) ?_
  · rw [weberCost_one_eq_excl_add p x ξ l (x l + lam • dir), add_sub_cancel_left, lpNorm_smul hp0,
      abs_of_nonneg hlam]
  · rw [weberCost_one_eq_excl_add p x ξ l (x l + 0 • dir)]
    simp

end DirectionalDerivatives

/-! ### Theorem 4: Subdifferential Characterization of `weberCost` -/

section SubdifferentialCharacterization

/-- For `p = q = 1` and nonnegative weights, the subdifferential of `weberCost 1 1 x ξ` at `y`
consists of `desingSubgrad 1 1 x ξ y + u` where `|u t| ≤ singularWeightSum 1 x ξ y t` on every
coordinate `t`. -/
theorem subdifferential_weberCost_one_one {m d : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin d)) {ξ : Fin m → ℝ} (hξ : ∀ i, 0 ≤ ξ i)
    (y : EuclideanSpace ℝ (Fin d)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ (weberCost 1 1 x ξ z : EReal)) y =
      {v | ∃ u : EuclideanSpace ℝ (Fin d),
        (∀ t : Fin d,
          -singularWeightSum 1 x ξ y t ≤ u t ∧ u t ≤ singularWeightSum 1 x ξ y t) ∧
        v = desingSubgrad 1 1 x ξ y + u} := by
  ext v
  simp only [Set.mem_ofPred_eq, TauCeti.mem_subdifferential_coe_iff, innerₗ_apply_apply]
  constructor
  · intro hv
    refine ⟨v - desingSubgrad 1 1 x ξ y, fun t ↦ ?_, by abel⟩
    have hdir (dir : EuclideanSpace ℝ (Fin d)) :
        ⟪dir, v⟫_ℝ ≤ ⟪desingSubgrad 1 1 x ξ y, dir⟫_ℝ +
          ∑ s : Fin d, singularWeightSum 1 x ξ y s * |dir s| := by
      have htend := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl 0)).1
        (hasDerivWithinAt_weberCost_one_one_Ici x ξ y dir).Ioi_of_Ici
      refine ge_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
      have hz := hv (y + lam • dir)
      rw [add_sub_cancel_left, inner_smul_left, RCLike.conj_to_real] at hz
      rw [slope_def_field, sub_zero, zero_smul, add_zero, le_div_iff₀ hlam]
      linarith
    have hinner_single (w : EuclideanSpace ℝ (Fin d)) :
        ⟪EuclideanSpace.single t (1 : ℝ), w⟫_ℝ = w t := by
      rw [PiLp.inner_apply]
      simp [RCLike.inner_apply, PiLp.single_apply]
    have hsum_single :
        ∑ s : Fin d, singularWeightSum 1 x ξ y s * |(EuclideanSpace.single t (1 : ℝ)) s| =
          singularWeightSum 1 x ξ y t := by
      simp [PiLp.single_apply, apply_ite abs]
    have hpos := hdir (EuclideanSpace.single t (1 : ℝ))
    have hneg := hdir (-EuclideanSpace.single t (1 : ℝ))
    simp only [inner_neg_left, inner_neg_right, PiLp.neg_apply, abs_neg, hinner_single,
      hsum_single] at hpos hneg
    rw [real_inner_comm, hinner_single] at hpos hneg
    rw [PiLp.sub_apply]
    constructor <;> linarith
  · rintro ⟨u, hu, rfl⟩ z
    rw [weberCost_one_one_eq_sum_coords, weberCost_one_one_eq_sum_coords, PiLp.inner_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.add_apply]
    rw [← Finset.sum_add_sum_compl (singularPoints x y t) (fun i ↦ ξ i * |y t - x i t|),
      ← Finset.sum_add_sum_compl (singularPoints x y t) (fun i ↦ ξ i * |z t - x i t|)]
    have hsing_y : ∑ i ∈ singularPoints x y t, ξ i * |y t - x i t| = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [mem_singularPoints_iff] at hi; simp [hi]
    have hsing_le : (z t - y t) * u t ≤ ∑ i ∈ singularPoints x y t, ξ i * |z t - x i t| := by
      have hub : |u t| ≤ singularWeightSum 1 x ξ y t := abs_le.2 (hu t)
      calc (z t - y t) * u t ≤ |(z t - y t) * u t| := le_abs_self _
        _ = |z t - y t| * |u t| := abs_mul _ _
        _ ≤ |z t - y t| * singularWeightSum 1 x ξ y t :=
          mul_le_mul_of_nonneg_left hub (abs_nonneg _)
        _ = ∑ i ∈ singularPoints x y t, ξ i * |z t - x i t| := by
          rw [singularWeightSum_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [mem_singularPoints_iff] at hi; simp [hi, mul_comm]
    have hnonsing_le :
        (∑ i ∈ (singularPoints x y t)ᶜ, ξ i * |y t - x i t|) +
          (z t - y t) * desingSubgrad 1 1 x ξ y t ≤
          ∑ i ∈ (singularPoints x y t)ᶜ, ξ i * |z t - x i t| := by
      rw [desingSubgrad_one_one_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hne : y t - x i t ≠ 0 := sub_ne_zero.2 <| by
        simpa [mem_singularPoints_iff] using hi
      have hsign_abs : |(SignType.sign (y t - x i t) : ℝ)| = 1 := by
        rcases hne.lt_or_gt with hlt | hgt
        · simp [sign_neg hlt]
        · simp [sign_pos hgt]
      calc ξ i * |y t - x i t| + (z t - y t) * (ξ i * (SignType.sign (y t - x i t) : ℝ))
          = ξ i * ((SignType.sign (y t - x i t) : ℝ) * (z t - x i t)) := by
            rw [← sign_mul_self (y t - x i t)]; ring
        _ ≤ ξ i * |(SignType.sign (y t - x i t) : ℝ) * (z t - x i t)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (hξ i)
        _ = ξ i * |z t - x i t| := by rw [abs_mul, hsign_abs, one_mul]
    rw [hsing_y, zero_add]
    linarith

/-- For `1 < p`, `q = 1`, nonnegative weights, and `y ∉ Set.range x`, the subdifferential of
`weberCost p 1 x ξ` at `y` is `{desingSubgrad p 1 x ξ y}`. -/
theorem subdifferential_weberCost_one_of_notMem_range {m d : ℕ} {p : ℝ} (hp : 1 < p)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) {ξ : Fin m → ℝ} (hξ : ∀ i, 0 ≤ ξ i)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∉ Set.range x) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ (weberCost p 1 x ξ z : EReal)) y =
      {desingSubgrad p 1 x ξ y} :=
  subdifferential_eq_singleton_of_convexOn_hasGradientAt
    (convexOn_weberCost hp.le le_rfl x hξ)
    (hasGradientAt_weberCost_of_notMem_range hp le_rfl x ξ hy)

/-- For Hölder conjugates `p, r`, injective data points `x`, and positive weights `ξ`, the
subdifferential of `weberCost p 1 x ξ` at a data point `x l` consists of
`desingSubgrad p 1 x ξ (x l) + ξ l • b` with `lpNorm r b ≤ 1`. -/
theorem subdifferential_weberCost_one_at_dataPoint {m d : ℕ} {p r : ℝ}
    (hp : p.HolderConjugate r) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (hinj : Function.Injective x) {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) (l : Fin m) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ (weberCost p 1 x ξ z : EReal)) (x l) =
      {v | ∃ b : EuclideanSpace ℝ (Fin d),
        lpNorm r b ≤ 1 ∧ v = desingSubgrad p 1 x ξ (x l) + ξ l • b} := by
  have hgradR := hasGradientAt_weberCostExcl hp.lt x hinj ξ l
  have hconvR := convexOn_weberCostExcl hp.lt.le x (fun i ↦ (hξ i).le) l
  have hR_ineq : ∀ z : EuclideanSpace ℝ (Fin d),
      weberCostExcl p x ξ l (x l) + ⟪z - x l, desingSubgrad p 1 x ξ (x l)⟫_ℝ ≤
        weberCostExcl p x ξ l z := by
    intro z
    have htan := hconvR.inner_gradient_sub_le hgradR.differentiableAt z
    rw [hgradR.gradient, real_inner_comm] at htan
    linarith
  ext v
  simp only [Set.mem_ofPred_eq, TauCeti.mem_subdifferential_coe_iff, innerₗ_apply_apply]
  constructor
  · intro hv
    refine ⟨(ξ l)⁻¹ • (v - desingSubgrad p 1 x ξ (x l)), ?_, ?_⟩
    · have hsub_norm : (ξ l)⁻¹ • (v - desingSubgrad p 1 x ξ (x l)) ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
            (fun z ↦ (lpNorm p (z - x l) : EReal)) (x l) := by
        rw [TauCeti.mem_subdifferential_coe_iff]
        intro z
        simp only [sub_self, lpNorm_zero, zero_add, innerₗ_apply_apply]
        have hline : HasDerivAt (fun s : ℝ ↦ weberCostExcl p x ξ l (x l + s • (z - x l)))
            ⟪desingSubgrad p 1 x ξ (x l), z - x l⟫_ℝ 0 := by
          have hd := hgradR.hasFDerivAt.hasLineDerivAt (z - x l)
          dsimp only [HasLineDerivAt] at hd
          simpa only [InnerProductSpace.toDual_apply_apply] using hd
        have htend : Tendsto
            (fun s : ℝ ↦ s⁻¹ * (weberCostExcl p x ξ l (x l + s • (z - x l)) -
              weberCostExcl p x ξ l (x l)) + ξ l * lpNorm p (z - x l))
            (𝓝[>] 0)
            (𝓝 (⟪desingSubgrad p 1 x ξ (x l), z - x l⟫_ℝ + ξ l * lpNorm p (z - x l))) := by
          have hslope : Tendsto
              (fun s : ℝ ↦ s⁻¹ • (weberCostExcl p x ξ l (x l + s • (z - x l)) -
                weberCostExcl p x ξ l (x l)))
              (𝓝[>] 0) (𝓝 ⟪desingSubgrad p 1 x ξ (x l), z - x l⟫_ℝ) := by
            simpa only [zero_add, zero_smul, add_zero] using hline.tendsto_slope_zero_right
          simpa only [smul_eq_mul] using hslope.add tendsto_const_nhds
        have hev : ∀ᶠ s : ℝ in 𝓝[>] 0,
            ⟪z - x l, v⟫_ℝ ≤
              s⁻¹ * (weberCostExcl p x ξ l (x l + s • (z - x l)) -
                weberCostExcl p x ξ l (x l)) + ξ l * lpNorm p (z - x l) := by
          filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
          have hzs := hv (x l + s • (z - x l))
          rw [weberCost_one_eq_excl_add p x ξ l (x l),
            weberCost_one_eq_excl_add p x ξ l (x l + s • (z - x l))] at hzs
          simp only [sub_self, lpNorm_zero, mul_zero, add_zero, add_sub_cancel_left,
            inner_smul_left, RCLike.conj_to_real, lpNorm_smul hp.pos, abs_of_pos hs] at hzs
          set D : ℝ :=
            weberCostExcl p x ξ l (x l + s • (z - x l)) - weberCostExcl p x ξ l (x l)
          set c : ℝ := ξ l * lpNorm p (z - x l)
          have hinv := mul_le_mul_of_nonneg_left (by linarith : s * ⟪z - x l, v⟫_ℝ ≤ D + s * c)
            (inv_pos.2 hs).le
          rwa [mul_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul, one_mul] at hinv
        have hle := ge_of_tendsto htend hev
        rw [inner_smul_right, inner_sub_right]
        have hdiff_le : ⟪z - x l, v⟫_ℝ - ⟪z - x l, desingSubgrad p 1 x ξ (x l)⟫_ℝ ≤
            ξ l * lpNorm p (z - x l) := by
          linarith [real_inner_comm (desingSubgrad p 1 x ξ (x l)) (z - x l)]
        calc (ξ l)⁻¹ * (⟪z - x l, v⟫_ℝ - ⟪z - x l, desingSubgrad p 1 x ξ (x l)⟫_ℝ)
            ≤ (ξ l)⁻¹ * (ξ l * lpNorm p (z - x l)) :=
              mul_le_mul_of_nonneg_left hdiff_le (inv_pos.2 (hξ l)).le
          _ = lpNorm p (z - x l) := by rw [← mul_assoc, inv_mul_cancel₀ (hξ l).ne', one_mul]
      rwa [subdifferential_lpNorm_sub_self hp (x l)] at hsub_norm
    · rw [smul_smul, mul_inv_cancel₀ (hξ l).ne', one_smul]
      abel
  · rintro ⟨b, hb, rfl⟩ z
    have hmem_b : b ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun w ↦ (lpNorm p (w - x l) : EReal)) (x l) := by
      rw [subdifferential_lpNorm_sub_self hp (x l)]
      exact hb
    rw [TauCeti.mem_subdifferential_coe_iff] at hmem_b
    have hb_ineq : ⟪z - x l, b⟫_ℝ ≤ lpNorm p (z - x l) := by
      simpa only [sub_self, lpNorm_zero, zero_add, innerₗ_apply_apply] using hmem_b z
    have hb_scaled : ξ l * ⟪z - x l, b⟫_ℝ ≤ ξ l * lpNorm p (z - x l) :=
      mul_le_mul_of_nonneg_left hb_ineq (hξ l).le
    rw [weberCost_one_eq_excl_add p x ξ l (x l), weberCost_one_eq_excl_add p x ξ l z,
      inner_add_right, inner_smul_right]
    simp only [sub_self, lpNorm_zero, mul_zero, add_zero]
    linarith [hR_ineq z]

/-- For `1 < p`, `1 < q`, and nonnegative weights, the subdifferential of `weberCost p q x ξ` at
every point `y` (singular or nonsingular) is `{desingSubgrad p q x ξ y}`. -/
theorem subdifferential_weberCost_of_one_lt_q {m d : ℕ} {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) {ξ : Fin m → ℝ} (hξ : ∀ i, 0 ≤ ξ i)
    (y : EuclideanSpace ℝ (Fin d)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ (weberCost p q x ξ z : EReal)) y =
      {desingSubgrad p q x ξ y} :=
  subdifferential_eq_singleton_of_convexOn_hasGradientAt
    (convexOn_weberCost hp.le hq.le x hξ)
    (hasGradientAt_weberCost_of_one_lt_q hp hq x ξ y)

end SubdifferentialCharacterization

/-! ### Fermat Optimality Criteria -/

section OptimalityCriteria

/-- For `p = q = 1` and nonnegative weights, `y` minimizes `weberCost 1 1 x ξ` if and only if
`|desingSubgrad 1 1 x ξ y t| ≤ singularWeightSum 1 x ξ y t` for every coordinate `t`. -/
theorem isMinOn_weberCost_one_one_iff {m d : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin d)) {ξ : Fin m → ℝ} (hξ : ∀ i, 0 ≤ ξ i)
    (y : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (weberCost 1 1 x ξ) Set.univ y ↔
      ∀ t : Fin d, |desingSubgrad 1 1 x ξ y t| ≤ singularWeightSum 1 x ξ y t := by
  rw [isMinOn_weberCost_iff_zero_mem_subdifferential, subdifferential_weberCost_one_one x hξ y]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, hu, hu_eq⟩ t
    have hut : u t = -desingSubgrad 1 1 x ξ y t := by
      have h0 : (0 : EuclideanSpace ℝ (Fin d)) t = (desingSubgrad 1 1 x ξ y + u) t :=
        congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w t) hu_eq
      simp only [PiLp.zero_apply, PiLp.add_apply] at h0
      linarith
    have hut' := hu t
    rw [hut] at hut'
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · intro h
    refine ⟨-desingSubgrad 1 1 x ξ y, fun t ↦ ?_, by simp⟩
    have ht := abs_le.1 (h t)
    simp only [PiLp.neg_apply]
    exact ⟨by linarith, by linarith⟩

/-- For `1 < p`, `q = 1`, nonnegative weights, and `y ∉ Set.range x`, `y` minimizes
`weberCost p 1 x ξ` if and only if `desingSubgrad p 1 x ξ y = 0`. -/
theorem isMinOn_weberCost_one_of_notMem_range_iff {m d : ℕ} {p : ℝ} (hp : 1 < p)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) {ξ : Fin m → ℝ} (hξ : ∀ i, 0 ≤ ξ i)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∉ Set.range x) :
    IsMinOn (weberCost p 1 x ξ) Set.univ y ↔ desingSubgrad p 1 x ξ y = 0 := by
  rw [isMinOn_weberCost_iff_zero_mem_subdifferential,
    subdifferential_weberCost_one_of_notMem_range hp x hξ hy, Set.mem_singleton_iff, eq_comm]

/-- For Hölder conjugates `p, r`, injective data points `x`, and positive weights `ξ`, a data point
`x l` minimizes `weberCost p 1 x ξ` if and only if `lpNorm r (desingSubgrad p 1 x ξ (x l)) ≤ ξ l`.
-/
theorem isMinOn_weberCost_one_at_dataPoint_iff {m d : ℕ} {p r : ℝ}
    (hp : p.HolderConjugate r) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (hinj : Function.Injective x) {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) (l : Fin m) :
    IsMinOn (weberCost p 1 x ξ) Set.univ (x l) ↔
      lpNorm r (desingSubgrad p 1 x ξ (x l)) ≤ ξ l := by
  rw [isMinOn_weberCost_iff_zero_mem_subdifferential,
    subdifferential_weberCost_one_at_dataPoint hp x hinj hξ l]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b, hb, hzero⟩
    have hg : desingSubgrad p 1 x ξ (x l) = (-ξ l) • b := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hzero.symm
    rw [hg, lpNorm_smul hp.symm.pos, abs_neg, abs_of_pos (hξ l)]
    exact (mul_le_of_le_one_right (hξ l).le hb)
  · intro hle
    refine ⟨(-(ξ l)⁻¹) • desingSubgrad p 1 x ξ (x l), ?_, ?_⟩
    · rw [lpNorm_smul hp.symm.pos, abs_neg, abs_of_pos (inv_pos.2 (hξ l))]
      calc (ξ l)⁻¹ * lpNorm r (desingSubgrad p 1 x ξ (x l)) ≤ (ξ l)⁻¹ * ξ l :=
            mul_le_mul_of_nonneg_left hle (inv_pos.2 (hξ l)).le
        _ = 1 := inv_mul_cancel₀ (hξ l).ne'
    · rw [smul_smul, mul_neg, mul_inv_cancel₀ (hξ l).ne', neg_smul, one_smul, add_neg_cancel]

/-- For `1 < p`, `1 < q`, and nonnegative weights, `y` minimizes `weberCost p q x ξ` if and only
if `desingSubgrad p q x ξ y = 0`. -/
theorem isMinOn_weberCost_of_one_lt_q_iff {m d : ℕ} {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) {ξ : Fin m → ℝ} (hξ : ∀ i, 0 ≤ ξ i)
    (y : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (weberCost p q x ξ) Set.univ y ↔ desingSubgrad p q x ξ y = 0 := by
  rw [isMinOn_weberCost_iff_zero_mem_subdifferential,
    subdifferential_weberCost_of_one_lt_q hp hq x hξ y, Set.mem_singleton_iff, eq_comm]

end OptimalityCriteria

end Papers.arxiv_2412_15546
