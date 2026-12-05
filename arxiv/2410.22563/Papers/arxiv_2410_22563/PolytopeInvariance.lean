module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indranil Ghosh, David J. W. Simpson,
   "Robust chaos in $\mathbb{R}^n$", arXiv:2410.22563 (v1), https://arxiv.org/abs/2410.22563.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22563.PolytopeBounds
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology

/-!
# Polytope Geometry, Forward Invariance, Trapping Region, and Fixed-Point Inclusion

This module formalizes the H-representation and interior characterization of the polytope
`Ω = Conv(C, K)` and its perturbed family `Ω_ν`, proves `f(Q^{(s)}) ∈ int(Ω)`
(`\label{pr:fQsInOmega}`), establishes forward invariance of `Ω` and trapping regions `Ω_ν` for
small `ν > 0` (`\label{pr:forwardInvariantRegion}`), and proves `X ∈ int(Ω)` and `X ∈ int(Ω_ν)`.
All results are proved under standard Lean axioms.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2410_22563

/-! ### Private Algebraic and Analytic Helpers -/

private lemma euclideanSpace_sum_apply {ι : Type*} {n : ℕ}
    (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma firstCoord_sum {ι : Type*} {n : ℕ}
    (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin n)) :
    firstCoord (∑ j ∈ s, f j) = ∑ j ∈ s, firstCoord (f j) := by
  by_cases hn : 0 < n
  · simp only [firstCoord_eq_apply _ hn]; exact euclideanSpace_sum_apply s f ⟨0, hn⟩
  · simp [firstCoord_def, hn]

private lemma norm_bcnfVec {n : ℕ} (hn : 0 < n) : ‖bcnfVec n‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin n, ‖bcnfVec n i‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · simp
    · intro i _ hi; have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h); simp [hi0]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [hsum, Real.sqrt_one]

private lemma pow_sub_eq_mul_inv {α : ℝ} (hα : α ≠ 0) {m k : ℕ} (hk : k ≤ m) :
    α ^ (m - k) = α ^ m * (α ^ k)⁻¹ :=
  (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero k hα)).mpr (by rw [← pow_add, Nat.sub_add_cancel hk])

private lemma nat_sub_one_cast {n : ℕ} (hn : 2 ≤ n) : ((n - 1 : ℕ) : ℝ) = (n - 1 : ℝ) := by
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]

private lemma convex_translate {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : Convex ℝ S) (v : EuclideanSpace ℝ (Fin n)) : Convex ℝ ((fun x ↦ x + v) '' S) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  exact ⟨a • x + b • y, hS hx hy ha hb hab, by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]⟩

private lemma image_add_const_convexHull {n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n)) :
    (fun x ↦ x + v) '' convexHull ℝ S = convexHull ℝ ((fun x ↦ x + v) '' S) := by
  refine Set.Subset.antisymm ?_ (convexHull_min (by rintro _ ⟨x, hx, rfl⟩; exact
    ⟨x, subset_convexHull ℝ S hx, rfl⟩) (convex_translate (convex_convexHull ℝ S) v))
  rintro _ ⟨x, hx, rfl⟩
  have hsub : convexHull ℝ S ⊆ (fun y ↦ y + (-v)) '' convexHull ℝ ((fun z ↦ z + v) '' S) :=
    convexHull_min (fun y hy ↦ ⟨y + v, subset_convexHull ℝ _ ⟨y, hy, rfl⟩, by simp⟩)
      (convex_translate (convex_convexHull ℝ _) (-v))
  rcases hsub hx with ⟨z, hz, hzx⟩
  have hxz : x + v = z := by dsimp at hzx; rw [← hzx, neg_add_cancel_right]
  dsimp; rwa [hxz]

private lemma eventually_lt_nhdsWithin_Ioi {f g : ℝ → ℝ}
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) (h0 : f 0 < g 0) :
    ∀ᶠ ν in nhdsWithin (0 : ℝ) (Set.Ioi 0), f ν < g ν :=
  eventually_nhdsWithin_of_eventually_nhds
    (((hg.sub hf).eventually (Ioi_mem_nhds (sub_pos.mpr h0))).mono fun _ h ↦ sub_pos.mp h)

private lemma exists_pos_of_eventually_nhdsWithin_Ioi {P : ℝ → Prop}
    (hP : ∀ᶠ ν in nhdsWithin (0 : ℝ) (Set.Ioi 0), P ν) :
    ∃ ν₀ > 0, ∀ ν : ℝ, 0 < ν → ν < ν₀ → P ν := by
  rcases Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hP) with ⟨ε, hε, hball⟩
  exact ⟨ε, hε, fun ν hν0 hνε ↦ hball
    (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hν0]) hν0⟩

/-! ### Stable Functional and Exact H-Representation of `K` and `Ω` -/

/-- The affine stable functional `ℓ(x) = uᵀ (x - Y)` vanishing on the stable hyperplane `E`
(`\label{eq:u}`, `\label{eq:E}`). -/
noncomputable def stableFunctional {n : ℕ} (aL : Fin n → ℝ) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, leftEigenvectorU n α i * (x i - fixedPointY aL i)

lemma stableFunctional_def {n : ℕ} (aL : Fin n → ℝ) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    stableFunctional aL α x =
      ∑ i : Fin n, leftEigenvectorU n α i * (x i - fixedPointY aL i) := by
  rfl

/-- A point lies on `E` if and only if its stable functional vanishes (`\label{eq:E}`). -/
lemma stableFunctional_eq_zero_iff_mem_stableHyperplaneE {n : ℕ} {aL : Fin n → ℝ} {α : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    stableFunctional aL α x = 0 ↔ x ∈ stableHyperplaneE aL α := by
  rw [stableFunctional_def, mem_stableHyperplaneE_iff]

/-- The affine stable functional `ℓ(x) = uᵀ (x - Y)` is continuous. -/
lemma continuous_stableFunctional {n : ℕ} (aL : Fin n → ℝ) (α : ℝ) :
    Continuous (stableFunctional aL α) := by
  have hsum : ∀ s : Finset (Fin n),
      Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
        ∑ i ∈ s, leftEigenvectorU n α i * (x i - fixedPointY aL i) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (continuous_const.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).sub continuous_const)).add ih
  exact hsum Finset.univ

/-- Translating by `t • b` shifts the stable functional by `α^{n - 1} t`. -/
lemma stableFunctional_add_smul_bcnfVec {n : ℕ} (aL : Fin n → ℝ) (α t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hn : 0 < n) :
    stableFunctional aL α (x + t • bcnfVec n) =
      stableFunctional aL α x + α ^ (n - 1) * t := by
  rw [stableFunctional_def, stableFunctional_def]
  have hterm : ∑ i : Fin n, leftEigenvectorU n α i * (t * bcnfVec n i) = α ^ (n - 1) * t := by
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · simp
    · intro i _ hi; have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h); simp [hi0]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [← hterm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Translating by `-t • b` shifts the stable functional by `-α^{n - 1} t`. -/
lemma stableFunctional_sub_smul_bcnfVec {n : ℕ} (aL : Fin n → ℝ) (α t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hn : 0 < n) :
    stableFunctional aL α (x - t • bcnfVec n) =
      stableFunctional aL α x - α ^ (n - 1) * t := by
  rw [show x - t • bcnfVec n = x + (-t) • bcnfVec n by rw [neg_smul, sub_eq_add_neg],
    stableFunctional_add_smul_bcnfVec aL α (-t) x hn]; ring

/-- The stable functional preserves affine combinations. -/
lemma stableFunctional_combo {n : ℕ} (aL : Fin n → ℝ) (α a b : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (hab : a + b = 1) :
    stableFunctional aL α (a • x + b • y) =
      a * stableFunctional aL α x + b * stableFunctional aL α y := by
  rw [stableFunctional_def, stableFunctional_def, stableFunctional_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc : (a • x + b • y) i - fixedPointY aL i =
      a * (x i - fixedPointY aL i) + b * (y i - fixedPointY aL i) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc a * x i + b * y i - fixedPointY aL i
        = a * x i + b * y i - (a + b) * fixedPointY aL i := by rw [hab, one_mul]
      _ = _ := by ring
  rw [hc]; ring

private lemma stableFunctional_sum_smul {ι : Type*} {n : ℕ} (aL : Fin n → ℝ) (α : ℝ)
    (s : Finset ι) (w : ι → ℝ) (z : ι → EuclideanSpace ℝ (Fin n)) (hw : ∑ j ∈ s, w j = 1) :
    stableFunctional aL α (∑ j ∈ s, w j • z j) = ∑ j ∈ s, w j * stableFunctional aL α (z j) := by
  rw [stableFunctional_def]
  simp_rw [stableFunctional_def, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [euclideanSpace_sum_apply]
  have hsum : ∑ j ∈ s, w j * (leftEigenvectorU n α i * (z j i - fixedPointY aL i)) =
      leftEigenvectorU n α i *
        ((∑ j ∈ s, (w j • z j) i) - (∑ j ∈ s, w j) * fixedPointY aL i) := by
    rw [mul_sub, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring
  rw [hsum, hw, one_mul]

/-- The left affine piece `f_L` scales the stable functional by `α` (`\label{eq:u}`,
`\label{eq:E}`). -/
lemma stableFunctional_bcnfLeft {n : ℕ} {aL : Fin n → ℝ} {α : ℝ}
    (hn : 0 < n) (hΔ : bcnfDelta aL ≠ 0) (hα : (bcnfCharPoly aL).eval α = 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    stableFunctional aL α (bcnfLeft aL x) = α * stableFunctional aL α x :=
  sum_leftEigenvectorU_bcnfLeft_sub_fixedPointY hn hΔ hα x

/-- Effect of subtracting `t • b` before applying `f_R` on the stable functional. -/
lemma stableFunctional_bcnfRight_sub_smul_bcnfVec {n : ℕ} (aL aR : Fin n → ℝ) {α : ℝ} (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hn : 0 < n) (hα : α ≠ 0) :
    stableFunctional aL α (bcnfRight aR (x - t • bcnfVec n)) =
      stableFunctional aL α (bcnfRight aR x) +
        α ^ (n - 1) * t * ∑ i : Fin n, (α ^ i.val)⁻¹ * aR i := by
  have hmat : ∀ i : Fin n, matVec (bcnfMatrix aR) (bcnfVec n) i = -aR i := fun i ↦ by
    rw [matVec_bcnfMatrix_apply aR (bcnfVec n) hn i]; simp
  rw [stableFunctional_def, stableFunctional_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bcnfRight_apply, bcnfRight_apply, matVec_sub, matVec_smul, leftEigenvectorU_apply,
    pow_sub_eq_mul_inv hα (by have := i.isLt; omega)]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hmat i]; ring

private lemma eq_of_stableFunctional_eq_of_tail_eq {n : ℕ} {aL : Fin n → ℝ} {α : ℝ}
    (hn : 0 < n) (hα : α ≠ 0) {x y : EuclideanSpace ℝ (Fin n)}
    (hL : stableFunctional aL α x = stableFunctional aL α y)
    (htail : ∀ i : Fin n, 1 ≤ i.val → x i = y i) : x = y := by
  have hzero : ∑ i : Fin n, leftEigenvectorU n α i * (x i - y i) = 0 := by
    have : ∑ i : Fin n, leftEigenvectorU n α i * (x i - y i) =
        stableFunctional aL α x - stableFunctional aL α y := by
      rw [stableFunctional_def, stableFunctional_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)] at hzero
  · simp only [leftEigenvectorU_apply, Nat.sub_zero] at hzero
    have h0 := (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero (n - 1) hα)
    ext i
    by_cases hi0 : i.val = 0
    · rw [show i = ⟨0, hn⟩ from Fin.ext hi0]; linarith
    · exact htail i (by omega)
  · intro i _ hi
    rw [htail i (by have : i.val ≠ 0 := fun h ↦ hi (Fin.ext h); omega), sub_self, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- The stable functional is strictly positive at the apex `C` whenever `1 < α`, `0 < C₁`, and
the vertices `P^{(true)}` and `P^{(false)}` lie in the open left half-space. -/
lemma stableFunctional_vertexC_pos {n : ℕ} {aL aR : Fin n → ℝ} {α r : ℝ}
    (hn : 0 < n) (hα : 1 < α) (hC1 : 0 < vertexC1 aL aR α)
    (hPt : firstCoord (vertexP aL α r (fun _ ↦ true)) < 0)
    (hPf : firstCoord (vertexP aL α r (fun _ ↦ false)) < 0) :
    0 < stableFunctional aL α (vertexC aL aR α) := by
  have hα0 : 0 < α := by linarith
  let p₀ : EuclideanSpace ℝ (Fin n) :=
    (1 / 2 : ℝ) • vertexP aL α r (fun _ ↦ true) + (1 / 2 : ℝ) • vertexP aL α r (fun _ ↦ false)
  have hp₀_L : stableFunctional aL α p₀ = 0 := by
    rw [stableFunctional_combo aL α (1 / 2) (1 / 2) _ _ (by norm_num),
      stableFunctional_eq_zero_iff_mem_stableHyperplaneE.mpr
        (vertexP_mem_stableHyperplaneE _ hn hα0.ne'),
      stableFunctional_eq_zero_iff_mem_stableHyperplaneE.mpr
        (vertexP_mem_stableHyperplaneE _ hn hα0.ne')]; ring
  have hp₀_fc : firstCoord p₀ < 0 := by simp only [p₀, firstCoord_add, firstCoord_smul]; linarith
  have hC_eq : vertexC aL aR α = p₀ + (vertexC1 aL aR α - firstCoord p₀) • bcnfVec n := by
    ext i; by_cases hi0 : i.val = 0
    · rw [show i = ⟨0, hn⟩ from Fin.ext hi0, vertexC_apply]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, bcnfVec_apply,
        firstCoord_eq_apply _ hn, ↓reduceIte]; ring
    · rw [vertexC_apply]; simp only [p₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        bcnfVec_apply, vertexP_apply, hi0, Bool.false_eq_true, ↓reduceIte]; ring
  rw [hC_eq, stableFunctional_add_smul_bcnfVec aL α _ p₀ hn, hp₀_L, zero_add]
  exact mul_pos (pow_pos hα0 (n - 1)) (by linarith)

/-- The stable hyperplane `E` is convex. -/
lemma convex_stableHyperplaneE {n : ℕ} (aL : Fin n → ℝ) (α : ℝ) :
    Convex ℝ (stableHyperplaneE aL α) := fun x hx y hy a b _ _ hab ↦ by
  rw [← stableFunctional_eq_zero_iff_mem_stableHyperplaneE] at hx hy ⊢
  rw [stableFunctional_combo aL α a b x y hab, hx, hy]; ring

/-- The coordinate slab `H` is convex. -/
lemma convex_slabH {n : ℕ} (α r : ℝ) : Convex ℝ (slabH n α r) := fun x hx y hy a b ha hb hab ↦ by
  rw [mem_slabH_iff] at hx hy ⊢; intro i hi
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have htri : |a * x i + b * y i| ≤ a * |x i| + b * |y i| := by
    simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x i) (b * y i)
  have hle := add_le_add (mul_le_mul_of_nonneg_left (hx i hi) ha)
    (mul_le_mul_of_nonneg_left (hy i hi) hb)
  exact (htri.trans hle).trans_eq (by rw [← add_mul, hab, one_mul])

/-- The left boundary facet `K = E ∩ H` is convex. -/
lemma convex_leftBoundaryK {n : ℕ} (aL : Fin n → ℝ) (α r : ℝ) :
    Convex ℝ (leftBoundaryK aL α r) := by
  rw [leftBoundaryK_def]; exact (convex_stableHyperplaneE aL α).inter (convex_slabH α r)

/-- Exact vertex characterization `K = Conv({P^{(s)}})` of the left boundary facet
(`\label{eq:K}`, `\label{eq:P1}`). -/
lemma leftBoundaryK_eq_convexHull_vertexP {n : ℕ} {aL : Fin n → ℝ} {α r : ℝ}
    (hn : 0 < n) (hα : 1 < α) (hr : 0 ≤ r) :
    leftBoundaryK aL α r = convexHull ℝ (Set.range (vertexP aL α r)) := by
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (convex_leftBoundaryK aL α r))
  · intro p hp; rcases mem_leftBoundaryK_iff.mp hp with ⟨hpE, hpH⟩; rw [mem_slabH_iff] at hpH
    have hα0 : 0 < α := by linarith
    have hα1 : 0 < α - 1 := sub_pos.mpr hα
    let R : Fin n → ℝ := fun i ↦ boundM n α i.val * r ^ i.val
    have hR0 : ∀ i : Fin n, 0 ≤ R i := fun i ↦ by simp only [R, boundM_def]; positivity
    let w : Fin n → ℝ := fun i ↦ if 1 ≤ i.val ∧ R i ≠ 0 then (1 + p i / R i) / 2 else 1 / 2
    have hw_bounds : ∀ i : Fin n, 0 ≤ w i ∧ w i ≤ 1 := fun i ↦ by
      simp only [w]; split_ifs with h
      · have hRp : 0 < R i := lt_of_le_of_ne (hR0 i) (Ne.symm h.2)
        rcases abs_le.mp (hpH i h.1) with ⟨hlo, hhi⟩
        have h1 : -1 ≤ p i / R i := (le_div_iff₀ hRp).mpr (by linarith)
        have h2 : p i / R i ≤ 1 := (div_le_one hRp).mpr hhi
        constructor <;> linarith
      · constructor <;> norm_num
    have hw_coord : ∀ i : Fin n, 1 ≤ i.val → (2 * w i - 1) * R i = p i := fun i hi ↦ by
      by_cases hRi : R i = 0
      · have hp0 : p i = 0 := abs_nonpos_iff.mp (hRi ▸ hpH i hi); simp [w, hRi, hp0]
      · simp only [w, hi, hRi, ne_eq, not_false_eq_true, and_self, ↓reduceIte]; field_simp; ring
    let W : (Fin n → Bool) → ℝ := fun s ↦ ∏ i : Fin n, if s i then w i else 1 - w i
    have hW_nonneg : ∀ s, 0 ≤ W s := fun s ↦ Finset.prod_nonneg fun i _ ↦ by
      cases s i <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · linarith [(hw_bounds i).2]
      · exact (hw_bounds i).1
    have hW_sum : ∑ s : Fin n → Bool, W s = 1 := by
      rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) ↦ if b then w i else 1 - w i)]
      exact Finset.prod_eq_one fun i _ ↦ by simp
    let q : EuclideanSpace ℝ (Fin n) := ∑ s : Fin n → Bool, W s • vertexP aL α r s
    have hq_tail : ∀ i : Fin n, 1 ≤ i.val → q i = p i := fun i₀ hi₀ ↦ by
      have hi₀0 : i₀.val ≠ 0 := by omega
      let F : Fin n → Bool → ℝ := fun i b ↦
        if i = i₀ then (if b then w i else -(1 - w i)) else (if b then w i else 1 - w i)
      have hq_apply : q i₀ = R i₀ * ∑ s : Fin n → Bool, ∏ i : Fin n, F i (s i) := by
        simp only [q, euclideanSpace_sum_apply, PiLp.smul_apply, smul_eq_mul, vertexP_apply,
          hi₀0, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hfac : ∏ i : Fin n, F i (s i) = (if s i₀ then (1 : ℝ) else -1) * W s := by
          simp only [W]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
          have hrest : ∏ i ∈ Finset.univ.erase i₀, F i (s i) =
              ∏ i ∈ Finset.univ.erase i₀, (if s i then w i else 1 - w i) :=
            Finset.prod_congr rfl fun i hi ↦ by simp [F, (Finset.mem_erase.mp hi).1]
          rw [hrest]; simp only [F, ↓reduceIte]
          cases s i₀
          · simp; ring
          · simp
        rw [hfac]; simp only [R]; ring
      rw [hq_apply, ← Fintype.prod_sum F, Finset.prod_eq_single i₀]
      · simp only [F, ↓reduceIte, Fintype.sum_bool, Bool.false_eq_true]
        rw [show w i₀ + -(1 - w i₀) = 2 * w i₀ - 1 by ring, mul_comm, hw_coord i₀ hi₀]
      · intro i _ hi; simp [F, hi]
      · exact fun h ↦ absurd (Finset.mem_univ i₀) h
    have hq_L : stableFunctional aL α q = stableFunctional aL α p := by
      rw [stableFunctional_eq_zero_iff_mem_stableHyperplaneE.mpr hpE,
        stableFunctional_sum_smul aL α Finset.univ W (vertexP aL α r) hW_sum]
      exact Finset.sum_eq_zero fun s _ ↦ by
        rw [stableFunctional_eq_zero_iff_mem_stableHyperplaneE.mpr
          (vertexP_mem_stableHyperplaneE s hn hα0.ne'), mul_zero]
    rw [← eq_of_stableFunctional_eq_of_tail_eq hn hα0.ne' hq_L hq_tail]
    exact mem_convexHull_of_exists_fintype W (vertexP aL α r) hW_nonneg hW_sum
      (fun s ↦ Set.mem_range_self s) rfl
  · rintro _ ⟨s, rfl⟩; exact vertexP_mem_leftBoundaryK s hn hα hr

/-- Vertex representation `Ω = Conv(C, {P^{(s)}})` of the polytope (`\label{eq:Omega}`). -/
lemma polytopeOmega_eq_convexHull_vertices {n : ℕ} {aL aR : Fin n → ℝ} {α r : ℝ}
    (hn : 0 < n) (hα : 1 < α) (hr : 0 ≤ r) :
    polytopeOmega aL aR α r =
      convexHull ℝ (insert (vertexC aL aR α) (Set.range (vertexP aL α r))) := by
  rw [polytopeOmega_def, leftBoundaryK_eq_convexHull_vertexP hn hα hr,
    Set.insert_eq, convexHull_convexHull_union_right, ← Set.insert_eq]

/-- The polytope `Ω` is compact whenever `0 < n`, `1 < α`, and `0 ≤ r`. -/
lemma isCompact_polytopeOmega {n : ℕ} {aL aR : Fin n → ℝ} {α r : ℝ}
    (hn : 0 < n) (hα : 1 < α) (hr : 0 ≤ r) : IsCompact (polytopeOmega aL aR α r) := by
  rw [polytopeOmega_eq_convexHull_vertices hn hα hr]
  exact ((Set.finite_range (vertexP aL α r)).insert (vertexC aL aR α)).isCompact_convexHull ℝ

/-! ### Unified Shifted Polytope H-Representation (Covering `Ω` and `Ω_ν`) -/

private noncomputable def shiftedOmega {n : ℕ} (aL : Fin n → ℝ) (α r δ : ℝ)
    (C' : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  convexHull ℝ (insert C' (Set.range fun s ↦ vertexP aL α r s + δ • bcnfVec n))

private lemma mem_shiftedOmega_iff {n : ℕ} {aL : Fin n → ℝ} {α r δ : ℝ}
    {C' : EuclideanSpace ℝ (Fin n)} (hn : 0 < n) (hα : 1 < α) (hr : 0 ≤ r)
    (hC'_axis : ∀ i : Fin n, 1 ≤ i.val → C' i = 0)
    (hLC : 0 < stableFunctional aL α C' - α ^ (n - 1) * δ)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ shiftedOmega aL α r δ C' ↔
      0 ≤ stableFunctional aL α x - α ^ (n - 1) * δ ∧
      stableFunctional aL α x - α ^ (n - 1) * δ ≤
        stableFunctional aL α C' - α ^ (n - 1) * δ ∧
      ∀ i : Fin n, 1 ≤ i.val →
        |x i| ≤ (1 - (stableFunctional aL α x - α ^ (n - 1) * δ) /
            (stableFunctional aL α C' - α ^ (n - 1) * δ)) *
          (boundM n α i.val * r ^ i.val) := by
  have hα0 : 0 < α := by linarith
  let L : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ stableFunctional aL α z - α ^ (n - 1) * δ
  let LC : ℝ := L C'
  have hLC_pos : 0 < LC := hLC
  have hL_combo : ∀ a b : ℝ, ∀ u v, a + b = 1 → L (a • u + b • v) = a * L u + b * L v := by
    intro a b u v hab; simp only [L, stableFunctional_combo aL α a b u v hab]
    calc a * stableFunctional aL α u + b * stableFunctional aL α v - α ^ (n - 1) * δ
        = a * stableFunctional aL α u + b * stableFunctional aL α v -
            (a + b) * (α ^ (n - 1) * δ) := by rw [hab, one_mul]
      _ = _ := by ring
  let Kδ : Set (EuclideanSpace ℝ (Fin n)) := {p | L p = 0 ∧ p ∈ slabH n α r}
  have hKδ_eq : Kδ = convexHull ℝ (Set.range fun s ↦ vertexP aL α r s + δ • bcnfVec n) := by
    have hKδ_img : Kδ = (fun z ↦ z + δ • bcnfVec n) '' leftBoundaryK aL α r := by
      ext p; constructor
      · rintro ⟨hpL, hpH⟩
        refine ⟨p - δ • bcnfVec n, mem_leftBoundaryK_iff.mpr ⟨?_, mem_slabH_iff.mpr fun i hi ↦ ?_⟩,
          sub_add_cancel p _⟩
        · rw [← stableFunctional_eq_zero_iff_mem_stableHyperplaneE,
            stableFunctional_sub_smul_bcnfVec aL α δ p hn]; exact hpL
        · have hi0 : i.val ≠ 0 := by omega
          simpa [PiLp.sub_apply, PiLp.smul_apply, bcnfVec_apply, hi0] using
            (mem_slabH_iff.mp hpH) i hi
      · rintro ⟨q, hq, rfl⟩
        rcases mem_leftBoundaryK_iff.mp hq with ⟨hqE, hqH⟩
        refine ⟨by simp only [L, stableFunctional_add_smul_bcnfVec aL α δ q hn,
          stableFunctional_eq_zero_iff_mem_stableHyperplaneE.mpr hqE]; ring,
          mem_slabH_iff.mpr fun i hi ↦ ?_⟩
        have hi0 : i.val ≠ 0 := by omega
        simpa [PiLp.add_apply, PiLp.smul_apply, bcnfVec_apply, hi0] using
          (mem_slabH_iff.mp hqH) i hi
    rw [hKδ_img, leftBoundaryK_eq_convexHull_vertexP hn hα hr, image_add_const_convexHull,
      ← Set.range_comp]; rfl
  have hΩ_eq : shiftedOmega aL α r δ C' = convexHull ℝ (insert C' Kδ) := by
    rw [shiftedOmega, hKδ_eq, Set.insert_eq, Set.insert_eq, convexHull_convexHull_union_right]
  let Hset : Set (EuclideanSpace ℝ (Fin n)) :=
    {z | 0 ≤ L z ∧ L z ≤ LC ∧
      ∀ i : Fin n, 1 ≤ i.val → |z i| ≤ (1 - L z / LC) * (boundM n α i.val * r ^ i.val)}
  change x ∈ shiftedOmega aL α r δ C' ↔ x ∈ Hset
  rw [hΩ_eq]; constructor
  · refine fun hx ↦ (convexHull_min ?_ ?_) hx
    · rintro z (rfl | ⟨hzL, hzH⟩)
      · exact ⟨hLC_pos.le, le_rfl, fun i hi ↦ by
          rw [hC'_axis i hi, abs_zero, div_self hLC_pos.ne', sub_self, zero_mul]⟩
      · exact ⟨hzL.symm.le, by linarith, fun i hi ↦ by
          rw [hzL, zero_div, sub_zero, one_mul]; exact (mem_slabH_iff.mp hzH) i hi⟩
    · rintro u ⟨hu0, huC, huH⟩ v ⟨hv0, hvC, hvH⟩ a b ha hb hab
      refine ⟨by rw [hL_combo a b u v hab]; nlinarith,
        by rw [hL_combo a b u v hab]; nlinarith, fun i hi ↦ ?_⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 : |a * u i + b * v i| ≤
          (a * (1 - L u / LC) + b * (1 - L v / LC)) * (boundM n α i.val * r ^ i.val) := by
        calc |a * u i + b * v i|
            ≤ a * |u i| + b * |v i| := by
              simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
                abs_add_le (a * u i) (b * v i)
          _ ≤ a * ((1 - L u / LC) * (boundM n α i.val * r ^ i.val)) +
                b * ((1 - L v / LC) * (boundM n α i.val * r ^ i.val)) :=
              add_le_add (mul_le_mul_of_nonneg_left (huH i hi) ha)
                (mul_le_mul_of_nonneg_left (hvH i hi) hb)
          _ = _ := by ring
      have hlin : a * (1 - L u / LC) + b * (1 - L v / LC) = 1 - L (a • u + b • v) / LC := by
        rw [hL_combo a b u v hab]
        have hne : LC ≠ 0 := hLC_pos.ne'
        field_simp
        calc a * (LC - L u) + b * (LC - L v)
            = (a + b) * LC - (a * L u + b * L v) := by ring
          _ = LC - (a * L u + b * L v) := by rw [hab, one_mul]
      rwa [hlin] at h1
  · rintro ⟨hx0, hxC, hxH⟩
    set t : ℝ := L x / LC
    have ht0 : 0 ≤ t := div_nonneg hx0 hLC_pos.le
    have ht1 : t ≤ 1 := (div_le_one hLC_pos).mpr hxC
    rcases ht1.eq_or_lt with hteq | htlt
    · have hLx : L x = LC := (div_eq_one_iff_eq hLC_pos.ne').mp hteq
      have htail : ∀ i : Fin n, 1 ≤ i.val → x i = C' i := fun i hi ↦ by
        have hle := hxH i hi; rw [hteq, sub_self, zero_mul] at hle
        rw [abs_nonpos_iff.mp hle, hC'_axis i hi]
      rw [eq_of_stableFunctional_eq_of_tail_eq hn hα0.ne' (by simp only [L, LC] at hLx; linarith)
        htail]
      exact subset_convexHull ℝ _ (Set.mem_insert C' Kδ)
    · have h1t_pos : 0 < 1 - t := sub_pos.mpr htlt
      let p : EuclideanSpace ℝ (Fin n) := (1 - t)⁻¹ • (x - t • C')
      have hp_mem : p ∈ Kδ := by
        refine ⟨?_, mem_slabH_iff.mpr fun i hi ↦ ?_⟩
        · have hp_rew : p = (1 - t)⁻¹ • x + (-(t / (1 - t))) • C' := by
            ext i; simp only [p, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
              div_eq_mul_inv]; ring
          have hne : 1 - t ≠ 0 := h1t_pos.ne'
          rw [hp_rew, hL_combo _ _ x C' (by field_simp; ring),
            (div_eq_iff hLC_pos.ne').mp (rfl : t = L x / LC)]; field_simp; ring
        · have hpi : p i = (1 - t)⁻¹ * x i := by
            simp [p, PiLp.smul_apply, PiLp.sub_apply, hC'_axis i hi]
          rw [hpi, abs_mul, abs_of_pos (inv_pos.mpr h1t_pos)]
          exact (mul_le_mul_of_nonneg_left (hxH i hi) (inv_pos.mpr h1t_pos).le).trans_eq
            (by rw [← mul_assoc, inv_mul_cancel₀ h1t_pos.ne', one_mul])
      rw [show x = t • C' + (1 - t) • p by
        simp only [p, smul_smul, mul_inv_cancel₀ h1t_pos.ne', one_smul, add_sub_cancel]]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Set.mem_insert C' Kδ))
        (subset_convexHull ℝ _ (Set.mem_insert_of_mem C' hp_mem)) ht0 h1t_pos.le (by ring)

private lemma mem_interior_shiftedOmega_iff {n : ℕ} {aL : Fin n → ℝ} {α r δ : ℝ}
    {C' : EuclideanSpace ℝ (Fin n)} (hn : 0 < n) (hα : 1 < α) (hr : 0 ≤ r)
    (hC'_axis : ∀ i : Fin n, 1 ≤ i.val → C' i = 0)
    (hLC : 0 < stableFunctional aL α C' - α ^ (n - 1) * δ)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ interior (shiftedOmega aL α r δ C') ↔
      0 < stableFunctional aL α x - α ^ (n - 1) * δ ∧
      stableFunctional aL α x - α ^ (n - 1) * δ <
        stableFunctional aL α C' - α ^ (n - 1) * δ ∧
      ∀ i : Fin n, 1 ≤ i.val →
        |x i| < (1 - (stableFunctional aL α x - α ^ (n - 1) * δ) /
            (stableFunctional aL α C' - α ^ (n - 1) * δ)) *
          (boundM n α i.val * r ^ i.val) := by
  have hα0 : 0 < α := by linarith
  let L : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ stableFunctional aL α z - α ^ (n - 1) * δ
  let LC : ℝ := L C'
  have hL_cont : Continuous L := (continuous_stableFunctional aL α).sub continuous_const
  constructor
  · intro hx
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx) with ⟨ε, hε, hball⟩
    have hshift : 0 < α ^ (n - 1) * (ε / 2) := mul_pos (pow_pos hα0 (n - 1)) (by linarith)
    have hdb : ∀ s : ℝ, |s| < ε → dist (x + s • bcnfVec n) x < ε := fun s hs ↦ by
      rwa [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_bcnfVec hn, mul_one]
    have hL_pos : 0 < L x := by
      have hy0 := ((mem_shiftedOmega_iff hn hα hr hC'_axis hLC).mp
        (hball (hdb (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)))).1
      rw [stableFunctional_add_smul_bcnfVec aL α (-(ε / 2)) x hn] at hy0
      change 0 < stableFunctional aL α x - α ^ (n - 1) * δ; linarith
    have hL_lt : L x < LC := by
      have hyC := ((mem_shiftedOmega_iff hn hα hr hC'_axis hLC).mp
        (hball (hdb (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith)))).2.1
      rw [stableFunctional_add_smul_bcnfVec aL α (ε / 2) x hn] at hyC
      change stableFunctional aL α x - α ^ (n - 1) * δ <
        stableFunctional aL α C' - α ^ (n - 1) * δ; linarith
    refine ⟨hL_pos, hL_lt, fun i hi ↦ ?_⟩
    have hi_ne0 : i ≠ ⟨0, hn⟩ := fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega
    let v : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun j ↦ if j = i then 1 else if j.val = 0 then -(α ^ i.val)⁻¹ else 0
    have hv_orth : ∑ j : Fin n, leftEigenvectorU n α j * v j = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi_ne0.symm, Finset.mem_univ _⟩)]
      have hrest : ∑ j ∈ (Finset.univ.erase i).erase ⟨0, hn⟩, leftEigenvectorU n α j * v j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hj0 : j.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
          simp [v, (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1, hj0]
      rw [hrest, add_zero]; simp only [leftEigenvectorU_apply, v, Nat.sub_zero, ↓reduceIte,
        hi_ne0.symm]
      rw [pow_sub_eq_mul_inv hα0.ne' (by have := i.isLt; omega)]; ring
    let sgn : ℝ := if 0 ≤ x i then 1 else -1
    let step : ℝ := ε / (2 * (‖v‖ + 1))
    have hstep_pos : 0 < step := div_pos hε (by positivity)
    let y : EuclideanSpace ℝ (Fin n) := x + (step * sgn) • v
    have hy_dist : dist y x < ε := by
      have hsgn : |sgn| = 1 := by simp only [sgn]; split_ifs <;> norm_num
      rw [dist_eq_norm, show y - x = (step * sgn) • v from add_sub_cancel_left x _,
        norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hstep_pos, hsgn, mul_one]
      have h1 : ‖v‖ / (2 * (‖v‖ + 1)) < 1 := (div_lt_one (by positivity)).mpr (by
        linarith [norm_nonneg v])
      have h2 : step * ‖v‖ = ε * (‖v‖ / (2 * (‖v‖ + 1))) := by simp only [step]; ring
      nlinarith
    have hy_L : L y = L x := by
      simp only [L, stableFunctional_def]
      have hsum : ∑ j : Fin n, leftEigenvectorU n α j * (y j - fixedPointY aL j) =
          (∑ j : Fin n, leftEigenvectorU n α j * (x j - fixedPointY aL j)) +
            (step * sgn) * ∑ j : Fin n, leftEigenvectorU n α j * v j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hsum, hv_orth, mul_zero, add_zero]
    have hy_le := ((mem_shiftedOmega_iff hn hα hr hC'_axis hLC).mp (hball hy_dist)).2.2 i hi
    have hy_abs : |y i| = |x i| + step := by
      rw [show y i = x i + step * sgn by simp [y, v]]
      by_cases hxi : 0 ≤ x i
      · simp [sgn, hxi, abs_of_nonneg hxi, abs_of_nonneg (by linarith : 0 ≤ x i + step)]
      · push Not at hxi
        have hs : sgn = -1 := by simp [sgn, not_le.mpr hxi]
        rw [hs, mul_neg_one, abs_of_neg hxi, abs_of_neg (by linarith)]; ring
    change |y i| ≤ (1 - L y / LC) * (boundM n α i.val * r ^ i.val) at hy_le
    rw [hy_L, hy_abs] at hy_le
    change |x i| < (1 - L x / LC) * (boundM n α i.val * r ^ i.val); linarith
  · rintro ⟨hx0, hxC, hxH⟩
    let U : Set (EuclideanSpace ℝ (Fin n)) :=
      {z | 0 < L z} ∩ {z | L z < LC} ∩
        ⋂ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val),
          {z | |z i| < (1 - L z / LC) * (boundM n α i.val * r ^ i.val)}
    have hU_open : IsOpen U :=
      ((isOpen_Ioi.preimage hL_cont).inter (isOpen_Iio.preimage hL_cont)).inter
        (isOpen_biInter_finset fun i _ ↦ isOpen_lt
          (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).abs
          ((continuous_const.sub (hL_cont.div_const LC)).mul continuous_const))
    have hU_sub : U ⊆ shiftedOmega aL α r δ C' := fun z hz ↦
      (mem_shiftedOmega_iff hn hα hr hC'_axis hLC).mpr ⟨hz.1.1.le, hz.1.2.le, fun i hi ↦
        ((Set.mem_iInter₂.mp hz.2) i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).le⟩
    exact interior_maximal hU_sub hU_open
      ⟨⟨hx0, hxC⟩, Set.mem_iInter₂.mpr fun i hi ↦ hxH i (Finset.mem_filter.mp hi).2⟩

private lemma polytopeOmega_eq_shiftedOmega {n : ℕ} {aL aR : Fin n → ℝ} {α r : ℝ}
    (hn : 0 < n) (hα : 1 < α) (hr : 0 ≤ r) :
    polytopeOmega aL aR α r = shiftedOmega aL α r 0 (vertexC aL aR α) := by
  rw [polytopeOmega_eq_convexHull_vertices hn hα hr, shiftedOmega]; simp

private lemma vertexC_axis {n : ℕ} (aL aR : Fin n → ℝ) (α : ℝ) (i : Fin n) (hi : 1 ≤ i.val) :
    vertexC aL aR α i = 0 := by
  have hi0 : i.val ≠ 0 := by omega
  simp [hi0]

/-- Exact H-representation of the polytope `Ω = Conv(C, K)` (`\label{eq:Omega}`). -/
lemma mem_polytopeOmega_iff {n : ℕ} {aL aR : Fin n → ℝ} {α r : ℝ}
    (hn : 0 < n) (hα : 1 < α) (hr : 0 ≤ r)
    (hLC : 0 < stableFunctional aL α (vertexC aL aR α)) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ polytopeOmega aL aR α r ↔
      0 ≤ stableFunctional aL α x ∧
      stableFunctional aL α x ≤ stableFunctional aL α (vertexC aL aR α) ∧
      ∀ i : Fin n, 1 ≤ i.val →
        |x i| ≤ (1 - stableFunctional aL α x / stableFunctional aL α (vertexC aL aR α)) *
          (boundM n α i.val * r ^ i.val) := by
  rw [polytopeOmega_eq_shiftedOmega hn hα hr]
  simpa using mem_shiftedOmega_iff (δ := 0) hn hα hr (vertexC_axis aL aR α)
    (by simpa using hLC) (x := x)

/-- Exact strict-inequality characterization of `int(Ω)` (`\label{eq:Omega}`). -/
lemma mem_interior_polytopeOmega_iff {n : ℕ} {aL aR : Fin n → ℝ} {α r : ℝ}
    (hn : 0 < n) (hα : 1 < α) (hr : 0 ≤ r)
    (hLC : 0 < stableFunctional aL α (vertexC aL aR α)) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ interior (polytopeOmega aL aR α r) ↔
      0 < stableFunctional aL α x ∧
      stableFunctional aL α x < stableFunctional aL α (vertexC aL aR α) ∧
      ∀ i : Fin n, 1 ≤ i.val →
        |x i| < (1 - stableFunctional aL α x / stableFunctional aL α (vertexC aL aR α)) *
          (boundM n α i.val * r ^ i.val) := by
  rw [polytopeOmega_eq_shiftedOmega hn hα hr]
  simpa using mem_interior_shiftedOmega_iff (δ := 0) hn hα hr (vertexC_axis aL aR α)
    (by simpa using hLC) (x := x)

/-- Strict H-inequalities imply membership in `int(Ω)`. -/
lemma mem_interior_polytopeOmega_of_strict {n : ℕ} {aL aR : Fin n → ℝ} {α r : ℝ}
    (hn : 0 < n) (hα : 1 < α) (hr : 0 ≤ r)
    (hLC : 0 < stableFunctional aL α (vertexC aL aR α)) {x : EuclideanSpace ℝ (Fin n)}
    (hx0 : 0 < stableFunctional aL α x)
    (hxC : stableFunctional aL α x < stableFunctional aL α (vertexC aL aR α))
    (hxH : ∀ i : Fin n, 1 ≤ i.val →
      |x i| < (1 - stableFunctional aL α x / stableFunctional aL α (vertexC aL aR α)) *
        (boundM n α i.val * r ^ i.val)) :
    x ∈ interior (polytopeOmega aL aR α r) :=
  (mem_interior_polytopeOmega_iff hn hα hr hLC).mpr ⟨hx0, hxC, hxH⟩

/-! ### Geometric Interior Bridge and Image Inclusion (`\label{pr:fQsInOmega}`) -/

/-- Geometric interior criterion: if `0 < y₁ < C₁` and `|y_i|` lies strictly inside the
cross-section spanned by every edge from `C` to `P^{(t)}`, then `y ∈ int(Ω)`. -/
lemma mem_interior_polytopeOmega_of_edge_bounds {n : ℕ} {aL aR : Fin n → ℝ} {α r : ℝ}
    (hn : 0 < n) (hα : 1 < α) (hr : 0 ≤ r) (hC1 : 0 < vertexC1 aL aR α)
    (hP_neg : ∀ t : Fin n → Bool, firstCoord (vertexP aL α r t) < 0)
    {y : EuclideanSpace ℝ (Fin n)}
    (hy_pos : 0 < firstCoord y) (hy_lt : firstCoord y < vertexC1 aL aR α)
    (hy_coord : ∀ (t : Fin n → Bool) (i : Fin n), 1 ≤ i.val →
      |y i| < ((vertexC1 aL aR α - firstCoord y) /
        (vertexC1 aL aR α - firstCoord (vertexP aL α r t))) * |vertexP aL α r t i|) :
    y ∈ interior (polytopeOmega aL aR α r) := by
  have hα0 : 0 < α := by linarith
  have hLC : 0 < stableFunctional aL α (vertexC aL aR α) :=
    stableFunctional_vertexC_pos hn hα hC1 (hP_neg _) (hP_neg _)
  let θ : Bool → ℝ := fun b ↦
    (vertexC1 aL aR α - firstCoord y) /
      (vertexC1 aL aR α - firstCoord (vertexP aL α r (fun _ ↦ b)))
  let W : Bool → EuclideanSpace ℝ (Fin n) := fun b ↦
    θ b • vertexP aL α r (fun _ ↦ b) + (1 - θ b) • vertexC aL aR α
  have hθ_bounds : ∀ b, 0 < θ b ∧ θ b < 1 := fun b ↦ by
    have hden : 0 < vertexC1 aL aR α - firstCoord (vertexP aL α r (fun _ ↦ b)) := by
      linarith [hP_neg (fun _ ↦ b)]
    exact ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith [hP_neg (fun _ ↦ b)])⟩
  have hW_L : ∀ b, stableFunctional aL α (W b) =
      (1 - θ b) * stableFunctional aL α (vertexC aL aR α) := fun b ↦ by
    rw [stableFunctional_combo aL α (θ b) (1 - θ b) _ _ (by ring),
      stableFunctional_eq_zero_iff_mem_stableHyperplaneE.mpr
        (vertexP_mem_stableHyperplaneE _ hn hα0.ne'), mul_zero, zero_add]
  have hW0 : ∀ b, W b ⟨0, hn⟩ = y ⟨0, hn⟩ := fun b ↦ by
    have hne : vertexC1 aL aR α - firstCoord (vertexP aL α r (fun _ ↦ b)) ≠ 0 := by
      linarith [hP_neg (fun _ ↦ b)]
    rw [← firstCoord_eq_apply _ hn, ← firstCoord_eq_apply _ hn]
    simp only [W, firstCoord_add, firstCoord_smul, θ]
    rw [firstCoord_eq_apply (vertexC aL aR α) hn, vertexC_apply]
    simp only [↓reduceIte]; field_simp; ring
  have hmono : ∀ u v : EuclideanSpace ℝ (Fin n), (∀ i, u i ≤ v i) →
      stableFunctional aL α u ≤ stableFunctional aL α v := fun u v huv ↦ by
    rw [stableFunctional_def, stableFunctional_def]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (sub_le_sub_right (huv i) _)
      (by rw [leftEigenvectorU_apply]; positivity)
  have hLy_le : stableFunctional aL α y ≤ (1 - θ true) * stableFunctional aL α (vertexC aL aR α) :=
    (hmono y (W true) fun i ↦ by
      by_cases hi0 : i.val = 0
      · rw [show i = ⟨0, hn⟩ from Fin.ext hi0, hW0 true]
      · have hi1 : 1 ≤ i.val := by omega
        have hlt := hy_coord (fun _ ↦ true) i hi1
        rw [vertexP_abs_coord (fun _ ↦ true) hα hr hi1] at hlt
        have hWi : W true i = θ true * (boundM n α i.val * r ^ i.val) := by
          simp only [W, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vertexP_apply,
            vertexC_apply, hi0, ↓reduceIte]; ring
        exact (le_abs_self (y i)).trans (by linarith)).trans_eq (hW_L true)
  have hWm_le : (1 - θ false) * stableFunctional aL α (vertexC aL aR α) ≤
      stableFunctional aL α y :=
    (hW_L false).symm.trans_le (hmono (W false) y fun i ↦ by
      by_cases hi0 : i.val = 0
      · rw [show i = ⟨0, hn⟩ from Fin.ext hi0, hW0 false]
      · have hi1 : 1 ≤ i.val := by omega
        have hlt := hy_coord (fun _ ↦ false) i hi1
        rw [vertexP_abs_coord (fun _ ↦ false) hα hr hi1] at hlt
        have hWi : W false i = -(θ false * (boundM n α i.val * r ^ i.val)) := by
          simp only [W, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vertexP_apply,
            vertexC_apply, hi0, Bool.false_eq_true, ↓reduceIte]; ring
        linarith [neg_abs_le (y i)])
  refine mem_interior_polytopeOmega_of_strict hn hα hr hLC
    (lt_of_lt_of_le (mul_pos (sub_pos.mpr (hθ_bounds false).2) hLC) hWm_le)
    (lt_of_le_of_lt hLy_le (by nlinarith [(hθ_bounds true).1])) fun i hi ↦ ?_
  have hθ_le : θ true ≤ 1 - stableFunctional aL α y / stableFunctional aL α (vertexC aL aR α) := by
    have := (div_le_iff₀ hLC).mpr hLy_le; linarith
  have hM0 : 0 ≤ boundM n α i.val * r ^ i.val := by
    rw [boundM_def]; have : 0 < α - 1 := sub_pos.mpr hα; positivity
  have hlt := hy_coord (fun _ ↦ true) i hi
  rw [vertexP_abs_coord (fun _ ↦ true) hα hr hi] at hlt
  exact hlt.trans_le (mul_le_mul_of_nonneg_right hθ_le hM0)

/-- Every switching-manifold intersection `Q^{(s)}` maps strictly into the interior of `Ω`
(`\label{pr:fQsInOmega}`). -/
theorem bcnfMap_intersectionQ_mem_interior_polytopeOmega {n : ℕ} {aL aR : Fin n → ℝ}
    {α β r : ℝ} {lamL lamR : Fin (n - 1) → ℂ} (s : Fin n → Bool)
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hrA : r * (n - 1 : ℝ) < (3 / 7) * (1 - 1 / α))
    (hrC : r * (n - 1 : ℝ) < (1 / 10) * (1 / α + 1 / β - 1)) :
    bcnfMap aL aR (intersectionQ aL aR α r s) ∈ interior (polytopeOmega aL aR α r) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, hα, hβ, hr0, _, _, _⟩
  have hrm : r * (n - 1 : ℝ) ≤ 1 / 10 :=
    (r_mul_pred_lt_one_tenth_of_rC hn hα hβ hr0 hrC).1.le
  exact mem_interior_polytopeOmega_of_edge_bounds (by omega) hα hr0.le (vertexC1_pos h hrm)
    (fun t ↦ (firstCoord_vertexP_bounds t h hrm).2)
    (firstCoord_bcnfMap_intersectionQ_pos s h hrA hrm)
    (firstCoord_bcnfMap_intersectionQ_lt_vertexC1 s h hrC)
    (fun t _ hi ↦ bcnfMap_intersectionQ_coord_lt_W s t h hrC hi)

/-! ### Half-Space Convex-Hull Splitting and Forward Invariance of `Ω` -/

/-- Intersection of the line segment joining `C'` and `P'` with the switching manifold `x₁ = 0`. -/
noncomputable def segmentIntersection {n : ℕ}
    (C' P' : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (firstCoord C' / (firstCoord C' - firstCoord P')) • P' +
    (-firstCoord P' / (firstCoord C' - firstCoord P')) • C'

lemma segmentIntersection_def {n : ℕ} (C' P' : EuclideanSpace ℝ (Fin n)) :
    segmentIntersection C' P' =
      (firstCoord C' / (firstCoord C' - firstCoord P')) • P' +
        (-firstCoord P' / (firstCoord C' - firstCoord P')) • C' := by
  rfl

/-- Every segment intersection `segmentIntersection C' P'` lies on `Σ`. -/
lemma firstCoord_segmentIntersection {n : ℕ} (C' P' : EuclideanSpace ℝ (Fin n)) :
    firstCoord (segmentIntersection C' P') = 0 := by
  rw [segmentIntersection_def, firstCoord_add, firstCoord_smul, firstCoord_smul]; ring

/-- For `C' = vertexC` and `P' = vertexP s`, `segmentIntersection` recovers `intersectionQ`. -/
lemma segmentIntersection_vertexC_vertexP {n : ℕ} (aL aR : Fin n → ℝ) (α r : ℝ)
    (s : Fin n → Bool) (hn : 0 < n) :
    segmentIntersection (vertexC aL aR α) (vertexP aL α r s) = intersectionQ aL aR α r s := by
  have hC0 : firstCoord (vertexC aL aR α) = vertexC1 aL aR α := by
    rw [firstCoord_eq_apply _ hn, vertexC_apply]; simp
  ext i
  by_cases hi0 : i.val = 0
  · rw [show i = ⟨0, hn⟩ from Fin.ext hi0, ← firstCoord_eq_apply _ hn,
      firstCoord_segmentIntersection, intersectionQ_apply]; simp
  · rw [segmentIntersection_def, intersectionQ_apply]
    simp [PiLp.add_apply, PiLp.smul_apply, hi0, hC0]

private lemma mem_convexHull_insert_range_iff {n : ℕ}
    (C' : EuclideanSpace ℝ (Fin n)) (P' : (Fin n → Bool) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ convexHull ℝ (insert C' (Set.range P')) ↔
      ∃ (wC : ℝ) (wP : (Fin n → Bool) → ℝ),
        0 ≤ wC ∧ (∀ s, 0 ≤ wP s) ∧ wC + ∑ s, wP s = 1 ∧
          wC • C' + ∑ s, wP s • P' s = x := by
  constructor
  · intro hx
    let T : Set (EuclideanSpace ℝ (Fin n)) :=
      {y | ∃ (wC : ℝ) (wP : (Fin n → Bool) → ℝ),
        0 ≤ wC ∧ (∀ s, 0 ≤ wP s) ∧ wC + ∑ s, wP s = 1 ∧ wC • C' + ∑ s, wP s • P' s = y}
    change x ∈ T
    refine (convexHull_min ?_ ?_) hx
    · rintro y (rfl | ⟨s₀, rfl⟩)
      · exact ⟨1, fun _ ↦ 0, zero_le_one, fun _ ↦ le_rfl, by simp, by simp⟩
      · exact ⟨0, fun s ↦ if s = s₀ then 1 else 0, le_rfl,
          fun s ↦ by dsimp; split_ifs <;> norm_num, by simp, by simp⟩
    · rintro y ⟨wC, wP, hwC, hwP, h1, rfl⟩ z ⟨vC, vP, hvC, hvP, h2, rfl⟩ a b ha hb hab
      refine ⟨a * wC + b * vC, fun s ↦ a * wP s + b * vP s, by positivity,
        fun s ↦ add_nonneg (mul_nonneg ha (hwP s)) (mul_nonneg hb (hvP s)), ?_, ?_⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        calc a * wC + b * vC + (a * ∑ s, wP s + b * ∑ s, vP s)
            = a * (wC + ∑ s, wP s) + b * (vC + ∑ s, vP s) := by ring
          _ = 1 := by rw [h1, h2]; linarith
      · simp_rw [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
        rw [smul_add, smul_add]; abel
  · rintro ⟨wC, wP, hwC, hwP, hsum, rfl⟩
    refine mem_convexHull_of_exists_fintype (Option.elim' wC wP) (Option.elim' C' P')
      (fun o ↦ by cases o with | none => exact hwC | some s => exact hwP s)
      (by rw [Fintype.sum_option]; exact hsum)
      (fun o ↦ by cases o with
        | none => exact Set.mem_insert C' _
        | some s => exact Set.mem_insert_of_mem C' (Set.mem_range_self s))
      (by rw [Fintype.sum_option]; rfl)

private lemma convex_preimage_bcnfLeft {n : ℕ} (aL : Fin n → ℝ)
    {T : Set (EuclideanSpace ℝ (Fin n))} (hT : Convex ℝ T) : Convex ℝ (bcnfLeft aL ⁻¹' T) :=
  fun x hx y hy a b ha hb hab ↦ by
    change bcnfLeft aL (a • x + b • y) ∈ T
    rw [show bcnfLeft aL (a • x + b • y) = a • bcnfLeft aL x + b • bcnfLeft aL y by
      rw [bcnfLeft_def, bcnfLeft_def, bcnfLeft_def, matVec_add, matVec_smul, matVec_smul,
        smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]]
    exact hT hx hy ha hb hab

private lemma convex_preimage_bcnfRight {n : ℕ} (aR : Fin n → ℝ)
    {T : Set (EuclideanSpace ℝ (Fin n))} (hT : Convex ℝ T) : Convex ℝ (bcnfRight aR ⁻¹' T) := by
  rw [show bcnfRight aR = bcnfLeft aR from funext fun x ↦ by rw [bcnfRight_def, bcnfLeft_def]]
  exact convex_preimage_bcnfLeft aR hT

private lemma mem_convexHull_left_half {n : ℕ}
    {C' : EuclideanSpace ℝ (Fin n)} {P' : (Fin n → Bool) → EuclideanSpace ℝ (Fin n)}
    (hC' : 0 < firstCoord C') (hP' : ∀ s, firstCoord (P' s) < 0)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ convexHull ℝ (insert C' (Set.range P'))) (hx0 : firstCoord x ≤ 0) :
    x ∈ convexHull ℝ (Set.range P' ∪ Set.range (fun s ↦ segmentIntersection C' (P' s))) := by
  rcases (mem_convexHull_insert_range_iff C' P' x).mp hx with ⟨wC, wP, hwC, hwP, hsum, rfl⟩
  let C₀ : ℝ := firstCoord C'; let P₀ : (Fin n → Bool) → ℝ := fun s ↦ firstCoord (P' s)
  have hfc : wC * C₀ + ∑ s, wP s * P₀ s ≤ 0 := by
    simpa [C₀, P₀, firstCoord_add, firstCoord_smul, firstCoord_sum] using hx0
  rcases hwC.eq_or_lt with h0 | hwC_pos
  · rw [show wC • C' + ∑ s, wP s • P' s = ∑ s, wP s • P' s by simp [← h0]]
    exact mem_convexHull_of_exists_fintype wP P' hwP (by linarith)
      (fun s ↦ Or.inl (Set.mem_range_self s)) rfl
  · let D : ℝ := ∑ s, wP s * (-P₀ s)
    have hD_ge : wC * C₀ ≤ D := by
      have : D = -(∑ s, wP s * P₀ s) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun s _ ↦ by ring
      linarith
    have hD_pos : 0 < D := lt_of_lt_of_le (mul_pos hwC_pos hC') hD_ge
    let θ : ℝ := (wC * C₀) / D
    have hθ_pos : 0 < θ := div_pos (mul_pos hwC_pos hC') hD_pos
    have hθ_le : θ ≤ 1 := (div_le_one hD_pos).mpr hD_ge
    let u : (Fin n → Bool) → ℝ := fun s ↦ θ * wP s * ((C₀ - P₀ s) / C₀)
    let v : (Fin n → Bool) → ℝ := fun s ↦ (1 - θ) * wP s
    have hC0ne : C₀ ≠ 0 := hC'.ne'; have hDne : D ≠ 0 := hD_pos.ne'
    have hθD : (θ / C₀) * D = wC := by simp only [θ]; field_simp
    refine mem_convexHull_of_exists_fintype (Sum.elim u v)
      (Sum.elim (fun s ↦ segmentIntersection C' (P' s)) P') ?_ ?_ ?_ ?_
    · rintro (s | s)
      · exact mul_nonneg (mul_nonneg hθ_pos.le (hwP s)) (div_nonneg (by linarith [hP' s]) hC'.le)
      · exact mul_nonneg (sub_nonneg.mpr hθ_le) (hwP s)
    · rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]
      have hcomb : (∑ s, u s) + (∑ s, v s) = (∑ s, wP s) + (θ / C₀) * D := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ by simp only [u, v]; field_simp; ring
      rw [hcomb, hθD]; linarith
    · rintro (s | s)
      · exact Or.inr (Set.mem_range_self s)
      · exact Or.inl (Set.mem_range_self s)
    · rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]
      have hterm : ∀ s, u s • segmentIntersection C' (P' s) + v s • P' s =
          wP s • P' s + ((θ / C₀) * (wP s * (-P₀ s))) • C' := fun s ↦ by
        have hden_ne : C₀ - P₀ s ≠ 0 := (by linarith [hP' s] : 0 < C₀ - P₀ s).ne'
        simp only [segmentIntersection_def, smul_add, smul_smul]
        rw [add_right_comm, ← add_smul,
          show u s * (C₀ / (C₀ - P₀ s)) + v s = wP s by simp only [u, v]; field_simp; ring,
          show u s * (-P₀ s / (C₀ - P₀ s)) = (θ / C₀) * (wP s * (-P₀ s)) by
            simp only [u]; field_simp]
      rw [← Finset.sum_add_distrib]; simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.mul_sum, hθD, add_comm]

private lemma mem_convexHull_right_half {n : ℕ}
    {C' : EuclideanSpace ℝ (Fin n)} {P' : (Fin n → Bool) → EuclideanSpace ℝ (Fin n)}
    (hC' : 0 < firstCoord C') (hP' : ∀ s, firstCoord (P' s) < 0)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ convexHull ℝ (insert C' (Set.range P'))) (hx0 : 0 ≤ firstCoord x) :
    x ∈ convexHull ℝ (insert C' (Set.range (fun s ↦ segmentIntersection C' (P' s)))) := by
  rcases (mem_convexHull_insert_range_iff C' P' x).mp hx with ⟨wC, wP, hwC, hwP, hsum, rfl⟩
  let C₀ : ℝ := firstCoord C'; let P₀ : (Fin n → Bool) → ℝ := fun s ↦ firstCoord (P' s)
  have hfc : 0 ≤ wC * C₀ + ∑ s, wP s * P₀ s := by
    simpa [C₀, P₀, firstCoord_add, firstCoord_smul, firstCoord_sum] using hx0
  have hC0ne : C₀ ≠ 0 := hC'.ne'
  let D : ℝ := ∑ s, wP s * (-P₀ s)
  have hD_le : D ≤ wC * C₀ := by
    have : D = -(∑ s, wP s * P₀ s) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    linarith
  let u : (Fin n → Bool) → ℝ := fun s ↦ wP s * ((C₀ - P₀ s) / C₀)
  rw [mem_convexHull_insert_range_iff]
  refine ⟨wC - D / C₀, u, sub_nonneg.mpr ((div_le_iff₀ hC').mpr hD_le),
    fun s ↦ mul_nonneg (hwP s) (div_nonneg (by linarith [hP' s]) hC'.le), ?_, ?_⟩
  · have hsum_u : ∑ s, u s = (∑ s, wP s) + D / C₀ := by
      simp only [D, Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by simp only [u]; field_simp; ring
    linarith
  · have hterm : ∀ s, u s • segmentIntersection C' (P' s) =
        wP s • P' s + (wP s * (-P₀ s) / C₀) • C' := fun s ↦ by
      have hden_ne : C₀ - P₀ s ≠ 0 := (by linarith [hP' s] : 0 < C₀ - P₀ s).ne'
      simp only [segmentIntersection_def, smul_add, smul_smul]
      rw [show u s * (C₀ / (C₀ - P₀ s)) = wP s by simp only [u]; field_simp,
        show u s * (-P₀ s / (C₀ - P₀ s)) = wP s * (-P₀ s) / C₀ by simp only [u]; field_simp]
    simp_rw [hterm]; rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_div, ← add_assoc,
      add_right_comm, ← add_smul]
    change (wC - D / C₀ + D / C₀) • C' + ∑ s, wP s • P' s = _; rw [sub_add_cancel]

/-- Piecewise-affine convex-hull image criterion: if `C'` lies in `x₁ > 0`, every `P' s` lies in
`x₁ < 0`, `T` is convex, and `C'`, `P' s`, and `segmentIntersection C' (P' s)` map into `T`, then
`f(Conv(C', {P' s})) ⊆ T`. -/
lemma bcnfMap_image_convexHull_subset_of_vertices {n : ℕ} {aL aR : Fin n → ℝ}
    {C' : EuclideanSpace ℝ (Fin n)} {P' : (Fin n → Bool) → EuclideanSpace ℝ (Fin n)}
    {T : Set (EuclideanSpace ℝ (Fin n))} (hT : Convex ℝ T)
    (hC' : 0 < firstCoord C') (hP' : ∀ s, firstCoord (P' s) < 0)
    (hfC : bcnfRight aR C' ∈ T) (hfP : ∀ s, bcnfLeft aL (P' s) ∈ T)
    (hfQ : ∀ s, bcnfLeft aL (segmentIntersection C' (P' s)) ∈ T) :
    bcnfMap aL aR '' convexHull ℝ (insert C' (Set.range P')) ⊆ T := by
  rintro _ ⟨x, hx, rfl⟩
  rcases le_total (firstCoord x) 0 with hxL | hxR
  · rw [bcnfMap_of_firstCoord_le_zero aL aR hxL]
    refine (convexHull_min ?_ (convex_preimage_bcnfLeft aL hT))
      (mem_convexHull_left_half hC' hP' hx hxL)
    rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact hfP s
    · exact hfQ s
  · rw [bcnfMap_of_firstCoord_nonneg aL aR hxR]
    refine (convexHull_min ?_ (convex_preimage_bcnfRight aR hT))
      (mem_convexHull_right_half hC' hP' hx hxR)
    rintro _ (rfl | ⟨s, rfl⟩)
    · exact hfC
    · change bcnfRight aR (segmentIntersection C' (P' s)) ∈ T
      rw [← bcnfLeft_eq_bcnfRight_of_firstCoord_eq_zero aL aR
        (firstCoord_segmentIntersection C' (P' s))]
      exact hfQ s

/-- The polytope `Ω` is forward invariant under the BCNF map `f`
(`\label{pr:forwardInvariantRegion}`). -/
theorem isForwardInvariant_polytopeOmega {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hrA : r * (n - 1 : ℝ) < (3 / 7) * (1 - 1 / α))
    (hrC : r * (n - 1 : ℝ) < (1 / 10) * (1 / α + 1 / β - 1)) :
    IsForwardInvariant (bcnfMap aL aR) (polytopeOmega aL aR α r) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, hα, hβ, hr0, _, _, _⟩
  have hn0 : 0 < n := by omega
  have hrm : r * (n - 1 : ℝ) ≤ 1 / 10 :=
    (r_mul_pred_lt_one_tenth_of_rC hn hα hβ hr0 hrC).1.le
  rw [isForwardInvariant_def, polytopeOmega_eq_convexHull_vertices hn0 hα hr0.le]
  have hC0 : firstCoord (vertexC aL aR α) = vertexC1 aL aR α := by
    rw [firstCoord_eq_apply _ hn0, vertexC_apply]; simp
  have hK_sub : leftBoundaryK aL α r ⊆
      convexHull ℝ (insert (vertexC aL aR α) (Set.range (vertexP aL α r))) := by
    rw [← polytopeOmega_eq_convexHull_vertices hn0 hα hr0.le, polytopeOmega_def]
    exact (Set.subset_insert _ _).trans (subset_convexHull ℝ _)
  refine bcnfMap_image_convexHull_subset_of_vertices (convex_convexHull ℝ _)
    (by rw [hC0]; exact vertexC1_pos h hrm) (fun s ↦ (firstCoord_vertexP_bounds s h hrm).2)
    ?_ ?_ ?_
  · rcases bcnfMap_vertexC_mem h hrm with ⟨hC1_pos, hfC_mem⟩
    rw [bcnfMap_of_firstCoord_nonneg aL aR (by rw [hC0]; exact hC1_pos.le)] at hfC_mem
    exact hK_sub (mem_leftBoundaryK_iff.mpr ⟨hfC_mem.1, interior_subset hfC_mem.2⟩)
  · intro s
    rcases bcnfMap_vertexP_mem s h hrm with ⟨hP1_neg, hfP_mem⟩
    rw [bcnfMap_of_firstCoord_le_zero aL aR hP1_neg.le] at hfP_mem
    exact hK_sub (mem_leftBoundaryK_iff.mpr ⟨hfP_mem.1, interior_subset hfP_mem.2⟩)
  · intro s
    rw [segmentIntersection_vertexC_vertexP aL aR α r s hn0]
    have hQ0 : firstCoord (intersectionQ aL aR α r s) = 0 := by
      rw [firstCoord_eq_apply _ hn0, intersectionQ_apply]; simp
    rw [← bcnfMap_of_firstCoord_le_zero aL aR hQ0.le,
      ← polytopeOmega_eq_convexHull_vertices hn0 hα hr0.le]
    exact interior_subset (bcnfMap_intersectionQ_mem_interior_polytopeOmega s h hrA hrC)

/-! ### Perturbed Polytope `Ω_ν` and Trapping Regions (`\label{pr:forwardInvariantRegion}`) -/

/-- Perturbed apex vertex `C_ν = C - ν b` of `Ω_ν` (`\label{pr:forwardInvariantRegion}`). -/
noncomputable def perturbedVertexC {n : ℕ} (aL aR : Fin n → ℝ) (α ν : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  vertexC aL aR α - ν • bcnfVec n

lemma perturbedVertexC_def {n : ℕ} (aL aR : Fin n → ℝ) (α ν : ℝ) :
    perturbedVertexC aL aR α ν = vertexC aL aR α - ν • bcnfVec n := by rfl

lemma perturbedVertexC_apply {n : ℕ} (aL aR : Fin n → ℝ) (α ν : ℝ) (i : Fin n) :
    perturbedVertexC aL aR α ν i = if i.val = 0 then vertexC1 aL aR α - ν else 0 := by
  rw [perturbedVertexC_def]
  by_cases hi0 : i.val = 0 <;> simp [PiLp.sub_apply, PiLp.smul_apply, hi0]

/-- Perturbed left-boundary vertex `P^{(s)}_ν = P^{(s)} + ν² b` of `Ω_ν`. -/
noncomputable def perturbedVertexP {n : ℕ} (aL : Fin n → ℝ) (α r ν : ℝ) (s : Fin n → Bool) :
    EuclideanSpace ℝ (Fin n) :=
  vertexP aL α r s + ν ^ 2 • bcnfVec n

lemma perturbedVertexP_def {n : ℕ} (aL : Fin n → ℝ) (α r ν : ℝ) (s : Fin n → Bool) :
    perturbedVertexP aL α r ν s = vertexP aL α r s + ν ^ 2 • bcnfVec n := by rfl

lemma perturbedVertexP_apply {n : ℕ} (aL : Fin n → ℝ) (α r ν : ℝ) (s : Fin n → Bool) (i : Fin n) :
    perturbedVertexP aL α r ν s i = vertexP aL α r s i + if i.val = 0 then ν ^ 2 else 0 := by
  rw [perturbedVertexP_def]
  by_cases hi0 : i.val = 0 <;> simp [PiLp.add_apply, PiLp.smul_apply, hi0]

/-- Perturbed polytope `Ω_ν = Conv(C_ν, {P^{(s)}_ν})` (`\label{pr:forwardInvariantRegion}`). -/
noncomputable def perturbedOmega {n : ℕ} (aL aR : Fin n → ℝ) (α r ν : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  convexHull ℝ (insert (perturbedVertexC aL aR α ν) (Set.range (perturbedVertexP aL α r ν)))

lemma perturbedOmega_def {n : ℕ} (aL aR : Fin n → ℝ) (α r ν : ℝ) :
    perturbedOmega aL aR α r ν =
      convexHull ℝ (insert (perturbedVertexC aL aR α ν) (Set.range (perturbedVertexP aL α r ν))) :=
  by rfl

/-- Every perturbed polytope `Ω_ν` is nonempty. -/
lemma perturbedOmega_nonempty {n : ℕ} (aL aR : Fin n → ℝ) (α r ν : ℝ) :
    (perturbedOmega aL aR α r ν).Nonempty :=
  ⟨perturbedVertexC aL aR α ν, subset_convexHull ℝ _ (Set.mem_insert _ _)⟩

/-- Every perturbed polytope `Ω_ν` is compact. -/
lemma isCompact_perturbedOmega {n : ℕ} (aL aR : Fin n → ℝ) (α r ν : ℝ) :
    IsCompact (perturbedOmega aL aR α r ν) := by
  rw [perturbedOmega_def]
  exact ((Set.finite_range (perturbedVertexP aL α r ν)).insert
    (perturbedVertexC aL aR α ν)).isCompact_convexHull ℝ

private lemma perturbedOmega_eq_shiftedOmega {n : ℕ} (aL aR : Fin n → ℝ) (α r ν : ℝ) :
    perturbedOmega aL aR α r ν = shiftedOmega aL α r (ν ^ 2) (perturbedVertexC aL aR α ν) := by
  rw [perturbedOmega_def, shiftedOmega]; congr 2

private lemma perturbedVertexC_axis {n : ℕ} (aL aR : Fin n → ℝ) (α ν : ℝ)
    (i : Fin n) (hi : 1 ≤ i.val) : perturbedVertexC aL aR α ν i = 0 := by
  have hi0 : i.val ≠ 0 := by omega
  simp [perturbedVertexC_apply, hi0]

private lemma stableFunctional_perturbedVertexC_sub {n : ℕ} (aL aR : Fin n → ℝ) (α ν : ℝ)
    (hn : 0 < n) :
    stableFunctional aL α (perturbedVertexC aL aR α ν) - α ^ (n - 1) * ν ^ 2 =
      stableFunctional aL α (vertexC aL aR α) - α ^ (n - 1) * (ν + ν ^ 2) := by
  rw [perturbedVertexC_def, stableFunctional_sub_smul_bcnfVec aL α ν _ hn]; ring

/-- Exact H-representation of the perturbed polytope `Ω_ν`. -/
lemma mem_perturbedOmega_iff {n : ℕ} {aL aR : Fin n → ℝ} {α r ν : ℝ}
    (hn : 0 < n) (hα : 1 < α) (hr : 0 ≤ r)
    (hLC : 0 < stableFunctional aL α (vertexC aL aR α) - α ^ (n - 1) * (ν + ν ^ 2))
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ perturbedOmega aL aR α r ν ↔
      0 ≤ stableFunctional aL α x - α ^ (n - 1) * ν ^ 2 ∧
      stableFunctional aL α x - α ^ (n - 1) * ν ^ 2 ≤
        stableFunctional aL α (vertexC aL aR α) - α ^ (n - 1) * (ν + ν ^ 2) ∧
      ∀ i : Fin n, 1 ≤ i.val →
        |x i| ≤ (1 - (stableFunctional aL α x - α ^ (n - 1) * ν ^ 2) /
          (stableFunctional aL α (vertexC aL aR α) - α ^ (n - 1) * (ν + ν ^ 2))) *
            (boundM n α i.val * r ^ i.val) := by
  have hLC_eq := stableFunctional_perturbedVertexC_sub aL aR α ν hn
  rw [perturbedOmega_eq_shiftedOmega,
    mem_shiftedOmega_iff hn hα hr (perturbedVertexC_axis aL aR α ν) (by rwa [hLC_eq]), hLC_eq]

/-- Exact strict-inequality characterization of `int(Ω_ν)`. -/
lemma mem_interior_perturbedOmega_iff {n : ℕ} {aL aR : Fin n → ℝ} {α r ν : ℝ}
    (hn : 0 < n) (hα : 1 < α) (hr : 0 ≤ r)
    (hLC : 0 < stableFunctional aL α (vertexC aL aR α) - α ^ (n - 1) * (ν + ν ^ 2))
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ interior (perturbedOmega aL aR α r ν) ↔
      0 < stableFunctional aL α x - α ^ (n - 1) * ν ^ 2 ∧
      stableFunctional aL α x - α ^ (n - 1) * ν ^ 2 <
        stableFunctional aL α (vertexC aL aR α) - α ^ (n - 1) * (ν + ν ^ 2) ∧
      ∀ i : Fin n, 1 ≤ i.val →
        |x i| < (1 - (stableFunctional aL α x - α ^ (n - 1) * ν ^ 2) /
          (stableFunctional aL α (vertexC aL aR α) - α ^ (n - 1) * (ν + ν ^ 2))) *
            (boundM n α i.val * r ^ i.val) := by
  have hLC_eq := stableFunctional_perturbedVertexC_sub aL aR α ν hn
  rw [perturbedOmega_eq_shiftedOmega,
    mem_interior_shiftedOmega_iff hn hα hr (perturbedVertexC_axis aL aR α ν) (by rwa [hLC_eq]),
    hLC_eq]

/-- Strict H-inequalities imply membership in `int(Ω_ν)`. -/
lemma mem_interior_perturbedOmega_of_strict {n : ℕ} {aL aR : Fin n → ℝ} {α r ν : ℝ}
    (hn : 0 < n) (hα : 1 < α) (hr : 0 ≤ r)
    (hLC : 0 < stableFunctional aL α (vertexC aL aR α) - α ^ (n - 1) * (ν + ν ^ 2))
    {x : EuclideanSpace ℝ (Fin n)}
    (hx0 : 0 < stableFunctional aL α x - α ^ (n - 1) * ν ^ 2)
    (hxC : stableFunctional aL α x - α ^ (n - 1) * ν ^ 2 <
      stableFunctional aL α (vertexC aL aR α) - α ^ (n - 1) * (ν + ν ^ 2))
    (hxH : ∀ i : Fin n, 1 ≤ i.val →
      |x i| < (1 - (stableFunctional aL α x - α ^ (n - 1) * ν ^ 2) /
        (stableFunctional aL α (vertexC aL aR α) - α ^ (n - 1) * (ν + ν ^ 2))) *
          (boundM n α i.val * r ^ i.val)) :
    x ∈ interior (perturbedOmega aL aR α r ν) :=
  (mem_interior_perturbedOmega_iff hn hα hr hLC).mpr ⟨hx0, hxC, hxH⟩

private lemma eventually_mem_interior_perturbedOmega
    {n : ℕ} {aL aR : Fin n → ℝ} {α r : ℝ} (hn : 0 < n) (hα : 1 < α) (hr : 0 ≤ r)
    (hLC : 0 < stableFunctional aL α (vertexC aL aR α))
    {g : ℝ → EuclideanSpace ℝ (Fin n)} (hg_cont : ContinuousAt g 0)
    (hL_pos : ∀ᶠ ν in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < stableFunctional aL α (g ν) - α ^ (n - 1) * ν ^ 2)
    (hg_lt : stableFunctional aL α (g 0) < stableFunctional aL α (vertexC aL aR α))
    (hg_H : ∀ i : Fin n, 1 ≤ i.val →
      |g 0 i| < (1 - stableFunctional aL α (g 0) / stableFunctional aL α (vertexC aL aR α)) *
        (boundM n α i.val * r ^ i.val)) :
    ∀ᶠ ν in nhdsWithin (0 : ℝ) (Set.Ioi 0), g ν ∈ interior (perturbedOmega aL aR α r ν) := by
  let LCf : ℝ → ℝ :=
    fun ν ↦ stableFunctional aL α (vertexC aL aR α) - α ^ (n - 1) * (ν + ν ^ 2)
  let Lf : ℝ → ℝ := fun ν ↦ stableFunctional aL α (g ν) - α ^ (n - 1) * ν ^ 2
  have hLC_cont : ContinuousAt LCf 0 :=
    continuousAt_const.sub (continuousAt_const.mul
      (continuousAt_id.add (continuous_pow 2).continuousAt))
  have hL_cont : ContinuousAt Lf 0 :=
    ((continuous_stableFunctional aL α).continuousAt.comp hg_cont).sub
      (continuousAt_const.mul (continuous_pow 2).continuousAt)
  have hLC0 : LCf 0 = stableFunctional aL α (vertexC aL aR α) := by simp [LCf]
  have hL0 : Lf 0 = stableFunctional aL α (g 0) := by simp [Lf]
  have hev_H : ∀ᶠ ν in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ i : Fin n, 1 ≤ i.val →
        |g ν i| < (1 - Lf ν / LCf ν) * (boundM n α i.val * r ^ i.val) := by
    rw [Filter.eventually_all]; intro i
    by_cases hi : 1 ≤ i.val
    · have hlhs : ContinuousAt (fun ν ↦ |g ν i|) 0 :=
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).abs).continuousAt.comp hg_cont
      have hrhs : ContinuousAt
          (fun ν ↦ (1 - Lf ν / LCf ν) * (boundM n α i.val * r ^ i.val)) 0 :=
        (continuousAt_const.sub (hL_cont.div hLC_cont (by rw [hLC0]; exact hLC.ne'))).mul
          continuousAt_const
      exact (eventually_lt_nhdsWithin_Ioi hlhs hrhs (by rw [hL0, hLC0]; exact hg_H i hi)).mono
        fun _ h _ ↦ h
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hi
  filter_upwards [eventually_lt_nhdsWithin_Ioi (f := fun _ ↦ 0) continuousAt_const hLC_cont
    (by rwa [hLC0]), hL_pos, eventually_lt_nhdsWithin_Ioi hL_cont hLC_cont (by rwa [hL0, hLC0]),
    hev_H] with ν h1 h2 h3 h4
  exact mem_interior_perturbedOmega_of_strict hn hα hr h1 h2 h3 h4

private lemma eventually_mem_interior_perturbedOmega_of_mem
    {n : ℕ} {aL aR : Fin n → ℝ} {α r : ℝ} (hn : 0 < n) (hα : 1 < α) (hr : 0 ≤ r)
    (hLC : 0 < stableFunctional aL α (vertexC aL aR α))
    {g : ℝ → EuclideanSpace ℝ (Fin n)} (hg_cont : ContinuousAt g 0)
    (hg0 : g 0 ∈ interior (polytopeOmega aL aR α r)) :
    ∀ᶠ ν in nhdsWithin (0 : ℝ) (Set.Ioi 0), g ν ∈ interior (perturbedOmega aL aR α r ν) := by
  rcases (mem_interior_polytopeOmega_iff hn hα hr hLC).mp hg0 with ⟨h0, hlt, hH⟩
  exact eventually_mem_interior_perturbedOmega hn hα hr hLC hg_cont
    (eventually_lt_nhdsWithin_Ioi (f := fun _ ↦ 0) continuousAt_const
      (((continuous_stableFunctional aL α).continuousAt.comp hg_cont).sub
        (continuousAt_const.mul (continuous_pow 2).continuousAt)) (by simpa using h0)) hlt hH

private lemma eventually_isTrappingRegion_perturbedOmega {n : ℕ} {aL aR : Fin n → ℝ}
    {α β r : ℝ} {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hrA : r * (n - 1 : ℝ) < (3 / 7) * (1 - 1 / α))
    (hrC : r * (n - 1 : ℝ) < (1 / 10) * (1 / α + 1 / β - 1)) :
    ∀ᶠ ν in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IsTrappingRegion (bcnfMap aL aR) (perturbedOmega aL aR α r ν) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, hα, hβ, hr0, _, hL, _⟩
  have hn0 : 0 < n := by omega
  have hα0 : 0 < α := by linarith
  have hrm : r * (n - 1 : ℝ) ≤ 1 / 10 := (r_mul_pred_lt_one_tenth_of_rC hn hα hβ hr0 hrC).1.le
  have hC1_pos : 0 < vertexC1 aL aR α := vertexC1_pos h hrm
  have hP_neg : ∀ s, firstCoord (vertexP aL α r s) < 0 :=
    fun s ↦ (firstCoord_vertexP_bounds s h hrm).2
  have hLC : 0 < stableFunctional aL α (vertexC aL aR α) :=
    stableFunctional_vertexC_pos hn0 hα hC1_pos (hP_neg _) (hP_neg _)
  have hC_cont : Continuous (perturbedVertexC aL aR α) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hP_cont : ∀ s, Continuous (fun ν ↦ perturbedVertexP aL α r ν s) := fun s ↦
    continuous_const.add ((continuous_pow 2).smul continuous_const)
  have hC0 : perturbedVertexC aL aR α 0 = vertexC aL aR α := by simp [perturbedVertexC_def]
  have hP0 : ∀ s, perturbedVertexP aL α r 0 s = vertexP aL α r s := fun s ↦ by
    simp [perturbedVertexP_def]
  have hCfc : firstCoord (vertexC aL aR α) = vertexC1 aL aR α := by
    rw [firstCoord_eq_apply _ hn0, vertexC_apply]; simp
  have hev_Cpos : ∀ᶠ ν in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < firstCoord (perturbedVertexC aL aR α ν) :=
    eventually_lt_nhdsWithin_Ioi continuousAt_const
      ((continuous_firstCoord n).comp hC_cont).continuousAt (by rw [hC0, hCfc]; exact hC1_pos)
  have hev_Pneg : ∀ᶠ ν in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ s : Fin n → Bool, firstCoord (perturbedVertexP aL α r ν s) < 0 :=
    Filter.eventually_all.mpr fun s ↦ eventually_lt_nhdsWithin_Ioi
      ((continuous_firstCoord n).comp (hP_cont s)).continuousAt continuousAt_const
      (by rw [hP0 s]; exact hP_neg s)
  have hev_fP : ∀ᶠ ν in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ s : Fin n → Bool,
      bcnfLeft aL (perturbedVertexP aL α r ν s) ∈ interior (perturbedOmega aL aR α r ν) := by
    rw [Filter.eventually_all]; intro s
    rcases bcnfMap_vertexP_mem s h hrm with ⟨hP1, hfP_mem⟩
    rw [bcnfMap_of_firstCoord_le_zero aL aR hP1.le] at hfP_mem
    have hf0 : stableFunctional aL α (bcnfLeft aL (perturbedVertexP aL α r 0 s)) = 0 :=
      stableFunctional_eq_zero_iff_mem_stableHyperplaneE.mpr (by simpa [hP0 s] using hfP_mem.1)
    refine eventually_mem_interior_perturbedOmega hn0 hα hr0.le hLC
      ((continuous_bcnfLeft aL).comp (hP_cont s)).continuousAt ?_ (by rw [hf0]; exact hLC)
      fun i hi ↦ by
        rw [hf0, zero_div, sub_zero, one_mul, hP0 s]; exact mem_interior_slabH_iff.mp hfP_mem.2 i hi
    filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
    have hst : stableFunctional aL α (bcnfLeft aL (perturbedVertexP aL α r ν s)) -
        α ^ (n - 1) * ν ^ 2 = (α - 1) * α ^ (n - 1) * ν ^ 2 := by
      rw [perturbedVertexP_def, stableFunctional_bcnfLeft hn0 (bcnfDelta_neg_of_left h).ne
          (bcnfCharPoly_eval_eq_zero_of_isSingleUnstable hL),
        stableFunctional_add_smul_bcnfVec aL α (ν ^ 2) _ hn0,
        stableFunctional_eq_zero_iff_mem_stableHyperplaneE.mpr
          (vertexP_mem_stableHyperplaneE s hn0 hα0.ne')]; ring
    rw [hst]; have : 0 < α - 1 := sub_pos.mpr hα; positivity
  have hev_fC : ∀ᶠ ν in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      bcnfRight aR (perturbedVertexC aL aR α ν) ∈ interior (perturbedOmega aL aR α r ν) := by
    rcases bcnfMap_vertexC_mem h hrm with ⟨hC1, hfC_mem⟩
    rw [bcnfMap_of_firstCoord_nonneg aL aR (by rw [hCfc]; exact hC1.le)] at hfC_mem
    have hf0 : stableFunctional aL α (bcnfRight aR (perturbedVertexC aL aR α 0)) = 0 :=
      stableFunctional_eq_zero_iff_mem_stableHyperplaneE.mpr (by simpa [hC0] using hfC_mem.1)
    set T : ℝ := ∑ i : Fin n, (α ^ i.val)⁻¹ * aR i
    have hT_pos : 0 < T := sum_aR_weighted_pos h (by norm_num : (1 / 10 : ℝ) < 1 / 3) hrm
    refine eventually_mem_interior_perturbedOmega hn0 hα hr0.le hLC
      ((continuous_bcnfRight aR).comp hC_cont).continuousAt ?_ (by rw [hf0]; exact hLC)
      fun i hi ↦ by
        rw [hf0, zero_div, sub_zero, one_mul, hC0]; exact mem_interior_slabH_iff.mp hfC_mem.2 i hi
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hT_pos)] with ν (hν : 0 < ν) hνT
    have hst : stableFunctional aL α (bcnfRight aR (perturbedVertexC aL aR α ν)) -
        α ^ (n - 1) * ν ^ 2 = α ^ (n - 1) * ν * (T - ν) := by
      rw [perturbedVertexC_def, stableFunctional_bcnfRight_sub_smul_bcnfVec aL aR ν _ hn0 hα0.ne',
        stableFunctional_eq_zero_iff_mem_stableHyperplaneE.mpr
          (bcnfRight_vertexC_mem_stableHyperplaneE hn0 hα0.ne' hT_pos.ne')]
      simp only [T]; ring
    rw [hst]; have : 0 < T - ν := sub_pos.mpr hνT; positivity
  have hev_fQ : ∀ᶠ ν in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ s : Fin n → Bool,
      bcnfLeft aL (segmentIntersection (perturbedVertexC aL aR α ν)
        (perturbedVertexP aL α r ν s)) ∈ interior (perturbedOmega aL aR α r ν) := by
    rw [Filter.eventually_all]; intro s
    let Qν : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun ν ↦ segmentIntersection (perturbedVertexC aL aR α ν) (perturbedVertexP aL α r ν s)
    have hden0 : firstCoord (perturbedVertexC aL aR α 0) -
        firstCoord (perturbedVertexP aL α r 0 s) ≠ 0 := by
      rw [hC0, hP0 s, hCfc]; linarith [hP_neg s]
    have hQ_cont : ContinuousAt Qν 0 := by
      have hfC_c := ((continuous_firstCoord n).comp hC_cont).continuousAt (x := (0 : ℝ))
      have hfP_c := ((continuous_firstCoord n).comp (hP_cont s)).continuousAt (x := (0 : ℝ))
      exact ((hfC_c.div (hfC_c.sub hfP_c) hden0).smul (hP_cont s).continuousAt).add
        ((hfP_c.neg.div (hfC_c.sub hfP_c) hden0).smul hC_cont.continuousAt)
    have hQ0 : bcnfLeft aL (Qν 0) = bcnfMap aL aR (intersectionQ aL aR α r s) := by
      have hseg : Qν 0 = intersectionQ aL aR α r s := by
        simp only [Qν, hC0, hP0 s]; exact segmentIntersection_vertexC_vertexP aL aR α r s hn0
      have hfc0 : firstCoord (intersectionQ aL aR α r s) = 0 := by
        rw [firstCoord_eq_apply _ hn0, intersectionQ_apply]; simp
      rw [hseg, bcnfMap_of_firstCoord_le_zero aL aR hfc0.le]
    exact eventually_mem_interior_perturbedOmega_of_mem hn0 hα hr0.le hLC
      ((continuous_bcnfLeft aL).continuousAt.comp hQ_cont)
      (by rw [hQ0]; exact bcnfMap_intersectionQ_mem_interior_polytopeOmega s h hrA hrC)
  filter_upwards [hev_Cpos, hev_Pneg, hev_fP, hev_fC, hev_fQ] with ν hCp hPn hfP hfC hfQ
  rw [isTrappingRegion_def]
  refine ⟨perturbedOmega_nonempty aL aR α r ν, isCompact_perturbedOmega aL aR α r ν, ?_⟩
  rw [perturbedOmega_def]
  exact bcnfMap_image_convexHull_subset_of_vertices
    (convex_convexHull ℝ _).interior hCp hPn hfC hfP hfQ

/-- For all sufficiently small `ν > 0`, the perturbed polytope `Ω_ν` is a trapping region for the
BCNF map `f` (`\label{pr:forwardInvariantRegion}`). -/
theorem exists_trappingRegion_perturbedOmega {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hrA : r * (n - 1 : ℝ) < (3 / 7) * (1 - 1 / α))
    (hrC : r * (n - 1 : ℝ) < (1 / 10) * (1 / α + 1 / β - 1)) :
    ∃ ν₀ > 0, ∀ ν : ℝ, 0 < ν → ν < ν₀ →
      IsTrappingRegion (bcnfMap aL aR) (perturbedOmega aL aR α r ν) :=
  exists_pos_of_eventually_nhdsWithin_Ioi (eventually_isTrappingRegion_perturbedOmega h hrA hrC)

/-- The polytope `Ω` is forward invariant under `f`, and there exists `ν > 0` such that `Ω_ν` is a
trapping region for `f` (`\label{pr:forwardInvariantRegion}`). -/
theorem forwardInvariant_and_trappingRegion {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hrA : r * (n - 1 : ℝ) < (3 / 7) * (1 - 1 / α))
    (hrC : r * (n - 1 : ℝ) < (1 / 10) * (1 / α + 1 / β - 1)) :
    IsForwardInvariant (bcnfMap aL aR) (polytopeOmega aL aR α r) ∧
      ∃ ν > 0, IsTrappingRegion (bcnfMap aL aR) (perturbedOmega aL aR α r ν) := by
  refine ⟨isForwardInvariant_polytopeOmega h hrA hrC, ?_⟩
  rcases exists_trappingRegion_perturbedOmega h hrA hrC with ⟨ν₀, hν₀, htrap⟩
  exact ⟨ν₀ / 2, by linarith, htrap (ν₀ / 2) (by linarith) (by linarith)⟩

/-! ### Strict Interior Inclusion of the Fixed Point `X` -/

private lemma abs_sum_aR_tail_le {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR) (i : Fin n) :
    |∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), aR j| ≤
      β * ((n - 1).choose i.val : ℝ) * r ^ i.val +
        (β + 1) * ∑ k ∈ Finset.Ico (i.val + 1) n, ((n - 1).choose k : ℝ) * r ^ k := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨_, _, hβ, hr0, _, _, hR⟩
  have hη := norm_scaledEigs_le_one hr0 ((isSingleUnstableEigenvalue_def ..).mp hR).2
  have hβ0 : 0 < β := by linarith
  have hterm1 : ‖(-1 : ℂ) ^ i.val * (β : ℂ) * elemSymSum (scaledEigs r lamR) i.val *
      (r : ℂ) ^ i.val‖ ≤ β * ((n - 1).choose i.val : ℝ) * r ^ i.val := by
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hβ0.le, Real.norm_of_nonneg hr0.le]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_elemSymSum_le hη i.val) hβ0.le) (pow_nonneg hr0.le i.val)
  have hterm2 : ‖(1 + (β : ℂ)) * ∑ k ∈ Finset.Ico (i.val + 1) n,
      (-1 : ℂ) ^ k * elemSymSum (scaledEigs r lamR) k * (r : ℂ) ^ k‖ ≤
      (β + 1) * ∑ k ∈ Finset.Ico (i.val + 1) n, ((n - 1).choose k : ℝ) * r ^ k := by
    rw [norm_mul, show (1 : ℂ) + (β : ℂ) = ((β + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
      (by linarith)
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0.le]
    exact mul_le_mul_of_nonneg_right (norm_elemSymSum_le hη k) (pow_nonneg hr0.le k)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, sum_aR_tail h i]
  exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)

private lemma choose_mul_pow_add_le {n i : ℕ} {r : ℝ} (hn : 2 ≤ n) (hi : 1 ≤ i) (hr : 0 ≤ r) :
    ∀ d : ℕ, ((n - 1).choose (i + d) : ℝ) * r ^ (i + d) ≤
      ((n - 1).choose i : ℝ) * r ^ i * (r * (n - 1 : ℝ) / 2) ^ d
  | 0 => by simp
  | d + 1 => by
    have ih := choose_mul_pow_add_le hn hi hr d
    have hden_pos : (0 : ℝ) < ((i + d + 1 : ℕ) : ℝ) := by positivity
    have hchoose : ((n - 1).choose (i + d + 1) : ℝ) = ((n - 1).choose (i + d) : ℝ) *
        (((n - 1 - (i + d) : ℕ) : ℝ) / ((i + d + 1 : ℕ) : ℝ)) := by
      rw [← mul_div_assoc, eq_div_iff hden_pos.ne']
      exact_mod_cast Nat.choose_succ_right_eq (n - 1) (i + d)
    have hratio : ((n - 1 - (i + d) : ℕ) : ℝ) / ((i + d + 1 : ℕ) : ℝ) ≤ (n - 1 : ℝ) / 2 := by
      rw [← nat_sub_one_cast hn, div_le_div_iff₀ hden_pos (by norm_num)]
      exact_mod_cast Nat.mul_le_mul (Nat.sub_le (n - 1) (i + d)) (by omega : 2 ≤ i + d + 1)
    have hmul : (((n - 1 - (i + d) : ℕ) : ℝ) / ((i + d + 1 : ℕ) : ℝ)) * r ≤
        r * (n - 1 : ℝ) / 2 := (mul_le_mul_of_nonneg_right hratio hr).trans_eq (by ring)
    have ht0 : 0 ≤ r * (n - 1 : ℝ) / 2 := by rw [← nat_sub_one_cast hn]; positivity
    rw [show i + (d + 1) = i + d + 1 by omega, hchoose, pow_succ, pow_succ]
    calc _ = (((n - 1).choose (i + d) : ℝ) * r ^ (i + d)) *
            ((((n - 1 - (i + d) : ℕ) : ℝ) / ((i + d + 1 : ℕ) : ℝ)) * r) := by ring
      _ ≤ (((n - 1).choose (i + d) : ℝ) * r ^ (i + d)) * (r * (n - 1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ ≤ _ := (mul_le_mul_of_nonneg_right ih ht0).trans_eq (by ring)

private lemma sum_Ico_choose_mul_pow_le {n : ℕ} {r : ℝ} (hn : 2 ≤ n) (hr : 0 < r)
    (ht : r * (n - 1 : ℝ) < 1 / 3) {i : Fin n} (hi : 1 ≤ i.val) :
    ∑ k ∈ Finset.Ico (i.val + 1) n, ((n - 1).choose k : ℝ) * r ^ k ≤
      ((n - 1).choose i.val : ℝ) * r ^ i.val * ((3 / 5) * (r * (n - 1 : ℝ))) := by
  set t : ℝ := r * (n - 1 : ℝ)
  have ht0 : 0 < t :=
    mul_pos hr (by rw [← nat_sub_one_cast hn]; exact_mod_cast (by omega : 0 < n - 1))
  have hshift : ∑ k ∈ Finset.Ico (i.val + 1) n, ((n - 1).choose k : ℝ) * r ^ k =
      ∑ j ∈ Finset.range (n - 1 - i.val),
        ((n - 1).choose (i.val + (j + 1)) : ℝ) * r ^ (i.val + (j + 1)) := by
    refine Finset.sum_bij (fun k _ ↦ k - (i.val + 1))
      (fun k hk ↦ Finset.mem_range.mpr (by rcases Finset.mem_Ico.mp hk with ⟨_, _⟩; omega))
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        have := (Finset.mem_Ico.mp hk₁).1; have := (Finset.mem_Ico.mp hk₂).1; omega)
      (fun j hj ↦ ⟨i.val + 1 + j, Finset.mem_Ico.mpr ⟨by omega, by
        have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
      (fun k hk ↦ by
        have := (Finset.mem_Ico.mp hk).1
        rw [show i.val + (k - (i.val + 1) + 1) = k by omega])
  have hterm : ∑ j ∈ Finset.range (n - 1 - i.val),
      ((n - 1).choose (i.val + (j + 1)) : ℝ) * r ^ (i.val + (j + 1)) ≤
      ((n - 1).choose i.val : ℝ) * r ^ i.val * (t / 2) *
        ∑ j ∈ Finset.range (n - 1 - i.val), (t / 2) ^ j := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 := choose_mul_pow_add_le hn hi hr.le (j + 1); rw [pow_succ'] at h1; linarith
  have hgeom : ∑ j ∈ Finset.range (n - 1 - i.val), (t / 2) ^ j ≤ 2 / (2 - t) := by
    rw [geom_sum_eq (by linarith : t / 2 ≠ 1)]
    have hden : 0 < 1 - t / 2 := by linarith
    have hpow : 0 ≤ (t / 2) ^ (n - 1 - i.val) := by positivity
    rw [show 2 / (2 - t) = 1 / (1 - t / 2) by
        have : 2 - t ≠ 0 := (by linarith); have := hden.ne'; field_simp,
      show ((t / 2) ^ (n - 1 - i.val) - 1) / (t / 2 - 1) =
        (1 - (t / 2) ^ (n - 1 - i.val)) / (1 - t / 2) by rw [← neg_div_neg_eq]; congr 1 <;> ring]
    exact div_le_div_of_nonneg_right (by linarith) hden.le
  have hfrac : (t / 2) * (2 / (2 - t)) ≤ (3 / 5) * t := by
    have h2t : 0 < 2 - t := by linarith
    rw [show (t / 2) * (2 / (2 - t)) = t / (2 - t) by have := h2t.ne'; field_simp, div_le_iff₀ h2t]
    nlinarith
  rw [hshift]
  exact ((hterm.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left hfrac (by positivity))

private lemma fixedPointX_poly_lt {α β t : ℝ} (hα : 1 < α) (hβ : 1 < β)
    (ht0 : 0 < t) (ht : t < 3 / 37) :
    (β + (3 / 5) * t * (β + 1)) * (α + 5 * t) < (β - t * (β + 1)) * (2 * α) := by
  have hdiff : (β - t * (β + 1)) * (2 * α) - (β + (3 / 5) * t * (β + 1)) * (α + 5 * t) =
      (α - 1) * (β - 1) * (1 - (13 / 5) * t) + (α - 1) * (1 - (26 / 5) * t) +
        (β - 1) * (1 - (38 / 5) * t - 3 * t ^ 2) + (1 - (51 / 5) * t - 6 * t ^ 2) := by ring
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  have ht2 : t ^ 2 < (3 / 37 : ℝ) ^ 2 := by nlinarith
  have hp1 : 0 < (α - 1) * (β - 1) * (1 - (13 / 5) * t) :=
    mul_pos (mul_pos hα1 hβ1) (by linarith)
  have hp2 : 0 < (α - 1) * (1 - (26 / 5) * t) := mul_pos hα1 (by linarith)
  have hp3 : 0 < (β - 1) * (1 - (38 / 5) * t - 3 * t ^ 2) := mul_pos hβ1 (by linarith)
  linarith

private lemma t_lt_three_div_37 {α β t : ℝ} (hα : 1 < α) (hβ : 1 < β)
    (hrA : t < (3 / 7) * (1 - 1 / α)) (hrC : t < (1 / 10) * (1 / α + 1 / β - 1)) :
    t < 3 / 37 := by
  have hα0 : 0 < α := by linarith
  have hαne : α ≠ 0 := hα0.ne'
  have hA : 7 * α * t < 3 * α - 3 := by
    have := mul_lt_mul_of_pos_left hrA (by positivity : 0 < 7 * α)
    rw [show (7 * α) * ((3 / 7) * (1 - 1 / α)) = 3 * α - 3 by field_simp] at this; linarith
  have hC : 30 * α * t < 3 := by
    have hinvβ : 1 / β < 1 := (div_lt_one (by linarith)).mpr hβ
    have := mul_lt_mul_of_pos_left (by linarith : t < (1 / 10) * (1 / α))
      (by positivity : 0 < 30 * α)
    rw [show (30 * α) * ((1 / 10) * (1 / α)) = 3 by field_simp; norm_num] at this; linarith
  nlinarith

/-- The right fixed point `X` lies strictly in the interior of `Ω`. -/
theorem fixedPointX_mem_interior_polytopeOmega {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hrA : r * (n - 1 : ℝ) < (3 / 7) * (1 - 1 / α))
    (hrC : r * (n - 1 : ℝ) < (1 / 10) * (1 / α + 1 / β - 1)) :
    fixedPointX aR ∈ interior (polytopeOmega aL aR α r) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, hα, hβ, hr0, hr1, _, _⟩
  have hn0 : 0 < n := by omega
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  set t : ℝ := r * (n - 1 : ℝ)
  have ht_pos : 0 < t :=
    mul_pos hr0 (by rw [← nat_sub_one_cast hn]; exact_mod_cast (by omega : 0 < n - 1))
  have ht_lt : t < 3 / 37 := t_lt_three_div_37 hα hβ hrA hrC
  have hrm : t ≤ 1 / 10 := by linarith
  have hΔR_pos : 0 < bcnfDelta aR := bcnfDelta_pos_of_right h
  have hden_pos : 0 < (β + 1) * (1 - t) := mul_pos (by linarith) (by linarith)
  have hΔR_lb : (β + 1) * (1 - t) ≤ bcnfDelta aR := by
    have h1 := (bcnfDelta_bounds_right h).1; have h2 := pow_one_sub_ge_linear hn hr1.le; nlinarith
  have hX0_eq : firstCoord (fixedPointX aR) = 1 / bcnfDelta aR := by
    rw [firstCoord_eq_apply _ hn0, fixedPointX_apply]; simp
  have hX0_pos : 0 < firstCoord (fixedPointX aR) := by rw [hX0_eq]; exact one_div_pos.mpr hΔR_pos
  have hX0_le : firstCoord (fixedPointX aR) ≤ 1 / ((β + 1) * (1 - t)) := by
    rw [hX0_eq]; exact one_div_le_one_div_of_le hden_pos hΔR_lb
  have hX0_lt_one : firstCoord (fixedPointX aR) < 1 :=
    hX0_le.trans_lt ((div_lt_one hden_pos).mpr (by nlinarith))
  have hC1_gt_one : 1 < vertexC1 aL aR α := one_lt_vertexC1 h hrC
  refine mem_interior_polytopeOmega_of_edge_bounds hn0 hα hr0.le (by linarith)
    (fun s ↦ (firstCoord_vertexP_bounds s h hrm).2) hX0_pos (by linarith) fun s i hi ↦ ?_
  have hi0 : i.val ≠ 0 := by omega
  have hPs_neg : firstCoord (vertexP aL α r s) < 0 := (firstCoord_vertexP_bounds s h hrm).2
  have hch_pos : (0 : ℝ) < ((n - 1).choose i.val : ℝ) := by
    exact_mod_cast Nat.choose_pos (by have := i.isLt; omega : i.val ≤ n - 1)
  have hbase_pos : 0 < ((n - 1).choose i.val : ℝ) * r ^ i.val := by positivity
  have hXi_le : |fixedPointX aR i| ≤
      ((β + (3 / 5) * t * (β + 1)) / ((β + 1) * (1 - t))) *
        (((n - 1).choose i.val : ℝ) * r ^ i.val) := by
    rw [fixedPointX_apply]; simp only [hi0, ↓reduceIte, abs_div, abs_neg, abs_of_pos hΔR_pos]
    have hnum_le : |∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), aR j| ≤
        (β + (3 / 5) * t * (β + 1)) * (((n - 1).choose i.val : ℝ) * r ^ i.val) := by
      have h1 := abs_sum_aR_tail_le h i
      have h2 := mul_le_mul_of_nonneg_left
        (sum_Ico_choose_mul_pow_le hn hr0 (by linarith) hi) (by linarith : 0 ≤ β + 1)
      linarith
    exact ((div_le_div_of_nonneg_right hnum_le hΔR_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hden_pos hΔR_lb)).trans_eq (by ring)
  have hPs_lb : -((1 + 5 * t) / (α - 1)) ≤ firstCoord (vertexP aL α r s) := by
    have hlow := (abs_le.mp (abs_firstCoord_vertexP_add_le s h (by norm_num : (1 / 10 : ℝ) < 1)
      hrm)).1
    have hcoeff : 2 * (2 - (1 / 10 : ℝ)) / ((α - 1) * (1 - (1 / 10 : ℝ)) ^ 2) ≤ 5 / (α - 1) := by
      rw [show 2 * (2 - (1 / 10 : ℝ)) / ((α - 1) * (1 - (1 / 10 : ℝ)) ^ 2) =
          (380 / 81) / (α - 1) by have := hα1.ne'; field_simp; norm_num]
      exact div_le_div_of_nonneg_right (by norm_num) hα1.le
    have hstep := mul_le_mul_of_nonneg_right hcoeff ht_pos.le
    linarith [show -(1 / (α - 1)) - (5 / (α - 1)) * t = -((1 + 5 * t) / (α - 1)) by ring]
  have h1mP_pos : 0 < 1 - firstCoord (vertexP aL α r s) := by linarith
  have h1mP_le : 1 - firstCoord (vertexP aL α r s) ≤ (α + 5 * t) / (α - 1) := by
    linarith [show 1 + (1 + 5 * t) / (α - 1) = (α + 5 * t) / (α - 1) by
      have := hα1.ne'; field_simp; ring]
  have hratio_mono :
      (1 - firstCoord (fixedPointX aR)) / (1 - firstCoord (vertexP aL α r s)) <
        (vertexC1 aL aR α - firstCoord (fixedPointX aR)) /
          (vertexC1 aL aR α - firstCoord (vertexP aL α r s)) := by
    rw [div_lt_div_iff₀ h1mP_pos (by linarith)]; nlinarith
  have h1mX_lb : (β - t * (β + 1)) / ((β + 1) * (1 - t)) ≤ 1 - firstCoord (fixedPointX aR) := by
    have hrew : 1 - 1 / ((β + 1) * (1 - t)) = (β - t * (β + 1)) / ((β + 1) * (1 - t)) := by
      rw [eq_div_iff hden_pos.ne', sub_mul, one_div_mul_cancel hden_pos.ne']; ring
    linarith
  have hnum_pos : 0 < β - t * (β + 1) := by nlinarith
  have hα5t_pos : 0 < α + 5 * t := by linarith
  have hratio_lb : ((β - t * (β + 1)) * (α - 1)) / (((β + 1) * (1 - t)) * (α + 5 * t)) ≤
      (1 - firstCoord (fixedPointX aR)) / (1 - firstCoord (vertexP aL α r s)) := by
    rw [show ((β - t * (β + 1)) * (α - 1)) / (((β + 1) * (1 - t)) * (α + 5 * t)) =
        ((β - t * (β + 1)) / ((β + 1) * (1 - t))) / ((α + 5 * t) / (α - 1)) by
        have := hden_pos.ne'; have := hα5t_pos.ne'; have := hα1.ne'; field_simp]
    exact (div_le_div_of_nonneg_left (by positivity) h1mP_pos h1mP_le).trans
      (div_le_div_of_nonneg_right h1mX_lb h1mP_pos.le)
  have hcoeff_lt : (β + (3 / 5) * t * (β + 1)) / ((β + 1) * (1 - t)) <
      (((β - t * (β + 1)) * (α - 1)) / (((β + 1) * (1 - t)) * (α + 5 * t))) *
        (2 * α / (α - 1)) := by
    rw [show (((β - t * (β + 1)) * (α - 1)) / (((β + 1) * (1 - t)) * (α + 5 * t))) *
          (2 * α / (α - 1)) = ((β - t * (β + 1)) * (2 * α)) / (((β + 1) * (1 - t)) * (α + 5 * t))
        by have := hα1.ne'; field_simp,
      div_lt_div_iff₀ hden_pos (mul_pos hden_pos hα5t_pos)]
    linarith [mul_lt_mul_of_pos_left (fixedPointX_poly_lt hα hβ ht_pos ht_lt) hden_pos]
  have h1 := (hcoeff_lt.trans_le (mul_le_mul_of_nonneg_right hratio_lb (by positivity))).trans
    (mul_lt_mul_of_pos_right hratio_mono (by positivity))
  rw [vertexP_abs_coord s hα hr0.le hi, boundM_def]
  exact (hXi_le.trans_lt (mul_lt_mul_of_pos_right h1 hbase_pos)).trans_eq (by ring)

/-- For all sufficiently small `ν > 0`, the perturbed polytope `Ω_ν` is a trapping region for `f`
whose interior contains the right fixed point `X`. -/
theorem exists_trappingRegion_perturbedOmega_with_fixedPointX {n : ℕ} {aL aR : Fin n → ℝ}
    {α β r : ℝ} {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hrA : r * (n - 1 : ℝ) < (3 / 7) * (1 - 1 / α))
    (hrC : r * (n - 1 : ℝ) < (1 / 10) * (1 / α + 1 / β - 1)) :
    ∃ ν₀ > 0, ∀ ν : ℝ, 0 < ν → ν < ν₀ →
      IsTrappingRegion (bcnfMap aL aR) (perturbedOmega aL aR α r ν) ∧
        fixedPointX aR ∈ interior (perturbedOmega aL aR α r ν) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, hα, hβ, hr0, _, _, _⟩
  have hn0 : 0 < n := by omega
  have hrm : r * (n - 1 : ℝ) ≤ 1 / 10 := (r_mul_pred_lt_one_tenth_of_rC hn hα hβ hr0 hrC).1.le
  have hLC : 0 < stableFunctional aL α (vertexC aL aR α) :=
    stableFunctional_vertexC_pos hn0 hα (vertexC1_pos h hrm)
      (firstCoord_vertexP_bounds _ h hrm).2 (firstCoord_vertexP_bounds _ h hrm).2
  exact exists_pos_of_eventually_nhdsWithin_Ioi
    ((eventually_isTrappingRegion_perturbedOmega h hrA hrC).and
      (eventually_mem_interior_perturbedOmega_of_mem hn0 hα hr0.le hLC
        continuousAt_const (fixedPointX_mem_interior_polytopeOmega h hrA hrC)))

end Papers.arxiv_2410_22563
