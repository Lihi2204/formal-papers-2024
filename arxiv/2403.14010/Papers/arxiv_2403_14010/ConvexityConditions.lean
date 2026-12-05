module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Eilyan Bitar, "When are
   Lossy Energy Storage Optimization Models Convex?", arXiv:2403.14010 (v2),
   https://arxiv.org/abs/2403.14010. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_14010.Defs

/-!
# Convexity Conditions for Lossy Energy Storage Reformulations

Sufficient conditions guaranteeing convexity of the reformulated energy storage objective
$c \circ \phi^{-1}$ under round-trip efficiency loss $\eta^c \eta^d \le 1$, together with the
five benchmark storage optimization applications in Table I and counterexamples showing that
coordinate-wise monotonicity on $[0, \infty)$ is sufficient rather than necessary.

## Main declarations

* `Papers.«arxiv-2403.14010».convexOn_comp_powerEfficiencyInv`: convexity of $c \circ g$ when
  $c$ is convex and coordinate-wise nondecreasing on $[0, \infty)$ and $0 < \eta^d \le 1/\eta^c$.
* `Papers.«arxiv-2403.14010».convexOn_comp_energyToPower`: Theorem 3 (`thm:cvx_cond`),
  establishing convexity of $c \circ \phi^{-1}$ under the same hypotheses.
* `Papers.«arxiv-2403.14010».convexOn_peakShavingCost_comp_energyToPower`,
  `Papers.«arxiv-2403.14010».convexOn_loadBalancingCost_comp_energyToPower`,
  `Papers.«arxiv-2403.14010».convexOn_powerRegulationCost_comp_energyToPower`,
  `Papers.«arxiv-2403.14010».convexOn_energyArbitrageCost_comp_energyToPower`: convexity of the
  reformulated objectives for examples (a)–(d) of Table I.
* `Papers.«arxiv-2403.14010».not_coordinateWiseMonotoneOn_energyArbitrageCost_example`:
  energy arbitrage counterexample showing coordinate-wise monotonicity on $[0, \infty)$ is not
  necessary for convexity of $c \circ \phi^{-1}$.
* `Papers.«arxiv-2403.14010».not_convexOn_powerSmoothingCost_comp_energyToPower_example`:
  power smoothing counterexample (example (e) of Table I) showing $c \circ \phi^{-1}$ need not
  be convex in general.

## Verification

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source correspondence

* Source: Feras Al Taha and Eilyan Bitar, *When are Lossy Energy Storage Optimization Models
  Convex?*, `arXiv:2403.14010v2`, Section III (`Reformulation.tex`, lines 66–138).
* Theorem 3 (`thm:cvx_cond`), Table I (`tab:examples`), and Section III-A (`Discussion`).
-/

public section

namespace Papers.arxiv_2403_14010

open scoped Matrix

noncomputable section

/-! ### Scalar inverse efficiency and coordinate-wise monotonicity helpers -/

private def scalarEfficiencyInv (ηc ηd x : ℝ) : ℝ :=
  (1 / ηc) * max 0 x + ηd * min 0 x

private lemma mul_le_mul_of_nonpos_right' {a b c : ℝ} (hab : a ≤ b) (hc : c ≤ 0) :
    b * c ≤ a * c :=
  neg_le_neg_iff.mp (by simpa [mul_neg] using mul_le_mul_of_nonneg_right hab (neg_nonneg.mpr hc))

private lemma scalarEfficiencyInv_eq_max {ηc ηd : ℝ} (hη : ηd ≤ 1 / ηc) (x : ℝ) :
    scalarEfficiencyInv ηc ηd x = max ((1 / ηc) * x) (ηd * x) := by
  unfold scalarEfficiencyInv
  rcases le_total 0 x with hx | hx
  · rw [max_eq_right hx, min_eq_left hx, mul_zero, add_zero, max_eq_left]
    exact mul_le_mul_of_nonneg_right hη hx
  · rw [max_eq_left hx, min_eq_right hx, mul_zero, zero_add, max_eq_right]
    exact mul_le_mul_of_nonpos_right' hη hx

private lemma scalarEfficiencyInv_convex {ηc ηd : ℝ} (hη : ηd ≤ 1 / ηc)
    {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    scalarEfficiencyInv ηc ηd (a * x + b * y) ≤
      a * scalarEfficiencyInv ηc ηd x + b * scalarEfficiencyInv ηc ηd y := by
  rw [scalarEfficiencyInv_eq_max hη, max_le_iff]
  have hx1 : (1 / ηc) * x ≤ scalarEfficiencyInv ηc ηd x := by
    rw [scalarEfficiencyInv_eq_max hη]
    exact le_max_left _ _
  have hy1 : (1 / ηc) * y ≤ scalarEfficiencyInv ηc ηd y := by
    rw [scalarEfficiencyInv_eq_max hη]
    exact le_max_left _ _
  have hx2 : ηd * x ≤ scalarEfficiencyInv ηc ηd x := by
    rw [scalarEfficiencyInv_eq_max hη]
    exact le_max_right _ _
  have hy2 : ηd * y ≤ scalarEfficiencyInv ηc ηd y := by
    rw [scalarEfficiencyInv_eq_max hη]
    exact le_max_right _ _
  constructor
  · calc
      (1 / ηc) * (a * x + b * y) = a * ((1 / ηc) * x) + b * ((1 / ηc) * y) := by ring
      _ ≤ a * scalarEfficiencyInv ηc ηd x + b * scalarEfficiencyInv ηc ηd y :=
        add_le_add (mul_le_mul_of_nonneg_left hx1 ha) (mul_le_mul_of_nonneg_left hy1 hb)
  · calc
      ηd * (a * x + b * y) = a * (ηd * x) + b * (ηd * y) := by ring
      _ ≤ a * scalarEfficiencyInv ηc ηd x + b * scalarEfficiencyInv ηc ηd y :=
        add_le_add (mul_le_mul_of_nonneg_left hx2 ha) (mul_le_mul_of_nonneg_left hy2 hb)

private lemma scalarEfficiencyInv_of_nonneg {ηc ηd x : ℝ} (hx : 0 ≤ x) :
    scalarEfficiencyInv ηc ηd x = (1 / ηc) * x := by
  simp [scalarEfficiencyInv, max_eq_right hx, min_eq_left hx]

private lemma scalarEfficiencyInv_of_nonpos {ηc ηd x : ℝ} (hx : x ≤ 0) :
    scalarEfficiencyInv ηc ηd x = ηd * x := by
  simp [scalarEfficiencyInv, max_eq_left hx, min_eq_right hx]

private lemma mul_le_scalarEfficiencyInv {ηc ηd : ℝ} (hη : ηd ≤ 1 / ηc) (x : ℝ) :
    ηd * x ≤ scalarEfficiencyInv ηc ηd x := by
  rw [scalarEfficiencyInv_eq_max hη]
  exact le_max_right _ _

private lemma coordinateWiseMonotoneOn_le_of_forall {ι α β : Type*} [Finite ι]
    [Preorder α] [Preorder β] {f : (ι → α) → β} {S : Set α}
    (hf : CoordinateWiseMonotoneOn f S) {u v : ι → α}
    (huv : ∀ i, u i = v i ∨ (u i ∈ S ∧ v i ∈ S ∧ u i ≤ v i)) :
    f u ≤ f v := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [coordinateWiseMonotoneOn_def] at hf
  have hstep : ∀ s : Finset ι, f u ≤ f (fun i ↦ if i ∈ s then v i else u i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp
    | @insert a s' ha ih =>
      refine ih.trans ?_
      rcases huv a with heq | ⟨hua, hva, hle⟩
      · have hfun :
            (fun i ↦ if i ∈ s' then v i else u i) =
              (fun i ↦ if i ∈ insert a s' then v i else u i) := by
          ext i
          by_cases hi : i = a
          · subst hi
            simp [ha, heq]
          · simp [hi]
        rw [hfun]
      · refine hf a (fun i ↦ if i ∈ s' then v i else u i)
          (fun i ↦ if i ∈ insert a s' then v i else u i) ?_ ?_ ?_ ?_
        · simpa [ha] using hua
        · simpa using hva
        · simpa [ha] using hle
        · intro j hj
          simp [hj]
  simpa using hstep Finset.univ

/-! ### Sufficient conditions for convexity (Theorem 3) -/

private def storageMulVecLinear (T : ℕ) (Δ lam : ℝ) : (Fin T → ℝ) →ₗ[ℝ] (Fin T → ℝ) where
  toFun v := storageMatrixInv T Δ lam *ᵥ v
  map_add' u v := Matrix.mulVec_add _ u v
  map_smul' c v := Matrix.mulVec_smul _ c v

private def energyToStateAffineMap (T : ℕ) (Δ lam x0 : ℝ) : (Fin T → ℝ) →ᵃ[ℝ] (Fin T → ℝ) where
  toFun x := storageMatrixInv T Δ lam *ᵥ (x - storageOffset T lam x0)
  linear := storageMulVecLinear T Δ lam
  map_vadd' p v := by
    simp only [vadd_eq_add, storageMulVecLinear, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Matrix.mulVec_add]
    congr 1
    abel

/-- **Theorem 3 (first step)**: if $c : \mathbb{R}^T \to \mathbb{R}$ is convex and
coordinate-wise nondecreasing on $[0, \infty)$ and $0 < \eta^d \le 1/\eta^c$, then the
composition $c \circ g$ with the inverse efficiency map
$g(v) = (1/\eta^c) v^+ + \eta^d v^-$ is convex on $\mathbb{R}^T$. -/
theorem convexOn_comp_powerEfficiencyInv {T : ℕ} {ηc ηd : ℝ}
    (hηc : 0 < ηc) (hηd : 0 < ηd) (hη : ηd ≤ 1 / ηc)
    {c : (Fin T → ℝ) → ℝ} (hc_conv : ConvexOn ℝ Set.univ c)
    (hc_mono : CoordinateWiseMonotoneOn c (Set.Ici 0)) :
    ConvexOn ℝ Set.univ (c ∘ powerEfficiencyInv ηc ηd) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let z : Fin T → ℝ := a • x + b • y
  let x' : Fin T → ℝ := fun t ↦ if 0 ≤ z t then powerEfficiencyInv ηc ηd x t else ηd * x t
  let y' : Fin T → ℝ := fun t ↦ if 0 ≤ z t then powerEfficiencyInv ηc ηd y t else ηd * y t
  have h1 : c (powerEfficiencyInv ηc ηd z) ≤ c (a • x' + b • y') := by
    refine coordinateWiseMonotoneOn_le_of_forall hc_mono fun t ↦ ?_
    by_cases hzt : 0 ≤ z t
    · right
      have hx't : x' t = powerEfficiencyInv ηc ηd x t := ite_eq_left_iff.mpr fun h ↦ absurd hzt h
      have hy't : y' t = powerEfficiencyInv ηc ηd y t := ite_eq_left_iff.mpr fun h ↦ absurd hzt h
      have hgz_eq : powerEfficiencyInv ηc ηd z t = scalarEfficiencyInv ηc ηd (z t) := by
        simp [scalarEfficiencyInv]
      have hgx_eq : powerEfficiencyInv ηc ηd x t = scalarEfficiencyInv ηc ηd (x t) := by
        simp [scalarEfficiencyInv]
      have hgy_eq : powerEfficiencyInv ηc ηd y t = scalarEfficiencyInv ηc ηd (y t) := by
        simp [scalarEfficiencyInv]
      have hgz_nonneg : 0 ≤ powerEfficiencyInv ηc ηd z t := by
        rw [hgz_eq, scalarEfficiencyInv_of_nonneg hzt]
        exact mul_nonneg (one_div_nonneg.mpr hηc.le) hzt
      have hle : powerEfficiencyInv ηc ηd z t ≤ (a • x' + b • y') t := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx't, hy't,
          hgz_eq, hgx_eq, hgy_eq]
        exact scalarEfficiencyInv_convex hη ha hb
      exact ⟨hgz_nonneg, hgz_nonneg.trans hle, hle⟩
    · left
      have hzt_neg : z t ≤ 0 := le_of_not_ge hzt
      have hx't : x' t = ηd * x t := ite_eq_right_iff.mpr fun h ↦ absurd h hzt
      have hy't : y' t = ηd * y t := ite_eq_right_iff.mpr fun h ↦ absurd h hzt
      have hgz_eq : powerEfficiencyInv ηc ηd z t = ηd * z t := by
        have haux : powerEfficiencyInv ηc ηd z t = scalarEfficiencyInv ηc ηd (z t) := by
          simp [scalarEfficiencyInv]
        rw [haux, scalarEfficiencyInv_of_nonpos hzt_neg]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx't, hy't, hgz_eq, z]
      ring
  have h2 : c (a • x' + b • y') ≤ a * c x' + b * c y' := by
    simpa [smul_eq_mul] using hc_conv.2 (Set.mem_univ x') (Set.mem_univ y') ha hb hab
  have h3x : c x' ≤ c (powerEfficiencyInv ηc ηd x) := by
    refine coordinateWiseMonotoneOn_le_of_forall hc_mono fun t ↦ ?_
    by_cases hzt : 0 ≤ z t
    · left
      exact ite_eq_left_iff.mpr fun h ↦ absurd hzt h
    · have hx't : x' t = ηd * x t := ite_eq_right_iff.mpr fun h ↦ absurd h hzt
      rw [hx't]
      rcases le_total 0 (x t) with hxt | hxt
      · right
        have hgx_eq : powerEfficiencyInv ηc ηd x t = scalarEfficiencyInv ηc ηd (x t) := by
          simp [scalarEfficiencyInv]
        have hx'_nonneg : 0 ≤ ηd * x t := mul_nonneg hηd.le hxt
        have hle : ηd * x t ≤ powerEfficiencyInv ηc ηd x t := by
          rw [hgx_eq]
          exact mul_le_scalarEfficiencyInv hη (x t)
        exact ⟨hx'_nonneg, hx'_nonneg.trans hle, hle⟩
      · left
        have hgx_eq : powerEfficiencyInv ηc ηd x t = scalarEfficiencyInv ηc ηd (x t) := by
          simp [scalarEfficiencyInv]
        rw [hgx_eq, scalarEfficiencyInv_of_nonpos hxt]
  have h3y : c y' ≤ c (powerEfficiencyInv ηc ηd y) := by
    refine coordinateWiseMonotoneOn_le_of_forall hc_mono fun t ↦ ?_
    by_cases hzt : 0 ≤ z t
    · left
      exact ite_eq_left_iff.mpr fun h ↦ absurd hzt h
    · have hy't : y' t = ηd * y t := ite_eq_right_iff.mpr fun h ↦ absurd h hzt
      rw [hy't]
      rcases le_total 0 (y t) with hyt | hyt
      · right
        have hgy_eq : powerEfficiencyInv ηc ηd y t = scalarEfficiencyInv ηc ηd (y t) := by
          simp [scalarEfficiencyInv]
        have hy'_nonneg : 0 ≤ ηd * y t := mul_nonneg hηd.le hyt
        have hle : ηd * y t ≤ powerEfficiencyInv ηc ηd y t := by
          rw [hgy_eq]
          exact mul_le_scalarEfficiencyInv hη (y t)
        exact ⟨hy'_nonneg, hy'_nonneg.trans hle, hle⟩
      · left
        have hgy_eq : powerEfficiencyInv ηc ηd y t = scalarEfficiencyInv ηc ηd (y t) := by
          simp [scalarEfficiencyInv]
        rw [hgy_eq, scalarEfficiencyInv_of_nonpos hyt]
  have h3 : a * c x' + b * c y' ≤
      a * c (powerEfficiencyInv ηc ηd x) + b * c (powerEfficiencyInv ηc ηd y) :=
    add_le_add (mul_le_mul_of_nonneg_left h3x ha) (mul_le_mul_of_nonneg_left h3y hb)
  simpa [Function.comp_apply, smul_eq_mul, z] using h1.trans (h2.trans h3)

/-- **Theorem 3** (`thm:cvx_cond`): if $c : \mathbb{R}^T \to \mathbb{R}$ is convex and
coordinate-wise nondecreasing on $[0, \infty)$ and $0 < \eta^d \le 1/\eta^c$, then the
reformulated objective $c \circ \phi^{-1}$ is convex on $\mathbb{R}^T$. -/
theorem convexOn_comp_energyToPower {T : ℕ} {Δ ηc ηd lam x0 : ℝ}
    (hηc : 0 < ηc) (hηd : 0 < ηd) (hη : ηd ≤ 1 / ηc)
    {c : (Fin T → ℝ) → ℝ} (hc_conv : ConvexOn ℝ Set.univ c)
    (hc_mono : CoordinateWiseMonotoneOn c (Set.Ici 0)) :
    ConvexOn ℝ Set.univ (c ∘ energyToPower Δ ηc ηd lam x0) := by
  have hcomp :
      c ∘ energyToPower Δ ηc ηd lam x0 =
        (c ∘ powerEfficiencyInv ηc ηd) ∘ energyToStateAffineMap T Δ lam x0 := by
    ext x
    simp [energyToPower_def, energyToStateAffineMap]
  rw [hcomp]
  simpa using
    (convexOn_comp_powerEfficiencyInv hηc hηd hη hc_conv hc_mono).comp_affineMap
      (energyToStateAffineMap T Δ lam x0)

/-! ### Benchmark storage optimization examples (Table I and Section III-A) -/

/-- **Table I, Example (a) (convexity)**: the peak shaving objective
$c(u) = \max_{t \in \{0, \dots, T-1\}} |u_t + \ell_t|$ is convex on $\mathbb{R}^T$. -/
theorem convexOn_peakShavingCost {T : ℕ} (ℓ : Fin T → ℝ) :
    ConvexOn ℝ Set.univ (peakShavingCost ℓ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [peakShavingCost_def, smul_eq_mul]
  split_ifs with hT
  · have hne : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, hT⟩, Finset.mem_univ _⟩
    refine Finset.sup'_le hne _ fun t _ ↦ ?_
    have hlin : (a • x + b • y) t + ℓ t = a * (x t + ℓ t) + b * (y t + ℓ t) := by
      calc
        (a • x + b • y) t + ℓ t = a * x t + b * y t + (a + b) * ℓ t := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hab, one_mul]
        _ = a * (x t + ℓ t) + b * (y t + ℓ t) := by ring
    have hxt : |x t + ℓ t| ≤ Finset.univ.sup' hne (fun s ↦ |x s + ℓ s|) :=
      Finset.le_sup' (fun s ↦ |x s + ℓ s|) (Finset.mem_univ t)
    have hyt : |y t + ℓ t| ≤ Finset.univ.sup' hne (fun s ↦ |y s + ℓ s|) :=
      Finset.le_sup' (fun s ↦ |y s + ℓ s|) (Finset.mem_univ t)
    calc
      |(a • x + b • y) t + ℓ t| = |a * (x t + ℓ t) + b * (y t + ℓ t)| := by rw [hlin]
      _ ≤ |a * (x t + ℓ t)| + |b * (y t + ℓ t)| := abs_add_le _ _
      _ = a * |x t + ℓ t| + b * |y t + ℓ t| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * Finset.univ.sup' hne (fun s ↦ |x s + ℓ s|) +
            b * Finset.univ.sup' hne (fun s ↦ |y s + ℓ s|) :=
        add_le_add (mul_le_mul_of_nonneg_left hxt ha) (mul_le_mul_of_nonneg_left hyt hb)
  · simp

/-- **Table I, Example (a) (monotonicity)**: when $\ell_t \ge 0$ for all $t$, the peak shaving
objective is coordinate-wise nondecreasing on $[0, \infty)$. -/
theorem coordinateWiseMonotoneOn_peakShavingCost {T : ℕ} {ℓ : Fin T → ℝ} (hℓ : 0 ≤ ℓ) :
    CoordinateWiseMonotoneOn (peakShavingCost ℓ) (Set.Ici 0) := by
  rw [coordinateWiseMonotoneOn_def]
  intro i x y hxi _ hxy hagree
  simp only [peakShavingCost_def]
  split_ifs with hT
  · have hne : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, hT⟩, Finset.mem_univ _⟩
    refine Finset.sup'_le hne _ fun t _ ↦ ?_
    have hyt : |y t + ℓ t| ≤ Finset.univ.sup' hne (fun s ↦ |y s + ℓ s|) :=
      Finset.le_sup' (fun s ↦ |y s + ℓ s|) (Finset.mem_univ t)
    refine le_trans ?_ hyt
    by_cases hti : t = i
    · subst hti
      have hx0 : 0 ≤ x t + ℓ t := add_nonneg hxi (hℓ t)
      have hy0 : 0 ≤ y t + ℓ t := add_nonneg (hxi.trans hxy) (hℓ t)
      rw [abs_of_nonneg hx0, abs_of_nonneg hy0]
      exact add_le_add_left hxy (ℓ t)
    · rw [hagree t hti]
  · exact le_rfl

/-- **Table I, Example (a)**: for $\ell \ge 0$ and $0 < \eta^d \le 1/\eta^c$, the reformulated
peak shaving objective is convex. -/
theorem convexOn_peakShavingCost_comp_energyToPower {T : ℕ} {Δ ηc ηd lam x0 : ℝ}
    (hηc : 0 < ηc) (hηd : 0 < ηd) (hη : ηd ≤ 1 / ηc)
    {ℓ : Fin T → ℝ} (hℓ : 0 ≤ ℓ) :
    ConvexOn ℝ Set.univ (peakShavingCost ℓ ∘ energyToPower Δ ηc ηd lam x0) :=
  convexOn_comp_energyToPower hηc hηd hη (convexOn_peakShavingCost ℓ)
    (coordinateWiseMonotoneOn_peakShavingCost hℓ)

/-- **Table I, Example (b) (convexity)**: the load balancing objective
$c(u) = \sum_{t=0}^{T-1} (u_t + \ell_t)^2$ is convex on $\mathbb{R}^T$. -/
theorem convexOn_loadBalancingCost {T : ℕ} (ℓ : Fin T → ℝ) :
    ConvexOn ℝ Set.univ (loadBalancingCost ℓ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [loadBalancingCost_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hlin : (a • x + b • y) t + ℓ t = a * (x t + ℓ t) + b * (y t + ℓ t) := by
    calc
      (a • x + b • y) t + ℓ t = a * x t + b * y t + (a + b) * ℓ t := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hab, one_mul]
      _ = a * (x t + ℓ t) + b * (y t + ℓ t) := by ring
  have hid :
      a * (x t + ℓ t) ^ 2 + b * (y t + ℓ t) ^ 2 -
        (a * (x t + ℓ t) + b * (y t + ℓ t)) ^ 2 =
        a * b * ((x t + ℓ t) - (y t + ℓ t)) ^ 2 := by
    have ha' : a = a ^ 2 + a * b := by
      calc
        a = a * (a + b) := by rw [hab, mul_one]
        _ = a ^ 2 + a * b := by ring
    have hb' : b = a * b + b ^ 2 := by
      calc
        b = b * (a + b) := by rw [hab, mul_one]
        _ = a * b + b ^ 2 := by ring
    calc
      a * (x t + ℓ t) ^ 2 + b * (y t + ℓ t) ^ 2 -
          (a * (x t + ℓ t) + b * (y t + ℓ t)) ^ 2
        = (a ^ 2 + a * b) * (x t + ℓ t) ^ 2 + (a * b + b ^ 2) * (y t + ℓ t) ^ 2 -
            (a * (x t + ℓ t) + b * (y t + ℓ t)) ^ 2 := by rw [← ha', ← hb']
      _ = a * b * ((x t + ℓ t) - (y t + ℓ t)) ^ 2 := by ring
  rw [hlin]
  have hnonneg : 0 ≤ a * b * ((x t + ℓ t) - (y t + ℓ t)) ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  rw [← hid] at hnonneg
  exact sub_nonneg.mp hnonneg

/-- **Table I, Example (b) (monotonicity)**: when $\ell_t \ge 0$ for all $t$, the load balancing
objective is coordinate-wise nondecreasing on $[0, \infty)$. -/
theorem coordinateWiseMonotoneOn_loadBalancingCost {T : ℕ} {ℓ : Fin T → ℝ} (hℓ : 0 ≤ ℓ) :
    CoordinateWiseMonotoneOn (loadBalancingCost ℓ) (Set.Ici 0) := by
  rw [coordinateWiseMonotoneOn_def]
  intro i x y hxi _ hxy hagree
  simp only [loadBalancingCost_apply]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  by_cases hti : t = i
  · subst hti
    have hx0 : 0 ≤ x t + ℓ t := add_nonneg hxi (hℓ t)
    have hle : x t + ℓ t ≤ y t + ℓ t := add_le_add_left hxy (ℓ t)
    exact pow_le_pow_left₀ hx0 hle 2
  · rw [hagree t hti]

/-- **Table I, Example (b)**: for $\ell \ge 0$ and $0 < \eta^d \le 1/\eta^c$, the reformulated
load balancing objective is convex. -/
theorem convexOn_loadBalancingCost_comp_energyToPower {T : ℕ} {Δ ηc ηd lam x0 : ℝ}
    (hηc : 0 < ηc) (hηd : 0 < ηd) (hη : ηd ≤ 1 / ηc)
    {ℓ : Fin T → ℝ} (hℓ : 0 ≤ ℓ) :
    ConvexOn ℝ Set.univ (loadBalancingCost ℓ ∘ energyToPower Δ ηc ηd lam x0) :=
  convexOn_comp_energyToPower hηc hηd hη (convexOn_loadBalancingCost ℓ)
    (coordinateWiseMonotoneOn_loadBalancingCost hℓ)

/-- **Table I, Example (c) (convexity)**: the power regulation objective
$c(u) = \sum_{t=0}^{T-1} |u_t - r_t|$ is convex on $\mathbb{R}^T$. -/
theorem convexOn_powerRegulationCost {T : ℕ} (r : Fin T → ℝ) :
    ConvexOn ℝ Set.univ (powerRegulationCost r) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [powerRegulationCost_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hlin : (a • x + b • y) t - r t = a * (x t - r t) + b * (y t - r t) := by
    calc
      (a • x + b • y) t - r t = a * x t + b * y t - (a + b) * r t := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hab, one_mul]
      _ = a * (x t - r t) + b * (y t - r t) := by ring
  calc
    |(a • x + b • y) t - r t| = |a * (x t - r t) + b * (y t - r t)| := by rw [hlin]
    _ ≤ |a * (x t - r t)| + |b * (y t - r t)| := abs_add_le _ _
    _ = a * |x t - r t| + b * |y t - r t| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- **Table I, Example (c) (monotonicity)**: when $r_t \le 0$ for all $t$, the power regulation
objective is coordinate-wise nondecreasing on $[0, \infty)$. -/
theorem coordinateWiseMonotoneOn_powerRegulationCost {T : ℕ} {r : Fin T → ℝ} (hr : r ≤ 0) :
    CoordinateWiseMonotoneOn (powerRegulationCost r) (Set.Ici 0) := by
  rw [coordinateWiseMonotoneOn_def]
  intro i x y hxi _ hxy hagree
  simp only [powerRegulationCost_apply]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  by_cases hti : t = i
  · subst hti
    have hx0 : 0 ≤ x t - r t := sub_nonneg.mpr ((hr t).trans hxi)
    have hy0 : 0 ≤ y t - r t := sub_nonneg.mpr ((hr t).trans (hxi.trans hxy))
    rw [abs_of_nonneg hx0, abs_of_nonneg hy0]
    exact sub_le_sub_right hxy (r t)
  · rw [hagree t hti]

/-- **Table I, Example (c)**: for $r \le 0$ and $0 < \eta^d \le 1/\eta^c$, the reformulated
power regulation objective is convex. -/
theorem convexOn_powerRegulationCost_comp_energyToPower {T : ℕ} {Δ ηc ηd lam x0 : ℝ}
    (hηc : 0 < ηc) (hηd : 0 < ηd) (hη : ηd ≤ 1 / ηc)
    {r : Fin T → ℝ} (hr : r ≤ 0) :
    ConvexOn ℝ Set.univ (powerRegulationCost r ∘ energyToPower Δ ηc ηd lam x0) :=
  convexOn_comp_energyToPower hηc hηd hη (convexOn_powerRegulationCost r)
    (coordinateWiseMonotoneOn_powerRegulationCost hr)

private lemma energyArbitrageStep_eq_max {pb ps : ℝ} (hp : ps ≤ pb) (w : ℝ) :
    pb * max 0 w + ps * min 0 w = max (pb * w) (ps * w) := by
  rcases le_total 0 w with hw | hw
  · rw [max_eq_right hw, min_eq_left hw, mul_zero, add_zero, max_eq_left]
    exact mul_le_mul_of_nonneg_right hp hw
  · rw [max_eq_left hw, min_eq_right hw, mul_zero, zero_add, max_eq_right]
    exact mul_le_mul_of_nonpos_right' hp hw

/-- **Table I, Example (d) (convexity)**: when $p_t^{\mathrm{sell}} \le p_t^{\mathrm{buy}}$ for
all $t$, the energy arbitrage objective is convex on $\mathbb{R}^T$. -/
theorem convexOn_energyArbitrageCost_of_le {T : ℕ} {pBuy pSell : Fin T → ℝ} (hp : pSell ≤ pBuy) :
    ConvexOn ℝ Set.univ (energyArbitrageCost pBuy pSell) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [energyArbitrageCost_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [energyArbitrageStep_eq_max (hp t), max_le_iff]
  have hx1 : pBuy t * x t ≤ pBuy t * max 0 (x t) + pSell t * min 0 (x t) := by
    rw [energyArbitrageStep_eq_max (hp t)]
    exact le_max_left _ _
  have hy1 : pBuy t * y t ≤ pBuy t * max 0 (y t) + pSell t * min 0 (y t) := by
    rw [energyArbitrageStep_eq_max (hp t)]
    exact le_max_left _ _
  have hx2 : pSell t * x t ≤ pBuy t * max 0 (x t) + pSell t * min 0 (x t) := by
    rw [energyArbitrageStep_eq_max (hp t)]
    exact le_max_right _ _
  have hy2 : pSell t * y t ≤ pBuy t * max 0 (y t) + pSell t * min 0 (y t) := by
    rw [energyArbitrageStep_eq_max (hp t)]
    exact le_max_right _ _
  constructor
  · calc
      pBuy t * ((a • x + b • y) t) = a * (pBuy t * x t) + b * (pBuy t * y t) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      _ ≤ a * (pBuy t * max 0 (x t) + pSell t * min 0 (x t)) +
            b * (pBuy t * max 0 (y t) + pSell t * min 0 (y t)) :=
        add_le_add (mul_le_mul_of_nonneg_left hx1 ha) (mul_le_mul_of_nonneg_left hy1 hb)
  · calc
      pSell t * ((a • x + b • y) t) = a * (pSell t * x t) + b * (pSell t * y t) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      _ ≤ a * (pBuy t * max 0 (x t) + pSell t * min 0 (x t)) +
            b * (pBuy t * max 0 (y t) + pSell t * min 0 (y t)) :=
        add_le_add (mul_le_mul_of_nonneg_left hx2 ha) (mul_le_mul_of_nonneg_left hy2 hb)

/-- **Section III-A, Example (d) (monotonicity)**: when $p_t^{\mathrm{buy}} \ge
(p_t^{\mathrm{sell}})^+$ for all $t$, the energy arbitrage objective is coordinate-wise
nondecreasing on $[0, \infty)$. -/
theorem coordinateWiseMonotoneOn_energyArbitrageCost {T : ℕ} {pBuy pSell : Fin T → ℝ}
    (hp : ∀ t, max 0 (pSell t) ≤ pBuy t) :
    CoordinateWiseMonotoneOn (energyArbitrageCost pBuy pSell) (Set.Ici 0) := by
  rw [coordinateWiseMonotoneOn_def]
  intro i x y hxi hyi hxy hagree
  simp only [energyArbitrageCost_apply]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  by_cases hti : t = i
  · subst hti
    have hpb : 0 ≤ pBuy t := (le_max_left 0 (pSell t)).trans (hp t)
    simp only [max_eq_right hxi, min_eq_left hxi, max_eq_right hyi, min_eq_left hyi,
      mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_left hxy hpb
  · rw [hagree t hti]

private lemma energyArbitrageCost_comp_powerEfficiencyInv {T : ℕ} {ηc ηd : ℝ}
    (hηc : 0 < ηc) (hηd : 0 < ηd) (pBuy pSell v : Fin T → ℝ) :
    energyArbitrageCost pBuy pSell (powerEfficiencyInv ηc ηd v) =
      energyArbitrageCost (fun t ↦ (1 / ηc) * pBuy t) (fun t ↦ ηd * pSell t) v := by
  simp only [energyArbitrageCost_apply, powerEfficiencyInv_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rcases le_total 0 (v t) with hv | hv
  · have hscaled : 0 ≤ (1 / ηc) * v t := mul_nonneg (one_div_nonneg.mpr hηc.le) hv
    simp only [max_eq_right hv, min_eq_left hv, mul_zero, add_zero, max_eq_right hscaled,
      min_eq_left hscaled]
    ring
  · have hscaled : ηd * v t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hηd.le hv
    simp only [max_eq_left hv, min_eq_right hv, mul_zero, zero_add, max_eq_left hscaled,
      min_eq_right hscaled]
    ring

/-- **Table I, Example (d)**: when $(1/\eta^c) p_t^{\mathrm{buy}} \ge \eta^d p_t^{\mathrm{sell}}$
for all $t$, the reformulated energy arbitrage objective $c \circ \phi^{-1}$ is convex. -/
theorem convexOn_energyArbitrageCost_comp_energyToPower {T : ℕ} {Δ ηc ηd lam x0 : ℝ}
    (hηc : 0 < ηc) (hηd : 0 < ηd)
    {pBuy pSell : Fin T → ℝ} (hp : ∀ t, ηd * pSell t ≤ (1 / ηc) * pBuy t) :
    ConvexOn ℝ Set.univ (energyArbitrageCost pBuy pSell ∘ energyToPower Δ ηc ηd lam x0) := by
  have hcomp :
      energyArbitrageCost pBuy pSell ∘ energyToPower Δ ηc ηd lam x0 =
        energyArbitrageCost (fun t ↦ (1 / ηc) * pBuy t) (fun t ↦ ηd * pSell t) ∘
          energyToStateAffineMap T Δ lam x0 := by
    ext x
    simp only [Function.comp_apply, energyToPower_def, energyToStateAffineMap,
      AffineMap.coe_mk]
    exact energyArbitrageCost_comp_powerEfficiencyInv hηc hηd pBuy pSell _
  rw [hcomp]
  simpa using
    (convexOn_energyArbitrageCost_of_le hp).comp_affineMap (energyToStateAffineMap T Δ lam x0)

/-- **Section III-A, Example (d) (non-necessity of Theorem 3)**: for $T = 1$,
$\eta^c = \eta^d = 1/2$, $p^{\mathrm{buy}} = -1$, and $p^{\mathrm{sell}} = -4$, the condition
$(1/\eta^c) p^{\mathrm{buy}} = -2 \ge -2 = \eta^d p^{\mathrm{sell}}$ holds (so $c \circ \phi^{-1}$
is convex), yet $c$ is not coordinate-wise nondecreasing on $[0, \infty)$. -/
theorem not_coordinateWiseMonotoneOn_energyArbitrageCost_example :
    ¬ CoordinateWiseMonotoneOn
      (energyArbitrageCost (fun _ : Fin 1 ↦ (-1 : ℝ)) (fun _ : Fin 1 ↦ (-4 : ℝ)))
      (Set.Ici 0) := by
  intro hmono
  rw [coordinateWiseMonotoneOn_def] at hmono
  have hle := hmono 0 (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ))
    (by simp) (by simp) (by norm_num) (fun j hj ↦ False.elim (hj (Subsingleton.elim j 0)))
  simp [energyArbitrageCost_apply] at hle
  norm_num at hle

/-- **Table I, Example (e) (nonconvexity)**: for $T = 2$, $\Delta = 1$, $\eta^c = \eta^d = 1/2$,
$\lambda = 1$, $x_0 = 0$, and $s = (0, 0)$, the reformulated power smoothing objective
$c \circ \phi^{-1}$ is not convex on $\mathbb{R}^2$ (witnessed by $x_1 = (1/2, 1)$ and
$x_2 = (-2, 0)$ with equal weights $1/2$). -/
theorem not_convexOn_powerSmoothingCost_comp_energyToPower_example :
    ¬ ConvexOn ℝ Set.univ
      (powerSmoothingCost (fun _ : Fin 2 ↦ (0 : ℝ)) ∘ energyToPower 1 (1 / 2) (1 / 2) 1 0) := by
  intro hconv
  let x1 : Fin 2 → ℝ := ![1 / 2, 1]
  let x2 : Fin 2 → ℝ := ![-2, 0]
  have hmid := hconv.2 (Set.mem_univ x1) (Set.mem_univ x2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [Function.comp_apply, smul_eq_mul] at hmid
  have hval1 :
      powerSmoothingCost (fun _ : Fin 2 ↦ (0 : ℝ))
        (energyToPower 1 (1 / 2) (1 / 2) 1 0 x1) = 0 := by
    simp [powerSmoothingCost_def, energyToPower_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, x1]
    norm_num
  have hval2 :
      powerSmoothingCost (fun _ : Fin 2 ↦ (0 : ℝ))
        (energyToPower 1 (1 / 2) (1 / 2) 1 0 x2) = 5 := by
    simp [powerSmoothingCost_def, energyToPower_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, x2]
    norm_num
  have hvalm :
      powerSmoothingCost (fun _ : Fin 2 ↦ (0 : ℝ))
        (energyToPower 1 (1 / 2) (1 / 2) 1 0 ((1 / 2 : ℝ) • x1 + (1 / 2 : ℝ) • x2)) =
        23 / 8 := by
    simp [powerSmoothingCost_def, energyToPower_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, x1, x2]
    norm_num
  rw [hvalm, hval1, hval2] at hmid
  norm_num at hmid

end

end Papers.arxiv_2403_14010
