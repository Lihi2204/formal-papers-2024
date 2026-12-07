module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khoa D. Nguyen, Anwesh Ray, "Counting
   rational maps on $\mathbb{P}^1$ with prescribed local conditions", arXiv:2408.15648 (v5,
   arXiv:2408.15648v3), https://arxiv.org/abs/2408.15648,
   DOI: https://doi.org/10.1007/s40993-026-00703-8. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Papers.arxiv_2408_15648.LocalConditionDensity
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Tail Prime-Divisor Estimates, Prime Euler Products, and Box Schanuel Asymptotics

Formalizes bounded `liminf` / `limsup` comparison inequalities, the uniform tail prime-divisor
density estimate on `ℤ^{2d+2}`, convergent infinite products over primes and their Euler-product
evaluation in terms of `riemannZeta`, the box version of Schanuel's asymptotic for `ℙ^{2d+1}(ℚ, r⃗)`
and `ℛ^{(d)}(r⃗)`, and exact proportionality of `coprimeLift` affine densities under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2408_15648.tailPrimeGcdSet`,
  `Papers.arxiv_2408_15648.upperAffineBoxDensity_tailPrimeGcdSet_le`,
  `Papers.arxiv_2408_15648.tendsto_upperAffineBoxDensity_tailPrimeGcdSet`: uniform tail GCD set
  `T_{>Z}` and vanishing of its upper affine box density as `Z → ∞`.
* `Papers.arxiv_2408_15648.eulerPrimeProd`,
  `Papers.arxiv_2408_15648.eulerPrimeProd_one_sub_inv_pow`,
  `Papers.arxiv_2408_15648.eulerPrimeProd_localAffineDensity_eq`: convergent Euler products over
  primes and relation `∏_p π(S_p) = (1 / ζ(2d + 2)) ∏_p π(𝒮_p)`.
* `Papers.arxiv_2408_15648.tendsto_projSpaceBoxCount_div_boxCount`,
  `Papers.arxiv_2408_15648.tendsto_ratMapLocus_div_projSpaceBoxCount`,
  `Papers.arxiv_2408_15648.ratMapBoxRatio`,
  `Papers.arxiv_2408_15648.coprimeLift_densities_eq`: box counting limits for `ℙ^{2d+1}(ℚ, r⃗)`
  and `ℛ^{(d)}(r⃗)`, `ℛ^{(d)}(r⃗)` denominator equivalence, and `coprimeLift` proportionality.

## Source correspondence

* `arXiv:2408.15648v3`, Section 2.2 (`v5_Submitted.tex:459-461`): `ℛ^{(d)}(r⃗)` denominator
  equivalence for box and weak box densities.
* `arXiv:2408.15648v3`, Section 3.1 (`v5_Submitted.tex:523-566`).
* `arXiv:2408.15648v3`, Section 3.2 (`v5_Submitted.tex:600-603`): prime partial-product limit
  convention.

## Formalization Notes

* None.
-/

@[expose] public section

namespace Papers.arxiv_2408_15648

open Filter
open scoped Topology

/-! ### 1. Bounded `liminf` / `limsup` inequalities and iterated weak-box invariance -/

/-- Monotonicity of `Filter.limsup` for eventually interval-bounded real functions. -/
theorem limsup_mono_of_bounded {α : Type*} {f : Filter α} [NeBot f] {u v : α → ℝ}
    {a b : ℝ} (hu : ∀ᶠ x in f, a ≤ u x ∧ u x ≤ b) (hv : ∀ᶠ x in f, a ≤ v x ∧ v x ≤ b)
    (huv : ∀ᶠ x in f, u x ≤ v x) : Filter.limsup u f ≤ Filter.limsup v f := by
  obtain ⟨_, _, hu_coble, _⟩ := isBoundedUnder_of_eventually_Icc hu
  obtain ⟨hv_ube, _, _, _⟩ := isBoundedUnder_of_eventually_Icc hv
  refine le_limsup_of_le hv_ube fun c hc ↦ limsup_le_of_le hu_coble ?_
  filter_upwards [huv, hc] with x h1 h2 using h1.trans h2

/-- Monotonicity of `Filter.liminf` for eventually interval-bounded real functions. -/
theorem liminf_mono_of_bounded {α : Type*} {f : Filter α} [NeBot f] {u v : α → ℝ}
    {a b : ℝ} (hu : ∀ᶠ x in f, a ≤ u x ∧ u x ≤ b) (hv : ∀ᶠ x in f, a ≤ v x ∧ v x ≤ b)
    (huv : ∀ᶠ x in f, u x ≤ v x) : Filter.liminf u f ≤ Filter.liminf v f := by
  obtain ⟨_, hu_uge, _, _⟩ := isBoundedUnder_of_eventually_Icc hu
  obtain ⟨_, _, _, hv_cobge⟩ := isBoundedUnder_of_eventually_Icc hv
  refine liminf_le_of_le hu_uge fun c hc ↦ le_liminf_of_le hv_cobge ?_
  filter_upwards [huv, hc] with x h1 h2 using h2.trans h1

/-- Subadditivity of `Filter.limsup` for eventually interval-bounded real functions. -/
theorem limsup_add_le_of_bounded {α : Type*} {f : Filter α} [NeBot f] {u v : α → ℝ}
    {a₁ b₁ a₂ b₂ : ℝ} (hu : ∀ᶠ x in f, a₁ ≤ u x ∧ u x ≤ b₁)
    (hv : ∀ᶠ x in f, a₂ ≤ v x ∧ v x ≤ b₂) :
    Filter.limsup (fun x ↦ u x + v x) f ≤ Filter.limsup u f + Filter.limsup v f := by
  have huv : ∀ᶠ x in f, a₁ + a₂ ≤ u x + v x ∧ u x + v x ≤ b₁ + b₂ := by
    filter_upwards [hu, hv] with x hx hy using ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩
  obtain ⟨hu_ube, _, _, _⟩ := isBoundedUnder_of_eventually_Icc hu
  obtain ⟨hv_ube, _, _, _⟩ := isBoundedUnder_of_eventually_Icc hv
  obtain ⟨_, _, huv_coble, _⟩ := isBoundedUnder_of_eventually_Icc huv
  have hstep : Filter.limsup (fun x ↦ u x + v x) f - Filter.limsup v f ≤ Filter.limsup u f := by
    refine le_limsup_of_le hu_ube fun c₁ hc₁ ↦ ?_
    have hstep2 : Filter.limsup (fun x ↦ u x + v x) f - c₁ ≤ Filter.limsup v f := by
      refine le_limsup_of_le hv_ube fun c₂ hc₂ ↦ ?_
      have hle : Filter.limsup (fun x ↦ u x + v x) f ≤ c₁ + c₂ := by
        refine limsup_le_of_le huv_coble ?_
        filter_upwards [hc₁, hc₂] with x hx hy using add_le_add hx hy
      linarith
    linarith
  linarith

/-- Lower bound `liminf u - limsup e ≤ liminf (u - e)` for eventually interval-bounded functions. -/
theorem liminf_sub_ge_of_bounded {α : Type*} {f : Filter α} [NeBot f] {u e : α → ℝ}
    {a₁ b₁ a₂ b₂ : ℝ} (hu : ∀ᶠ x in f, a₁ ≤ u x ∧ u x ≤ b₁)
    (he : ∀ᶠ x in f, a₂ ≤ e x ∧ e x ≤ b₂) :
    Filter.liminf u f - Filter.limsup e f ≤ Filter.liminf (fun x ↦ u x - e x) f := by
  have hue : ∀ᶠ x in f, a₁ - b₂ ≤ u x - e x ∧ u x - e x ≤ b₁ - a₂ := by
    filter_upwards [hu, he] with x hx hy using ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩
  obtain ⟨_, hu_uge, _, _⟩ := isBoundedUnder_of_eventually_Icc hu
  obtain ⟨he_ube, _, _, _⟩ := isBoundedUnder_of_eventually_Icc he
  obtain ⟨_, _, _, hue_cobge⟩ := isBoundedUnder_of_eventually_Icc hue
  have hstep : Filter.liminf u f ≤
      Filter.liminf (fun x ↦ u x - e x) f + Filter.limsup e f := by
    refine liminf_le_of_le hu_uge fun c₁ hc₁ ↦ ?_
    have hstep2 : c₁ - Filter.liminf (fun x ↦ u x - e x) f ≤ Filter.limsup e f := by
      refine le_limsup_of_le he_ube fun c₂ hc₂ ↦ ?_
      have hge : c₁ - c₂ ≤ Filter.liminf (fun x ↦ u x - e x) f := by
        refine le_liminf_of_le hue_cobge ?_
        filter_upwards [hc₁, hc₂] with x hx hy using sub_le_sub hx hy
      linarith
    linarith
  linarith

private lemma liminf_const_mul_le_of_pos {α : Type*} {f : Filter α} [NeBot f] {u : α → ℝ}
    {a b c : ℝ} (hc : 0 < c) (hu : ∀ᶠ x in f, a ≤ u x ∧ u x ≤ b) :
    Filter.liminf (fun x ↦ c * u x) f ≤ c * Filter.liminf u f ∧
      c * Filter.limsup u f ≤ Filter.limsup (fun x ↦ c * u x) f := by
  have hcu : ∀ᶠ x in f, c * a ≤ c * u x ∧ c * u x ≤ c * b :=
    hu.mono fun _ hx ↦ ⟨mul_le_mul_of_nonneg_left hx.1 hc.le, mul_le_mul_of_nonneg_left hx.2 hc.le⟩
  obtain ⟨_, _, hu_coble, hu_cobge⟩ := isBoundedUnder_of_eventually_Icc hu
  obtain ⟨hcu_ube, hcu_uge, _, _⟩ := isBoundedUnder_of_eventually_Icc hcu
  refine ⟨liminf_le_of_le hcu_uge fun y hy ↦ ?_, le_limsup_of_le hcu_ube fun y hy ↦ ?_⟩
  · exact (div_le_iff₀' hc).mp
      (le_liminf_of_le hu_cobge (hy.mono fun _ hx ↦ (div_le_iff₀' hc).mpr hx))
  · exact (le_div_iff₀' hc).mp
      (limsup_le_of_le hu_coble (hy.mono fun _ hx ↦ (le_div_iff₀' hc).mpr hx))

private lemma liminf_limsup_const_mul_of_pos {α : Type*} {f : Filter α} [NeBot f] {u : α → ℝ}
    {a b c : ℝ} (hc : 0 < c) (hu : ∀ᶠ x in f, a ≤ u x ∧ u x ≤ b) :
    Filter.liminf (fun x ↦ c * u x) f = c * Filter.liminf u f ∧
      Filter.limsup (fun x ↦ c * u x) f = c * Filter.limsup u f := by
  have h1 := liminf_const_mul_le_of_pos hc hu
  have hcu : ∀ᶠ x in f, c * a ≤ c * u x ∧ c * u x ≤ c * b :=
    hu.mono fun _ hx ↦ ⟨mul_le_mul_of_nonneg_left hx.1 hc.le, mul_le_mul_of_nonneg_left hx.2 hc.le⟩
  have h2 := liminf_const_mul_le_of_pos (inv_pos.mpr hc) hcu
  have hinv_u : (fun x ↦ c⁻¹ * (c * u x)) = u := funext fun x ↦ inv_mul_cancel_left₀ hc.ne' (u x)
  rw [hinv_u] at h2
  constructor
  · refine le_antisymm h1.1 ?_
    have hm := mul_le_mul_of_nonneg_left h2.1 hc.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hm
  · refine le_antisymm ?_ h1.2
    have hm := mul_le_mul_of_nonneg_left h2.2 hc.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hm

private lemma weak_liminf_and_limsup_eq_of_tendsto_sub_zero {N : ℕ} (hN : 1 < N) (i : Fin N)
    {u w : (Fin N → ℝ) → ℝ} {a b : ℝ} (hu : ∀ r, a ≤ u r ∧ u r ≤ b)
    (hdiff : Tendsto (fun r ↦ w r - u r) (boxFilter N) (𝓝 0)) :
    Filter.liminf (fun rHat ↦ Filter.liminf (fun rn ↦ w (spliceVec i rHat rn)) Filter.atTop)
        (hatBoxFilter N i) =
      Filter.liminf (fun rHat ↦ Filter.liminf (fun rn ↦ u (spliceVec i rHat rn)) Filter.atTop)
        (hatBoxFilter N i) ∧
    Filter.limsup (fun rHat ↦ Filter.limsup (fun rn ↦ w (spliceVec i rHat rn)) Filter.atTop)
        (hatBoxFilter N i) =
      Filter.limsup (fun rHat ↦ Filter.limsup (fun rn ↦ u (spliceVec i rHat rn)) Filter.atTop)
        (hatBoxFilter N i) := by
  let gInf_u := fun rHat ↦ Filter.liminf (fun rn ↦ u (spliceVec i rHat rn)) Filter.atTop
  let gInf_w := fun rHat ↦ Filter.liminf (fun rn ↦ w (spliceVec i rHat rn)) Filter.atTop
  let gSup_u := fun rHat ↦ Filter.limsup (fun rn ↦ u (spliceVec i rHat rn)) Filter.atTop
  let gSup_w := fun rHat ↦ Filter.limsup (fun rn ↦ w (spliceVec i rHat rn)) Filter.atTop
  have hinner_u := fun rHat ↦ isBoundedUnder_of_eventually_Icc (f := Filter.atTop)
    (Eventually.of_forall fun rn ↦ hu (spliceVec i rHat rn))
  have hgInf_u_bd : ∀ rHat, a ≤ gInf_u rHat ∧ gInf_u rHat ≤ b := fun rHat ↦
    ⟨le_liminf_of_le (hinner_u rHat).2.2.2 (Eventually.of_forall fun _ ↦ (hu _).1),
      (liminf_le_limsup (hinner_u rHat).1 (hinner_u rHat).2.1).trans
        (limsup_le_of_le (hinner_u rHat).2.2.1 (Eventually.of_forall fun _ ↦ (hu _).2))⟩
  have hgSup_u_bd : ∀ rHat, a ≤ gSup_u rHat ∧ gSup_u rHat ≤ b := fun rHat ↦
    ⟨(hgInf_u_bd rHat).1.trans (liminf_le_limsup (hinner_u rHat).1 (hinner_u rHat).2.1),
      limsup_le_of_le (hinner_u rHat).2.2.1 (Eventually.of_forall fun _ ↦ (hu _).2)⟩
  obtain ⟨B₁, hB₁⟩ := (eventually_boxFilter_iff (by omega)).mp
    (((tendsto_order.mp hdiff).1 (-1) (by norm_num)).and ((tendsto_order.mp hdiff).2 1 zero_lt_one))
  have hstep : ∀ ε : ℝ, 0 < ε → ∀ᶠ rHat in hatBoxFilter N i,
      |gInf_w rHat - gInf_u rHat| < ε ∧ |gSup_w rHat - gSup_u rHat| < ε := by
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨B₂, hB₂⟩ := (eventually_boxFilter_iff (by omega)).mp
      (((tendsto_order.mp hdiff).1 (-(ε / 2)) (neg_lt_zero.mpr hε2)).and
        ((tendsto_order.mp hdiff).2 (ε / 2) hε2))
    rw [eventually_hatBoxFilter_iff hN i]
    refine ⟨max B₁ B₂, fun rHat hrHat ↦ ?_⟩
    have hsplice_ge : ∀ {B : ℝ}, (∀ j, B ≤ rHat j) → ∀ rn : ℝ, B ≤ rn →
        ∀ j : Fin N, B ≤ spliceVec i rHat rn j := fun hrB rn hrn j ↦ by
      by_cases hj : j = i
      · subst hj; simpa using hrn
      · simpa [hj] using hrB ⟨j, hj⟩
    have hw_bd : ∀ᶠ rn in Filter.atTop,
        a - 1 ≤ w (spliceVec i rHat rn) ∧ w (spliceVec i rHat rn) ≤ b + 1 := by
      filter_upwards [Filter.eventually_ge_atTop B₁] with rn hrn
      have hb1 := hB₁ _ (hsplice_ge (fun j ↦ (le_max_left _ _).trans (hrHat j)) rn hrn)
      have hub := hu (spliceVec i rHat rn)
      exact ⟨by linarith, by linarith⟩
    have hw_eps : ∀ᶠ rn in Filter.atTop,
        u (spliceVec i rHat rn) - ε / 2 ≤ w (spliceVec i rHat rn) ∧
          w (spliceVec i rHat rn) ≤ u (spliceVec i rHat rn) + ε / 2 := by
      filter_upwards [Filter.eventually_ge_atTop B₂] with rn hrn
      have hb2 := hB₂ _ (hsplice_ge (fun j ↦ (le_max_right _ _).trans (hrHat j)) rn hrn)
      exact ⟨by linarith, by linarith⟩
    obtain ⟨hw_ube, hw_uge, hw_coble, hw_cobge⟩ := isBoundedUnder_of_eventually_Icc hw_bd
    have hinf1 : gInf_u rHat ≤ gInf_w rHat + ε / 2 := by
      refine liminf_le_of_le (hinner_u rHat).2.1 fun c hc ↦ ?_
      have hcw : ∀ᶠ rn in Filter.atTop, c - ε / 2 ≤ w (spliceVec i rHat rn) := by
        filter_upwards [hc, hw_eps] with rn h1 h2 using by linarith
      linarith [le_liminf_of_le hw_cobge hcw]
    have hinf2 : gInf_w rHat ≤ gInf_u rHat + ε / 2 := by
      refine liminf_le_of_le hw_uge fun c hc ↦ ?_
      have hcu : ∀ᶠ rn in Filter.atTop, c - ε / 2 ≤ u (spliceVec i rHat rn) := by
        filter_upwards [hc, hw_eps] with rn h1 h2 using by linarith
      linarith [le_liminf_of_le (hinner_u rHat).2.2.2 hcu]
    have hsup1 : gSup_w rHat - ε / 2 ≤ gSup_u rHat := by
      refine le_limsup_of_le (hinner_u rHat).1 fun c hc ↦ ?_
      have hcw : ∀ᶠ rn in Filter.atTop, w (spliceVec i rHat rn) ≤ c + ε / 2 := by
        filter_upwards [hc, hw_eps] with rn h1 h2 using by linarith
      linarith [limsup_le_of_le hw_coble hcw]
    have hsup2 : gSup_u rHat - ε / 2 ≤ gSup_w rHat := by
      refine le_limsup_of_le hw_ube fun c hc ↦ ?_
      have hcu : ∀ᶠ rn in Filter.atTop, u (spliceVec i rHat rn) ≤ c + ε / 2 := by
        filter_upwards [hc, hw_eps] with rn h1 h2 using by linarith
      linarith [limsup_le_of_le (hinner_u rHat).2.2.1 hcu]
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have ht_inf : Tendsto (fun rHat ↦ gInf_w rHat - gInf_u rHat) (hatBoxFilter N i) (𝓝 0) :=
    Metric.tendsto_nhds.mpr fun ε hε ↦ (hstep ε hε).mono fun _ h ↦ by
      simpa [Real.dist_eq] using h.1
  have ht_sup : Tendsto (fun rHat ↦ gSup_w rHat - gSup_u rHat) (hatBoxFilter N i) (𝓝 0) :=
    Metric.tendsto_nhds.mpr fun ε hε ↦ (hstep ε hε).mono fun _ h ↦ by
      simpa [Real.dist_eq] using h.2
  exact ⟨(liminf_and_limsup_eq_of_tendsto_sub_zero (Eventually.of_forall hgInf_u_bd) ht_inf).1,
    (liminf_and_limsup_eq_of_tendsto_sub_zero (Eventually.of_forall hgSup_u_bd) ht_sup).2⟩

/-! ### 2. Tail prime-divisor set `T_{>Z}` and uniform tail estimate -/

/-- Tail prime-divisor set `T_{>Z} ⊆ ℤ^{2d+2}` of integer tuples whose greatest common divisor is
divisible by some prime `p > Z` (`v5_Submitted.tex:523-526`). -/
def tailPrimeGcdSet (d : ℕ) (Z : ℝ) : Set (Fin (2 * d + 2) → ℤ) :=
  {C | ∃ p : ℕ, p.Prime ∧ Z < (p : ℝ) ∧ (p : ℤ) ∣ Finset.univ.gcd C}

theorem tailPrimeGcdSet_def (d : ℕ) (Z : ℝ) :
    tailPrimeGcdSet d Z = {C | ∃ p : ℕ, p.Prime ∧ Z < (p : ℝ) ∧ (p : ℤ) ∣ Finset.univ.gcd C} :=
  rfl

@[simp]
theorem mem_tailPrimeGcdSet_iff {d : ℕ} {Z : ℝ} {C : Fin (2 * d + 2) → ℤ} :
    C ∈ tailPrimeGcdSet d Z ↔ ∃ p : ℕ, p.Prime ∧ Z < (p : ℝ) ∧ (p : ℤ) ∣ Finset.univ.gcd C :=
  Iff.rfl

/-- `C ∈ tailPrimeGcdSet d Z` iff some prime `p > Z` divides every entry of `C`. -/
theorem mem_tailPrimeGcdSet_iff_forall_dvd {d : ℕ} {Z : ℝ} {C : Fin (2 * d + 2) → ℤ} :
    C ∈ tailPrimeGcdSet d Z ↔
      ∃ p : ℕ, p.Prime ∧ Z < (p : ℝ) ∧ ∀ i : Fin (2 * d + 2), (p : ℤ) ∣ C i := by
  simp_rw [mem_tailPrimeGcdSet_iff, Finset.dvd_gcd_iff, Finset.mem_univ, forall_const]

/-- `tailPrimeGcdSet d Z` decreases as `Z` increases. -/
theorem tailPrimeGcdSet_antitone (d : ℕ) {Z₁ Z₂ : ℝ} (hZ : Z₁ ≤ Z₂) :
    tailPrimeGcdSet d Z₂ ⊆ tailPrimeGcdSet d Z₁ :=
  fun _ ⟨p, hp, hgt, hdvd⟩ ↦ ⟨p, hp, lt_of_le_of_lt hZ hgt, hdvd⟩

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i₀ s' hi₀ ih =>
    rw [Finset.prod_insert hi₀, Finset.prod_insert hi₀]
    have hf0 := h0 i₀ (Finset.mem_insert_self i₀ s')
    have hfg0 := hle i₀ (Finset.mem_insert_self i₀ s')
    exact mul_le_mul hfg0
      (ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hle i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (hf0.trans hfg0)

private lemma finset_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 :=
  (finset_prod_le_prod s f (fun _ ↦ 1) h0 h1).trans (by simp)

private lemma tendsto_sum_zero_finset {α ι : Type*} {l : Filter α} (s : Finset ι)
    (g : ι → α → ℝ) (h : ∀ i ∈ s, Tendsto (g i) l (𝓝 0)) :
    Tendsto (fun a ↦ ∑ i ∈ s, g i a) l (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | @insert i₀ s' hi₀ ih =>
    simp_rw [Finset.sum_insert hi₀]
    simpa using (h i₀ (Finset.mem_insert_self i₀ s')).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma sum_range_inv_pow_tail_le {N B : ℕ} (hN : 2 ≤ N) (hB : 1 ≤ B) (K : ℕ) :
    ∑ k ∈ Finset.range K, 1 / ((k + B + 1 : ℕ) : ℝ) ^ N ≤ 1 / (B : ℝ) := by
  calc ∑ k ∈ Finset.range K, 1 / ((k + B + 1 : ℕ) : ℝ) ^ N
      ≤ ∑ k ∈ Finset.range K, (1 / ((k + B : ℕ) : ℝ) - 1 / ((k + 1 + B : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hm1 : (1 : ℝ) ≤ ((k + B : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + B)
        have hpos1 : (0 : ℝ) < ((k + B : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hm1
        have hpos2 : (0 : ℝ) < ((k + B + 1 : ℕ) : ℝ) := by positivity
        have hsub : 1 / ((k + B : ℕ) : ℝ) - 1 / ((k + 1 + B : ℕ) : ℝ) =
            1 / (((k + B : ℕ) : ℝ) * ((k + B + 1 : ℕ) : ℝ)) := by
          have heq : ((k + 1 + B : ℕ) : ℝ) = ((k + B : ℕ) : ℝ) + 1 := by push_cast; ring
          have heq' : ((k + B + 1 : ℕ) : ℝ) = ((k + B : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [heq, heq']; field_simp; ring
        rw [hsub]
        refine one_div_le_one_div_of_le (mul_pos hpos1 hpos2) ?_
        calc ((k + B : ℕ) : ℝ) * ((k + B + 1 : ℕ) : ℝ)
            ≤ ((k + B + 1 : ℕ) : ℝ) ^ 2 := by
              have : ((k + B : ℕ) : ℝ) ≤ ((k + B + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
              nlinarith
          _ ≤ ((k + B + 1 : ℕ) : ℝ) ^ N :=
              pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ k + B + 1)) hN
    _ = 1 / (B : ℝ) - 1 / ((K + B : ℕ) : ℝ) := by
        simpa [zero_add] using (Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k + B : ℕ) : ℝ)) K)
    _ ≤ 1 / (B : ℝ) := sub_le_self _ (by positivity)

private lemma card_nonzero_multiples_Icc_le (B : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    (((Finset.Icc (-(B : ℤ)) (B : ℤ)).filter fun z : ℤ ↦ z ≠ 0 ∧ (p : ℤ) ∣ z).card : ℝ) ≤
      (2 * (B : ℝ) + 1) / (p : ℝ) := by
  classical
  let M : Finset ℤ := (Finset.Icc (-(B : ℤ)) (B : ℤ)).filter fun z : ℤ ↦ z ≠ 0 ∧ (p : ℤ) ∣ z
  let q : ℕ := B / p
  let K : Finset ℤ := (Finset.Icc (-(q : ℤ)) (q : ℤ)).erase 0
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hsub : M.image (fun z : ℤ ↦ z / (p : ℤ)) ⊆ K := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨z, hz, rfl⟩
    simp only [M, Finset.mem_filter, Finset.mem_Icc] at hz
    rcases hz.2.2 with ⟨m, rfl⟩
    have hdiv : ((p : ℤ) * m) / (p : ℤ) = m :=
      Int.mul_ediv_cancel_left m (by exact_mod_cast (by omega : p ≠ 0))
    rw [hdiv, Finset.mem_erase, Finset.mem_Icc]
    have hm0 : m ≠ 0 := fun h0 ↦ hz.2.1 (by simp [h0])
    have habs : m.natAbs ≤ q := by
      have h1 : p * m.natAbs ≤ B := by
        have hcast : ((p * m.natAbs : ℕ) : ℤ) ≤ (B : ℤ) := by
          have heq : ((p * m.natAbs : ℕ) : ℤ) = |((p : ℤ) * m)| := by
            rw [abs_mul, abs_of_nonneg (by positivity), Nat.cast_mul, Int.natCast_natAbs]
          rw [heq]; exact abs_le.mpr hz.1
        exact_mod_cast hcast
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])
    have habs_z : (m.natAbs : ℤ) ≤ (q : ℤ) := by exact_mod_cast habs
    rcases Int.natAbs_eq m with hm_eq | hm_eq
    · exact ⟨hm0, by omega, by omega⟩
    · exact ⟨hm0, by omega, by omega⟩
  have hinj : Set.InjOn (fun z : ℤ ↦ z / (p : ℤ)) M := by
    intro z₁ hz₁ z₂ hz₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, M, Finset.mem_filter] at hz₁ hz₂
    calc z₁ = (p : ℤ) * (z₁ / (p : ℤ)) := (Int.mul_ediv_cancel' hz₁.2.2).symm
      _ = (p : ℤ) * (z₂ / (p : ℤ)) := by rw [heq]
      _ = z₂ := Int.mul_ediv_cancel' hz₂.2.2
  have hK_card : K.card = 2 * q := by
    have h0 : (0 : ℤ) ∈ Finset.Icc (-(q : ℤ)) (q : ℤ) :=
      Finset.mem_Icc.mpr ⟨neg_nonpos.mpr (Nat.cast_nonneg q), Nat.cast_nonneg q⟩
    rw [Finset.card_erase_of_mem h0, Int.card_Icc]
    have hq_nn : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
    omega
  have hnat_le : M.card ≤ 2 * q := by
    calc M.card = (M.image (fun z : ℤ ↦ z / (p : ℤ))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ K.card := Finset.card_le_card hsub
      _ = 2 * q := hK_card
  have h2q : (2 * q : ℕ) * p ≤ 2 * B + 1 := by
    have hqp : q * p ≤ B := Nat.div_mul_le_self B p
    calc 2 * q * p = 2 * (q * p) := Nat.mul_assoc 2 q p
      _ ≤ 2 * B := Nat.mul_le_mul_left 2 hqp
      _ ≤ 2 * B + 1 := Nat.le_succ _
  rw [le_div_iff₀ hp_pos]
  calc (M.card : ℝ) * (p : ℝ) ≤ ((2 * q : ℕ) : ℝ) * (p : ℝ) := by gcongr
    _ = ((2 * q * p : ℕ) : ℝ) := by push_cast; ring
    _ ≤ 2 * (B : ℝ) + 1 := by exact_mod_cast h2q

private lemma tendsto_inv_two_floor_add_one :
    Tendsto (fun t : ℝ ↦ 1 / (2 * (⌊t⌋₊ : ℝ) + 1)) Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Filter.eventually_gt_atTop (max 0 (1 / ε))] with t ht
  have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
  have htε : 1 / ε < t := lt_of_le_of_lt (le_max_right _ _) ht
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  have hfl : t - 1 < (⌊t⌋₊ : ℝ) := Nat.sub_one_lt_floor t
  exact (one_div_lt_one_div_of_lt ht0 (by linarith)).trans ((one_div_lt ht0 hε).mpr htε)

/-- Explicit upper affine box density bound `μ̄*(T_{>Z}) ≤ 1 / ⌊Z⌋₊` for `Z ≥ 1`
(`v5_Submitted.tex:523-531`). -/
theorem upperAffineBoxDensity_tailPrimeGcdSet_le (d : ℕ) {Z : ℝ} (hZ : 1 ≤ Z) :
    upperAffineBoxDensity d (tailPrimeGcdSet d Z) ≤ 1 / (⌊Z⌋₊ : ℝ) := by
  classical
  let N : ℕ := 2 * d + 2
  let BZ : ℕ := ⌊Z⌋₊
  have hBZ : 1 ≤ BZ := Nat.le_floor (by exact_mod_cast hZ)
  have hpointwise : ∀ r : Fin N → ℝ, (∀ j, 0 ≤ r j) →
      affineBoxRatio d (tailPrimeGcdSet d Z) r ≤
        (∑ i : Fin N, 1 / (2 * (⌊r i⌋₊ : ℝ) + 1)) + 1 / (BZ : ℝ) := by
    intro r hr0
    let b : Fin N → ℕ := fun j ↦ ⌊r j⌋₊
    let zeroBox : Finset (Fin N → ℤ) := Finset.univ.biUnion fun i₀ : Fin N ↦
      Fintype.piFinset fun j ↦
        if j = i₀ then ({0} : Finset ℤ) else Finset.Icc (-(b j : ℤ)) (b j : ℤ)
    let multFin : ℕ → ℕ → Finset ℤ := fun B p ↦
      (Finset.Icc (-(B : ℤ)) (B : ℤ)).filter fun z : ℤ ↦ z ≠ 0 ∧ (p : ℤ) ∣ z
    let nzTail : Finset (Fin N → ℤ) := (Finset.Icc (BZ + 1) (b 0)).biUnion fun p ↦
      Fintype.piFinset fun j ↦ multFin (b j) p
    have hslice_sub :
        intBoxSlice (tailPrimeGcdSet d Z) r ⊆ (zeroBox ∪ nzTail : Finset (Fin N → ℤ)) := by
      intro C hC
      rw [mem_intBoxSlice_iff, mem_tailPrimeGcdSet_iff_forall_dvd] at hC
      rcases hC with ⟨⟨p, hp, hZp, hdvd⟩, hbox⟩
      have hIcc : ∀ j, C j ∈ Finset.Icc (-(b j : ℤ)) (b j : ℤ) :=
        fun j ↦ (abs_intCast_le_iff_mem_Icc (hr0 j)).mp (hbox j)
      rw [Finset.mem_coe, Finset.mem_union]
      by_cases hzero : ∃ i₀ : Fin N, C i₀ = 0
      · left
        rcases hzero with ⟨i₀, hi₀⟩
        refine Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, Fintype.mem_piFinset.mpr fun j ↦ ?_⟩
        by_cases hj : j = i₀
        · subst hj; simp [hi₀]
        · simp [hj, hIcc j]
      · right
        push Not at hzero
        have hp_ge : BZ + 1 ≤ p := by
          by_contra hlt
          have hp_le : (p : ℝ) ≤ (BZ : ℝ) := by exact_mod_cast (by omega : p ≤ BZ)
          linarith [Nat.floor_le (zero_le_one.trans hZ)]
        have hp_le : p ≤ b 0 := by
          have hd0 : p ∣ (C 0).natAbs := Int.ofNat_dvd_left.mp (hdvd 0)
          have hpos0 : 0 < (C 0).natAbs := Int.natAbs_pos.mpr (hzero 0)
          have hle1 : p ≤ (C 0).natAbs := Nat.le_of_dvd hpos0 hd0
          have hI0 := Finset.mem_Icc.mp (hIcc 0)
          have hle2_z : ((C 0).natAbs : ℤ) ≤ (b 0 : ℤ) := by
            rcases Int.natAbs_eq (C 0) with hC0 | hC0 <;> omega
          exact hle1.trans (by exact_mod_cast hle2_z)
        refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_Icc.mpr ⟨hp_ge, hp_le⟩,
          Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_filter.mpr ⟨hIcc j, hzero j, hdvd j⟩⟩
    have hbox_eq : (boxCount r : ℝ) = ∏ j : Fin N, (2 * (b j : ℝ) + 1) := by
      rw [boxCount_eq_prod hr0, Nat.cast_prod]
      exact Finset.prod_congr rfl fun j _ ↦ by push_cast [b]; rfl
    have hbox_pos : (0 : ℝ) < (boxCount r : ℝ) := by rw [hbox_eq]; positivity
    have hzero_le : (zeroBox.card : ℝ) ≤
        (boxCount r : ℝ) * ∑ i₀ : Fin N, 1 / (2 * (b i₀ : ℝ) + 1) := by
      have hbi : (zeroBox.card : ℝ) ≤ ∑ i₀ : Fin N,
          ((Fintype.piFinset fun j ↦
            if j = i₀ then ({0} : Finset ℤ) else Finset.Icc (-(b j : ℤ)) (b j : ℤ)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      rw [Finset.mul_sum]
      refine hbi.trans (Finset.sum_le_sum fun i₀ _ ↦ ?_)
      rw [Fintype.card_piFinset, Nat.cast_prod, hbox_eq]
      have hprod_split := Finset.mul_prod_erase Finset.univ
        (fun j : Fin N ↦ (2 * (b j : ℝ) + 1)) (Finset.mem_univ i₀)
      have hprod_if := Finset.mul_prod_erase Finset.univ
        (fun j : Fin N ↦ (↑(if j = i₀ then ({0} : Finset ℤ) else
          Finset.Icc (-(b j : ℤ)) (b j : ℤ)).card : ℝ)) (Finset.mem_univ i₀)
      have herase_eq : (∏ j ∈ Finset.univ.erase i₀,
          (↑(if j = i₀ then ({0} : Finset ℤ) else
            Finset.Icc (-(b j : ℤ)) (b j : ℤ)).card : ℝ)) =
          ∏ j ∈ Finset.univ.erase i₀, (2 * (b j : ℝ) + 1) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
        simp only [hj_ne, ↓reduceIte]
        have hc : (Finset.Icc (-(b j : ℤ)) (b j : ℤ)).card = 2 * b j + 1 := by
          rw [Int.card_Icc]; have : (0 : ℤ) ≤ (b j : ℤ) := Nat.cast_nonneg _; omega
        rw [hc]; push_cast; ring
      rw [← hprod_if, herase_eq, ← hprod_split]
      simp only [↓reduceIte, Finset.card_singleton, Nat.cast_one, one_mul]
      have hne : (2 * (b i₀ : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne]; exact le_rfl
    have hnz_le : (nzTail.card : ℝ) ≤ (boxCount r : ℝ) * (1 / (BZ : ℝ)) := by
      have hbi : (nzTail.card : ℝ) ≤ ∑ p ∈ Finset.Icc (BZ + 1) (b 0),
          ((Fintype.piFinset fun j ↦ multFin (b j) p).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have hterm : ∀ p ∈ Finset.Icc (BZ + 1) (b 0),
          ((Fintype.piFinset fun j ↦ multFin (b j) p).card : ℝ) ≤
            (boxCount r : ℝ) * (1 / (p : ℝ) ^ N) := by
        intro p hp
        have hp1 : 1 ≤ p := by have := (Finset.mem_Icc.mp hp).1; omega
        rw [Fintype.card_piFinset, Nat.cast_prod, hbox_eq]
        calc ∏ j : Fin N, ((multFin (b j) p).card : ℝ)
            ≤ ∏ j : Fin N, ((2 * (b j : ℝ) + 1) / (p : ℝ)) :=
              finset_prod_le_prod Finset.univ _ _ (fun _ _ ↦ Nat.cast_nonneg _)
                fun j _ ↦ card_nonzero_multiples_Icc_le (b j) hp1
          _ = (∏ j : Fin N, (2 * (b j : ℝ) + 1)) * (1 / (p : ℝ) ^ N) := by
              rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin, div_eq_mul_one_div]
      have hsum1 : ∑ p ∈ Finset.Icc (BZ + 1) (b 0),
            ((Fintype.piFinset fun j ↦ multFin (b j) p).card : ℝ) ≤
          (boxCount r : ℝ) * ∑ p ∈ Finset.Icc (BZ + 1) (b 0), 1 / (p : ℝ) ^ N := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      have himg_sub : Finset.Icc (BZ + 1) (b 0) ⊆
          (Finset.range (b 0)).image (fun k ↦ k + BZ + 1) := by
        intro p hp
        rw [Finset.mem_Icc] at hp
        refine Finset.mem_image.mpr ⟨p - (BZ + 1), Finset.mem_range.mpr (by omega), by omega⟩
      have hinj_shift : Function.Injective (fun k : ℕ ↦ k + BZ + 1) :=
        fun k₁ k₂ h ↦ by dsimp only at h; omega
      have hsum_tail : ∑ p ∈ Finset.Icc (BZ + 1) (b 0), 1 / (p : ℝ) ^ N ≤ 1 / (BZ : ℝ) := by
        calc ∑ p ∈ Finset.Icc (BZ + 1) (b 0), 1 / (p : ℝ) ^ N
            ≤ ∑ p ∈ (Finset.range (b 0)).image (fun k ↦ k + BZ + 1), 1 / (p : ℝ) ^ N :=
              Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ by positivity
          _ = ∑ k ∈ Finset.range (b 0), 1 / ((k + BZ + 1 : ℕ) : ℝ) ^ N :=
              Finset.sum_image fun _ _ _ _ h ↦ hinj_shift h
          _ ≤ 1 / (BZ : ℝ) := sum_range_inv_pow_tail_le (by omega : 2 ≤ N) hBZ (b 0)
      exact hbi.trans (hsum1.trans (mul_le_mul_of_nonneg_left hsum_tail hbox_pos.le))
    have hcnt_le : (intBoxCount (tailPrimeGcdSet d Z) r : ℝ) ≤
        (zeroBox.card : ℝ) + (nzTail.card : ℝ) := by
      have h1 : intBoxCount (tailPrimeGcdSet d Z) r ≤ (zeroBox ∪ nzTail).card := by
        rw [intBoxCount_def, ← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
        exact Nat.card_mono (Finset.finite_toSet _) hslice_sub
      exact_mod_cast h1.trans (Finset.card_union_le _ _)
    rw [affineBoxRatio_def, div_le_iff₀ hbox_pos, add_mul]
    nlinarith
  have herr : Tendsto (fun r : Fin N → ℝ ↦ ∑ i : Fin N, 1 / (2 * (⌊r i⌋₊ : ℝ) + 1))
      (boxFilter N) (𝓝 0) :=
    tendsto_sum_zero_finset Finset.univ _ fun i _ ↦
      tendsto_inv_two_floor_add_one.comp (by rw [boxFilter_def]; exact tendsto_eval_pi _ i)
  obtain ⟨_, _, hcoble, _⟩ := isBoundedUnder_of_eventually_Icc (f := boxFilter N)
    (Eventually.of_forall (affineBoxRatio_mem_Icc d (tailPrimeGcdSet d Z)))
  refine le_of_forall_pos_le_add fun ε hε ↦ limsup_le_of_le hcoble ?_
  have hev0 : ∀ᶠ r in boxFilter N, ∀ j : Fin N, 0 ≤ r j :=
    (eventually_boxFilter_iff (by omega)).mpr ⟨0, fun _ hr ↦ hr⟩
  filter_upwards [hev0, (tendsto_order.mp herr).2 ε hε] with r hr0 hrε
  have hp := hpointwise r hr0
  have hrε' : ∑ i : Fin N, 1 / (2 * (⌊r i⌋₊ : ℝ) + 1) < ε := hrε
  dsimp only [BZ] at hp
  linarith

/-- Uniform tail estimate `lim_{Z → ∞} μ̄*(T_{>Z}) = 0` (`v5_Submitted.tex:523-531`). -/
theorem tendsto_upperAffineBoxDensity_tailPrimeGcdSet (d : ℕ) :
    Tendsto (fun Z : ℝ ↦ upperAffineBoxDensity d (tailPrimeGcdSet d Z)) Filter.atTop (𝓝 0) := by
  have hinv : Tendsto (fun Z : ℝ ↦ 1 / (⌊Z⌋₊ : ℝ)) Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Filter.eventually_gt_atTop (1 / ε + 1)] with Z hZ
    have hpos_eps : 0 < 1 / ε := by positivity
    have hfl_gt : 1 / ε < (⌊Z⌋₊ : ℝ) := by linarith [Nat.sub_one_lt_floor Z]
    have hZ_pos : 0 < (⌊Z⌋₊ : ℝ) := hpos_eps.trans hfl_gt
    rw [Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.mpr hZ_pos)]
    exact (one_div_lt hZ_pos hε).mpr hfl_gt
  refine squeeze_zero' ?_ ?_ hinv
  · refine Eventually.of_forall fun Z ↦ ?_
    obtain ⟨hube, huge, _, hcobge⟩ := isBoundedUnder_of_eventually_Icc (f := boxFilter (2 * d + 2))
      (Eventually.of_forall (affineBoxRatio_mem_Icc d (tailPrimeGcdSet d Z)))
    exact (le_liminf_of_le hcobge
      (Eventually.of_forall fun r ↦ (affineBoxRatio_mem_Icc d _ r).1)).trans
      (liminf_le_limsup hube huge)
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with Z hZ
    exact upperAffineBoxDensity_tailPrimeGcdSet_le d hZ

/-! ### 3. Infinite products over primes and Euler-product evaluation -/

/-- Infinite product `∏_p f(p)` over all prime numbers, defined as the limit as `n → ∞` of the
partial products `∏_{p < n, p prime} f(p)` (`v5_Submitted.tex:600-603`). -/
noncomputable def eulerPrimeProd (f : ℕ → ℝ) : ℝ :=
  limUnder Filter.atTop (fun n : ℕ ↦ ∏ p ∈ Nat.primesBelow n, f p)

theorem eulerPrimeProd_def (f : ℕ → ℝ) :
    eulerPrimeProd f = limUnder Filter.atTop (fun n : ℕ ↦ ∏ p ∈ Nat.primesBelow n, f p) :=
  rfl

/-- `eulerPrimeProd` depends only on the values of `f` at prime numbers. -/
theorem eulerPrimeProd_congr {f g : ℕ → ℝ} (h : ∀ p, p.Prime → f p = g p) :
    eulerPrimeProd f = eulerPrimeProd g := by
  rw [eulerPrimeProd_def, eulerPrimeProd_def]
  congr 1; ext n
  exact Finset.prod_congr rfl fun p hp ↦ h p (Nat.mem_primesBelow.mp hp).2

/-- If `0 ≤ f p ≤ 1` for every prime `p`, the partial products `∏_{p < n} f(p)` converge to
`eulerPrimeProd f` (`v5_Submitted.tex:600-603`). -/
theorem tendsto_prod_primesBelow_eulerPrimeProd {f : ℕ → ℝ}
    (hf : ∀ p, p.Prime → 0 ≤ f p ∧ f p ≤ 1) :
    Tendsto (fun n : ℕ ↦ ∏ p ∈ Nat.primesBelow n, f p) Filter.atTop (𝓝 (eulerPrimeProd f)) := by
  let seq : ℕ → ℝ := fun n ↦ ∏ p ∈ Nat.primesBelow n, f p
  have hanti : Antitone seq := by
    intro m n hmn
    have hunion : (Nat.primesBelow n \ Nat.primesBelow m) ∪ Nat.primesBelow m =
        Nat.primesBelow n := Finset.sdiff_union_of_subset (Nat.primesBelow_mono hmn)
    dsimp only [seq]
    rw [← hunion, Finset.prod_union Finset.sdiff_disjoint]
    have h1 : ∏ p ∈ Nat.primesBelow n \ Nat.primesBelow m, f p ≤ 1 :=
      finset_prod_le_one _ f
        (fun p hp ↦ (hf p (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2).1)
        (fun p hp ↦ (hf p (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2).2)
    have h0 : 0 ≤ ∏ p ∈ Nat.primesBelow m, f p :=
      Finset.prod_nonneg fun p hp ↦ (hf p (Nat.mem_primesBelow.mp hp).2).1
    exact mul_le_of_le_one_left h0 h1
  have hbdd : BddBelow (Set.range seq) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact Finset.prod_nonneg fun p hp ↦ (hf p (Nat.mem_primesBelow.mp hp).2).1
  have ht := tendsto_atTop_ciInf hanti hbdd
  have heq : eulerPrimeProd f = ⨅ n, seq n := ht.limUnder_eq
  rwa [heq]

/-- If `0 ≤ f p ≤ 1` for every prime `p`, then `0 ≤ eulerPrimeProd f ≤ 1` and every partial product
bounds `eulerPrimeProd f` above (`v5_Submitted.tex:601`). -/
theorem eulerPrimeProd_mem_Icc {f : ℕ → ℝ} (hf : ∀ p, p.Prime → 0 ≤ f p ∧ f p ≤ 1) :
    0 ≤ eulerPrimeProd f ∧ eulerPrimeProd f ≤ 1 ∧
      ∀ n : ℕ, eulerPrimeProd f ≤ ∏ p ∈ Nat.primesBelow n, f p := by
  have ht := tendsto_prod_primesBelow_eulerPrimeProd hf
  have h0 : 0 ≤ eulerPrimeProd f := ge_of_tendsto ht <| Eventually.of_forall fun n ↦
    Finset.prod_nonneg fun p hp ↦ (hf p (Nat.mem_primesBelow.mp hp).2).1
  have hle_n : ∀ n : ℕ, eulerPrimeProd f ≤ ∏ p ∈ Nat.primesBelow n, f p := fun n ↦ by
    refine le_of_tendsto ht ?_
    filter_upwards [Filter.eventually_ge_atTop n] with m hmn
    have hunion : (Nat.primesBelow m \ Nat.primesBelow n) ∪ Nat.primesBelow n =
        Nat.primesBelow m := Finset.sdiff_union_of_subset (Nat.primesBelow_mono hmn)
    rw [← hunion, Finset.prod_union Finset.sdiff_disjoint]
    exact mul_le_of_le_one_left
      (Finset.prod_nonneg fun p hp ↦ (hf p (Nat.mem_primesBelow.mp hp).2).1)
      (finset_prod_le_one _ f
        (fun p hp ↦ (hf p (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2).1)
        (fun p hp ↦ (hf p (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2).2))
  exact ⟨h0, by simpa using hle_n 0, hle_n⟩

/-- Euler product formula `∏_p (1 - 1 / p^k) = 1 / ζ(k)` for every integer `k ≥ 2`. -/
theorem eulerPrimeProd_one_sub_inv_pow {k : ℕ} (hk : 2 ≤ k) :
    eulerPrimeProd (fun p : ℕ ↦ 1 - 1 / (p : ℝ) ^ k) = 1 / (riemannZeta (k : ℕ)).re := by
  have hs : 1 < ((k : ℂ)).re := by simp; omega
  have heul := riemannZeta_eulerProduct hs
  have h1lt : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hre_pos : 0 < (riemannZeta (k : ℂ)).re := by simpa using riemannZeta_re_pos_of_one_lt h1lt
  have him0 : (riemannZeta (k : ℂ)).im = 0 := by simpa using riemannZeta_im_eq_zero_of_one_lt h1lt
  have hzeta_eq : riemannZeta (k : ℂ) = ((riemannZeta (k : ℂ)).re : ℂ) := Complex.ext rfl him0
  have hzeta_ne : riemannZeta (k : ℂ) ≠ 0 := by
    rw [hzeta_eq]; exact Complex.ofReal_ne_zero.mpr hre_pos.ne'
  have hinv := heul.inv₀ hzeta_ne
  have hre_lim := (Complex.continuous_re.continuousAt.tendsto).comp hinv
  have hlim_val : ((riemannZeta (k : ℂ))⁻¹).re = 1 / (riemannZeta (k : ℕ)).re := by
    rw [hzeta_eq, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
    rfl
  rw [hlim_val] at hre_lim
  have hcongr : Tendsto (fun n : ℕ ↦ ∏ p ∈ Nat.primesBelow n, (1 - 1 / (p : ℝ) ^ k))
      Filter.atTop (𝓝 (1 / (riemannZeta (k : ℕ)).re)) := by
    refine hre_lim.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [← Finset.prod_inv_distrib]
    have hprod_cast : (∏ p ∈ Nat.primesBelow n, ((1 - (p : ℂ) ^ (-(k : ℂ)))⁻¹)⁻¹) =
        ((∏ p ∈ Nat.primesBelow n, (1 - 1 / (p : ℝ) ^ k) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [inv_inv, Complex.cpow_neg, Complex.cpow_natCast]
      push_cast; simp [one_div]
    rw [hprod_cast, Complex.ofReal_re]
  exact hcongr.limUnder_eq

/-- Special case `∏_p (1 - 1 / p^{2d+2}) = 1 / ζ(2d + 2)` (`v5_Submitted.tex:551-555`). -/
theorem eulerPrimeProd_eq_inv_riemannZeta (d : ℕ) :
    eulerPrimeProd (fun p : ℕ ↦ 1 - 1 / (p : ℝ) ^ (2 * d + 2)) =
      1 / (riemannZeta (2 * d + 2 : ℕ)).re :=
  eulerPrimeProd_one_sub_inv_pow (by omega)

/-- Product relation `∏_p π(S_p) = (1 / ζ(2d + 2)) · ∏_p π(𝒮_p)` (`v5_Submitted.tex:508, 648-649`).
-/
theorem eulerPrimeProd_localAffineDensity_eq (d : ℕ) (Sp : ℕ → Set (ProjCoeffSpace d)) :
    eulerPrimeProd (fun p ↦ localAffineDensity d p (Sp p)) =
      (1 / (riemannZeta (2 * d + 2 : ℕ)).re) *
        eulerPrimeProd (fun p ↦ localProjDensity d p (Sp p)) := by
  have ht1 : Tendsto (fun n : ℕ ↦ ∏ p ∈ Nat.primesBelow n, (1 - 1 / (p : ℝ) ^ (2 * d + 2)))
      Filter.atTop (𝓝 (1 / (riemannZeta (2 * d + 2 : ℕ)).re)) := by
    rw [← eulerPrimeProd_eq_inv_riemannZeta d]
    refine tendsto_prod_primesBelow_eulerPrimeProd fun p hp ↦ ?_
    have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ (2 * d + 2) :=
      one_le_pow₀ (by exact_mod_cast hp.pos)
    exact ⟨sub_nonneg.mpr (div_le_one_of_le₀ hp1 (by positivity)),
      sub_le_self 1 (by positivity)⟩
  have ht2 : Tendsto (fun n : ℕ ↦ ∏ p ∈ Nat.primesBelow n, localProjDensity d p (Sp p))
      Filter.atTop (𝓝 (eulerPrimeProd fun p ↦ localProjDensity d p (Sp p))) :=
    tendsto_prod_primesBelow_eulerPrimeProd fun p _ ↦ localProjDensity_mem_Icc d p (Sp p)
  have hmul := ht1.mul ht2
  have hcongr : (fun n : ℕ ↦ (∏ p ∈ Nat.primesBelow n, (1 - 1 / (p : ℝ) ^ (2 * d + 2))) *
        (∏ p ∈ Nat.primesBelow n, localProjDensity d p (Sp p))) =
      (fun n : ℕ ↦ ∏ p ∈ Nat.primesBelow n, localAffineDensity d p (Sp p)) := by
    ext n
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ ↦
      (localAffineDensity_eq_mul_localProjDensity d p (Sp p)).symm
  rw [hcongr] at hmul
  exact hmul.limUnder_eq

/-! ### 4. Box Schanuel asymptotics, `ℛ^{(d)}` box ratio, and `coprimeLift` proportionality -/

/-- Pointwise affine box counting bounds comparing `⋂_p S_p` with the finite truncation
`⋂_{p ≤ k} S_p` and tail error `S_{≤ k} ∩ ⋃_{p > k} S_pᶜ` (`v5_Submitted.tex:548-560, 606-616`). -/
theorem affineDensity_local_sandwich (d : ℕ) (Sp : ℕ → Set (ProjCoeffSpace d))
    (hloc : ∀ p, p.Prime → IsDefinedByLocalConditionAt d p (Sp p)) (k : ℕ) :
    let S := ⋂ p ∈ {p : ℕ | p.Prime}, affineLiftingAt d p (Sp p)
    let Sk := ⋂ p ∈ Nat.primesBelow (k + 1), affineLiftingAt d p (Sp p)
    let Ek := Sk ∩ ⋃ p ∈ {p : ℕ | p.Prime ∧ (k : ℝ) < (p : ℝ)}, (affineLiftingAt d p (Sp p))ᶜ
    HasAffineBoxDensity d Sk (∏ p ∈ Nat.primesBelow (k + 1), localAffineDensity d p (Sp p)) ∧
      (∀ r, affineBoxRatio d S r ≤ affineBoxRatio d Sk r) ∧
      (∀ r, affineBoxRatio d Sk r - affineBoxRatio d Ek r ≤ affineBoxRatio d S r) := by
  intro S Sk Ek
  have hSk : HasAffineBoxDensity d Sk
      (∏ p ∈ Nat.primesBelow (k + 1), localAffineDensity d p (Sp p)) :=
    hasAffineBoxDensity_biInter_affineLiftingAt d (Nat.primesBelow (k + 1)) Sp
      fun p hp ↦ hloc p (Nat.mem_primesBelow.mp hp).2
  have hS_sub : S ⊆ Sk := fun Q hQ ↦ by
    simp only [S, Sk, Set.mem_iInter, Set.mem_ofPred] at hQ ⊢
    exact fun p hp ↦ hQ p (Nat.mem_primesBelow.mp hp).2
  have hSk_sub : Sk ⊆ S ∪ Ek := fun Q hQ ↦ by
    by_cases hmem : Q ∈ S
    · exact Or.inl hmem
    · right
      refine ⟨hQ, ?_⟩
      simp only [S, Set.mem_iInter, Set.mem_ofPred] at hmem
      push Not at hmem
      rcases hmem with ⟨p, hp, hQp⟩
      have hpk : (k : ℝ) < (p : ℝ) := by
        by_contra hle
        have hpk_le : p ≤ k := by exact_mod_cast not_lt.mp hle
        have hmem_pb : p ∈ Nat.primesBelow (k + 1) :=
          Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le hpk_le, hp⟩
        exact hQp (Set.mem_iInter₂.mp hQ p hmem_pb)
      exact Set.mem_biUnion ⟨hp, hpk⟩ hQp
  refine ⟨hSk, fun r ↦ ?_, fun r ↦ ?_⟩
  · rw [affineBoxRatio_def, affineBoxRatio_def]; gcongr
    rw [intBoxCount_def, intBoxCount_def]
    exact Nat.card_mono (finite_intBoxSlice _ r) fun Q hQ ↦ ⟨hS_sub hQ.1, hQ.2⟩
  · rw [affineBoxRatio_def, affineBoxRatio_def, affineBoxRatio_def, ← sub_div]; gcongr
    have hunion_sub : intBoxSlice Sk r ⊆ intBoxSlice S r ∪ intBoxSlice Ek r := fun Q ⟨h1, h2⟩ ↦
      (hSk_sub h1).elim (fun h ↦ Or.inl ⟨h, h2⟩) (fun h ↦ Or.inr ⟨h, h2⟩)
    have hnat : intBoxCount Sk r ≤ intBoxCount S r + intBoxCount Ek r := by
      rw [intBoxCount_def, intBoxCount_def, intBoxCount_def,
        Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      exact (Set.ncard_le_ncard hunion_sub
        ((finite_intBoxSlice S r).union (finite_intBoxSlice Ek r))).trans (Set.ncard_union_le _ _)
    have hcast : (intBoxCount Sk r : ℝ) ≤ (intBoxCount S r : ℝ) + (intBoxCount Ek r : ℝ) := by
      exact_mod_cast hnat
    linarith

/-- Box version of Schanuel's theorem on `ℙ^{2d+1}(ℚ)`:
`# ℙ^{2d+1}(ℚ, r⃗) / # Box(r⃗) → 1 / (2 ζ(2d + 2))` (`v5_Submitted.tex:534-535`). -/
theorem tendsto_projSpaceBoxCount_div_boxCount (d : ℕ) :
    Tendsto (fun r ↦ (projSpaceBoxCount (2 * d + 1) r : ℝ) / (boxCount r : ℝ))
      (boxFilter (2 * d + 2)) (𝓝 (1 / (2 * (riemannZeta (2 * d + 2 : ℕ)).re))) := by
  let Sp : ℕ → Set (ProjCoeffSpace d) := fun _ ↦ Set.univ
  let S : Set (Fin (2 * d + 2) → ℤ) := ⋂ p ∈ {p : ℕ | p.Prime}, affineLiftingAt d p (Sp p)
  have hloc : ∀ p, p.Prime → IsDefinedByLocalConditionAt d p (Sp p) :=
    fun _ hp ↦ isDefinedByLocalConditionAt_univ d hp
  have hS_dens : HasAffineBoxDensity d S (1 / (riemannZeta (2 * d + 2 : ℕ)).re) := by
    have hbd_S : ∀ᶠ r in boxFilter (2 * d + 2),
        0 ≤ affineBoxRatio d S r ∧ affineBoxRatio d S r ≤ 1 :=
      Eventually.of_forall (affineBoxRatio_mem_Icc d S)
    rw [hasAffineBoxDensity_def, tendsto_iff_liminf_eq_and_limsup_eq hbd_S]
    have hprod_lim : Tendsto
        (fun k : ℕ ↦ ∏ p ∈ Nat.primesBelow (k + 1), localAffineDensity d p (Sp p))
        Filter.atTop (𝓝 (1 / (riemannZeta (2 * d + 2 : ℕ)).re)) := by
      have ht := eulerPrimeProd_localAffineDensity_eq d Sp
      have hproj_one : eulerPrimeProd (fun p ↦ localProjDensity d p (Sp p)) = 1 := by
        have hcongr := eulerPrimeProd_congr (g := fun _ ↦ (1 : ℝ))
          fun p hp ↦ (localProjDensity_univ d hp).1
        rw [hcongr, eulerPrimeProd_def]
        simp [tendsto_const_nhds.limUnder_eq]
      rw [hproj_one, mul_one] at ht
      rw [← ht]
      exact (tendsto_prod_primesBelow_eulerPrimeProd
        (fun p _ ↦ localAffineDensity_mem_Icc d p (Sp p))).comp
        (Filter.tendsto_add_atTop_nat 1)
    have hsup_le : Filter.limsup (affineBoxRatio d S) (boxFilter (2 * d + 2)) ≤
        1 / (riemannZeta (2 * d + 2 : ℕ)).re := by
      refine ge_of_tendsto hprod_lim (Eventually.of_forall fun k ↦ ?_)
      obtain ⟨hSk, hle, _⟩ := affineDensity_local_sandwich d Sp hloc k
      rw [← hSk.limsup_eq]
      exact limsup_mono_of_bounded hbd_S (Eventually.of_forall (affineBoxRatio_mem_Icc d _))
        (Eventually.of_forall hle)
    have hinf_ge : 1 / (riemannZeta (2 * d + 2 : ℕ)).re ≤
        Filter.liminf (affineBoxRatio d S) (boxFilter (2 * d + 2)) := by
      have htail0 : Tendsto
          (fun k : ℕ ↦ upperAffineBoxDensity d (tailPrimeGcdSet d (k : ℝ)))
          Filter.atTop (𝓝 0) :=
        (tendsto_upperAffineBoxDensity_tailPrimeGcdSet d).comp tendsto_natCast_atTop_atTop
      have hdiff_lim : Tendsto (fun k : ℕ ↦
          (∏ p ∈ Nat.primesBelow (k + 1), localAffineDensity d p (Sp p)) -
            upperAffineBoxDensity d (tailPrimeGcdSet d (k : ℝ)))
          Filter.atTop (𝓝 (1 / (riemannZeta (2 * d + 2 : ℕ)).re)) := by
        simpa using hprod_lim.sub htail0
      refine le_of_tendsto hdiff_lim (Eventually.of_forall fun k ↦ ?_)
      obtain ⟨hSk, _, hge⟩ := affineDensity_local_sandwich d Sp hloc k
      let Ek := (⋂ p ∈ Nat.primesBelow (k + 1), affineLiftingAt d p (Sp p)) ∩
        ⋃ p ∈ {p : ℕ | p.Prime ∧ (k : ℝ) < (p : ℝ)}, (affineLiftingAt d p (Sp p))ᶜ
      have hEk_sub : Ek ⊆ tailPrimeGcdSet d (k : ℝ) := by
        intro Q ⟨_, htail⟩
        rcases Set.mem_iUnion₂.mp htail with ⟨p, ⟨hp, hkp⟩, hnot⟩
        simp only [Sp, affineLiftingAt_univ, Set.mem_compl_iff, Set.mem_ofPred] at hnot
        push Not at hnot
        exact mem_tailPrimeGcdSet_iff_forall_dvd.mpr ⟨p, hp, hkp, hnot⟩
      have hEk_le_T : ∀ r, affineBoxRatio d Ek r ≤ affineBoxRatio d (tailPrimeGcdSet d (k : ℝ)) r :=
        fun r ↦ by
          rw [affineBoxRatio_def, affineBoxRatio_def]; gcongr
          rw [intBoxCount_def, intBoxCount_def]
          exact Nat.card_mono (finite_intBoxSlice _ r) fun Q hQ ↦ ⟨hEk_sub hQ.1, hQ.2⟩
      have hEk_sup : Filter.limsup (affineBoxRatio d Ek) (boxFilter (2 * d + 2)) ≤
          upperAffineBoxDensity d (tailPrimeGcdSet d (k : ℝ)) :=
        limsup_mono_of_bounded (Eventually.of_forall (affineBoxRatio_mem_Icc d _))
          (Eventually.of_forall (affineBoxRatio_mem_Icc d _)) (Eventually.of_forall hEk_le_T)
      have hsub_ge := liminf_sub_ge_of_bounded (f := boxFilter (2 * d + 2))
        (Eventually.of_forall (affineBoxRatio_mem_Icc d
          (⋂ p ∈ Nat.primesBelow (k + 1), affineLiftingAt d p (Sp p))))
        (Eventually.of_forall (affineBoxRatio_mem_Icc d Ek))
      have hmono := liminf_mono_of_bounded (f := boxFilter (2 * d + 2)) (a := -1) (b := 1)
        (u := fun r ↦ affineBoxRatio d (⋂ p ∈ Nat.primesBelow (k + 1), affineLiftingAt d p (Sp p)) r
          - affineBoxRatio d Ek r)
        (v := affineBoxRatio d S)
        (Eventually.of_forall fun r ↦ by
          have h1 := affineBoxRatio_mem_Icc d
            (⋂ p ∈ Nat.primesBelow (k + 1), affineLiftingAt d p (Sp p)) r
          have h2 := affineBoxRatio_mem_Icc d Ek r
          exact ⟨by linarith, by linarith⟩)
        (Eventually.of_forall fun r ↦ by
          have h1 := affineBoxRatio_mem_Icc d S r
          exact ⟨by linarith, by linarith⟩)
        (Eventually.of_forall hge)
      rw [hSk.liminf_eq] at hsub_ge
      linarith
    obtain ⟨hube, huge, _, _⟩ := isBoundedUnder_of_eventually_Icc hbd_S
    have hle := liminf_le_limsup hube huge
    exact ⟨by linarith, by linarith⟩
  have hhalf := hS_dens.const_mul (1 / 2 : ℝ)
  have hlim_eq : (1 / 2 : ℝ) * (1 / (riemannZeta (2 * d + 2 : ℕ)).re) =
      1 / (2 * (riemannZeta (2 * d + 2 : ℕ)).re) := by ring
  rw [hlim_eq] at hhalf
  refine hhalf.congr' (Eventually.of_forall fun r ↦ ?_)
  have h2count := intBoxCount_biInter_affineLiftingAt d Sp r
  have huniv : (⋂ p ∈ {p : ℕ | p.Prime}, Sp p) = Set.univ := by ext P; simp [Sp]
  rw [huniv, ← projSpaceBoxCount_def] at h2count
  dsimp only [S]
  rw [affineBoxRatio_def, h2count]
  push_cast; ring

/-- `# ℛ^{(d)}(r⃗) / # ℙ^{2d+1}(ℚ, r⃗) → 1` along `boxFilter (2 * d + 2)`
(`v5_Submitted.tex:536`). -/
theorem tendsto_ratMapLocus_div_projSpaceBoxCount (d : ℕ) :
    Tendsto (fun r ↦ (projBoxCount (ratMapLocus d) r : ℝ) / (projSpaceBoxCount (2 * d + 1) r : ℝ))
      (boxFilter (2 * d + 2)) (𝓝 1) := by
  obtain ⟨C, _, hcompl⟩ := exists_pos_projBoxCount_compl_ratMapLocus_le d
  have hproj_box := tendsto_projSpaceBoxCount_div_boxCount d
  have h1lt : (1 : ℝ) < ((2 * d + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 * d + 2)
  have hzeta_pos : 0 < (riemannZeta (2 * d + 2 : ℕ)).re := by
    simpa using riemannZeta_re_pos_of_one_lt h1lt
  have hlim_pos : 0 < 1 / (2 * (riemannZeta (2 * d + 2 : ℕ)).re) := by positivity
  have hcompl_div_box : Tendsto
      (fun r ↦ (projBoxCount (ratMapLocus d)ᶜ r : ℝ) / (boxCount r : ℝ))
      (boxFilter (2 * d + 2)) (𝓝 0) := by
    have herr : Tendsto
        (fun r : Fin (2 * d + 2) → ℝ ↦ C * ∑ i : Fin (2 * d + 2), 1 / (2 * (⌊r i⌋₊ : ℝ) + 1))
        (boxFilter (2 * d + 2)) (𝓝 0) := by
      simpa using (tendsto_sum_zero_finset Finset.univ _ fun i _ ↦
        tendsto_inv_two_floor_add_one.comp
          (by rw [boxFilter_def]; exact tendsto_eval_pi _ i)).const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ herr
    rw [eventually_boxFilter_iff (by omega)]
    refine ⟨0, fun r hr0 ↦ ?_⟩
    have hbox_pos : (0 : ℝ) < (boxCount r : ℝ) := by rw [boxCount_eq_prod hr0]; positivity
    rw [div_le_iff₀ hbox_pos]
    linarith [hcompl r hr0]
  have hcompl_div_proj : Tendsto
      (fun r ↦ (projBoxCount (ratMapLocus d)ᶜ r : ℝ) / (projSpaceBoxCount (2 * d + 1) r : ℝ))
      (boxFilter (2 * d + 2)) (𝓝 0) := by
    have hquot := hcompl_div_box.div hproj_box hlim_pos.ne'
    rw [zero_div] at hquot
    refine hquot.congr' ?_
    rw [Filter.EventuallyEq, eventually_boxFilter_iff (by omega)]
    refine ⟨0, fun r hr0 ↦ ?_⟩
    have hne : (boxCount r : ℝ) ≠ 0 := by rw [boxCount_eq_prod hr0]; positivity
    dsimp only [Pi.div_apply]
    exact div_div_div_cancel_right₀ hne _ _
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hcompl_div_proj
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [(tendsto_order.mp hproj_box).1 0 hlim_pos] with r hr_pos
  have hproj_ne : (projSpaceBoxCount (2 * d + 1) r : ℝ) ≠ 0 := by
    intro h0; simp [h0] at hr_pos
  have hsum : (projBoxCount (ratMapLocus d) r : ℝ) + (projBoxCount (ratMapLocus d)ᶜ r : ℝ) =
      (projSpaceBoxCount (2 * d + 1) r : ℝ) := by
    exact_mod_cast projBoxCount_add_compl (ratMapLocus d) r
  field_simp [hproj_ne]; linarith

/-- Projective box counting ratio `# 𝒮(r⃗) / # ℛ^{(d)}(r⃗)` relative to `ℛ^{(d)}`
(`v5_Submitted.tex:459-461`). -/
noncomputable def ratMapBoxRatio (d : ℕ) (𝒮 : Set (ProjCoeffSpace d)) (r : Fin (2 * d + 2) → ℝ) :
    ℝ :=
  (projBoxCount 𝒮 r : ℝ) / (projBoxCount (ratMapLocus d) r : ℝ)

theorem ratMapBoxRatio_def (d : ℕ) (𝒮 : Set (ProjCoeffSpace d)) (r : Fin (2 * d + 2) → ℝ) :
    ratMapBoxRatio d 𝒮 r = (projBoxCount 𝒮 r : ℝ) / (projBoxCount (ratMapLocus d) r : ℝ) :=
  rfl

/-- Replacing `# ℙ^{2d+1}(ℚ, r⃗)` by `# ℛ^{(d)}(r⃗)` leaves lower, upper, and exact box densities
and `i`-th weak box densities unchanged (`v5_Submitted.tex:459-461`). -/
theorem ratMapBoxRatio_densities_eq (d : ℕ) (i : Fin (2 * d + 2)) (𝒮 : Set (ProjCoeffSpace d)) :
    Filter.liminf (ratMapBoxRatio d 𝒮) (boxFilter (2 * d + 2)) = lowerBoxDensity d 𝒮 ∧
      Filter.limsup (ratMapBoxRatio d 𝒮) (boxFilter (2 * d + 2)) = upperBoxDensity d 𝒮 ∧
      Filter.liminf (fun rHat ↦
        Filter.liminf (fun rn ↦ ratMapBoxRatio d 𝒮 (spliceVec i rHat rn)) Filter.atTop)
        (hatBoxFilter (2 * d + 2) i) = lowerWeakBoxDensity d i 𝒮 ∧
      Filter.limsup (fun rHat ↦
        Filter.limsup (fun rn ↦ ratMapBoxRatio d 𝒮 (spliceVec i rHat rn)) Filter.atTop)
        (hatBoxFilter (2 * d + 2) i) = upperWeakBoxDensity d i 𝒮 := by
  have hinv : Tendsto (fun r ↦
      (projSpaceBoxCount (2 * d + 1) r : ℝ) / (projBoxCount (ratMapLocus d) r : ℝ))
      (boxFilter (2 * d + 2)) (𝓝 1) := by
    simpa [one_div] using (tendsto_ratMapLocus_div_projSpaceBoxCount d).inv₀ one_ne_zero
  have h1lt : (1 : ℝ) < ((2 * d + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 * d + 2)
  have hzeta_pos : 0 < (riemannZeta (2 * d + 2 : ℕ)).re := by
    simpa using riemannZeta_re_pos_of_one_lt h1lt
  have hlim_pos : 0 < 1 / (2 * (riemannZeta (2 * d + 2 : ℕ)).re) := by positivity
  have hdiff : Tendsto (fun r ↦ ratMapBoxRatio d 𝒮 r - projBoxRatio d 𝒮 r)
      (boxFilter (2 * d + 2)) (𝓝 0) := by
    have hc0 : Tendsto (fun r ↦
        (projSpaceBoxCount (2 * d + 1) r : ℝ) / (projBoxCount (ratMapLocus d) r : ℝ) - 1)
        (boxFilter (2 * d + 2)) (𝓝 0) := by simpa using hinv.sub_const 1
    refine squeeze_zero_norm' ?_ (by simpa only [norm_zero] using hc0.norm)
    filter_upwards [(tendsto_order.mp (tendsto_projSpaceBoxCount_div_boxCount d)).1 0 hlim_pos]
      with r hr_pos
    have hproj_ne : (projSpaceBoxCount (2 * d + 1) r : ℝ) ≠ 0 := by
      intro h0; simp [h0] at hr_pos
    have hrew : ratMapBoxRatio d 𝒮 r - projBoxRatio d 𝒮 r =
        projBoxRatio d 𝒮 r *
          ((projSpaceBoxCount (2 * d + 1) r : ℝ) / (projBoxCount (ratMapLocus d) r : ℝ) - 1) := by
      rw [ratMapBoxRatio_def, projBoxRatio_def]; field_simp [hproj_ne]
    rw [hrew, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    have hb := projBoxRatio_mem_Icc d 𝒮 r
    rw [abs_of_nonneg hb.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hb.2
  have hbox := liminf_and_limsup_eq_of_tendsto_sub_zero
    (Eventually.of_forall (projBoxRatio_mem_Icc d 𝒮)) hdiff
  have hweak := weak_liminf_and_limsup_eq_of_tendsto_sub_zero (by omega) i
    (projBoxRatio_mem_Icc d 𝒮) hdiff
  exact ⟨hbox.1, hbox.2, hweak.1, hweak.2⟩

private lemma tendsto_coprimeLift_boxRatio_sub (d : ℕ) (𝒯 : Set (ProjCoeffSpace d)) :
    Tendsto (fun r ↦ affineBoxRatio d (coprimeLift 𝒯) r -
      (1 / (riemannZeta (2 * d + 2 : ℕ)).re) * projBoxRatio d 𝒯 r)
      (boxFilter (2 * d + 2)) (𝓝 0) := by
  have h2proj : Tendsto (fun r ↦ 2 * ((projSpaceBoxCount (2 * d + 1) r : ℝ) / (boxCount r : ℝ)))
      (boxFilter (2 * d + 2)) (𝓝 (1 / (riemannZeta (2 * d + 2 : ℕ)).re)) := by
    have h := (tendsto_projSpaceBoxCount_div_boxCount d).const_mul 2
    have heq : (2 : ℝ) * (1 / (2 * (riemannZeta (2 * d + 2 : ℕ)).re)) =
        1 / (riemannZeta (2 * d + 2 : ℕ)).re := by ring
    rwa [heq] at h
  have hc0 : Tendsto (fun r ↦ 2 * ((projSpaceBoxCount (2 * d + 1) r : ℝ) / (boxCount r : ℝ)) -
      1 / (riemannZeta (2 * d + 2 : ℕ)).re) (boxFilter (2 * d + 2)) (𝓝 0) := by
    have hs := h2proj.sub_const (1 / (riemannZeta (2 * d + 2 : ℕ)).re)
    rwa [sub_self] at hs
  have h1lt : (1 : ℝ) < ((2 * d + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 * d + 2)
  have hzeta_pos : 0 < (riemannZeta (2 * d + 2 : ℕ)).re := by
    simpa using riemannZeta_re_pos_of_one_lt h1lt
  have hlim_pos : 0 < 1 / (2 * (riemannZeta (2 * d + 2 : ℕ)).re) := by positivity
  refine squeeze_zero_norm' ?_ (by simpa only [norm_zero] using hc0.norm)
  filter_upwards [(tendsto_order.mp (tendsto_projSpaceBoxCount_div_boxCount d)).1 0 hlim_pos]
    with r hr_pos
  have hproj_ne : (projSpaceBoxCount (2 * d + 1) r : ℝ) ≠ 0 := by intro h0; simp [h0] at hr_pos
  have hrew : affineBoxRatio d (coprimeLift 𝒯) r -
      (1 / (riemannZeta (2 * d + 2 : ℕ)).re) * projBoxRatio d 𝒯 r =
      projBoxRatio d 𝒯 r *
        (2 * ((projSpaceBoxCount (2 * d + 1) r : ℝ) / (boxCount r : ℝ)) -
          1 / (riemannZeta (2 * d + 2 : ℕ)).re) := by
    rw [affineBoxRatio_def, projBoxRatio_def, ← two_mul_projBoxCount_eq_intBoxCount_coprimeLift]
    push_cast; field_simp [hproj_ne]
  rw [hrew, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  have hb := projBoxRatio_mem_Icc d 𝒯 r
  rw [abs_of_nonneg hb.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hb.2

/-- Exact proportionality `(1 / ζ(2d + 2))` between projective and `coprimeLift` affine lower/upper
height, box, and `i`-th weak box densities (`v5_Submitted.tex:517-519, 648-649`). -/
theorem coprimeLift_densities_eq (d : ℕ) (i : Fin (2 * d + 2)) (𝒯 : Set (ProjCoeffSpace d)) :
    let c := 1 / (riemannZeta (2 * d + 2 : ℕ)).re
    (lowerAffineHeightDensity d (coprimeLift 𝒯) = c * lowerHeightDensity d 𝒯 ∧
      upperAffineHeightDensity d (coprimeLift 𝒯) = c * upperHeightDensity d 𝒯) ∧
    (lowerAffineBoxDensity d (coprimeLift 𝒯) = c * lowerBoxDensity d 𝒯 ∧
      upperAffineBoxDensity d (coprimeLift 𝒯) = c * upperBoxDensity d 𝒯) ∧
    (lowerAffineWeakBoxDensity d i (coprimeLift 𝒯) = c * lowerWeakBoxDensity d i 𝒯 ∧
      upperAffineWeakBoxDensity d i (coprimeLift 𝒯) = c * upperWeakBoxDensity d i 𝒯) := by
  intro c
  have h1lt : (1 : ℝ) < ((2 * d + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 * d + 2)
  have hzeta_pos : 0 < (riemannZeta (2 * d + 2 : ℕ)).re := by
    simpa using riemannZeta_re_pos_of_one_lt h1lt
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hdiff := tendsto_coprimeLift_boxRatio_sub d 𝒯
  have hc_bd : ∀ r, 0 ≤ c * projBoxRatio d 𝒯 r ∧ c * projBoxRatio d 𝒯 r ≤ c := fun r ↦
    ⟨mul_nonneg hc_pos.le (projBoxRatio_mem_Icc d 𝒯 r).1,
      mul_le_of_le_one_right hc_pos.le (projBoxRatio_mem_Icc d 𝒯 r).2⟩
  refine ⟨?_, ?_, ?_⟩
  · have hdiag_diff : Tendsto (fun x : ℝ ↦ affineBoxRatio d (coprimeLift 𝒯) (fun _ ↦ x) -
        c * projHeightRatio d 𝒯 x) Filter.atTop (𝓝 0) := by
      have hd := hdiff.comp (tendsto_const_vec_boxFilter (2 * d + 2))
      exact hd.congr fun x ↦ by simp [projHeightRatio_eq_projBoxRatio_const, c]
    have hdiag_eq := liminf_and_limsup_eq_of_tendsto_sub_zero
      (u := fun x ↦ c * projHeightRatio d 𝒯 x)
      (Eventually.of_forall fun x ↦ by
        rw [projHeightRatio_eq_projBoxRatio_const]; exact hc_bd _) hdiag_diff
    have hmul := liminf_limsup_const_mul_of_pos (f := Filter.atTop) (u := projHeightRatio d 𝒯)
      hc_pos (Eventually.of_forall fun x ↦ by
        rw [projHeightRatio_eq_projBoxRatio_const]; exact projBoxRatio_mem_Icc d 𝒯 _)
    have haff := affineHeightDensity_eq_diag_affineBoxRatio d (coprimeLift 𝒯)
    exact ⟨haff.1.trans (hdiag_eq.1.trans hmul.1), haff.2.trans (hdiag_eq.2.trans hmul.2)⟩
  · have hbox_eq := liminf_and_limsup_eq_of_tendsto_sub_zero (Eventually.of_forall hc_bd) hdiff
    have hmul := liminf_limsup_const_mul_of_pos (f := boxFilter (2 * d + 2)) hc_pos
      (Eventually.of_forall (projBoxRatio_mem_Icc d 𝒯))
    exact ⟨hbox_eq.1.trans hmul.1, hbox_eq.2.trans hmul.2⟩
  · have hweak_eq := weak_liminf_and_limsup_eq_of_tendsto_sub_zero (by omega) i hc_bd hdiff
    have hinner_mul : ∀ rHat,
        Filter.liminf (fun rn ↦ c * projBoxRatio d 𝒯 (spliceVec i rHat rn)) Filter.atTop =
          c * Filter.liminf (fun rn ↦ projBoxRatio d 𝒯 (spliceVec i rHat rn)) Filter.atTop ∧
        Filter.limsup (fun rn ↦ c * projBoxRatio d 𝒯 (spliceVec i rHat rn)) Filter.atTop =
          c * Filter.limsup (fun rn ↦ projBoxRatio d 𝒯 (spliceVec i rHat rn)) Filter.atTop :=
      fun rHat ↦ liminf_limsup_const_mul_of_pos hc_pos
        (Eventually.of_forall fun rn ↦ projBoxRatio_mem_Icc d 𝒯 (spliceVec i rHat rn))
    have hinner_bd : ∀ rHat,
        (0 ≤ Filter.liminf (fun rn ↦ projBoxRatio d 𝒯 (spliceVec i rHat rn)) Filter.atTop ∧
          Filter.liminf (fun rn ↦ projBoxRatio d 𝒯 (spliceVec i rHat rn)) Filter.atTop ≤ 1) ∧
        (0 ≤ Filter.limsup (fun rn ↦ projBoxRatio d 𝒯 (spliceVec i rHat rn)) Filter.atTop ∧
          Filter.limsup (fun rn ↦ projBoxRatio d 𝒯 (spliceVec i rHat rn)) Filter.atTop ≤ 1) := by
      intro rHat
      have hi := isBoundedUnder_of_eventually_Icc (f := Filter.atTop)
        (Eventually.of_forall fun rn ↦ projBoxRatio_mem_Icc d 𝒯 (spliceVec i rHat rn))
      have hle := liminf_le_limsup hi.1 hi.2.1
      have h0 : 0 ≤ Filter.liminf (fun rn ↦ projBoxRatio d 𝒯 (spliceVec i rHat rn)) Filter.atTop :=
        le_liminf_of_le hi.2.2.2 (Eventually.of_forall fun _ ↦ (projBoxRatio_mem_Icc d 𝒯 _).1)
      have h1 : Filter.limsup (fun rn ↦ projBoxRatio d 𝒯 (spliceVec i rHat rn)) Filter.atTop ≤ 1 :=
        limsup_le_of_le hi.2.2.1 (Eventually.of_forall fun _ ↦ (projBoxRatio_mem_Icc d 𝒯 _).2)
      exact ⟨⟨h0, hle.trans h1⟩, ⟨h0.trans hle, h1⟩⟩
    have houter_inf := (liminf_limsup_const_mul_of_pos (f := hatBoxFilter (2 * d + 2) i) hc_pos
      (Eventually.of_forall fun rHat ↦ (hinner_bd rHat).1)).1
    have houter_sup := (liminf_limsup_const_mul_of_pos (f := hatBoxFilter (2 * d + 2) i) hc_pos
      (Eventually.of_forall fun rHat ↦ (hinner_bd rHat).2)).2
    have hrew_inf : (fun rHat ↦
          Filter.liminf (fun rn ↦ c * projBoxRatio d 𝒯 (spliceVec i rHat rn)) Filter.atTop) =
        fun rHat ↦ c *
          Filter.liminf (fun rn ↦ projBoxRatio d 𝒯 (spliceVec i rHat rn)) Filter.atTop :=
      funext fun rHat ↦ (hinner_mul rHat).1
    have hrew_sup : (fun rHat ↦
          Filter.limsup (fun rn ↦ c * projBoxRatio d 𝒯 (spliceVec i rHat rn)) Filter.atTop) =
        fun rHat ↦ c *
          Filter.limsup (fun rn ↦ projBoxRatio d 𝒯 (spliceVec i rHat rn)) Filter.atTop :=
      funext fun rHat ↦ (hinner_mul rHat).2
    exact ⟨by rw [lowerAffineWeakBoxDensity_def, hweak_eq.1, hrew_inf, houter_inf,
                ← lowerWeakBoxDensity_def],
      by rw [upperAffineWeakBoxDensity_def, hweak_eq.2, hrew_sup, houter_sup,
             ← upperWeakBoxDensity_def]⟩

end Papers.arxiv_2408_15648
