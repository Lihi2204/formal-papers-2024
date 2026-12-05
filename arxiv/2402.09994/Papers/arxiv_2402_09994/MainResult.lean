module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Yixin Tao, László A. Végh,
   "Approximating Competitive Equilibrium by Nash Welfare", arXiv:2402.09994 (v3),
   https://arxiv.org/abs/2402.09994v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09994.Market
public import Papers.arxiv_2402_09994.GaleDemand
public import Papers.arxiv_2402_09994.GaleDuality

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Efficiency of Nash Welfare for $\Sigma$-Gale-Substitutes (`arxiv-2402.09994`, Section 5)

KKT supergradient optimality for Marshallian demand bundles, domination of Marshallian demand by
Gale demand under $\Sigma$-Gale-substitutes utilities, aggregate Gale demand bounds on
unchanged-price coordinates, existence of Gale prices bounded above by competitive equilibrium
prices, and the factor-2 utility approximation guarantee of maximum Nash welfare allocations.

## Main declarations

- **KKT optimality and Gale demand domination**: `exists_kkt_orthantSupergrad_of_mem_demandSet`,
  `exists_mem_galeDemandSet_le_of_isGaleSubstitutes_of_pos_kkt`,
  `exists_mem_galeDemandSet_le_of_mem_demandSet`.
- **Aggregate Gale demand bounds**: `exists_galeDemandSet_sum_le_one_of_eq_of_mem`,
  `exists_galeDemandSet_sum_le_one_of_eq`.
- **Main utility approximation theorem**: `exists_isGalePrice_le_of_mem_galeDemandSet`,
  `exists_isGalePrice_le_of_isCompetitiveEquilibrium`,
  `utility_ge_half_ce_of_exists_isGalePrice_le`,
  `utility_ge_half_ce_of_isSigmaGaleSubstitutes`.

## Source correspondence

- `setting.tex`, Section 5
  (`\label{sec:agentwise_utility_guarantee}`, lines 387--403): Lemma `\label{lem:gale-demands}`
  and Theorem `\label{thm::main-result}` (restated from `intro.tex` lines 78--81) with proof
  sketch.
- `result_gale_substitutes.tex`, Appendix B
  (`\label{sec:main-proof}`, lines 7--97): Lemma `\label{lem:gale-demands}` (lines 7--27:
  `exists_kkt_orthantSupergrad_of_mem_demandSet`,
  `exists_mem_galeDemandSet_le_of_isGaleSubstitutes_of_pos_kkt`,
  `exists_mem_galeDemandSet_le_of_mem_demandSet`); Lemma `\label{lem::bounds-aggregate}`
  (lines 32--38: `exists_galeDemandSet_sum_le_one_of_eq_of_mem`,
  `exists_galeDemandSet_sum_le_one_of_eq`); Theorem `\label{thm::main-result}` (lines 55--97:
  `exists_isGalePrice_le_of_mem_galeDemandSet`,
  `exists_isGalePrice_le_of_isCompetitiveEquilibrium`,
  `utility_ge_half_ce_of_exists_isGalePrice_le`, `utility_ge_half_ce_of_isSigmaGaleSubstitutes`).

## Formalization notes

- None.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2402_09994

section GaleDemandDomination

variable {M : Type*} [Fintype M]

private lemma add_mul_csSup_le {S₁ S₂ : Set ℝ} {a c M₀ : ℝ}
    (h1_ne : S₁.Nonempty) (h2_ne : S₂.Nonempty) (ha : 0 < a) (hc : 0 < c)
    (h : ∀ x ∈ S₁, ∀ y ∈ S₂, a * x + c * y ≤ M₀) :
    a * sSup S₁ + c * sSup S₂ ≤ M₀ := by
  have h1 : ∀ y ∈ S₂, a * sSup S₁ + c * y ≤ M₀ := fun y hy ↦ by
    have hs1 : sSup S₁ ≤ (M₀ - c * y) / a :=
      csSup_le h1_ne fun x hx ↦ (le_div_iff₀ ha).mpr (by linarith [h x hx y hy])
    linarith [(le_div_iff₀ ha).mp hs1]
  have hs2 : sSup S₂ ≤ (M₀ - a * sSup S₁) / c :=
    csSup_le h2_ne fun y hy ↦ (le_div_iff₀ hc).mpr (by linarith [h1 y hy])
  linarith [(le_div_iff₀ hc).mp hs2]

/-- Any optimal bundle `x ∈ demandSet u p b` at nonnegative prices `p` and positive budget `b`
attains strictly positive utility and admits a nonnegative KKT multiplier `lam` such that
`lam > 0 → p ⬝ᵥ x = b` and `j ↦ lam * p j` is an orthant supergradient of `u` at `x`. -/
theorem exists_kkt_orthantSupergrad_of_mem_demandSet
    {u : (M → ℝ) → ℝ} [hu : IsUtilityFun u] {p : M → ℝ} {b : ℝ} {x : M → ℝ}
    (hp : p ∈ nonnegOrthant M) (hb : 0 < b) (hx : x ∈ demandSet u p b) :
    0 < u x ∧ ∃ lam : ℝ, 0 ≤ lam ∧
      (0 < lam → p ⬝ᵥ x = b) ∧
      (fun j ↦ lam * p j) ∈ orthantSupergrad u x := by
  rcases mem_demandSet_iff.mp hx with ⟨hx_nn, hx_b, hx_max⟩
  obtain ⟨z₀, hz₀_nn, hz₀_pos⟩ := hu.exists_pos
  have hux_pos : 0 < u x := by
    rcases le_or_gt (p ⬝ᵥ z₀) b with hpz | hpz
    · exact lt_of_lt_of_le hz₀_pos (hx_max z₀ hz₀_nn hpz)
    · have hpz_pos : 0 < p ⬝ᵥ z₀ := lt_trans hb hpz
      set t : ℝ := b / (p ⬝ᵥ z₀)
      have ht_pos : 0 < t := div_pos hb hpz_pos
      have htz₀_b : p ⬝ᵥ (t • z₀) ≤ b := by
        simp only [dotProduct_smul, smul_eq_mul, t]; rw [div_mul_cancel₀ b hpz_pos.ne']
      have hsmul := hu.smul_le_of_le_one hz₀_nn ht_pos.le ((div_lt_one hpz_pos).mpr hpz).le
      exact lt_of_lt_of_le (mul_pos ht_pos hz₀_pos)
        (le_trans hsmul (hx_max _ (smul_mem_nonnegOrthant ht_pos.le hz₀_nn) htz₀_b))
  let S : ℝ → Set ℝ := fun r ↦ u '' {z ∈ nonnegOrthant M | p ⬝ᵥ z ≤ b + r}
  let V : ℝ → ℝ := fun r ↦ sSup (S r)
  have hS_ne : ∀ r ∈ Set.Ioi (-b), (S r).Nonempty := fun r hr ↦
    ⟨u 0, 0, ⟨zero_mem_nonnegOrthant M, by simp; linarith [Set.mem_Ioi.mp hr]⟩, rfl⟩
  have hS_bdd : ∀ r ∈ Set.Ioi (-b), BddAbove (S r) := fun r hr ↦ by
    have hbr_pos : 0 < b + r := by linarith [Set.mem_Ioi.mp hr]
    let t : ℝ := min 1 (b / (b + r))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hb hbr_pos)
    refine ⟨u x / t, ?_⟩
    rintro v ⟨z, ⟨hz_nn, hz_b⟩, rfl⟩
    have hpz_nn : 0 ≤ p ⬝ᵥ z := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (hz_nn j)
    have htz_b : p ⬝ᵥ (t • z) ≤ b := by
      simp only [dotProduct_smul, smul_eq_mul]
      calc t * (p ⬝ᵥ z)
          ≤ (b / (b + r)) * (b + r) :=
            mul_le_mul (min_le_right 1 _) hz_b hpz_nn (div_pos hb hbr_pos).le
        _ = b := div_mul_cancel₀ b hbr_pos.ne'
    have hsmul := hu.smul_le_of_le_one hz_nn ht_pos.le (min_le_left 1 _)
    exact (le_div_iff₀' ht_pos).mpr
      (le_trans hsmul (hx_max (t • z) (smul_mem_nonnegOrthant ht_pos.le hz_nn) htz_b))
  have h0_mem : (0 : ℝ) ∈ Set.Ioi (-b) := Set.mem_Ioi.mpr (neg_lt_zero.mpr hb)
  have hV0 : V 0 = u x := le_antisymm
    (csSup_le (hS_ne 0 h0_mem) fun _ ⟨z, ⟨hz_nn, hz_b⟩, hv⟩ ↦
      hv ▸ hx_max z hz_nn (by simpa using hz_b))
    (le_csSup (hS_bdd 0 h0_mem) ⟨x, ⟨hx_nn, by simpa using hx_b⟩, rfl⟩)
  have hV_conc : ConcaveOn ℝ (Set.Ioi (-b)) V := by
    refine ⟨convex_Ioi (-b), fun r₁ hr₁ r₂ hr₂ a c ha hc hac ↦ ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · obtain rfl : c = 1 := by linarith
      simp
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · obtain rfl : a = 1 := by linarith
      simp
    simp only [smul_eq_mul]
    refine add_mul_csSup_le (hS_ne r₁ hr₁) (hS_ne r₂ hr₂) ha_pos hc_pos ?_
    rintro v₁ ⟨z₁, ⟨hz₁_nn, hz₁_b⟩, rfl⟩ v₂ ⟨z₂, ⟨hz₂_nn, hz₂_b⟩, rfl⟩
    let z : M → ℝ := a • z₁ + c • z₂
    have hz_b : p ⬝ᵥ z ≤ b + (a * r₁ + c * r₂) := by
      simp only [z, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left hz₁_b ha
      have h2 := mul_le_mul_of_nonneg_left hz₂_b hc
      have hid : a * (b + r₁) + c * (b + r₂) = (a + c) * b + (a * r₁ + c * r₂) := by ring
      rw [hac, one_mul] at hid; linarith
    have hconc : a * u z₁ + c * u z₂ ≤ u z := by
      simpa only [smul_eq_mul] using hu.concaveOn.2 hz₁_nn hz₂_nn ha hc hac
    exact le_trans hconc (le_csSup (hS_bdd _ (convex_Ioi (-b) hr₁ hr₂ ha hc hac))
      ⟨z, ⟨convex_nonnegOrthant M hz₁_nn hz₂_nn ha hc hac, hz_b⟩, rfl⟩)
  have hneg_conv : ConvexOn ℝ (Set.Ioi (-b)) (-V) :=
    ⟨hV_conc.1, fun r₁ hr₁ r₂ hr₂ a c ha hc hac ↦ by
      have hle := hV_conc.2 hr₁ hr₂ ha hc hac
      simp only [Pi.neg_apply, smul_eq_mul] at hle ⊢; linarith⟩
  obtain ⟨μ, hμ⟩ := ConvexOn.exists_forall_add_inner_le isOpen_Ioi hneg_conv h0_mem
  let lam : ℝ := -μ
  have hV_le : ∀ r, -b < r → V r ≤ u x + lam * r := fun r hr ↦ by
    have h1 := hμ r (Set.mem_Ioi.mpr hr)
    simp only [Pi.neg_apply, sub_zero, RCLike.inner_apply, conj_trivial, hV0] at h1
    dsimp only [lam]; linarith
  have hlam_nn : 0 ≤ lam := by
    have h1_lt : -b < (1 : ℝ) := by linarith
    have hux_le : u x ≤ V 1 :=
      le_csSup (hS_bdd 1 (Set.mem_Ioi.mpr h1_lt)) ⟨x, ⟨hx_nn, by linarith⟩, rfl⟩
    linarith [hV_le 1 h1_lt]
  have hpx_eq : 0 < lam → p ⬝ᵥ x = b := fun hlam_pos ↦ by
    have hpx_nn : 0 ≤ p ⬝ᵥ x := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (hx_nn j)
    let r : ℝ := (p ⬝ᵥ x - b) / 2
    have hr_lt : -b < r := by dsimp only [r]; linarith
    have hux_le : u x ≤ V r :=
      le_csSup (hS_bdd r (Set.mem_Ioi.mpr hr_lt)) ⟨x, ⟨hx_nn, by dsimp only [r]; linarith⟩, rfl⟩
    have hr_nn : 0 ≤ r := nonneg_of_mul_nonneg_right (by linarith [hV_le r hr_lt]) hlam_pos
    dsimp only [r] at hr_nn; linarith
  have hsuper : (fun j ↦ lam * p j) ∈ orthantSupergrad u x := by
    refine mem_orthantSupergrad_iff.mpr ⟨hx_nn, fun z hz_nn ↦ ?_⟩
    have hpz_nn : 0 ≤ p ⬝ᵥ z := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (hz_nn j)
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, u z ≤ u x + lam * (p ⬝ᵥ z - b + ε) :=
      eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ by
        have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
        have hr_lt : -b < p ⬝ᵥ z - b + ε := by linarith
        exact le_trans
          (le_csSup (hS_bdd _ (Set.mem_Ioi.mpr hr_lt)) ⟨z, ⟨hz_nn, by linarith⟩, rfl⟩)
          (hV_le (p ⬝ᵥ z - b + ε) hr_lt)
    have htend : Tendsto (fun ε : ℝ ↦ u x + lam * (p ⬝ᵥ z - b + ε)) (𝓝[>] 0)
        (𝓝 (u x + lam * (p ⬝ᵥ z - b))) := by
      have heq : u x + lam * (p ⬝ᵥ z - b + 0) = u x + lam * (p ⬝ᵥ z - b) := by ring
      rw [← heq]
      exact ((by fun_prop : Continuous fun ε : ℝ ↦ u x + lam * (p ⬝ᵥ z - b + ε)).tendsto
        0).mono_left nhdsWithin_le_nhds
    have hlim_le : u z ≤ u x + lam * (p ⬝ᵥ z - b) := ge_of_tendsto htend hev
    have hlamb : lam * b = lam * (p ⬝ᵥ x) :=
      (eq_or_lt_of_le hlam_nn).elim (fun h ↦ by simp [← h]) (fun h ↦ by rw [hpx_eq h])
    have hdot : (fun j ↦ lam * p j) ⬝ᵥ (z - x) = lam * (p ⬝ᵥ z - b) := by
      have hsum1 : (fun j ↦ lam * p j) ⬝ᵥ (z - x) = lam * (p ⬝ᵥ z) - lam * (p ⬝ᵥ x) := by
        simp only [dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum1, ← hlamb, mul_sub]
    linarith
  exact ⟨hux_pos, lam, hlam_nn, hpx_eq, hsuper⟩

/-- Positive-multiplier step for Gale demand domination: if `u` is Gale-substitutes and
`j ↦ lam * p j` (`lam > 0`) is an orthant supergradient at a positive-utility bundle `x`
with `p ⬝ᵥ x = b`, then `p ∈ galePriceDomain u` and some `y ∈ galeDemandSet u p b` satisfies
`y ≤ x`. -/
theorem exists_mem_galeDemandSet_le_of_isGaleSubstitutes_of_pos_kkt
    {u : (M → ℝ) → ℝ} [hu : IsUtilityFun u] (hgs : IsGaleSubstitutes u)
    {p : M → ℝ} {b lam : ℝ} {x : M → ℝ}
    (hp : p ∈ nonnegOrthant M) (hb : 0 < b) (hlam : 0 < lam)
    (hux : 0 < u x) (hpx : p ⬝ᵥ x = b)
    (hg : (fun j ↦ lam * p j) ∈ orthantSupergrad u x) :
    p ∈ galePriceDomain u ∧ ∃ y ∈ galeDemandSet u p b, y ≤ x := by
  have hlam_b_le : lam * b ≤ u x := by
    have hdot := hu.dotProduct_le_of_mem_orthantSupergrad hg
    have heq : (fun j ↦ lam * p j) ⬝ᵥ x = lam * b := by
      simp only [dotProduct] at hpx ⊢; rw [← hpx, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ mul_assoc lam (p j) (x j)
    linarith
  let c : ℝ := lam * b / u x
  let q : M → ℝ := c • p
  have hobj_le : ∀ z ∈ nonnegOrthant M, 0 < u z → galeObj u q b z ≤ galeObj u q b x := by
    intro z hz_nn huz
    have hsuper : u z ≤ u x + (fun j ↦ lam * p j) ⬝ᵥ (z - x) := hg.2 z hz_nn
    have hdot_eq : (fun j ↦ lam * p j) ⬝ᵥ (z - x) = (u x / b) * (q ⬝ᵥ z - q ⬝ᵥ x) := by
      simp only [q, dotProduct, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, c]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp [hb.ne', hux.ne']
    have hdiv : u z / u x ≤ 1 + (q ⬝ᵥ z - q ⬝ᵥ x) / b := by
      rw [div_le_iff₀ hux]
      have hrhs : (1 + (q ⬝ᵥ z - q ⬝ᵥ x) / b) * u x =
          u x + (u x / b) * (q ⬝ᵥ z - q ⬝ᵥ x) := by field_simp [hb.ne']
      linarith
    have hlog : Real.log (u z) - Real.log (u x) ≤ (q ⬝ᵥ z - q ⬝ᵥ x) / b := by
      rw [← Real.log_div huz.ne' hux.ne']
      exact le_trans (Real.log_le_sub_one_of_pos (div_pos huz hux)) (by linarith)
    have hmul := (mul_le_mul_iff_right₀ hb).mpr hlog
    rw [mul_div_cancel₀ _ hb.ne'] at hmul; simp only [galeObj_def]; linarith
  have hp_dom : p ∈ galePriceDomain u :=
    mem_galePriceDomain_iff.mpr ⟨hp, b, hb, galeObj u q b x, by
      rintro r ⟨z, ⟨hz_nn, huz⟩, rfl⟩
      have hpz_nn : 0 ≤ p ⬝ᵥ z := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (hz_nn j)
      have hqz_le : q ⬝ᵥ z ≤ p ⬝ᵥ z := by
        simp only [q, smul_dotProduct, smul_eq_mul]
        exact mul_le_of_le_one_left hpz_nn ((div_le_one hux).mpr hlam_b_le)
      have hobj_z := hobj_le z hz_nn huz
      simp only [galeObj_def] at hobj_z ⊢; linarith⟩
  have hx_p_dem : x ∈ galeDemandSet u p (u x / lam) := by
    let α : ℝ := u x / (lam * b)
    have hαq : α • q = p := by
      ext j; simp only [q, α, c, Pi.smul_apply, smul_eq_mul]
      field_simp [hlam.ne', hb.ne', hux.ne']
    have hαb : α * b = u x / lam := by simp only [α]; field_simp [hlam.ne', hb.ne']
    rw [← hαq, ← hαb, galeDemandSet_smul_budget u q (div_pos hux (mul_pos hlam hb)) hb]
    exact mem_galeDemandSet_iff.mpr ⟨hg.1, hux, hobj_le⟩
  exact ⟨hp_dom, hgs.2 (u x / lam) b hb
    ((le_div_iff₀ hlam).mpr (by linarith)) p hp_dom x hx_p_dem⟩

/-- For any $\Sigma$-Gale-substitutes utility function `u`, nonnegative price vector `p`, and
positive budget `b`, every Marshallian demand bundle `x ∈ demandSet u p b` satisfies
`p ∈ galePriceDomain u` and dominates some Gale demand bundle `y ∈ galeDemandSet u p b`. -/
theorem exists_mem_galeDemandSet_le_of_mem_demandSet
    {u : (M → ℝ) → ℝ} [hu : IsUtilityFun u] (hgs : IsSigmaGaleSubstitutes u)
    {p : M → ℝ} {b : ℝ} {x : M → ℝ}
    (hp : p ∈ nonnegOrthant M) (hb : 0 < b) (hx : x ∈ demandSet u p b) :
    p ∈ galePriceDomain u ∧ ∃ y ∈ galeDemandSet u p b, y ≤ x := by
  obtain ⟨hux, lam, hlam_nn, hpx, hg⟩ :=
    exists_kkt_orthantSupergrad_of_mem_demandSet hp hb hx
  rcases eq_or_lt_of_le hlam_nn with rfl | hlam_pos
  · have hlog_le : ∀ z ∈ nonnegOrthant M, 0 < u z → b * Real.log (u z) ≤ b * Real.log (u x) := by
      intro z hz_nn huz
      have h1 := hg.2 z hz_nn
      simp only [dotProduct, zero_mul, Finset.sum_const_zero, add_zero] at h1
      exact mul_le_mul_of_nonneg_left (Real.log_le_log huz h1) hb.le
    have h0_dom : (0 : M → ℝ) ∈ galePriceDomain u :=
      mem_galePriceDomain_iff.mpr ⟨zero_mem_nonnegOrthant M, b, hb, b * Real.log (u x), by
        rintro r ⟨z, ⟨hz_nn, huz⟩, rfl⟩; simpa [galeObj_def] using hlog_le z hz_nn huz⟩
    have hp_dom : p ∈ galePriceDomain u :=
      mem_galePriceDomain_iff.mpr ⟨hp, b, hb, b * Real.log (u x), by
        rintro r ⟨z, ⟨hz_nn, huz⟩, rfl⟩
        have hpz_nn : 0 ≤ p ⬝ᵥ z := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (hz_nn j)
        have hbz := hlog_le z hz_nn huz; rw [galeObj_def]; linarith⟩
    have hx0_dem : x ∈ galeDemandSet u 0 b := mem_galeDemandSet_iff.mpr
      ⟨hg.1, hux, fun z hz_nn huz ↦ by simpa [galeObj_def] using hlog_le z hz_nn huz⟩
    exact ⟨hp_dom, hgs.2 h0_dom b hb p hp x hx0_dem⟩
  · exact exists_mem_galeDemandSet_le_of_isGaleSubstitutes_of_pos_kkt
      hgs.1 hp hb hlam_pos hux (hpx hlam_pos) hg

end GaleDemandDomination

section AggregateBoundsAndMainResult

variable {A M : Type*} [Fintype A] [Fintype M]

/-- Given Gale-substitutes utilities and Gale demand bundles at `p` bounded above by a feasible
allocation `x`, any price vector `q ≤ p` in `galeDualDomain FM` admits Gale demand bundles `y i`
with aggregate demand `∑ i, y i j ≤ 1` on every coordinate where `q j = p j`. -/
theorem exists_galeDemandSet_sum_le_one_of_eq_of_mem
    {FM : FisherMarket A M} (hgs : ∀ i, IsGaleSubstitutes (FM.u i))
    {x : A → M → ℝ} {p q : M → ℝ}
    (hp_dom : ∀ i, p ∈ galePriceDomain (FM.u i))
    (hy_bar : ∀ i, ∃ yBar ∈ galeDemandSet (FM.u i) p (FM.b i), yBar ≤ x i)
    (hx_sum : ∀ j, ∑ i, x i j ≤ 1)
    (hq_dom : q ∈ FM.galeDualDomain) (hqp : q ≤ p) :
    ∃ y : A → M → ℝ, (∀ i, y i ∈ galeDemandSet (FM.u i) q (FM.b i)) ∧
      ∀ j, q j = p j → ∑ i, y i j ≤ 1 := by
  have hex : ∀ i, ∃ y_i ∈ galeDemandSet (FM.u i) q (FM.b i), ∀ j, q j = p j → y_i j ≤ x i j := by
    intro i
    obtain ⟨yBar, hyBar_mem, hyBar_le⟩ := hy_bar i
    obtain ⟨y_i, hy_mem, hy_le⟩ :=
      (hgs i).1 (FM.b i) (FM.b_pos i) p (hp_dom i) q (hq_dom.2 i) hqp yBar hyBar_mem
    exact ⟨y_i, hy_mem, fun j hqp_j ↦ le_trans (hy_le j hqp_j) (hyBar_le j)⟩
  choose y hy_mem hy_le using hex
  exact ⟨y, hy_mem, fun j hqp_j ↦
    le_trans (Finset.sum_le_sum fun i _ ↦ hy_le i j hqp_j) (hx_sum j)⟩

/-- For any competitive equilibrium `(x, p)` of a Fisher market with $\Sigma$-Gale-substitutes
utilities and any `q ∈ galeDualDomain FM` with `q ≤ p`, there exist Gale demand bundles
`y i ∈ galeDemandSet (FM.u i) q (FM.b i)` whose total demand on every unchanged coordinate
`q j = p j` is at most `1`. -/
theorem exists_galeDemandSet_sum_le_one_of_eq
    {FM : FisherMarket A M} (hgs : ∀ i, IsSigmaGaleSubstitutes (FM.u i))
    {x : A → M → ℝ} {p q : M → ℝ}
    (hce : FM.IsCompetitiveEquilibrium x p) (hq_dom : q ∈ FM.galeDualDomain) (hqp : q ≤ p) :
    ∃ y : A → M → ℝ, (∀ i, y i ∈ galeDemandSet (FM.u i) q (FM.b i)) ∧
      ∀ j, q j = p j → ∑ i, y i j ≤ 1 := by
  have hdom : ∀ i, p ∈ galePriceDomain (FM.u i) ∧
      ∃ yBar ∈ galeDemandSet (FM.u i) p (FM.b i), yBar ≤ x i :=
    fun i ↦ exists_mem_galeDemandSet_le_of_mem_demandSet (hgs i) hce.1 (FM.b_pos i) (hce.2.1 i)
  exact exists_galeDemandSet_sum_le_one_of_eq_of_mem (fun i ↦ (hgs i).1)
    (fun i ↦ (hdom i).1) (fun i ↦ (hdom i).2) hce.2.2.1 hq_dom hqp

private lemma sum_csSup_le {ι : Type*} (s : Finset ι) (S : ι → Set ℝ) (C : ℝ)
    (hne : ∀ i ∈ s, (S i).Nonempty)
    (hle : ∀ f : ι → ℝ, (∀ i ∈ s, f i ∈ S i) → ∑ i ∈ s, f i ≤ C) :
    ∑ i ∈ s, sSup (S i) ≤ C := by
  classical
  induction s using Finset.induction generalizing C with
  | empty => simpa using hle (fun _ ↦ 0) (fun _ h ↦ absurd h (Finset.notMem_empty _))
  | insert i₀ s hi₀ ih =>
    rw [Finset.sum_insert hi₀]
    have hle_s : ∀ f : ι → ℝ, (∀ i ∈ s, f i ∈ S i) → ∑ i ∈ s, f i ≤ C - sSup (S i₀) :=
      fun f hf ↦ by
        have hsup0 : sSup (S i₀) ≤ C - ∑ i ∈ s, f i :=
          csSup_le (hne i₀ (Finset.mem_insert_self i₀ s)) fun x hx ↦ by
            let g : ι → ℝ := fun i ↦ if i = i₀ then x else f i
            have hg_le := hle g fun i hi ↦ by
              rcases Finset.mem_insert.mp hi with rfl | his
              · simp [g, hx]
              · simp [g, show i ≠ i₀ from fun h ↦ hi₀ (h ▸ his), hf i his]
            rw [Finset.sum_insert hi₀] at hg_le
            have hsum_eq : ∑ i ∈ s, g i = ∑ i ∈ s, f i :=
              Finset.sum_congr rfl fun i his ↦ by simp [g, show i ≠ i₀ from fun h ↦ hi₀ (h ▸ his)]
            simp only [g, ↓reduceIte, hsum_eq] at hg_le; linarith
        linarith
    linarith [ih (C - sSup (S i₀)) (fun i hi ↦ hne i (Finset.mem_insert_of_mem hi)) hle_s]

private lemma mem_galeDualDomain_of_tendsto {FM : FisherMarket A M}
    {qSeq : ℕ → M → ℝ} {qLim B : M → ℝ} {M_dual : ℝ}
    (hqSeq_dom : ∀ k, qSeq k ∈ FM.galeDualDomain)
    (hqSeq_le : ∀ k j, qSeq k j ≤ B j)
    (hdual_bdd : ∀ k, FM.galeDualFun (qSeq k) ≤ M_dual)
    (hlim : Tendsto qSeq atTop (𝓝 qLim)) :
    qLim ∈ FM.galeDualDomain := by
  classical
  have hqLim_nn : qLim ∈ nonnegOrthant M := fun j ↦
    ge_of_tendsto' ((continuous_apply j).tendsto qLim |>.comp hlim) fun k ↦ (hqSeq_dom k).1 j
  refine mem_galeDualDomain_iff.mpr ⟨hqLim_nn, fun i₀ ↦ ?_⟩
  have hlow : ∀ i : A, ∃ L : ℝ, ∀ k, L ≤ galeDualTerm (FM.u i) (qSeq k) (FM.b i) := by
    intro i
    obtain ⟨z, hz_nn, hz_pos⟩ := (FM.u_util i).exists_pos
    refine ⟨FM.b i * Real.log (FM.u i z) - B ⬝ᵥ z, fun k ↦ ?_⟩
    have hle_sup : galeObj (FM.u i) (qSeq k) (FM.b i) z ≤
        galeDualTerm (FM.u i) (qSeq k) (FM.b i) := by
      rw [galeDualTerm_def]
      exact le_csSup (bddAbove_galeObj_of_mem_galePriceDomain ((hqSeq_dom k).2 i) (FM.b_pos i))
        ⟨z, ⟨hz_nn, hz_pos⟩, rfl⟩
    have hdot_le : (qSeq k) ⬝ᵥ z ≤ B ⬝ᵥ z :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hqSeq_le k j) (hz_nn j)
    rw [galeObj_def] at hle_sup; linarith
  choose L hL using hlow
  let M₀ : ℝ := M_dual - ∑ i ∈ Finset.univ.erase i₀, L i
  have hterm_bdd : ∀ k, galeDualTerm (FM.u i₀) (qSeq k) (FM.b i₀) ≤ M₀ := fun k ↦ by
    have hsplit := (Finset.add_sum_erase Finset.univ
      (fun i ↦ galeDualTerm (FM.u i) (qSeq k) (FM.b i)) (Finset.mem_univ i₀)).symm
    have herase : ∑ i ∈ Finset.univ.erase i₀, L i ≤
        ∑ i ∈ Finset.univ.erase i₀, galeDualTerm (FM.u i) (qSeq k) (FM.b i) :=
      Finset.sum_le_sum fun i _ ↦ hL i k
    have hsum_q_nn : 0 ≤ ∑ j, qSeq k j := Finset.sum_nonneg fun j _ ↦ (hqSeq_dom k).1 j
    have hdk := hdual_bdd k
    rw [galeDualFun_def, hsplit] at hdk
    dsimp only [M₀]; linarith
  exact mem_galePriceDomain_of_tendsto (FM.b_pos i₀)
    (fun k ↦ (hqSeq_dom k).2 i₀) hterm_bdd hlim

private lemma exists_isGalePrice_of_mem_galeDualDomain
    {FM : FisherMarket A M} {p : M → ℝ} (hp : p ∈ FM.galeDualDomain) :
    ∃ q, FM.IsGalePrice q := by
  classical
  by_cases hA : Nonempty A
  · obtain ⟨x₀, hx₀_feas, hx₀_pos⟩ := exists_feasibleAllocation_pos FM
    let w₀ : A → M → ℝ := fun i ↦ (1 / 2 : ℝ) • x₀ i
    have hw₀_nn : ∀ i, w₀ i ∈ nonnegOrthant M :=
      fun i ↦ smul_mem_nonnegOrthant (by norm_num) (hx₀_feas.1 i)
    have hw₀_pos : ∀ i, 0 < FM.u i (w₀ i) :=
      fun i ↦ (FM.u_util i).pos_of_pos_smul (hx₀_feas.1 i) (by norm_num) (hx₀_pos i)
    have hw₀_half : ∀ j, ∑ i, w₀ i j ≤ 1 / 2 := fun j ↦ by
      have hsum : ∑ i : A, w₀ i j = (1 / 2 : ℝ) * ∑ i : A, x₀ i j := by
        simp only [w₀, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      linarith [hx₀_feas.2 j]
    have hw₀_feas : IsFeasibleAllocation w₀ :=
      ⟨hw₀_nn, fun j ↦ le_trans (hw₀_half j) (by norm_num)⟩
    let S_dual : Set ℝ := FM.galeDualFun '' FM.galeDualDomain
    have hS_bdd : BddBelow S_dual := ⟨FM.egLogObj w₀, by
      rintro r ⟨q, hq, rfl⟩; exact egLogObj_le_galeDualFun hw₀_feas hw₀_pos hq⟩
    obtain ⟨r, hr_anti, hr_lim, hr_mem⟩ :=
      exists_seq_tendsto_sInf (⟨FM.galeDualFun p, p, hp, rfl⟩ : S_dual.Nonempty) hS_bdd
    choose qSeq hqSeq_dom hqSeq_eq using
      (hr_mem : ∀ k, ∃ q, q ∈ FM.galeDualDomain ∧ FM.galeDualFun q = r k)
    have hM_dual : ∀ k, FM.galeDualFun (qSeq k) ≤ r 0 := fun k ↦ by
      rw [hqSeq_eq k]; exact hr_anti (Nat.zero_le k)
    let B : ℝ := max 0 (2 * (r 0 - FM.egLogObj w₀))
    have hqSeq_box : ∀ k, qSeq k ∈ Set.pi Set.univ fun _ : M ↦ Set.Icc (0 : ℝ) B := by
      intro k j _
      refine ⟨(hqSeq_dom k).1 j, ?_⟩
      have hsum_i : FM.egLogObj w₀ - ∑ i, (qSeq k) ⬝ᵥ (w₀ i) ≤
          ∑ i, galeDualTerm (FM.u i) (qSeq k) (FM.b i) := by
        rw [egLogObj_def, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [galeDualTerm_def]
        exact le_csSup (bddAbove_galeObj_of_mem_galePriceDomain ((hqSeq_dom k).2 i) (FM.b_pos i))
          ⟨w₀ i, ⟨hw₀_nn i, hw₀_pos i⟩, rfl⟩
      have hsum_swap : ∑ i, (qSeq k) ⬝ᵥ (w₀ i) = ∑ j', qSeq k j' * ∑ i, w₀ i j' := by
        simp only [dotProduct]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j' _ ↦ (Finset.mul_sum _ _ _).symm
      have hhalf_le : (1 / 2 : ℝ) * ∑ j', qSeq k j' ≤
          ∑ j', qSeq k j' - ∑ i, (qSeq k) ⬝ᵥ (w₀ i) := by
        rw [hsum_swap, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun j' _ ↦ ?_
        have h1 := mul_le_mul_of_nonneg_right
          (by linarith [hw₀_half j'] : (1 / 2 : ℝ) ≤ 1 - ∑ i, w₀ i j') ((hqSeq_dom k).1 j')
        linarith
      have hdk := hM_dual k; rw [galeDualFun_def] at hdk
      have hj_le := Finset.single_le_sum (fun j' _ ↦ (hqSeq_dom k).1 j') (Finset.mem_univ j)
      exact le_trans (by linarith) (le_max_right 0 _)
    obtain ⟨qStar, _, φ, hφ_mono, hqStar_lim⟩ :=
      (isCompact_univ_pi fun _ : M ↦ isCompact_Icc).tendsto_subseq hqSeq_box
    have hqStar_dom : qStar ∈ FM.galeDualDomain :=
      mem_galeDualDomain_of_tendsto (fun k ↦ hqSeq_dom (φ k))
        (fun k j ↦ (hqSeq_box (φ k) j trivial).2) (fun k ↦ hM_dual (φ k)) hqStar_lim
    have hqStar_opt : FM.galeDualFun qStar ≤ sInf S_dual := by
      let S_i : A → Set ℝ := fun i ↦
        (galeObj (FM.u i) qStar (FM.b i)) '' {z ∈ nonnegOrthant M | 0 < FM.u i z}
      have hsum_le : ∑ i : A, sSup (S_i i) ≤ sInf S_dual - ∑ j, qStar j := by
        refine sum_csSup_le Finset.univ S_i (sInf S_dual - ∑ j, qStar j)
          (fun i _ ↦ ⟨galeObj (FM.u i) qStar (FM.b i) (w₀ i),
            w₀ i, ⟨hw₀_nn i, hw₀_pos i⟩, rfl⟩) ?_
        intro f hf
        choose y hy_prop hy_eq using (fun i ↦ hf i (Finset.mem_univ i) :
          ∀ i, ∃ y_i, (y_i ∈ nonnegOrthant M ∧ 0 < FM.u i y_i) ∧
            galeObj (FM.u i) qStar (FM.b i) y_i = f i)
        have hle_k : ∀ k, ∑ i, galeObj (FM.u i) (qSeq (φ k)) (FM.b i) (y i) +
            ∑ j, qSeq (φ k) j ≤ FM.galeDualFun (qSeq (φ k)) := fun k ↦ by
          rw [galeDualFun_def]
          have hi_le : ∀ i, galeObj (FM.u i) (qSeq (φ k)) (FM.b i) (y i) ≤
              galeDualTerm (FM.u i) (qSeq (φ k)) (FM.b i) := fun i ↦ by
            rw [galeDualTerm_def]
            exact le_csSup
              (bddAbove_galeObj_of_mem_galePriceDomain ((hqSeq_dom (φ k)).2 i) (FM.b_pos i))
              ⟨y i, hy_prop i, rfl⟩
          linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hi_le i]
        have hcont : Continuous fun q : M → ℝ ↦
            ∑ i, galeObj (FM.u i) q (FM.b i) (y i) + ∑ j, q j := by
          simp only [galeObj_def, dotProduct]; fun_prop
        have htend_lhs : Tendsto (fun k ↦
            ∑ i, galeObj (FM.u i) (qSeq (φ k)) (FM.b i) (y i) + ∑ j, qSeq (φ k) j)
            atTop (𝓝 (∑ i, f i + ∑ j, qStar j)) := by
          have heq : ∑ i, galeObj (FM.u i) qStar (FM.b i) (y i) + ∑ j, qStar j =
              ∑ i, f i + ∑ j, qStar j :=
            congrArg (· + ∑ j, qStar j) (Finset.sum_congr rfl fun i _ ↦ hy_eq i)
          rw [← heq]; exact (hcont.tendsto qStar).comp hqStar_lim
        have htend_rhs : Tendsto (fun k ↦ FM.galeDualFun (qSeq (φ k)))
            atTop (𝓝 (sInf S_dual)) := by
          rw [show (fun k ↦ FM.galeDualFun (qSeq (φ k))) = fun k ↦ r (φ k) from
            funext fun k ↦ hqSeq_eq (φ k)]
          exact hr_lim.comp hφ_mono.tendsto_atTop
        linarith [le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall hle_k)]
      rw [galeDualFun_def]; simp_rw [fun i ↦ galeDualTerm_def (FM.u i) qStar (FM.b i)]; linarith
    exact ⟨qStar, isGalePrice_iff.mpr
      ⟨hqStar_dom, fun q' hq' ↦ le_trans hqStar_opt (csInf_le hS_bdd ⟨q', hq', rfl⟩)⟩⟩
  · rw [not_nonempty_iff] at hA
    refine ⟨0, isGalePrice_iff.mpr
      ⟨mem_galeDualDomain_iff.mpr ⟨zero_mem_nonnegOrthant M, fun i ↦ isEmptyElim i⟩,
        fun q' hq' ↦ ?_⟩⟩
    simpa [galeDualFun_def] using Finset.sum_nonneg fun j _ ↦ hq'.1 j

private lemma exists_isGalePrice_le_of_isGalePrice_of_mem_galeDemandSet
    {FM : FisherMarket A M} (hgs : ∀ i, IsGaleSubstitutes (FM.u i))
    {x : A → M → ℝ} {p qStar : M → ℝ}
    (hce : FM.IsCompetitiveEquilibrium x p)
    (hp_dom : ∀ i, p ∈ galePriceDomain (FM.u i))
    (hy_bar : ∀ i, ∃ yBar ∈ galeDemandSet (FM.u i) p (FM.b i), yBar ≤ x i)
    (hqStar : FM.IsGalePrice qStar) :
    ∃ q, FM.IsGalePrice q ∧ q ≤ p := by
  let qBar : M → ℝ := fun j ↦ min (qStar j) (p j)
  have hqBar_le_p : qBar ≤ p := fun j ↦ min_le_right (qStar j) (p j)
  let qSeq : ℕ → M → ℝ := fun k j ↦
    if qStar j = 0 ∧ 0 < p j then p j / ((k : ℝ) + 1) else qBar j
  have hqSeq_nn : ∀ k, qSeq k ∈ nonnegOrthant M := fun k j ↦ by
    dsimp only [qSeq]; split_ifs with h
    · exact div_nonneg h.2.le (by positivity)
    · exact le_min (hqStar.1.1 j) (hce.1 j)
  have hqSeq_le_p : ∀ k, qSeq k ≤ p := fun k j ↦ by
    dsimp only [qSeq]; split_ifs with h
    · exact div_le_self h.2.le (by linarith)
    · exact hqBar_le_p j
  have hqSeq_zero : ∀ k j, qSeq k j = 0 → p j = 0 := fun k j hkj ↦ by
    dsimp only [qSeq] at hkj; split_ifs at hkj with h
    · exact absurd hkj (div_pos h.2 (by positivity)).ne'
    · rcases min_eq_iff.mp hkj with ⟨hq0, _⟩ | ⟨hp0, _⟩
      · by_contra hp_ne; exact h ⟨hq0, lt_of_le_of_ne (hce.1 j) (Ne.symm hp_ne)⟩
      · exact hp0
  have hqSeq_dom : ∀ k, qSeq k ∈ FM.galeDualDomain := fun k ↦
    mem_galeDualDomain_iff.mpr ⟨hqSeq_nn k, fun i ↦
      mem_galePriceDomain_of_le_of_zero_eq (hqSeq_nn k) (hp_dom i) (hqSeq_le_p k) (hqSeq_zero k)⟩
  have hdual_bdd : ∀ k, FM.galeDualFun (qSeq k) ≤ FM.galeDualFun qStar + ∑ j, p j := fun k ↦ by
    obtain ⟨y, hy_mem, hy_sum⟩ := exists_galeDemandSet_sum_le_one_of_eq_of_mem
      hgs hp_dom hy_bar hce.2.2.1 (hqSeq_dom k) (hqSeq_le_p k)
    have hsub := subgrad_galeDualFun_of_mem_galeDemandSet (hqSeq_dom k) hy_mem qStar hqStar.1
    have hterm : ∀ j, -p j ≤ (1 - ∑ i, y i j) * (qStar j - qSeq k j) := fun j ↦ by
      dsimp only [qSeq]; split_ifs with h
      · have hy_nn : 0 ≤ ∑ i, y i j := Finset.sum_nonneg fun i _ ↦ (hy_mem i).1 j
        have hdiv_le : p j / ((k : ℝ) + 1) ≤ p j := div_le_self h.2.le (by linarith)
        have hdiv_pos : 0 < p j / ((k : ℝ) + 1) := div_pos h.2 (by positivity)
        have hmul := mul_le_mul_of_nonneg_right (by linarith : 1 - ∑ i, y i j ≤ 1) hdiv_pos.le
        rw [h.1, zero_sub, mul_neg]; linarith
      · rcases le_total (p j) (qStar j) with hpq | hqp
        · have hqbar_eq : qBar j = p j := min_eq_right hpq
          have h1 : 0 ≤ (1 - ∑ i, y i j) * (qStar j - p j) :=
            mul_nonneg (sub_nonneg.mpr (hy_sum j (by simp [qSeq, h, hqbar_eq])))
              (sub_nonneg.mpr hpq)
          rw [hqbar_eq]; linarith [hce.1 j]
        · have hqbar_eq : qBar j = qStar j := min_eq_left hqp
          rw [hqbar_eq, sub_self, mul_zero]; linarith [hce.1 j]
    have hdot_ge : -(∑ j, p j) ≤ (fun j ↦ 1 - ∑ i, y i j) ⬝ᵥ (qStar - qSeq k) := by
      simp only [dotProduct, Pi.sub_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j _ ↦ hterm j
    linarith
  have hlim : Tendsto qSeq atTop (𝓝 qBar) := by
    rw [tendsto_pi_nhds]; intro j; dsimp only [qSeq]; split_ifs with h
    · rw [show qBar j = 0 by simp [qBar, h.1, h.2.le]]
      exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    · exact tendsto_const_nhds
  have hqBar_dom : qBar ∈ FM.galeDualDomain :=
    mem_galeDualDomain_of_tendsto hqSeq_dom hqSeq_le_p hdual_bdd hlim
  obtain ⟨yBar, hyBar_mem, hyBar_sum⟩ := exists_galeDemandSet_sum_le_one_of_eq_of_mem
    hgs hp_dom hy_bar hce.2.2.1 hqBar_dom hqBar_le_p
  have hsub := subgrad_galeDualFun_of_mem_galeDemandSet hqBar_dom hyBar_mem qStar hqStar.1
  have hdot_nn : 0 ≤ (fun j ↦ 1 - ∑ i, yBar i j) ⬝ᵥ (qStar - qBar) :=
    Finset.sum_nonneg fun j _ ↦ by
      dsimp only [Pi.sub_apply]
      rcases le_total (p j) (qStar j) with hpq | hqp
      · have hqbar_eq : qBar j = p j := min_eq_right hpq
        rw [hqbar_eq]
        exact mul_nonneg (sub_nonneg.mpr (hyBar_sum j hqbar_eq)) (sub_nonneg.mpr hpq)
      · dsimp only [qBar]; rw [min_eq_left hqp, sub_self, mul_zero]
  exact ⟨qBar, isGalePrice_iff.mpr
    ⟨hqBar_dom, fun q' hq' ↦ le_trans (by linarith) (hqStar.2 q' hq')⟩, hqBar_le_p⟩

/-- Given Gale-substitutes utilities, a competitive equilibrium `(x, p)` with
`p ∈ galeDualDomain`, and Gale demand bundles at `p` bounded above by `x`, there exists a Gale
price `q ≤ p`. -/
theorem exists_isGalePrice_le_of_mem_galeDemandSet
    {FM : FisherMarket A M} (hgs : ∀ i, IsGaleSubstitutes (FM.u i))
    {x : A → M → ℝ} {p : M → ℝ}
    (hce : FM.IsCompetitiveEquilibrium x p)
    (hp_dom : ∀ i, p ∈ galePriceDomain (FM.u i))
    (hy_bar : ∀ i, ∃ yBar ∈ galeDemandSet (FM.u i) p (FM.b i), yBar ≤ x i) :
    ∃ q, FM.IsGalePrice q ∧ q ≤ p := by
  obtain ⟨qStar, hqStar⟩ :=
    exists_isGalePrice_of_mem_galeDualDomain (mem_galeDualDomain_iff.mpr ⟨hce.1, hp_dom⟩)
  exact exists_isGalePrice_le_of_isGalePrice_of_mem_galeDemandSet hgs hce hp_dom hy_bar hqStar

/-- For any competitive equilibrium `(x, p)` of a Fisher market with $\Sigma$-Gale-substitutes
utilities, there exists a Gale price `q` satisfying `q ≤ p`. -/
theorem exists_isGalePrice_le_of_isCompetitiveEquilibrium
    {FM : FisherMarket A M} (hgs : ∀ i, IsSigmaGaleSubstitutes (FM.u i))
    {x : A → M → ℝ} {p : M → ℝ} (hce : FM.IsCompetitiveEquilibrium x p) :
    ∃ q, FM.IsGalePrice q ∧ q ≤ p := by
  have hdom : ∀ i, p ∈ galePriceDomain (FM.u i) ∧
      ∃ yBar ∈ galeDemandSet (FM.u i) p (FM.b i), yBar ≤ x i :=
    fun i ↦ exists_mem_galeDemandSet_le_of_mem_demandSet (hgs i) hce.1 (FM.b_pos i) (hce.2.1 i)
  exact exists_isGalePrice_le_of_mem_galeDemandSet
    (fun i ↦ (hgs i).1) hce (fun i ↦ (hdom i).1) (fun i ↦ (hdom i).2)

/-- Whenever there exists a Gale price `q ≤ p` for a competitive equilibrium `(x, p)`, every
maximum Nash welfare allocation `y` guarantees every agent at least half of their equilibrium
utility. -/
theorem utility_ge_half_ce_of_exists_isGalePrice_le
    {FM : FisherMarket A M} {x y : A → M → ℝ} {p : M → ℝ}
    (hce : FM.IsCompetitiveEquilibrium x p) (hy : FM.IsMaxNashWelfare y)
    (hq : ∃ q, FM.IsGalePrice q ∧ q ≤ p) :
    ∀ i, (1 / 2 : ℝ) * FM.u i (x i) ≤ FM.u i (y i) := by
  obtain ⟨q, hq_gale, hqp⟩ := hq
  obtain ⟨_, hy_dem, _⟩ := mem_galeDemandSet_of_isMaxNashWelfare_of_isGalePrice hy hq_gale
  intro i
  have hle := utility_ge_half_of_mem_galeDemandSet_of_mem_demandSet
    (FM.b_pos i) hce.1 (hq_gale.1.2 i) hqp (hy_dem i) (hce.2.1 i)
  linarith

/-- In any Fisher market with $\Sigma$-Gale-substitutes utilities, every maximum Nash welfare
allocation `y` provides every agent at least half of their utility in any competitive equilibrium
`(x, p)`. -/
theorem utility_ge_half_ce_of_isSigmaGaleSubstitutes
    {FM : FisherMarket A M} (hgs : ∀ i, IsSigmaGaleSubstitutes (FM.u i))
    {x y : A → M → ℝ} {p : M → ℝ}
    (hce : FM.IsCompetitiveEquilibrium x p) (hy : FM.IsMaxNashWelfare y) :
    ∀ i, (1 / 2 : ℝ) * FM.u i (x i) ≤ FM.u i (y i) := by
  have hdom : ∀ i, p ∈ galePriceDomain (FM.u i) ∧
      ∃ yBar ∈ galeDemandSet (FM.u i) p (FM.b i), yBar ≤ x i :=
    fun i ↦ exists_mem_galeDemandSet_le_of_mem_demandSet (hgs i) hce.1 (FM.b_pos i) (hce.2.1 i)
  obtain ⟨qStar, _, _, hqStar, _⟩ := exists_isGalePrice_and_egLogObj_eq hy
  have hq := exists_isGalePrice_le_of_isGalePrice_of_mem_galeDemandSet
    (fun i ↦ (hgs i).1) hce (fun i ↦ (hdom i).1) (fun i ↦ (hdom i).2) hqStar
  exact utility_ge_half_ce_of_exists_isGalePrice_le hce hy hq

end AggregateBoundsAndMainResult

end Papers.arxiv_2402_09994
