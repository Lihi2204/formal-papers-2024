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

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Eisenberg--Gale Strong Duality and Approximate Competitive Equilibrium (`arxiv-2402.09994`)

Existence of maximum Nash welfare allocations, convexity and subgradient characterization of the
Eisenberg--Gale dual objective `galeDualFun`, strong duality and Gale price attainment via
Slater's condition, and the 2-demand-approximate competitive equilibrium and 2-envy-freeness
guarantees for maximum Nash welfare allocations.

## Main declarations

- **Maximum Nash welfare existence**: `exists_isMaxNashWelfare`.
- **Eisenberg--Gale dual convexity, subgradients, and strong duality**: `convexOn_galeDualFun`,
  `subgrad_galeDualFun_of_mem_galeDemandSet`, `egLogObj_le_galeDualFun`,
  `exists_isGalePrice_and_egLogObj_eq`, `mem_galeDemandSet_of_isMaxNashWelfare_of_isGalePrice`.
- **Approximate competitive equilibrium**: `isApproxCompetitiveEquilibrium_two_of_isMaxNashWelfare`,
  `isBetaEnvyFree_two_of_isMaxNashWelfare`, `exists_galePrice_isApproxCompetitiveEquilibrium`.

## Source correspondence

- `setting.tex`: Section 2.3 (`\label{sec:prelim}`,
  lines 169--197: `exists_isMaxNashWelfare`, `egLogObj_le_galeDualFun`); Section 4
  (`\label{sec:nash_welfare_approximates_equilibrium}`, Theorem `\label{thm:1}`, lines 301--313:
  `isApproxCompetitiveEquilibrium_two_of_isMaxNashWelfare`,
  `isBetaEnvyFree_two_of_isMaxNashWelfare`, `exists_galePrice_isApproxCompetitiveEquilibrium`).
- `result_gale_substitutes.tex`, Appendix B, Lemma `\label{fact::subgrad-NSW}` (lines 44--52):
  `convexOn_galeDualFun`, `subgrad_galeDualFun_of_mem_galeDemandSet`,
  `exists_isGalePrice_and_egLogObj_eq`, `mem_galeDemandSet_of_isMaxNashWelfare_of_isGalePrice`.

## Formalization notes

- None.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2402_09994

section GaleDualAndStrongDuality

variable {A M : Type*} [Fintype A] [Fintype M]

/-- Every Fisher market admits a feasible allocation maximizing weighted Nash welfare. -/
theorem exists_isMaxNashWelfare (FM : FisherMarket A M) :
    ∃ y, FM.IsMaxNashWelfare y := by
  by_cases hA : Nonempty A
  · let K : Set (A → M → ℝ) := {y | IsFeasibleAllocation y}
    let box : Set (A → M → ℝ) :=
      Set.pi Set.univ fun _ : A ↦ Set.pi Set.univ fun _ : M ↦ Set.Icc (0 : ℝ) 1
    have hK_sub : K ⊆ box := by
      intro y hy i _ j _
      refine ⟨hy.1 i j, ?_⟩
      have hj : y i j ≤ ∑ i', y i' j :=
        Finset.single_le_sum (fun i' _ ↦ hy.1 i' j) (Finset.mem_univ i)
      exact le_trans hj (hy.2 j)
    have hK_eq : K =
        (⋂ i : A, ⋂ j : M, (fun y : A → M → ℝ ↦ y i j) ⁻¹' Set.Ici 0) ∩
        (⋂ j : M, (fun y : A → M → ℝ ↦ ∑ i : A, y i j) ⁻¹' Set.Iic 1) := by
      ext y
      simp only [K, Set.mem_ofPred_eq, isFeasibleAllocation_iff, mem_nonnegOrthant_iff,
        Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
    have hK_closed : IsClosed K := by
      rw [hK_eq]
      refine IsClosed.inter
        (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_Ici.preimage (by fun_prop))
        (isClosed_iInter fun j ↦ isClosed_Iic.preimage (by fun_prop))
    have hbox_compact : IsCompact box :=
      isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hK_compact : IsCompact K := hbox_compact.of_isClosed_subset hK_closed hK_sub
    have hnw_cont : ContinuousOn FM.nashWelfare K := by
      have hprod : ContinuousOn (fun y : A → M → ℝ ↦ ∏ i : A, FM.u i (y i) ^ FM.b i) K := by
        refine continuousOn_finsetProd Finset.univ fun i _ ↦ ?_
        have hui : ContinuousOn (fun y : A → M → ℝ ↦ FM.u i (y i)) K :=
          (FM.u_util i).continuousOn.comp (continuous_apply i).continuousOn fun y hy ↦ hy.1 i
        exact hui.rpow_const fun _ _ ↦ Or.inr (FM.b_pos i).le
      have hexp_nn : 0 ≤ 1 / ∑ i : A, FM.b i :=
        div_nonneg zero_le_one (Finset.sum_nonneg fun i _ ↦ (FM.b_pos i).le)
      have hnw_eq : FM.nashWelfare =
          fun y ↦ (∏ i : A, FM.u i (y i) ^ FM.b i) ^ (1 / ∑ i : A, FM.b i) := by
        ext y; exact nashWelfare_def FM y
      rw [hnw_eq]
      exact hprod.rpow_const fun _ _ ↦ Or.inr hexp_nn
    obtain ⟨x₀, hx₀, _⟩ := exists_feasibleAllocation_pos FM
    obtain ⟨y, hy_mem, hy_max⟩ := hK_compact.exists_isMaxOn ⟨x₀, hx₀⟩ hnw_cont
    exact ⟨y, hy_mem, fun z hz ↦ isMaxOn_iff.mp hy_max z hz⟩
  · rw [not_nonempty_iff] at hA
    exact ⟨fun i ↦ isEmptyElim i,
      ⟨fun i ↦ isEmptyElim i, fun _ ↦ by simp⟩,
      fun _ _ ↦ by simp [nashWelfare_def]⟩

private lemma convex_galeDualDomain (FM : FisherMarket A M) :
    Convex ℝ FM.galeDualDomain := by
  intro q₁ hq₁ q₂ hq₂ a c ha hc hac
  exact mem_galeDualDomain_iff.mpr
    ⟨convex_nonnegOrthant M hq₁.1 hq₂.1 ha hc hac,
      fun i ↦ convex_galePriceDomain (hq₁.2 i) (hq₂.2 i) ha hc hac⟩

private lemma convexOn_sum {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) (t : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ t, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s fun x ↦ ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction with
  | empty => simpa using convexOn_const (0 : ℝ) hs
  | insert i t hi ih =>
    have h1 := hf i (Finset.mem_insert_self i t)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hadd : ConvexOn ℝ s fun x ↦ f i x + ∑ j ∈ t, f j x := h1.add h2
    simpa only [Finset.sum_insert hi] using hadd

/-- The Eisenberg--Gale dual objective `galeDualFun FM` is convex on `galeDualDomain FM`. -/
theorem convexOn_galeDualFun (FM : FisherMarket A M) :
    ConvexOn ℝ FM.galeDualDomain FM.galeDualFun := by
  have hdom : Convex ℝ FM.galeDualDomain := convex_galeDualDomain FM
  have hterm : ∀ i ∈ (Finset.univ : Finset A),
      ConvexOn ℝ FM.galeDualDomain fun q ↦ galeDualTerm (FM.u i) q (FM.b i) := by
    intro i _
    refine ⟨hdom, fun q₁ hq₁ q₂ hq₂ a c ha hc hac ↦ ?_⟩
    set q : M → ℝ := a • q₁ + c • q₂
    set S : Set ℝ := (galeObj (FM.u i) q (FM.b i)) '' {y ∈ nonnegOrthant M | 0 < FM.u i y}
    obtain ⟨x₀, hx₀_nn, hx₀_pos⟩ := (FM.u_util i).exists_pos
    have hS_ne : S.Nonempty := ⟨galeObj (FM.u i) q (FM.b i) x₀, x₀, ⟨hx₀_nn, hx₀_pos⟩, rfl⟩
    have hbdd₁ := bddAbove_galeObj_of_mem_galePriceDomain (hq₁.2 i) (FM.b_pos i)
    have hbdd₂ := bddAbove_galeObj_of_mem_galePriceDomain (hq₂.2 i) (FM.b_pos i)
    change galeDualTerm (FM.u i) q (FM.b i) ≤
      a • galeDualTerm (FM.u i) q₁ (FM.b i) + c • galeDualTerm (FM.u i) q₂ (FM.b i)
    rw [galeDualTerm_def]
    refine csSup_le hS_ne ?_
    rintro r ⟨y, ⟨hy_nn, hy_pos⟩, rfl⟩
    have h1 : galeObj (FM.u i) q₁ (FM.b i) y ≤ galeDualTerm (FM.u i) q₁ (FM.b i) := by
      rw [galeDualTerm_def]
      exact le_csSup hbdd₁ ⟨y, ⟨hy_nn, hy_pos⟩, rfl⟩
    have h2 : galeObj (FM.u i) q₂ (FM.b i) y ≤ galeDualTerm (FM.u i) q₂ (FM.b i) := by
      rw [galeDualTerm_def]
      exact le_csSup hbdd₂ ⟨y, ⟨hy_nn, hy_pos⟩, rfl⟩
    have hid : galeObj (FM.u i) q (FM.b i) y =
        a * galeObj (FM.u i) q₁ (FM.b i) y + c * galeObj (FM.u i) q₂ (FM.b i) y := by
      simp only [q, galeObj_def, add_dotProduct, smul_dotProduct, smul_eq_mul]
      calc FM.b i * Real.log (FM.u i y) - (a * (q₁ ⬝ᵥ y) + c * (q₂ ⬝ᵥ y))
          = (a + c) * (FM.b i * Real.log (FM.u i y)) -
              (a * (q₁ ⬝ᵥ y) + c * (q₂ ⬝ᵥ y)) := by rw [hac, one_mul]
        _ = a * (FM.b i * Real.log (FM.u i y) - q₁ ⬝ᵥ y) +
              c * (FM.b i * Real.log (FM.u i y) - q₂ ⬝ᵥ y) := by ring
    simp only [smul_eq_mul]
    rw [hid]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hc)
  have hsum : ConvexOn ℝ FM.galeDualDomain
      fun q ↦ ∑ i : A, galeDualTerm (FM.u i) q (FM.b i) :=
    convexOn_sum hdom Finset.univ (fun i q ↦ galeDualTerm (FM.u i) q (FM.b i)) hterm
  have hlin : ConvexOn ℝ FM.galeDualDomain fun q : M → ℝ ↦ ∑ j, q j :=
    ⟨hdom, fun q₁ _ q₂ _ a c _ _ _ ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      exact le_rfl⟩
  have heq : FM.galeDualFun =
      (fun q ↦ ∑ i : A, galeDualTerm (FM.u i) q (FM.b i)) + (fun q : M → ℝ ↦ ∑ j, q j) := by
    ext q
    exact galeDualFun_def FM q
  rw [heq]
  exact hsum.add hlin

/-- Given `q ∈ galeDualDomain FM` and Gale demand bundles `y i ∈ galeDemandSet (FM.u i) q (FM.b i)`,
the excess supply vector `j ↦ 1 - ∑ i, y i j` is a subgradient of `galeDualFun FM` at `q`. -/
theorem subgrad_galeDualFun_of_mem_galeDemandSet {FM : FisherMarket A M}
    {q : M → ℝ} {y : A → M → ℝ} (_hq : q ∈ FM.galeDualDomain)
    (hy : ∀ i, y i ∈ galeDemandSet (FM.u i) q (FM.b i)) :
    ∀ q' ∈ FM.galeDualDomain,
      FM.galeDualFun q + (fun j ↦ 1 - ∑ i, y i j) ⬝ᵥ (q' - q) ≤ FM.galeDualFun q' := by
  intro q' hq'
  have hterm : ∀ i, galeDualTerm (FM.u i) q (FM.b i) - (q' - q) ⬝ᵥ y i ≤
      galeDualTerm (FM.u i) q' (FM.b i) := by
    intro i
    rw [← galeObj_eq_of_mem_galeDemandSet (hy i)]
    have hbdd' := bddAbove_galeObj_of_mem_galePriceDomain (hq'.2 i) (FM.b_pos i)
    have hle' : galeObj (FM.u i) q' (FM.b i) (y i) ≤ galeDualTerm (FM.u i) q' (FM.b i) := by
      rw [galeDualTerm_def]
      exact le_csSup hbdd' ⟨y i, ⟨(hy i).1, (hy i).2.1⟩, rfl⟩
    have hid : galeObj (FM.u i) q (FM.b i) (y i) - (q' - q) ⬝ᵥ y i =
        galeObj (FM.u i) q' (FM.b i) (y i) := by
      simp only [galeObj_def, sub_dotProduct]
      ring
    rwa [hid]
  have hsum_i : ∑ i, galeDualTerm (FM.u i) q (FM.b i) - ∑ i, (q' - q) ⬝ᵥ y i ≤
      ∑ i, galeDualTerm (FM.u i) q' (FM.b i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hterm i
  have hsum_swap : ∑ j : M, ∑ i : A, y i j * (q' j - q j) = ∑ i : A, (q' - q) ⬝ᵥ y i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.sub_apply, mul_comm]
  have hdot_eq : (fun j ↦ 1 - ∑ i, y i j) ⬝ᵥ (q' - q) =
      (∑ j, q' j - ∑ j, q j) - ∑ i, (q' - q) ⬝ᵥ y i := by
    simp only [dotProduct, Pi.sub_apply, sub_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_mul,
      hsum_swap]
  rw [galeDualFun_def, galeDualFun_def, hdot_eq]
  linarith

/-- Weak duality between the Eisenberg--Gale primal objective and the Gale dual objective. -/
theorem egLogObj_le_galeDualFun {FM : FisherMarket A M} {y : A → M → ℝ} {q : M → ℝ}
    (hy_feas : IsFeasibleAllocation y) (hy_pos : ∀ i, 0 < FM.u i (y i))
    (hq : q ∈ FM.galeDualDomain) :
    FM.egLogObj y ≤ FM.galeDualFun q := by
  have hterm : ∀ i, FM.b i * Real.log (FM.u i (y i)) - q ⬝ᵥ y i ≤
      galeDualTerm (FM.u i) q (FM.b i) := by
    intro i
    have hbdd := bddAbove_galeObj_of_mem_galePriceDomain (hq.2 i) (FM.b_pos i)
    rw [galeDualTerm_def]
    exact le_csSup hbdd ⟨y i, ⟨hy_feas.1 i, hy_pos i⟩, rfl⟩
  have hsum_i : FM.egLogObj y - ∑ i, q ⬝ᵥ y i ≤ ∑ i, galeDualTerm (FM.u i) q (FM.b i) := by
    rw [egLogObj_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hterm i
  have hsum_dot : ∑ i, q ⬝ᵥ y i ≤ ∑ j, q j := by
    simp only [dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (hq.1 j) (hy_feas.2 j)
  rw [galeDualFun_def]
  linarith

private lemma add_mul_csSup_le {S₁ S₂ : Set ℝ} {a c M₀ : ℝ}
    (h1_ne : S₁.Nonempty) (_h1_bdd : BddAbove S₁)
    (h2_ne : S₂.Nonempty) (_h2_bdd : BddAbove S₂)
    (ha : 0 < a) (hc : 0 < c)
    (h : ∀ x ∈ S₁, ∀ y ∈ S₂, a * x + c * y ≤ M₀) :
    a * sSup S₁ + c * sSup S₂ ≤ M₀ := by
  have h1 : ∀ y ∈ S₂, a * sSup S₁ + c * y ≤ M₀ := by
    intro y hy
    have hs1 : sSup S₁ ≤ (M₀ - c * y) / a :=
      csSup_le h1_ne fun x hx ↦ (le_div_iff₀ ha).mpr (by linarith [h x hx y hy])
    have hmul := (mul_le_mul_iff_right₀ ha).mpr hs1
    rw [mul_div_cancel₀ (M₀ - c * y) ha.ne'] at hmul
    linarith
  have hs2 : sSup S₂ ≤ (M₀ - a * sSup S₁) / c :=
    csSup_le h2_ne fun y hy ↦ (le_div_iff₀ hc).mpr (by linarith [h1 y hy])
  have hmul := (mul_le_mul_iff_right₀ hc).mpr hs2
  rw [mul_div_cancel₀ (M₀ - a * sSup S₁) hc.ne'] at hmul
  linarith

private lemma gale_optimality_of_duality_eq {FM : FisherMarket A M} {y : A → M → ℝ} {q : M → ℝ}
    (hy_feas : IsFeasibleAllocation y) (hy_pos : ∀ i, 0 < FM.u i (y i))
    (hq_dom : q ∈ FM.galeDualDomain) (heq : FM.galeDualFun q = FM.egLogObj y) :
    (∀ i, y i ∈ galeDemandSet (FM.u i) q (FM.b i)) ∧ (∀ j, 0 < q j → ∑ i, y i j = 1) := by
  have hterm : ∀ i, galeObj (FM.u i) q (FM.b i) (y i) ≤
      galeDualTerm (FM.u i) q (FM.b i) := fun i ↦ by
    rw [galeDualTerm_def]
    exact le_csSup (bddAbove_galeObj_of_mem_galePriceDomain (hq_dom.2 i) (FM.b_pos i))
      ⟨y i, ⟨hy_feas.1 i, hy_pos i⟩, rfl⟩
  have hj_le : ∀ j, q j * (∑ i, y i j) ≤ q j :=
    fun j ↦ mul_le_of_le_one_right (hq_dom.1 j) (hy_feas.2 j)
  have hsum_dot : ∑ i, q ⬝ᵥ y i = ∑ j, q j * (∑ i, y i j) := by
    simp only [dotProduct]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  have hdiff_zero :
      (∑ i, (galeDualTerm (FM.u i) q (FM.b i) - galeObj (FM.u i) q (FM.b i) (y i))) +
      (∑ j, (q j - q j * (∑ i, y i j))) = 0 := by
    simp only [Finset.sum_sub_distrib]
    have hobj_sum : ∑ i, galeObj (FM.u i) q (FM.b i) (y i) =
        FM.egLogObj y - ∑ i, q ⬝ᵥ y i := by
      simp only [galeObj_def, Finset.sum_sub_distrib, egLogObj_def]
    rw [hobj_sum, hsum_dot, ← heq, galeDualFun_def]
    ring
  have hs1_nn : 0 ≤ ∑ i, (galeDualTerm (FM.u i) q (FM.b i) - galeObj (FM.u i) q (FM.b i) (y i)) :=
    Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hterm i)
  have hs2_nn : 0 ≤ ∑ j, (q j - q j * (∑ i, y i j)) :=
    Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (hj_le j)
  have hs1_zero :
      ∑ i, (galeDualTerm (FM.u i) q (FM.b i) - galeObj (FM.u i) q (FM.b i) (y i)) = 0 := by
    linarith
  have hs2_zero : ∑ j, (q j - q j * (∑ i, y i j)) = 0 := by linarith
  have hi_eq : ∀ i, galeDualTerm (FM.u i) q (FM.b i) = galeObj (FM.u i) q (FM.b i) (y i) := by
    intro i
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ sub_nonneg.mpr (hterm i')).mp
      hs1_zero i (Finset.mem_univ i)
    linarith
  have hj_eq : ∀ j, q j * (∑ i, y i j) = q j := by
    intro j
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ sub_nonneg.mpr (hj_le j')).mp
      hs2_zero j (Finset.mem_univ j)
    linarith
  refine ⟨fun i ↦ mem_galeDemandSet_iff.mpr ⟨hy_feas.1 i, hy_pos i, fun z hz_nn hz_pos ↦ ?_⟩,
    fun j hqj ↦ ?_⟩
  · rw [← hi_eq i, galeDualTerm_def]
    exact le_csSup (bddAbove_galeObj_of_mem_galePriceDomain (hq_dom.2 i) (FM.b_pos i))
      ⟨z, ⟨hz_nn, hz_pos⟩, rfl⟩
  · exact mul_left_cancel₀ hqj.ne' (by simpa using hj_eq j)

private lemma slater_perturbation_subgrad [Nonempty A] (FM : FisherMarket A M) {y : A → M → ℝ}
    (hy_eg : FM.IsEGOptimal y) :
    ∃ q ∈ nonnegOrthant M, ∀ w : A → M → ℝ,
      (∀ i, w i ∈ nonnegOrthant M) → (∀ i, 0 < FM.u i (w i)) →
      (∑ i, galeObj (FM.u i) q (FM.b i) (w i)) + ∑ j, q j ≤ FM.egLogObj y := by
  classical
  rcases hy_eg with ⟨hy_feas, hy_pos, hy_opt⟩
  let E := EuclideanSpace ℝ M
  let e : E ≃L[ℝ] (M → ℝ) := EuclideanSpace.equiv M ℝ
  let Ω : Set E := {r : E | ∀ j : M, |r j| < 1 / 2}
  have hΩ_eq : Ω = ⋂ j : M, (EuclideanSpace.proj j : E → ℝ) ⁻¹' Metric.ball 0 (1 / 2) := by
    ext r
    simp [Ω]
  have hΩ_open : IsOpen Ω := by
    rw [hΩ_eq]
    exact isOpen_iInter_of_finite fun j ↦
      Metric.isOpen_ball.preimage (EuclideanSpace.proj j).continuous
  have hΩ_conv : Convex ℝ Ω := by
    rw [hΩ_eq]
    exact convex_iInter fun j ↦
      (convex_ball (0 : ℝ) (1 / 2)).linear_preimage (EuclideanSpace.projₗ j)
  have h0_mem : (0 : E) ∈ Ω := fun j ↦ by norm_num
  let Feas : (M → ℝ) → Set (A → M → ℝ) :=
    fun v ↦ {z | (∀ i, z i ∈ nonnegOrthant M) ∧ (∀ j, ∑ i, z i j ≤ 1 + v j)}
  let ValSet : (M → ℝ) → Set ℝ :=
    fun v ↦ FM.egLogObj '' {z ∈ Feas v | ∀ i, 0 < FM.u i (z i)}
  let h : E → ℝ := fun r ↦ sSup (ValSet (e r))
  obtain ⟨x₀, hx₀_feas, hx₀_pos⟩ := exists_feasibleAllocation_pos FM
  have hVal_ne : ∀ r ∈ Ω, (ValSet (e r)).Nonempty := by
    intro r hr
    let z₀ : A → M → ℝ := fun i ↦ (1 / 2 : ℝ) • x₀ i
    have hz₀_nn : ∀ i, z₀ i ∈ nonnegOrthant M :=
      fun i ↦ smul_mem_nonnegOrthant (by norm_num) (hx₀_feas.1 i)
    have hz₀_pos : ∀ i, 0 < FM.u i (z₀ i) :=
      fun i ↦ (FM.u_util i).pos_of_pos_smul (hx₀_feas.1 i) (by norm_num) (hx₀_pos i)
    have hz₀_feas : z₀ ∈ Feas (e r) := by
      refine ⟨hz₀_nn, fun j ↦ ?_⟩
      have hrj : -(1 / 2 : ℝ) < (e r) j := (abs_lt.mp (hr j)).1
      have hsum : ∑ i : A, z₀ i j = (1 / 2 : ℝ) * ∑ i : A, x₀ i j := by
        simp only [z₀, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      have hle1 : (1 / 2 : ℝ) * ∑ i : A, x₀ i j ≤ 1 / 2 :=
        mul_le_of_le_one_right (by norm_num) (hx₀_feas.2 j)
      linarith
    exact ⟨FM.egLogObj z₀, z₀, ⟨hz₀_feas, hz₀_pos⟩, rfl⟩
  have hVal_bdd : ∀ r ∈ Ω, BddAbove (ValSet (e r)) := by
    intro r hr
    let w : M → ℝ := fun _ ↦ 3 / 2
    have hw_nn : w ∈ nonnegOrthant M := fun _ ↦ by norm_num
    refine ⟨∑ i, FM.b i * Real.log (FM.u i w), ?_⟩
    rintro val ⟨z, ⟨hz_feas, hz_pos⟩, rfl⟩
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hzw : z i ≤ w := fun j ↦ by
      have hj : z i j ≤ ∑ i', z i' j :=
        Finset.single_le_sum (fun i' _ ↦ hz_feas.1 i' j) (Finset.mem_univ i)
      have hrj : (e r) j < 1 / 2 := (abs_lt.mp (hr j)).2
      have hsum_le := hz_feas.2 j
      dsimp only [w]
      linarith
    have hu_le : FM.u i (z i) ≤ FM.u i w := (FM.u_util i).monotoneOn (hz_feas.1 i) hw_nn hzw
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (hz_pos i) hu_le) (FM.b_pos i).le
  have hh_conc : ConcaveOn ℝ Ω h := by
    refine ⟨hΩ_conv, fun r₁ hr₁ r₂ hr₂ a c ha hc hac ↦ ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hc1 : c = 1 := by linarith
      subst hc1
      simp
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · have ha1 : a = 1 := by linarith
      subst ha1
      simp
    have hr_mem : a • r₁ + c • r₂ ∈ Ω := hΩ_conv hr₁ hr₂ ha hc hac
    simp only [smul_eq_mul]
    refine add_mul_csSup_le (hVal_ne r₁ hr₁) (hVal_bdd r₁ hr₁)
      (hVal_ne r₂ hr₂) (hVal_bdd r₂ hr₂) ha_pos hc_pos fun v₁ hv₁ v₂ hv₂ ↦ ?_
    rcases hv₁ with ⟨z₁, ⟨hz₁_feas, hz₁_pos⟩, rfl⟩
    rcases hv₂ with ⟨z₂, ⟨hz₂_feas, hz₂_pos⟩, rfl⟩
    let z : A → M → ℝ := fun i ↦ a • z₁ i + c • z₂ i
    have hz_nn : ∀ i, z i ∈ nonnegOrthant M :=
      fun i ↦ convex_nonnegOrthant M (hz₁_feas.1 i) (hz₂_feas.1 i) ha hc hac
    have hz_feas : z ∈ Feas (e (a • r₁ + c • r₂)) := by
      refine ⟨hz_nn, fun j ↦ ?_⟩
      have hsum : ∑ i : A, z i j = a * (∑ i : A, z₁ i j) + c * (∑ i : A, z₂ i j) := by
        simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
      have he_map : (e (a • r₁ + c • r₂)) j = a * (e r₁) j + c * (e r₂) j := by
        simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left (hz₁_feas.2 j) ha
      have h2 := mul_le_mul_of_nonneg_left (hz₂_feas.2 j) hc
      linarith
    have hz_pos : ∀ i, 0 < FM.u i (z i) := fun i ↦ by
      have hc_u := (FM.u_util i).concaveOn.2 (hz₁_feas.1 i) (hz₂_feas.1 i) ha hc hac
      simp only [smul_eq_mul] at hc_u
      have hpos : 0 < a * FM.u i (z₁ i) + c * FM.u i (z₂ i) :=
        add_pos (mul_pos ha_pos (hz₁_pos i)) (mul_pos hc_pos (hz₂_pos i))
      exact lt_of_lt_of_le hpos hc_u
    have hlog_le : a * FM.egLogObj z₁ + c * FM.egLogObj z₂ ≤ FM.egLogObj z := by
      simp only [egLogObj_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hc_u := (FM.u_util i).concaveOn.2 (hz₁_feas.1 i) (hz₂_feas.1 i) ha hc hac
      simp only [smul_eq_mul] at hc_u
      have hpos_comb : 0 < a * FM.u i (z₁ i) + c * FM.u i (z₂ i) :=
        add_pos (mul_pos ha_pos (hz₁_pos i)) (mul_pos hc_pos (hz₂_pos i))
      have hc_log := strictConcaveOn_log_Ioi.concaveOn.2
        (Set.mem_Ioi.mpr (hz₁_pos i)) (Set.mem_Ioi.mpr (hz₂_pos i)) ha hc hac
      simp only [smul_eq_mul] at hc_log
      have hlog_u : a * Real.log (FM.u i (z₁ i)) + c * Real.log (FM.u i (z₂ i)) ≤
          Real.log (FM.u i (z i)) :=
        le_trans hc_log (Real.log_le_log hpos_comb hc_u)
      have hmul := mul_le_mul_of_nonneg_left hlog_u (FM.b_pos i).le
      linarith
    exact le_trans hlog_le (le_csSup (hVal_bdd _ hr_mem) ⟨z, ⟨hz_feas, hz_pos⟩, rfl⟩)
  have hh0 : h 0 = FM.egLogObj y := by
    have he0 : e 0 = 0 := map_zero e
    have hFeas0 : ∀ z, z ∈ Feas (e 0) ↔ IsFeasibleAllocation z := fun z ↦ by
      simp [Feas, he0, isFeasibleAllocation_iff]
    refine le_antisymm (csSup_le (hVal_ne 0 h0_mem) ?_)
      (le_csSup (hVal_bdd 0 h0_mem) ⟨y, ⟨(hFeas0 y).mpr hy_feas, hy_pos⟩, rfl⟩)
    rintro val ⟨z, ⟨hz_feas, hz_pos⟩, rfl⟩
    exact hy_opt z ((hFeas0 z).mp hz_feas) hz_pos
  have hneg_conv : ConvexOn ℝ Ω (-h) :=
    ⟨hh_conc.1, fun r₁ hr₁ r₂ hr₂ a c ha hc hac ↦ by
      have hle := hh_conc.2 hr₁ hr₂ ha hc hac
      simp only [Pi.neg_apply, smul_eq_mul] at hle ⊢
      linarith⟩
  obtain ⟨q_E, hq_E⟩ := ConvexOn.exists_forall_add_inner_le hΩ_open hneg_conv h0_mem
  let q : M → ℝ := -(e q_E)
  have hsubgrad : ∀ r ∈ Ω, h r - q ⬝ᵥ (e r) ≤ FM.egLogObj y := by
    intro r hr
    have h1 := hq_E r hr
    simp only [Pi.neg_apply, sub_zero] at h1
    have hinner : inner ℝ r q_E = -(q ⬝ᵥ (e r)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp only [q, dotProduct_neg, neg_neg, dotProduct_comm]
      rfl
    linarith
  have hq_nn : q ∈ nonnegOrthant M := by
    intro j₀
    let r : E := e.symm (Pi.single j₀ (1 / 4 : ℝ))
    have her : e r = Pi.single j₀ (1 / 4 : ℝ) := e.apply_symm_apply _
    have hr_mem : r ∈ Ω := by
      intro j
      have hrj : (e r) j = (Pi.single j₀ (1 / 4 : ℝ) : M → ℝ) j := congrFun her j
      have hrj' : r j = (Pi.single j₀ (1 / 4 : ℝ) : M → ℝ) j := hrj
      rw [hrj']
      by_cases hj : j = j₀ <;> simp [hj]; norm_num
    have hy_feas_r : y ∈ Feas (e r) := by
      refine ⟨hy_feas.1, fun j ↦ ?_⟩
      rw [her]
      have h0j : (0 : ℝ) ≤ (Pi.single j₀ (1 / 4 : ℝ) : M → ℝ) j := by
        by_cases hj : j = j₀ <;> simp [hj]
      linarith [hy_feas.2 j]
    have hy_le_hr : FM.egLogObj y ≤ h r :=
      le_csSup (hVal_bdd r hr_mem) ⟨y, ⟨hy_feas_r, hy_pos⟩, rfl⟩
    have hdot_r : q ⬝ᵥ (e r) = (1 / 4 : ℝ) * q j₀ := by
      rw [her, dotProduct_single, mul_comm]
    have hsub := hsubgrad r hr_mem
    rw [hdot_r] at hsub
    linarith
  obtain ⟨i₀⟩ := ‹Nonempty A›
  let y' : A → M → ℝ := fun i j ↦
    if i = i₀ then y i₀ j + (1 - ∑ i', y i' j) else y i j
  have hy'_nn : ∀ i, y' i ∈ nonnegOrthant M := by
    intro i j
    by_cases hi : i = i₀
    · simp only [y', hi, ↓reduceIte]
      exact add_nonneg (hy_feas.1 i₀ j) (sub_nonneg.mpr (hy_feas.2 j))
    · simp only [y', hi, ↓reduceIte]
      exact hy_feas.1 i j
  have hy'_pos : ∀ i, 0 < FM.u i (y' i) := by
    intro i
    have hle : y i ≤ y' i := fun j ↦ by
      by_cases hi : i = i₀
      · subst hi; simp only [y', ↓reduceIte]; linarith [hy_feas.2 j]
      · simp only [y', hi, ↓reduceIte, le_rfl]
    exact lt_of_lt_of_le (hy_pos i) ((FM.u_util i).monotoneOn (hy_feas.1 i) (hy'_nn i) hle)
  have hy'_log : FM.egLogObj y ≤ FM.egLogObj y' := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle : y i ≤ y' i := fun j ↦ by
      by_cases hi : i = i₀
      · subst hi; simp only [y', ↓reduceIte]; linarith [hy_feas.2 j]
      · simp only [y', hi, ↓reduceIte, le_rfl]
    have hu_le : FM.u i (y i) ≤ FM.u i (y' i) :=
      (FM.u_util i).monotoneOn (hy_feas.1 i) (hy'_nn i) hle
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (hy_pos i) hu_le) (FM.b_pos i).le
  have hy'_sum : ∀ j, ∑ i, y' i j = 1 := by
    intro j
    have hsplit : ∑ i : A, y' i j =
        y' i₀ j + ∑ i ∈ Finset.univ.erase i₀, y' i j :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ y' i j) (Finset.mem_univ i₀)).symm
    have herase : ∑ i ∈ Finset.univ.erase i₀, y' i j =
        ∑ i ∈ Finset.univ.erase i₀, y i j :=
      Finset.sum_congr rfl fun i hi ↦ by simp [y', Finset.ne_of_mem_erase hi]
    have hsplit_y : ∑ i : A, y i j =
        y i₀ j + ∑ i ∈ Finset.univ.erase i₀, y i j :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ y i j) (Finset.mem_univ i₀)).symm
    rw [hsplit, herase]
    simp only [y', ↓reduceIte]
    linarith
  refine ⟨q, hq_nn, fun w hw_nn hw_pos ↦ ?_⟩
  let K_w : ℝ := ∑ j : M, |∑ i : A, w i j - 1|
  have hKw_nn : 0 ≤ K_w := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  let t : ℝ := min (1 / 2) (1 / (4 * (1 + K_w)))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_lt : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let r : E := e.symm (fun j ↦ t * (∑ i : A, w i j - 1))
  have her : e r = fun j ↦ t * (∑ i : A, w i j - 1) := e.apply_symm_apply _
  have hr_mem : r ∈ Ω := by
    intro j
    have hrj : r j = t * (∑ i : A, w i j - 1) := congrFun her j
    rw [hrj, abs_mul, abs_of_pos ht_pos]
    have hj_le : |∑ i : A, w i j - 1| ≤ K_w :=
      Finset.single_le_sum (f := fun j' ↦ |∑ i : A, w i j' - 1|)
        (fun j' _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have ht_le : t ≤ 1 / (4 * (1 + K_w)) := min_le_right _ _
    calc t * |∑ i : A, w i j - 1|
        ≤ (1 / (4 * (1 + K_w))) * K_w :=
          mul_le_mul ht_le hj_le (abs_nonneg _) (by positivity)
      _ ≤ 1 / 4 := by
          rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
          linarith
      _ < 1 / 2 := by norm_num
  let z : A → M → ℝ := fun i ↦ (1 - t) • y' i + t • w i
  have hz_nn : ∀ i, z i ∈ nonnegOrthant M :=
    fun i ↦ convex_nonnegOrthant M (hy'_nn i) (hw_nn i) (sub_nonneg.mpr ht_lt.le) ht_pos.le
      (sub_add_cancel 1 t)
  have hz_feas : z ∈ Feas (e r) := by
    refine ⟨hz_nn, fun j ↦ ?_⟩
    rw [her]
    have hsum : ∑ i : A, z i j =
        (1 - t) * (∑ i : A, y' i j) + t * (∑ i : A, w i j) := by
      simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [hsum, hy'_sum j]
    linarith
  have hz_pos : ∀ i, 0 < FM.u i (z i) := fun i ↦ by
    have hc_u := (FM.u_util i).concaveOn.2 (hy'_nn i) (hw_nn i)
      (sub_nonneg.mpr ht_lt.le) ht_pos.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hc_u
    have hpos : 0 < (1 - t) * FM.u i (y' i) + t * FM.u i (w i) :=
      add_pos (mul_pos (sub_pos.mpr ht_lt) (hy'_pos i)) (mul_pos ht_pos (hw_pos i))
    exact lt_of_lt_of_le hpos hc_u
  have hlog_z : (1 - t) * FM.egLogObj y + t * FM.egLogObj w ≤ FM.egLogObj z := by
    have hlog_y' : (1 - t) * FM.egLogObj y' + t * FM.egLogObj w ≤ FM.egLogObj z := by
      simp only [egLogObj_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hc_u := (FM.u_util i).concaveOn.2 (hy'_nn i) (hw_nn i)
        (sub_nonneg.mpr ht_lt.le) ht_pos.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hc_u
      have hpos : 0 < (1 - t) * FM.u i (y' i) + t * FM.u i (w i) :=
        add_pos (mul_pos (sub_pos.mpr ht_lt) (hy'_pos i)) (mul_pos ht_pos (hw_pos i))
      have hc_log := strictConcaveOn_log_Ioi.concaveOn.2
        (Set.mem_Ioi.mpr (hy'_pos i)) (Set.mem_Ioi.mpr (hw_pos i))
        (sub_nonneg.mpr ht_lt.le) ht_pos.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hc_log
      have hlu := le_trans hc_log (Real.log_le_log hpos hc_u)
      have hmul := mul_le_mul_of_nonneg_left hlu (FM.b_pos i).le
      linarith
    have h1t : (1 - t) * FM.egLogObj y ≤ (1 - t) * FM.egLogObj y' :=
      mul_le_mul_of_nonneg_left hy'_log (sub_nonneg.mpr ht_lt.le)
    linarith
  have hdot_r : q ⬝ᵥ (e r) = t * ((∑ i, q ⬝ᵥ w i) - ∑ j, q j) := by
    rw [her]
    simp only [dotProduct, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      (Finset.sum_congr rfl fun j _ ↦ by ring)
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hz_le_hr : FM.egLogObj z ≤ h r :=
    le_csSup (hVal_bdd r hr_mem) ⟨z, ⟨hz_feas, hz_pos⟩, rfl⟩
  have hsub := hsubgrad r hr_mem
  have ht_ineq :
      t * (FM.egLogObj w - (∑ i, q ⬝ᵥ w i) + ∑ j, q j) ≤ t * FM.egLogObj y := by
    rw [hdot_r] at hsub
    linarith
  have hdiv := (mul_le_mul_iff_right₀ ht_pos).mp ht_ineq
  have hsum_obj : ∑ i, galeObj (FM.u i) q (FM.b i) (w i) =
      FM.egLogObj w - ∑ i, q ⬝ᵥ w i := by
    simp only [galeObj_def, Finset.sum_sub_distrib, egLogObj_def]
  linarith

private lemma exists_dual_le_egLogObj [Nonempty A] (FM : FisherMarket A M) {y : A → M → ℝ}
    (hy_eg : FM.IsEGOptimal y) :
    ∃ q ∈ FM.galeDualDomain, FM.galeDualFun q ≤ FM.egLogObj y := by
  classical
  obtain ⟨q, hq_nn, hbundle⟩ := slater_perturbation_subgrad FM hy_eg
  rcases hy_eg with ⟨hy_feas, hy_pos, _⟩
  have hq_dom : q ∈ FM.galeDualDomain := by
    refine mem_galeDualDomain_iff.mpr ⟨hq_nn, fun i₁ ↦ ?_⟩
    refine mem_galePriceDomain_iff.mpr ⟨hq_nn, FM.b i₁, FM.b_pos i₁,
      FM.egLogObj y - ∑ j, q j -
        ∑ i ∈ Finset.univ.erase i₁, galeObj (FM.u i) q (FM.b i) (y i), ?_⟩
    rintro val ⟨v, ⟨hv_nn, hv_pos⟩, rfl⟩
    let w : A → M → ℝ := fun i ↦ if i = i₁ then v else y i
    have hw_nn : ∀ i, w i ∈ nonnegOrthant M := fun i ↦ by
      by_cases hi : i = i₁
      · subst hi; simp [w, hv_nn]
      · simp [w, hi, hy_feas.1 i]
    have hw_pos : ∀ i, 0 < FM.u i (w i) := fun i ↦ by
      by_cases hi : i = i₁
      · subst hi; simp [w, hv_pos]
      · simp [w, hi, hy_pos i]
    have hb_w := hbundle w hw_nn hw_pos
    have hsplit : ∑ i : A, galeObj (FM.u i) q (FM.b i) (w i) =
        galeObj (FM.u i₁) q (FM.b i₁) v +
        ∑ i ∈ Finset.univ.erase i₁, galeObj (FM.u i) q (FM.b i) (y i) := by
      have h1 := (Finset.add_sum_erase Finset.univ
        (fun i ↦ galeObj (FM.u i) q (FM.b i) (w i)) (Finset.mem_univ i₁)).symm
      have h2 : ∑ i ∈ Finset.univ.erase i₁, galeObj (FM.u i) q (FM.b i) (w i) =
          ∑ i ∈ Finset.univ.erase i₁, galeObj (FM.u i) q (FM.b i) (y i) :=
        Finset.sum_congr rfl fun i hi ↦ by simp [w, Finset.ne_of_mem_erase hi]
      rw [h1, h2]
      simp [w]
    linarith
  refine ⟨q, hq_dom, ?_⟩
  rw [galeDualFun_def]
  by_contra hgt
  push Not at hgt
  set n : ℝ := (Fintype.card A : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  set ε : ℝ := ((∑ i, galeDualTerm (FM.u i) q (FM.b i)) + ∑ j, q j - FM.egLogObj y) / n
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hgt) hn_pos
  have hex_w : ∀ i : A, ∃ w_i ∈ nonnegOrthant M, 0 < FM.u i w_i ∧
      galeDualTerm (FM.u i) q (FM.b i) - ε < galeObj (FM.u i) q (FM.b i) w_i := by
    intro i
    obtain ⟨x_i, hx_i_nn, hx_i_pos⟩ := (FM.u_util i).exists_pos
    have hS_ne :
        ((galeObj (FM.u i) q (FM.b i)) '' {z ∈ nonnegOrthant M | 0 < FM.u i z}).Nonempty :=
      ⟨galeObj (FM.u i) q (FM.b i) x_i, x_i, ⟨hx_i_nn, hx_i_pos⟩, rfl⟩
    obtain ⟨r_i, ⟨w_i, ⟨hw_i_nn, hw_i_pos⟩, rfl⟩, hr_i⟩ :=
      exists_lt_of_lt_csSup hS_ne (sub_lt_self (galeDualTerm (FM.u i) q (FM.b i)) hε_pos)
    exact ⟨w_i, hw_i_nn, hw_i_pos, hr_i⟩
  choose w hw_nn hw_pos hw_lt using hex_w
  have hb_w := hbundle w hw_nn hw_pos
  have hsum_lt : (∑ i, galeDualTerm (FM.u i) q (FM.b i)) - n * ε <
      ∑ i, galeObj (FM.u i) q (FM.b i) (w i) := by
    have h1 : ∑ i : A, (galeDualTerm (FM.u i) q (FM.b i) - ε) <
        ∑ i : A, galeObj (FM.u i) q (FM.b i) (w i) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hw_lt i
    have h2 : ∑ i : A, (galeDualTerm (FM.u i) q (FM.b i) - ε) =
        (∑ i : A, galeDualTerm (FM.u i) q (FM.b i)) - n * ε := by
      simp [Finset.sum_sub_distrib, n]
    linarith
  have hnε : n * ε = (∑ i, galeDualTerm (FM.u i) q (FM.b i)) + ∑ j, q j - FM.egLogObj y := by
    simp only [ε]; exact mul_div_cancel₀ _ hn_pos.ne'
  linarith

/-- Strong duality and Gale price attainment: for a maximum Nash welfare allocation `y`, there
exists a Gale price `q ∈ galeDualDomain FM` achieving `galeDualFun FM q = egLogObj FM y`,
supporting `y i ∈ galeDemandSet (FM.u i) q (FM.b i)` for every agent, and clearing every
positively priced good. -/
theorem exists_isGalePrice_and_egLogObj_eq {FM : FisherMarket A M}
    {y : A → M → ℝ} (hy : FM.IsMaxNashWelfare y) :
    ∃ q ∈ FM.galeDualDomain, FM.galeDualFun q = FM.egLogObj y ∧ FM.IsGalePrice q ∧
      (∀ i, y i ∈ galeDemandSet (FM.u i) q (FM.b i)) ∧ (∀ j, 0 < q j → ∑ i, y i j = 1) := by
  by_cases hA : Nonempty A
  · have hy_eg : FM.IsEGOptimal y := (isMaxNashWelfare_iff_isEGOptimal FM).mp hy
    obtain ⟨q, hq_dom, hq_le⟩ := exists_dual_le_egLogObj FM hy_eg
    have hq_ge : FM.egLogObj y ≤ FM.galeDualFun q :=
      egLogObj_le_galeDualFun hy_eg.1 hy_eg.2.1 hq_dom
    have hq_eq : FM.galeDualFun q = FM.egLogObj y := le_antisymm hq_le hq_ge
    have hq_gale : FM.IsGalePrice q :=
      isGalePrice_iff.mpr ⟨hq_dom, fun q' hq' ↦
        hq_eq.le.trans (egLogObj_le_galeDualFun hy_eg.1 hy_eg.2.1 hq')⟩
    obtain ⟨hy_dem, hclear⟩ := gale_optimality_of_duality_eq hy_eg.1 hy_eg.2.1 hq_dom hq_eq
    exact ⟨q, hq_dom, hq_eq, hq_gale, hy_dem, hclear⟩
  · rw [not_nonempty_iff] at hA
    have h0_dom : (0 : M → ℝ) ∈ FM.galeDualDomain :=
      mem_galeDualDomain_iff.mpr ⟨zero_mem_nonnegOrthant M, fun i ↦ isEmptyElim i⟩
    refine ⟨0, h0_dom, by simp [galeDualFun_def, egLogObj_def],
      isGalePrice_iff.mpr ⟨h0_dom, fun q' hq' ↦ ?_⟩,
      fun i ↦ isEmptyElim i, fun j hj ↦ absurd hj (lt_irrefl 0)⟩
    simp only [galeDualFun_def, Finset.univ_eq_empty, Finset.sum_empty, Pi.zero_apply,
      Finset.sum_const_zero, zero_add]
    exact Finset.sum_nonneg fun j _ ↦ hq'.1 j

/-- Any maximum Nash welfare allocation `y` and any Gale price `q` satisfy strong duality
`galeDualFun FM q = egLogObj FM y`, individual Gale demand optimality
`y i ∈ galeDemandSet (FM.u i) q (FM.b i)`, and market clearing for positively priced goods. -/
theorem mem_galeDemandSet_of_isMaxNashWelfare_of_isGalePrice {FM : FisherMarket A M}
    {y : A → M → ℝ} {q : M → ℝ} (hy : FM.IsMaxNashWelfare y) (hq : FM.IsGalePrice q) :
    FM.galeDualFun q = FM.egLogObj y ∧
      (∀ i, y i ∈ galeDemandSet (FM.u i) q (FM.b i)) ∧ (∀ j, 0 < q j → ∑ i, y i j = 1) := by
  by_cases hA : Nonempty A
  · obtain ⟨q₀, hq₀_dom, hq₀_eq, _, _⟩ := exists_isGalePrice_and_egLogObj_eq hy
    have hy_eg : FM.IsEGOptimal y := (isMaxNashWelfare_iff_isEGOptimal FM).mp hy
    have hq_le : FM.galeDualFun q ≤ FM.egLogObj y := hq₀_eq ▸ hq.2 q₀ hq₀_dom
    have hq_ge : FM.egLogObj y ≤ FM.galeDualFun q :=
      egLogObj_le_galeDualFun hy_eg.1 hy_eg.2.1 hq.1
    have hq_eq : FM.galeDualFun q = FM.egLogObj y := le_antisymm hq_le hq_ge
    exact ⟨hq_eq, gale_optimality_of_duality_eq hy_eg.1 hy_eg.2.1 hq.1 hq_eq⟩
  · rw [not_nonempty_iff] at hA
    have h0_dom : (0 : M → ℝ) ∈ FM.galeDualDomain :=
      mem_galeDualDomain_iff.mpr ⟨zero_mem_nonnegOrthant M, fun i ↦ isEmptyElim i⟩
    have hq_le0 : FM.galeDualFun q ≤ 0 := by
      simpa [galeDualFun_def] using hq.2 0 h0_dom
    have hsum_nn : 0 ≤ ∑ j, q j := Finset.sum_nonneg fun j _ ↦ hq.1.1 j
    have hsum_zero : ∑ j, q j = 0 := by
      have hq_eq_sum : FM.galeDualFun q = ∑ j, q j := by simp [galeDualFun_def]
      linarith
    have hq_zero : ∀ j, q j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hq.1.1 j').mp hsum_zero j (Finset.mem_univ j)
    refine ⟨?_, fun i ↦ isEmptyElim i, fun j hqj ↦ absurd (hq_zero j ▸ hqj) (lt_irrefl 0)⟩
    simp [galeDualFun_def, egLogObj_def, hsum_zero]

end GaleDualAndStrongDuality

section ApproxMarketEquilibrium

variable {A M : Type*} [Fintype A] [Fintype M]

/-- Any maximum Nash welfare allocation `y` together with any Gale price `q` forms a
`2`-demand-approximate competitive equilibrium. -/
theorem isApproxCompetitiveEquilibrium_two_of_isMaxNashWelfare
    {FM : FisherMarket A M} {y : A → M → ℝ} {q : M → ℝ}
    (hy : FM.IsMaxNashWelfare y) (hq : FM.IsGalePrice q) :
    FM.IsApproxCompetitiveEquilibrium 2 y q := by
  obtain ⟨_, hy_dem, hclear⟩ := mem_galeDemandSet_of_isMaxNashWelfare_of_isGalePrice hy hq
  refine isApproxCompetitiveEquilibrium_iff.mpr
    ⟨by norm_num, hq.1.1, fun i ↦ ⟨(hy_dem i).1,
      dotProduct_le_of_mem_galeDemandSet (FM.b_pos i) hq.1.1 (hy_dem i),
      fun z hz_nn hz_b ↦ utility_ge_half_of_mem_galeDemandSet_budget (FM.b_pos i) (hq.1.2 i)
        (fun _ ↦ le_rfl) (hy_dem i) hz_nn hz_b⟩,
      hy.1.2, hclear⟩

/-- Any maximum Nash welfare allocation `y` is `2`-envy-free when all agents have equal budgets. -/
theorem isBetaEnvyFree_two_of_isMaxNashWelfare
    {FM : FisherMarket A M} {y : A → M → ℝ}
    (hy : FM.IsMaxNashWelfare y) (hb : ∀ i k, FM.b i = FM.b k) :
    FM.IsBetaEnvyFree 2 y := by
  obtain ⟨q, _, _, hq, _⟩ := exists_isGalePrice_and_egLogObj_eq hy
  exact approx_envy_free_of_isApproxCompetitiveEquilibrium
    (isApproxCompetitiveEquilibrium_two_of_isMaxNashWelfare hy hq) hb

/-- Every maximum Nash welfare allocation admits a Gale price `q` forming a
`2`-demand-approximate competitive equilibrium. -/
theorem exists_galePrice_isApproxCompetitiveEquilibrium
    {FM : FisherMarket A M} {y : A → M → ℝ} (hy : FM.IsMaxNashWelfare y) :
    ∃ q, FM.IsGalePrice q ∧ FM.IsApproxCompetitiveEquilibrium 2 y q := by
  obtain ⟨q, _, _, hq, _⟩ := exists_isGalePrice_and_egLogObj_eq hy
  exact ⟨q, hq, isApproxCompetitiveEquilibrium_two_of_isMaxNashWelfare hy hq⟩

end ApproxMarketEquilibrium

end Papers.arxiv_2402_09994
