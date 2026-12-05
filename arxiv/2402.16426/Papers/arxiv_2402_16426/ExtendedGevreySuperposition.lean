module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nenad Teofanov, Filip Tomić, Stefan Tutić,
   "Band-limited wavelets beyond Gevrey regularity", arXiv:2402.16426,
   https://arxiv.org/abs/2402.16426. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2402_16426.ExtendedGevrey

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Superposition Closure of Extended Gevrey Classes (Proposition 2.4 `iii)`)

This module formalizes Proposition 2.4 `iii)` of Teofanov, Tomić, and Tutić,
*Band-limited wavelets beyond Gevrey regularity* (`arXiv:2402.16426`):

For every $\tau > 0$ and $\sigma > 1$, the Roumieu class $\mathcal{E}_{\{\tau,\sigma\}}$,
the Beurling class $\mathcal{E}_{(\tau,\sigma)}$, and their intersections
$\mathcal{E}_{\{\sigma\}}$ and $\mathcal{E}_{(\sigma)}$ are closed under superposition $F \circ f$
with entire functions $F : \mathbb{C} \to \mathbb{C}$ (as well as real restrictions
$g : \mathbb{R} \to \mathbb{R}$ of entire functions, and specifically $\sin$, $\cos$, $\exp$,
and $\mathrm{cexp}$).

The proof uses Cauchy's derivative estimate on a compact closed $1$-thickening of $f(K)$, the
multivariate Faà di Bruno formula via `OrderedFinpartition`, an index-partition slice bound over
the deficit $m = n - \max_i p_i$, and the concavity-derived exponent gap
$n^\sigma - \sum_i p_i^\sigma \ge (1 - 2^{1-\sigma}) m n^{\sigma - 1}$ valid for every
$\sigma > 1$.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_16426

open Real Filter Set Finset
open scoped Topology ContDiff

/-! ### 1. Continuous Linear Map Post-Composition -/

section LinearPostComp

variable {d : ℕ} {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {τ σ : ℝ} {f : (Fin d → ℝ) → E₁}

private lemma partialDerivVec_comp_clm (L : E₁ →L[ℝ] E₂) (α : MultiIndex d)
    (hf : ContDiff ℝ ∞ f) (x : Fin d → ℝ) :
    partialDerivVec ℝ α (L ∘ f) x = L (partialDerivVec ℝ α f x) := by
  rw [partialDerivVec_def, partialDerivVec_def,
    L.iteratedFDeriv_comp_left (hf.contDiffAt.of_le (by simp))
      (by simp : (α.degree : ℕ∞ω) ≤ α.degree)]
  rfl

/-- Post-composition by a continuous `ℝ`-linear map preserves $\mathcal{E}_{\{\tau,\sigma\}}$. -/
theorem ExtendedGevreyRoumieu.comp_continuousLinearMap (L : E₁ →L[ℝ] E₂)
    (hf : ExtendedGevreyRoumieu τ σ f) : ExtendedGevreyRoumieu τ σ (L ∘ f) := by
  refine ⟨L.contDiff.comp hf.1, fun K hK ↦ ?_⟩
  obtain ⟨C, hC, h, hh, hbd⟩ := hf.2 K hK
  refine ⟨max ‖L‖ 1 * C, mul_pos (by positivity) hC, h, hh, fun α x hx ↦ ?_⟩
  rw [partialDerivVec_comp_clm L α hf.1 x]
  exact ((L.le_opNorm _).trans (mul_le_mul (le_max_left ‖L‖ 1) (hbd α x hx)
    (norm_nonneg _) (by positivity))).trans_eq (by ring)

/-- Post-composition by a continuous `ℝ`-linear map preserves $\mathcal{E}_{(\tau,\sigma)}$. -/
theorem ExtendedGevreyBeurling.comp_continuousLinearMap (L : E₁ →L[ℝ] E₂)
    (hf : ExtendedGevreyBeurling τ σ f) : ExtendedGevreyBeurling τ σ (L ∘ f) := by
  refine ⟨L.contDiff.comp hf.1, fun K hK h hh ↦ ?_⟩
  obtain ⟨C, hC, hbd⟩ := hf.2 K hK h hh
  refine ⟨max ‖L‖ 1 * C, mul_pos (by positivity) hC, fun α x hx ↦ ?_⟩
  rw [partialDerivVec_comp_clm L α hf.1 x]
  exact ((L.le_opNorm _).trans (mul_le_mul (le_max_left ‖L‖ 1) (hbd α x hx)
    (norm_nonneg _) (by positivity))).trans_eq (by ring)

/-- Post-composition by a continuous `ℝ`-linear map preserves $\mathcal{E}_{\{\sigma\}}$. -/
theorem ExtendedGevreyRoumieuInter.comp_continuousLinearMap (L : E₁ →L[ℝ] E₂)
    (hf : ExtendedGevreyRoumieuInter σ f) : ExtendedGevreyRoumieuInter σ (L ∘ f) :=
  fun τ hτ ↦ (hf τ hτ).comp_continuousLinearMap L

/-- Post-composition by a continuous `ℝ`-linear map preserves $\mathcal{E}_{(\sigma)}$. -/
theorem ExtendedGevreyBeurlingInter.comp_continuousLinearMap (L : E₁ →L[ℝ] E₂)
    (hf : ExtendedGevreyBeurlingInter σ f) : ExtendedGevreyBeurlingInter σ (L ∘ f) :=
  fun τ hτ ↦ (hf τ hτ).comp_continuousLinearMap L

end LinearPostComp

/-! ### 2. Cauchy Estimate and Multivariate Faà di Bruno Bound -/

section CauchyAndFaaDiBruno

private lemma exists_cauchy_bound {d : ℕ} {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {f : (Fin d → ℝ) → ℂ} (hfc : Continuous f) {K : Set (Fin d → ℝ)} (hK : IsCompact K) :
    ∃ M > (0 : ℝ), ∀ (k : ℕ), ∀ x ∈ K, ‖iteratedFDeriv ℝ k F (f x)‖ ≤ M * (k.factorial : ℝ) := by
  let S : Set ℂ := Metric.cthickening 1 (f '' K)
  have hS : IsCompact S := (hK.image hfc).cthickening
  obtain ⟨M₀, hM₀⟩ := (hS.image hF.continuous.norm).bddAbove
  refine ⟨max M₀ 1, by positivity, fun k x hx ↦ ?_⟩
  have hbd : ∀ z ∈ Metric.sphere (f x) 1, ‖F z‖ ≤ max M₀ 1 := fun z hz ↦
    (hM₀ ⟨z, Metric.closedBall_subset_cthickening (Set.mem_image_of_mem f hx) 1
      (Metric.sphere_subset_closedBall hz), rfl⟩).trans (le_max_left _ _)
  have hcauchy : ‖iteratedDeriv k F (f x)‖ ≤ (k.factorial : ℝ) * max M₀ 1 := by
    simpa using Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k zero_lt_one
      hF.diffContOnCl hbd
  have hres : (iteratedFDeriv ℂ k F (f x)).restrictScalars ℝ = iteratedFDeriv ℝ k F (f x) :=
    (hF.contDiff (n := (k : ℕ∞ω))).contDiffAt.restrictScalars_iteratedFDeriv
  rw [← hres, ContinuousMultilinearMap.norm_restrictScalars,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact hcauchy.trans_eq (mul_comm _ _)

private lemma norm_iteratedFDeriv_comp_le_sum {d : ℕ} {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {f : (Fin d → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : Fin d → ℝ) :
    ‖iteratedFDeriv ℝ n (F ∘ f) x‖ ≤ ∑ c : OrderedFinpartition n,
      ‖iteratedFDeriv ℝ c.length F (f x)‖ *
        ∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) f x‖ := by
  have hFr : ContDiff ℝ ∞ F := hF.contDiff.restrict_scalars ℝ
  rw [iteratedFDeriv_comp (hFr.contDiffAt.of_le (by simp)) (hf.contDiffAt.of_le (by simp))
    (by simp : (n : ℕ∞ω) ≤ n)]
  dsimp [FormalMultilinearSeries.taylorComp, FormalMultilinearSeries.compAlongOrderedFinpartition]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦
    c.norm_compAlongOrderedFinpartition_le _ _)

end CauchyAndFaaDiBruno

/-! ### 3. Combinatorics of `OrderedFinpartition` and Exponent Slack -/

section FinpartitionAndExponent

private lemma orderedFinpartition_sum_partSize {n : ℕ} (c : OrderedFinpartition n) :
    ∑ i : Fin c.length, c.partSize i = n := by
  simpa [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr c.equivSigma

private lemma eq_of_strictMono_range_eq {α : Type*} [LinearOrder α] {k : ℕ}
    {f g : Fin k → α} (hf : StrictMono f) (hg : StrictMono g)
    (hr : Set.range f = Set.range g) : f = g := by
  have haux : ∀ (m : ℕ) (hm : m < k), f ⟨m, hm⟩ = g ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      have h1 : g ⟨m, hm⟩ ≤ f ⟨m, hm⟩ := by
        obtain ⟨y, hy⟩ : f ⟨m, hm⟩ ∈ Set.range g := by rw [← hr]; exact Set.mem_range_self _
        have hxy : (⟨m, hm⟩ : Fin k) ≤ y := by
          by_contra! hyx
          exact (hf.injective (hy.symm.trans (ih y.val hyx y.isLt).symm)) |> hyx.ne'
        exact hy ▸ hg.monotone hxy
      have h2 : f ⟨m, hm⟩ ≤ g ⟨m, hm⟩ := by
        obtain ⟨z, hz⟩ : g ⟨m, hm⟩ ∈ Set.range f := by rw [hr]; exact Set.mem_range_self _
        have hxz : (⟨m, hm⟩ : Fin k) ≤ z := by
          by_contra! hzx
          exact (hg.injective (hz.symm.trans (ih z.val hzx z.isLt))) |> hzx.ne'
        exact hz ▸ hf.monotone hxz
      exact le_antisymm h2 h1
  ext ⟨m, hm⟩
  exact haux m hm

private lemma orderedFinpartition_range_emb {n : ℕ} (c : OrderedFinpartition n)
    (i : Fin c.length) : Set.range (c.emb i) = {j : Fin n | c.index j = i} := by
  ext j
  constructor
  · rintro ⟨a, rfl⟩
    have h := c.emb_invEmbedding (c.emb i a)
    exact (Sigma.mk.inj_iff.mp (c.emb_injective h)).1
  · intro hj
    refine ⟨Fin.cast (congrArg c.partSize hj) (c.invEmbedding j), ?_⟩
    have hinv := c.emb_invEmbedding j
    cases hj
    simp [hinv]

private lemma orderedFinpartition_eq_of_index_eq {n : ℕ} {c₁ c₂ : OrderedFinpartition n}
    (hlen : c₁.length = c₂.length) (hidx : ∀ j : Fin n, (c₁.index j : ℕ) = (c₂.index j : ℕ)) :
    c₁ = c₂ := by
  have hrange : ∀ i : Fin c₁.length,
      Set.range (c₁.emb i) = Set.range (c₂.emb (Fin.cast hlen i)) := by
    intro i
    rw [orderedFinpartition_range_emb, orderedFinpartition_range_emb]
    ext j
    simp [Fin.ext_iff, hidx j]
  have hsize : ∀ i : Fin c₁.length, c₁.partSize i = c₂.partSize (Fin.cast hlen i) := by
    intro i
    have h1 : (Finset.univ.image (c₁.emb i)).card = c₁.partSize i := by
      rw [Finset.card_image_of_injective _ (c₁.emb_strictMono i).injective, Finset.card_fin]
    have h2 : (Finset.univ.image (c₂.emb (Fin.cast hlen i))).card =
        c₂.partSize (Fin.cast hlen i) := by
      rw [Finset.card_image_of_injective _ (c₂.emb_strictMono _).injective, Finset.card_fin]
    have himg : Finset.univ.image (c₁.emb i) = Finset.univ.image (c₂.emb (Fin.cast hlen i)) := by
      ext j
      simpa using Set.ext_iff.mp (hrange i) j
    exact h1.symm.trans ((congrArg Finset.card himg).trans h2)
  have hemb : ∀ i : Fin c₁.length, ∀ a : Fin (c₁.partSize i),
      c₁.emb i a = c₂.emb (Fin.cast hlen i) (Fin.cast (hsize i) a) := by
    intro i a
    have hfun : c₁.emb i = (fun b ↦ c₂.emb (Fin.cast hlen i) (Fin.cast (hsize i) b)) := by
      refine eq_of_strictMono_range_eq (c₁.emb_strictMono i)
        ((c₂.emb_strictMono _).comp (Fin.cast_strictMono _)) ?_
      rw [hrange i]
      ext j
      constructor
      · rintro ⟨b, rfl⟩; exact ⟨Fin.cast (hsize i).symm b, by simp⟩
      · rintro ⟨b, rfl⟩; exact ⟨Fin.cast (hsize i) b, by simp⟩
    exact congrFun hfun a
  rcases c₁ with ⟨l₁, p₁, hp₁, e₁, he₁, hpm₁, hd₁, hc₁⟩
  rcases c₂ with ⟨l₂, p₂, hp₂, e₂, he₂, hpm₂, hd₂, hc₂⟩
  dsimp at hlen
  subst hlen
  obtain rfl : p₁ = p₂ := funext hsize
  congr 1
  funext i a
  exact hemb i a

private lemma orderedFinpartition_card_length_one_le (n : ℕ) :
    (Finset.univ.filter (fun c : OrderedFinpartition n ↦ c.length = 1)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
  refine orderedFinpartition_eq_of_index_eq (hc₁.trans hc₂.symm) fun j ↦ ?_
  have h1 : (c₁.index j).val < 1 := hc₁ ▸ (c₁.index j).isLt
  have h2 : (c₂.index j).val < 1 := hc₂ ▸ (c₂.index j).isLt
  omega

private lemma exists_mem_eq_maxPart {n : ℕ} (c : OrderedFinpartition n) (hc : 0 < c.length) :
    ∃ i₀ : Fin c.length, c.partSize i₀ = Finset.univ.sup c.partSize := by
  have hne : (Finset.univ : Finset (Fin c.length)).Nonempty := ⟨⟨0, hc⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne c.partSize
  have hsup : Finset.univ.sup' hne c.partSize = Finset.univ.sup c.partSize :=
    le_antisymm (Finset.sup'_le hne c.partSize fun i hi ↦ Finset.le_sup hi)
      (Finset.sup_le fun i hi ↦ Finset.le_sup' c.partSize hi)
  exact ⟨i₀, hi₀.symm.trans hsup⟩

private lemma partSize_max_bounds {n : ℕ} (c : OrderedFinpartition n) (hc : 2 ≤ c.length) :
    1 ≤ Finset.univ.sup c.partSize ∧ Finset.univ.sup c.partSize ≤ n - 1 ∧
      c.length ≤ n - Finset.univ.sup c.partSize + 1 := by
  obtain ⟨i₀, hi₀⟩ := exists_mem_eq_maxPart c (by omega)
  have hsum : ∑ i : Fin c.length, c.partSize i = n := orderedFinpartition_sum_partSize c
  have hsplit : c.partSize i₀ + ∑ i ∈ Finset.univ.erase i₀, c.partSize i = n := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hsum]
  have hcard : (Finset.univ.erase i₀).card = c.length - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
  have hge : c.length - 1 ≤ ∑ i ∈ Finset.univ.erase i₀, c.partSize i := by
    calc
      c.length - 1 = ∑ _ ∈ Finset.univ.erase i₀, 1 := by simp [hcard]
      _ ≤ ∑ i ∈ Finset.univ.erase i₀, c.partSize i :=
          Finset.sum_le_sum fun i _ ↦ c.partSize_pos i
  have hp0 : 1 ≤ c.partSize i₀ := c.partSize_pos i₀
  omega

private lemma orderIsoOfFin_coe_eq {n m : ℕ} {s₁ s₂ : Finset (Fin n)} (hs : s₁ = s₂)
    (h₁ : s₁.card = m) (h₂ : s₂.card = m) (t : Fin m) :
    (s₁.orderIsoOfFin h₁ t).1 = (s₂.orderIsoOfFin h₂ t).1 := by
  subst hs; rfl

private noncomputable def maxPartIdx {n : ℕ} (c : OrderedFinpartition n) (hc : 2 ≤ c.length) :
    Fin c.length :=
  Classical.choose (exists_mem_eq_maxPart c (by omega))

private lemma maxPartIdx_spec {n : ℕ} (c : OrderedFinpartition n) (hc : 2 ≤ c.length) :
    c.partSize (maxPartIdx c hc) = Finset.univ.sup c.partSize :=
  Classical.choose_spec (exists_mem_eq_maxPart c (by omega))

private noncomputable def maxPartSet {n : ℕ} (c : OrderedFinpartition n) (hc : 2 ≤ c.length) :
    Finset (Fin n) :=
  Finset.univ.filter fun j ↦ c.index j = maxPartIdx c hc

private lemma maxPartSet_card {n m : ℕ} (c : OrderedFinpartition n) (hc : 2 ≤ c.length)
    (hm : n - Finset.univ.sup c.partSize = m) : (maxPartSet c hc).card = n - m := by
  have hbd := partSize_max_bounds c hc
  have heq : maxPartSet c hc = Finset.univ.image (c.emb (maxPartIdx c hc)) := by
    ext j
    simp only [maxPartSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    have hr := Set.ext_iff.mp (orderedFinpartition_range_emb c (maxPartIdx c hc)) j
    simpa [eq_comm] using hr.symm
  rw [heq, Finset.card_image_of_injective _ (c.emb_strictMono _).injective,
    Finset.card_fin, maxPartIdx_spec c hc]
  omega

private lemma card_orderedFinpartition_slice_le {n m : ℕ} (hn : 2 ≤ n)
    (hm1 : 1 ≤ m) (hm2 : m ≤ n - 1) :
    (Finset.univ.filter (fun c : OrderedFinpartition n ↦
      2 ≤ c.length ∧ n - Finset.univ.sup c.partSize = m)).card ≤ n ^ (2 * m + 2) := by
  classical
  let S := Finset.univ.filter (fun c : OrderedFinpartition n ↦
    2 ≤ c.length ∧ n - Finset.univ.sup c.partSize = m)
  let T := { s : Finset (Fin n) // s ∈ Finset.powersetCard (n - m) Finset.univ } ×
    Fin (m + 1) × Fin (m + 1) × (Fin m → Fin (m + 1))
  let g : S → T := fun ⟨c, hc⟩ ↦
    let hc' := (Finset.mem_filter.mp hc).2
    have hbd := partSize_max_bounds c hc'.1
    have hs_card : (maxPartSet c hc'.1).card = n - m := maxPartSet_card c hc'.1 hc'.2
    have hs_mem : maxPartSet c hc'.1 ∈
        Finset.powersetCard (n - m) (Finset.univ : Finset (Fin n)) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs_card⟩
    have hsc_card : (maxPartSet c hc'.1)ᶜ.card = m := by
      rw [Finset.card_compl, Fintype.card_fin, hs_card]; omega
    let e := (maxPartSet c hc'.1)ᶜ.orderIsoOfFin hsc_card
    (⟨maxPartSet c hc'.1, hs_mem⟩,
      ⟨(maxPartIdx c hc'.1).val, by have := (maxPartIdx c hc'.1).isLt; omega⟩,
      ⟨c.length - 1, by omega⟩,
      fun t ↦ ⟨(c.index (e t).1).val, by have := (c.index (e t).1).isLt; omega⟩)
  have hginj : Function.Injective g := by
    rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ h
    have hc₁' := (Finset.mem_filter.mp hc₁).2
    have hc₂' := (Finset.mem_filter.mp hc₂).2
    have hbd₁ := partSize_max_bounds c₁ hc₁'.1
    have hbd₂ := partSize_max_bounds c₂ hc₂'.1
    have hsc₁ : (maxPartSet c₁ hc₁'.1)ᶜ.card = m := by
      rw [Finset.card_compl, Fintype.card_fin, maxPartSet_card c₁ hc₁'.1 hc₁'.2]; omega
    have hsc₂ : (maxPartSet c₂ hc₂'.1)ᶜ.card = m := by
      rw [Finset.card_compl, Fintype.card_fin, maxPartSet_card c₂ hc₂'.1 hc₂'.2]; omega
    have hs_eq : maxPartSet c₁ hc₁'.1 = maxPartSet c₂ hc₂'.1 := congrArg (fun x ↦ x.1.1) h
    have hi₀_eq : (maxPartIdx c₁ hc₁'.1).val = (maxPartIdx c₂ hc₂'.1).val :=
      congrArg (fun x ↦ x.2.1.val) h
    have hlen_eq : c₁.length - 1 = c₂.length - 1 := congrArg (fun x ↦ x.2.2.1.val) h
    have hlabel : ∀ t : Fin m,
        (c₁.index (((maxPartSet c₁ hc₁'.1)ᶜ.orderIsoOfFin hsc₁ t).1)).val =
          (c₂.index (((maxPartSet c₂ hc₂'.1)ᶜ.orderIsoOfFin hsc₂ t).1)).val :=
      fun t ↦ congrArg (fun x ↦ (x.2.2.2 t).val) h
    have hlen : c₁.length = c₂.length := by omega
    refine Subtype.ext (orderedFinpartition_eq_of_index_eq hlen fun j ↦ ?_)
    by_cases hj : j ∈ maxPartSet c₁ hc₁'.1
    · have hj₁ : c₁.index j = maxPartIdx c₁ hc₁'.1 := (Finset.mem_filter.mp hj).2
      have hj₂' : j ∈ maxPartSet c₂ hc₂'.1 := hs_eq ▸ hj
      have hj₂ : c₂.index j = maxPartIdx c₂ hc₂'.1 := (Finset.mem_filter.mp hj₂').2
      rw [hj₁, hj₂, hi₀_eq]
    · let e₁ := (maxPartSet c₁ hc₁'.1)ᶜ.orderIsoOfFin hsc₁
      let t := e₁.symm ⟨j, Finset.mem_compl.mpr hj⟩
      have het₁ : (e₁ t).1 = j := by simp [e₁, t]
      have het₂ : ((maxPartSet c₂ hc₂'.1)ᶜ.orderIsoOfFin hsc₂ t).1 = j :=
        (orderIsoOfFin_coe_eq (congrArg compl hs_eq) hsc₁ hsc₂ t).symm.trans het₁
      have hlt := hlabel t
      change (c₁.index (e₁ t).1).val = _ at hlt
      rwa [het₁, het₂] at hlt
  have hle : S.card ≤ Fintype.card T := by
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective g hginj
  have hT : Fintype.card T = n.choose (n - m) * ((m + 1) * ((m + 1) * (m + 1) ^ m)) := by
    simp [T]
  have hch : n.choose (n - m) ≤ n ^ m := by
    rw [Nat.choose_symm (by omega : m ≤ n)]
    exact Nat.choose_le_pow n m
  have hm1n : m + 1 ≤ n := by omega
  have hp1 : (m + 1) * ((m + 1) * (m + 1) ^ m) ≤ n * (n * n ^ m) :=
    Nat.mul_le_mul hm1n (Nat.mul_le_mul hm1n (Nat.pow_le_pow_left hm1n m))
  have hpow : n ^ m * (n * (n * n ^ m)) = n ^ (2 * m + 2) := by ring
  exact hle.trans (hT ▸ (Nat.mul_le_mul hch hp1).trans_eq hpow)

private lemma two_mul_c_mul_le_one_sub_rpow_sub_rpow {σ t : ℝ} (hσ : 1 < σ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    2 * (1 - (2 : ℝ) ^ (1 - σ)) * t ≤ 1 - (1 - t) ^ σ - t ^ σ := by
  let ψ : ℝ → ℝ := fun u ↦ (1 - u) ^ σ + u ^ σ - 1
  have hσ0 : 0 < σ := zero_lt_one.trans hσ
  have hd : ∀ u ∈ interior (Set.Icc (0 : ℝ) (1 / 2)),
      HasDerivAt ψ (σ * u ^ (σ - 1) - σ * (1 - u) ^ (σ - 1)) u := by
    intro u hu
    rw [interior_Icc] at hu
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ σ) (- (σ * (1 - u) ^ (σ - 1))) u := by
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub 1
      have hc := (Real.hasDerivAt_rpow_const (x := 1 - u) (p := σ)
        (Or.inl (by linarith [hu.2] : 1 - u ≠ 0))).comp u hsub
      rwa [mul_neg_one] at hc
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ σ) (σ * u ^ (σ - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl (by linarith [hu.1] : u ≠ 0))
    convert (h1.add h2).sub_const 1 using 1
    ring
  have hmono : MonotoneOn (deriv ψ) (interior (Set.Icc (0 : ℝ) (1 / 2))) := by
    intro u hu v hv huv
    have hu' : u ∈ Set.Ioo (0 : ℝ) (1 / 2) := by rwa [← interior_Icc]
    have hv' : v ∈ Set.Ioo (0 : ℝ) (1 / 2) := by rwa [← interior_Icc]
    rw [(hd u hu).deriv, (hd v hv).deriv]
    have h1 : u ^ (σ - 1) ≤ v ^ (σ - 1) :=
      Real.rpow_le_rpow hu'.1.le huv (sub_nonneg.mpr hσ.le)
    have h2 : (1 - v) ^ (σ - 1) ≤ (1 - u) ^ (σ - 1) :=
      Real.rpow_le_rpow (by linarith [hv'.2]) (by linarith) (sub_nonneg.mpr hσ.le)
    nlinarith
  have hcont : ContinuousOn ψ (Set.Icc (0 : ℝ) (1 / 2)) :=
    ((Continuous.rpow_const (continuous_const.sub continuous_id) fun _ ↦ Or.inr hσ0.le).add
      (continuous_id.rpow_const fun _ ↦ Or.inr hσ0.le)).sub continuous_const |>.continuousOn
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) ψ :=
    hmono.convexOn_of_deriv (convex_Icc 0 (1 / 2)) hcont fun u hu ↦
      (hd u hu).differentiableAt.differentiableWithinAt
  have hc := hconv.2 (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) by norm_num)
    (show (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) by norm_num)
    (show (0 : ℝ) ≤ 1 - 2 * t by linarith)
    (show (0 : ℝ) ≤ 2 * t by linarith) (by ring)
  simp only [smul_eq_mul] at hc
  have hmid : (1 - 2 * t) * 0 + 2 * t * (1 / 2 : ℝ) = t := by ring
  have hψ0 : ψ 0 = 0 := by simp [ψ, Real.zero_rpow hσ0.ne']
  have hψh : ψ (1 / 2) = (2 : ℝ) ^ (1 - σ) - 1 := by
    have hhalf : (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ := by norm_num
    dsimp only [ψ]
    rw [hhalf, one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, ← two_mul,
      show (2 : ℝ) * (2 : ℝ) ^ (-σ) = (2 : ℝ) ^ (1 - σ) by
        rw [Real.rpow_sub zero_lt_two, Real.rpow_one, Real.rpow_neg zero_le_two, div_eq_mul_inv]]
  rw [hmid, hψ0, hψh] at hc
  dsimp only [ψ] at hc
  linarith

private lemma sum_rpow_le_sum_rpow {ι : Type*} (s : Finset ι) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i)
    {σ : ℝ} (hσ : 1 ≤ σ) : ∑ i ∈ s, (a i) ^ σ ≤ (∑ i ∈ s, a i) ^ σ := by
  have hσ0 : 0 < σ := zero_lt_one.trans_le hσ
  by_cases hsum : ∑ i ∈ s, a i = 0
  · have ha0 : ∀ i ∈ s, a i = 0 := fun i hi ↦
      le_antisymm ((Finset.single_le_sum ha hi).trans hsum.le) (ha i hi)
    rw [hsum, Real.zero_rpow hσ0.ne']
    exact (Finset.sum_eq_zero fun i hi ↦ by simp [ha0 i hi, Real.zero_rpow hσ0.ne']).le
  · have hS : 0 < ∑ i ∈ s, a i := lt_of_le_of_ne (Finset.sum_nonneg ha) (Ne.symm hsum)
    have hdiv : ∑ i ∈ s, (a i / ∑ j ∈ s, a j) ^ σ ≤ 1 := by
      calc
        ∑ i ∈ s, (a i / ∑ j ∈ s, a j) ^ σ
            ≤ ∑ i ∈ s, (a i / ∑ j ∈ s, a j) := Finset.sum_le_sum fun i hi ↦
              Real.rpow_le_self_of_le_one (div_nonneg (ha i hi) hS.le)
                ((div_le_one hS).mpr (Finset.single_le_sum ha hi)) hσ
        _ = (∑ i ∈ s, a i) / ∑ j ∈ s, a j := (Finset.sum_div _ _ _).symm
        _ = 1 := div_self hS.ne'
    have hmul := mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg hS.le σ)
    rw [Finset.sum_mul, one_mul] at hmul
    refine (Finset.sum_congr rfl fun i hi ↦ ?_).symm.trans_le hmul
    rw [Real.div_rpow (ha i hi) hS.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hS σ).ne']

private lemma one_sub_sum_rpow_ge {σ : ℝ} (hσ : 1 < σ) {n : ℕ} (hn : 2 ≤ n)
    (c : OrderedFinpartition n) (hc : 2 ≤ c.length) :
    (1 - (2 : ℝ) ^ (1 - σ)) * ((n - Finset.univ.sup c.partSize : ℕ) : ℝ) * (n : ℝ) ^ (σ - 1) ≤
      (n : ℝ) ^ σ - ∑ i : Fin c.length, (c.partSize i : ℝ) ^ σ := by
  have hcσ : 0 ≤ 1 - (2 : ℝ) ^ (1 - σ) := by
    have : (2 : ℝ) ^ (1 - σ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
    linarith
  obtain ⟨i₀, hi₀⟩ := exists_mem_eq_maxPart c (by omega)
  have hbd := partSize_max_bounds c hc
  set p_max : ℕ := Finset.univ.sup c.partSize
  set m : ℕ := n - p_max
  have hm_sum : ∑ i ∈ Finset.univ.erase i₀, c.partSize i = m := by
    have hsum := orderedFinpartition_sum_partSize c
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsum
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set t : ℝ := (m : ℝ) / (n : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : m ≤ n))
  have hsub_frac : ((p_max : ℝ) / (n : ℝ)) = 1 - t := by
    have hpn : (p_max : ℝ) + (m : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : p_max + m = n)
    dsimp only [t]
    field_simp [hn_pos.ne']
    linarith
  have hfrac_le : ∑ i : Fin c.length, ((c.partSize i : ℝ) / (n : ℝ)) ^ σ ≤
      1 - (1 - (2 : ℝ) ^ (1 - σ)) * t := by
    by_cases htm : t ≤ 1 / 2
    · have hrest : ∑ i ∈ Finset.univ.erase i₀, ((c.partSize i : ℝ) / (n : ℝ)) ^ σ ≤ t ^ σ := by
        calc
          ∑ i ∈ Finset.univ.erase i₀, ((c.partSize i : ℝ) / (n : ℝ)) ^ σ
              ≤ (∑ i ∈ Finset.univ.erase i₀, (c.partSize i : ℝ) / (n : ℝ)) ^ σ :=
                sum_rpow_le_sum_rpow _ (fun i _ ↦ by positivity) hσ.le
          _ = t ^ σ := by
                rw [← Finset.sum_div]
                congr 1
                have hcast : ∑ i ∈ Finset.univ.erase i₀, (c.partSize i : ℝ) = (m : ℝ) := by
                  exact_mod_cast hm_sum
                rw [hcast]
      have hsplit : ∑ i : Fin c.length, ((c.partSize i : ℝ) / (n : ℝ)) ^ σ =
          (1 - t) ^ σ + ∑ i ∈ Finset.univ.erase i₀, ((c.partSize i : ℝ) / (n : ℝ)) ^ σ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀, hsub_frac]
      have hconc := two_mul_c_mul_le_one_sub_rpow_sub_rpow hσ ht0 htm
      have h2t : (1 - (2 : ℝ) ^ (1 - σ)) * t ≤ 2 * (1 - (2 : ℝ) ^ (1 - σ)) * t := by
        nlinarith
      linarith
    · have hp_half : (p_max : ℝ) / (n : ℝ) ≤ 1 / 2 := by linarith
      have hterm : ∀ i : Fin c.length,
          ((c.partSize i : ℝ) / (n : ℝ)) ^ σ ≤
            (2 : ℝ) ^ (1 - σ) * ((c.partSize i : ℝ) / (n : ℝ)) := by
        intro i
        have hi_pos : 0 < (c.partSize i : ℝ) / (n : ℝ) := by
          exact div_pos (Nat.cast_pos.mpr (c.partSize_pos i)) hn_pos
        have hi_le : (c.partSize i : ℝ) / (n : ℝ) ≤ 1 / 2 := by
          have : (c.partSize i : ℝ) ≤ (p_max : ℝ) := by
            exact_mod_cast Finset.le_sup (Finset.mem_univ i)
          exact (div_le_div_of_nonneg_right this hn_pos.le).trans hp_half
        have hpow_le : ((c.partSize i : ℝ) / (n : ℝ)) ^ (σ - 1) ≤ (2 : ℝ) ^ (1 - σ) := by
          have h1 : ((c.partSize i : ℝ) / (n : ℝ)) ^ (σ - 1) ≤ (1 / 2 : ℝ) ^ (σ - 1) :=
            Real.rpow_le_rpow hi_pos.le hi_le (sub_nonneg.mpr hσ.le)
          have h2 : (1 / 2 : ℝ) ^ (σ - 1) = (2 : ℝ) ^ (1 - σ) := by
            rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
            congr 1; ring
          exact h1.trans_eq h2
        have hsplit : ((c.partSize i : ℝ) / (n : ℝ)) ^ σ =
            ((c.partSize i : ℝ) / (n : ℝ)) ^ (σ - 1) * ((c.partSize i : ℝ) / (n : ℝ)) := by
          rw [← Real.rpow_add_one hi_pos.ne', sub_add_cancel]
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right hpow_le hi_pos.le
      have hsum_frac : ∑ i : Fin c.length, (c.partSize i : ℝ) / (n : ℝ) = 1 := by
        rw [← Finset.sum_div]
        have : ∑ i : Fin c.length, (c.partSize i : ℝ) = (n : ℝ) := by
          exact_mod_cast orderedFinpartition_sum_partSize c
        rw [this, div_self hn_pos.ne']
      calc
        ∑ i : Fin c.length, ((c.partSize i : ℝ) / (n : ℝ)) ^ σ
            ≤ ∑ i : Fin c.length, (2 : ℝ) ^ (1 - σ) * ((c.partSize i : ℝ) / (n : ℝ)) :=
              Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (2 : ℝ) ^ (1 - σ) * ∑ i : Fin c.length, (c.partSize i : ℝ) / (n : ℝ) :=
              (Finset.mul_sum _ _ _).symm
        _ = (2 : ℝ) ^ (1 - σ) := by rw [hsum_frac, mul_one]
        _ ≤ 1 - (1 - (2 : ℝ) ^ (1 - σ)) * t := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hfrac_le (Real.rpow_nonneg hn_pos.le σ)
  have hlhs : (∑ i : Fin c.length, ((c.partSize i : ℝ) / (n : ℝ)) ^ σ) * (n : ℝ) ^ σ =
      ∑ i : Fin c.length, (c.partSize i : ℝ) ^ σ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.div_rpow (Nat.cast_nonneg _) hn_pos.le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hn_pos σ).ne']
  have hrhs : (1 - (1 - (2 : ℝ) ^ (1 - σ)) * t) * (n : ℝ) ^ σ =
      (n : ℝ) ^ σ - (1 - (2 : ℝ) ^ (1 - σ)) * (m : ℝ) * (n : ℝ) ^ (σ - 1) := by
    have hns : (n : ℝ) ^ σ = (n : ℝ) * (n : ℝ) ^ (σ - 1) := by
      rw [mul_comm, ← Real.rpow_add_one hn_pos.ne', sub_add_cancel]
    dsimp only [t]
    rw [sub_mul, one_mul, mul_assoc ((1 - (2 : ℝ) ^ (1 - σ))), div_mul_eq_mul_div, hns]
    field_simp [hn_pos.ne']
  rw [hlhs, hrhs] at hmul
  linarith

end FinpartitionAndExponent

/-! ### 4. Core Asymptotic Superposition Bound -/

section CoreBound

private lemma sum_one_half_pow_le_one (k : ℕ) :
    ∑ m ∈ Finset.Icc 1 k, (1 / 2 : ℝ) ^ m ≤ 1 := by
  have hsum : ∑ m ∈ Finset.Icc 1 k, (1 / 2 : ℝ) ^ m = 1 - (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
      ring
  linarith [hsum, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]

private lemma exists_const_comp_entire_bound {d : ℕ} {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {f : (Fin d → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) {C₀ r : ℝ} (hC₀ : 0 < C₀) (hr : 0 < r)
    (hbd : ∀ (p : ℕ), ∀ x ∈ K, ‖iteratedFDeriv ℝ p f x‖ ≤
      C₀ * r ^ ((p : ℝ) ^ σ) * extendedGevreyM τ σ p) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ), ∀ x ∈ K,
      ‖iteratedFDeriv ℝ n (F ∘ f) x‖ ≤ C * r ^ ((n : ℝ) ^ σ) * extendedGevreyM τ σ n := by
  classical
  obtain ⟨M, hM, hFbd⟩ := exists_cauchy_bound hF hf.continuous hK
  let term : ∀ {n : ℕ}, OrderedFinpartition n → ℝ := fun {n} c ↦
    (M * (c.length.factorial : ℝ)) * ∏ i : Fin c.length,
      (C₀ * r ^ ((c.partSize i : ℝ) ^ σ) * extendedGevreyM τ σ (c.partSize i))
  let B : ℕ → ℝ := fun n ↦ ∑ c : OrderedFinpartition n, term c
  have hB : ∀ (n : ℕ), ∀ x ∈ K, ‖iteratedFDeriv ℝ n (F ∘ f) x‖ ≤ B n := fun n x hx ↦
    (norm_iteratedFDeriv_comp_le_sum hF hf n x).trans (Finset.sum_le_sum fun c _ ↦
      mul_le_mul (hFbd c.length x hx)
        (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hbd (c.partSize i) x hx)
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity))
  have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
  set c_σ : ℝ := 1 - (2 : ℝ) ^ (1 - σ)
  have hcσ : 0 < c_σ := by
    have : (2 : ℝ) ^ (1 - σ) < 1 := by
      simpa only [Real.rpow_zero] using
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : 1 - σ < 0)
    linarith
  set r' : ℝ := max r⁻¹ 1
  have hr' : 1 ≤ r' := le_max_right _ _
  set Lr : ℝ := Real.log r'
  have hLr : 0 ≤ Lr := Real.log_nonneg hr'
  set C₀' : ℝ := max C₀ 1
  have hC₀' : 1 ≤ C₀' := le_max_right _ _
  set LC : ℝ := Real.log (C₀' ^ 2)
  have hLC : 0 ≤ LC := Real.log_nonneg (by nlinarith)
  have ht_log : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht_pow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (σ - 1)) atTop atTop :=
    (tendsto_rpow_atTop hσ1).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.tendsto_atTop_atTop.mp ht_log (2 * Lr / τ)
  have hKc : 0 < (τ / 4) * c_σ := by positivity
  obtain ⟨N₂, hN₂⟩ := Filter.tendsto_atTop_atTop.mp ht_pow
    ((max 6 ((LC + Real.log 2) / Real.log 2)) / ((τ / 4) * c_σ))
  set N₀ : ℕ := max 2 (max N₁ N₂)
  have hasymp : ∀ n : ℕ, N₀ ≤ n →
      B n ≤ (M * C₀ + M) * r ^ ((n : ℝ) ^ σ) * extendedGevreyM τ σ n := by
    intro n hn
    have hn2 : 2 ≤ n := (le_max_left 2 _).trans hn
    have hn1 : N₁ ≤ n := ((le_max_left N₁ N₂).trans (le_max_right 2 _)).trans hn
    have hn2' : N₂ ≤ n := ((le_max_right N₁ N₂).trans (le_max_right 2 _)).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hlog2 : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log zero_lt_two hn_ge2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_n_pos : 0 < Real.log (n : ℝ) := hlog2_pos.trans_le hlog2
    have hLr_le : Lr ≤ (τ / 2) * Real.log (n : ℝ) := by
      have h1 := (div_le_iff₀ hτ).mp (hN₁ n hn1)
      linarith
    have hpow_le :
        max 6 ((LC + Real.log 2) / Real.log 2) ≤ (τ / 4) * c_σ * (n : ℝ) ^ (σ - 1) := by
      have h1 := (div_le_iff₀ hKc).mp (hN₂ n hn2')
      linarith
    have h6_le : 6 ≤ (τ / 4) * c_σ * (n : ℝ) ^ (σ - 1) := (le_max_left _ _).trans hpow_le
    have hLC_le : LC + Real.log 2 ≤ (τ / 4) * c_σ * (n : ℝ) ^ (σ - 1) * Real.log (n : ℝ) := by
      have h1 : (LC + Real.log 2) / Real.log 2 ≤ (τ / 4) * c_σ * (n : ℝ) ^ (σ - 1) :=
        (le_max_right _ _).trans hpow_le
      have h2 : LC + Real.log 2 ≤ (τ / 4) * c_σ * (n : ℝ) ^ (σ - 1) * Real.log 2 :=
        (div_le_iff₀ hlog2_pos).mp h1
      have h3 : (τ / 4) * c_σ * (n : ℝ) ^ (σ - 1) * Real.log 2 ≤
          (τ / 4) * c_σ * (n : ℝ) ^ (σ - 1) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_left hlog2 (by positivity)
      exact h2.trans h3
    have hcomb : 6 * Real.log (n : ℝ) + LC + Real.log 2 ≤
        (τ / 2) * c_σ * (n : ℝ) ^ (σ - 1) * Real.log (n : ℝ) := by
      have h1 : 6 * Real.log (n : ℝ) ≤ (τ / 4) * c_σ * (n : ℝ) ^ (σ - 1) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right h6_le hlog_n_pos.le
      linarith
    let S₁ := Finset.univ.filter (fun c : OrderedFinpartition n ↦ c.length = 1)
    let S₂ := Finset.univ.filter (fun c : OrderedFinpartition n ↦ 2 ≤ c.length)
    have huniv : Finset.univ = S₁ ∪ S₂ := by
      ext c
      simp only [S₁, S₂, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      by_contra! hcon
      have hlen0 : c.length = 0 := by omega
      have hsum := orderedFinpartition_sum_partSize c
      have hzero : ∑ i : Fin c.length, c.partSize i = 0 :=
        Finset.sum_eq_zero fun i _ ↦ absurd i.isLt (by omega)
      omega
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
      omega
    have hsplit_sum : B n = (∑ c ∈ S₁, term c) + ∑ c ∈ S₂, term c := by
      dsimp only [B]
      rw [← Finset.sum_union hdisj, ← huniv]
    let M0 : ℝ := M * r ^ ((n : ℝ) ^ σ) * extendedGevreyM τ σ n
    have hM0_nn : 0 ≤ M0 := mul_nonneg (by positivity) (extendedGevreyM_pos τ σ n).le
    have hS₁_le : ∑ c ∈ S₁, term c ≤ C₀ * M0 := by
      have hterm1 : ∀ c ∈ S₁, term c = C₀ * M0 := by
        intro c hc
        have hlen1 : c.length = 1 := (Finset.mem_filter.mp hc).2
        let i₀ : Fin c.length := ⟨0, by omega⟩
        have huniq : ∀ i : Fin c.length, i = i₀ := fun i ↦ Fin.ext (by omega)
        have hpi₀ : c.partSize i₀ = n := by
          have hsum := orderedFinpartition_sum_partSize c
          rwa [Finset.sum_eq_single i₀ (fun i _ hi ↦ absurd (huniq i) hi)
            (fun hi ↦ absurd (Finset.mem_univ i₀) hi)] at hsum
        have hprod : ∏ i : Fin c.length,
            (C₀ * r ^ ((c.partSize i : ℝ) ^ σ) * extendedGevreyM τ σ (c.partSize i)) =
            C₀ * r ^ ((n : ℝ) ^ σ) * extendedGevreyM τ σ n := by
          rw [Finset.prod_eq_single i₀ (fun i _ hi ↦ absurd (huniq i) hi)
            (fun hi ↦ absurd (Finset.mem_univ i₀) hi), hpi₀]
        have hfac : (c.length.factorial : ℝ) = 1 := by rw [hlen1]; simp
        dsimp only [term, M0]
        rw [hprod, hfac, mul_one]
        ring
      calc
        ∑ c ∈ S₁, term c = ∑ _ ∈ S₁, (C₀ * M0) := Finset.sum_congr rfl hterm1
        _ = (S₁.card : ℝ) * (C₀ * M0) := by simp [nsmul_eq_mul]
        _ ≤ 1 * (C₀ * M0) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast orderedFinpartition_card_length_one_le n)
            (mul_nonneg hC₀.le hM0_nn)
        _ = C₀ * M0 := one_mul _
    have hmaps : ∀ c ∈ S₂, n - Finset.univ.sup c.partSize ∈ Finset.Icc 1 (n - 1) := by
      intro c hc
      have hlen2 : 2 ≤ c.length := (Finset.mem_filter.mp hc).2
      have hbd_c := partSize_max_bounds c hlen2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hfib : ∑ c ∈ S₂, term c = ∑ m ∈ Finset.Icc 1 (n - 1),
        ∑ c ∈ S₂.filter (fun c ↦ n - Finset.univ.sup c.partSize = m), term c :=
      (Finset.sum_fiberwise_of_maps_to hmaps term).symm
    have hslice : ∀ m ∈ Finset.Icc 1 (n - 1),
        ∑ c ∈ S₂.filter (fun c ↦ n - Finset.univ.sup c.partSize = m), term c ≤
          M0 * (1 / 2 : ℝ) ^ m := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      set Sm := S₂.filter (fun c ↦ n - Finset.univ.sup c.partSize = m)
      have hSm_eq : Sm = Finset.univ.filter (fun c : OrderedFinpartition n ↦
          2 ≤ c.length ∧ n - Finset.univ.sup c.partSize = m) := by
        ext c
        simp only [Sm, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
      have hSm_card : Sm.card ≤ n ^ (2 * m + 2) :=
        hSm_eq ▸ card_orderedFinpartition_slice_le hn2 hm.1 hm.2
      let Em : ℝ := Real.exp (- (τ / 2) * c_σ * (m : ℝ) * (n : ℝ) ^ (σ - 1) * Real.log (n : ℝ))
      have hterm_c : ∀ c ∈ Sm, term c ≤ M0 * ((n : ℝ) ^ (m + 1) * (C₀' ^ 2) ^ m * Em) := by
        intro c hc
        have hc' := (Finset.mem_filter.mp (hSm_eq ▸ hc)).2
        have hbd_c := partSize_max_bounds c hc'.1
        have hfact : (c.length.factorial : ℝ) ≤ (n : ℝ) ^ (m + 1) := by
          exact_mod_cast (Nat.factorial_le (by omega : c.length ≤ m + 1)).trans
            ((Nat.factorial_le_pow (m + 1)).trans
              (Nat.pow_le_pow_left (by omega : m + 1 ≤ n) _))
        have hC₀_prod : ∏ _i : Fin c.length, C₀ ≤ (C₀' ^ 2) ^ m := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          refine (pow_le_pow_left₀ hC₀.le (le_max_left C₀ 1) _).trans ?_
          exact (pow_le_pow_right₀ hC₀' (by omega : c.length ≤ 2 * m)).trans_eq (pow_mul _ _ _)
        set Spow : ℝ := ∑ i : Fin c.length, (c.partSize i : ℝ) ^ σ
        set Δ : ℝ := (n : ℝ) ^ σ - Spow
        have hgap : c_σ * (m : ℝ) * (n : ℝ) ^ (σ - 1) ≤ Δ := by
          simpa only [c_σ, Δ, Spow, hc'.2] using one_sub_sum_rpow_ge hσ hn2 c hc'.1
        have hΔ0 : 0 ≤ Δ :=
          (by positivity : 0 ≤ c_σ * (m : ℝ) * (n : ℝ) ^ (σ - 1)).trans hgap
        have hr_prod : ∏ i : Fin c.length, r ^ ((c.partSize i : ℝ) ^ σ) ≤
            r ^ ((n : ℝ) ^ σ) * Real.exp (Lr * Δ) := by
          rw [← Real.rpow_sum_of_pos hr]
          change r ^ Spow ≤ r ^ ((n : ℝ) ^ σ) * Real.exp (Lr * Δ)
          have hrew : Spow = (n : ℝ) ^ σ + (-Δ) := by dsimp only [Δ]; ring
          rw [hrew, Real.rpow_add hr, Real.rpow_neg hr.le, ← Real.inv_rpow hr.le]
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr.le _)
          have h1 : (r⁻¹) ^ Δ ≤ r' ^ Δ := Real.rpow_le_rpow (by positivity) (le_max_left _ _) hΔ0
          have h2 : r' ^ Δ = Real.exp (Lr * Δ) := by
            rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hr'), mul_comm]
          exact h1.trans_eq h2
        have hM_prod : ∏ i : Fin c.length, extendedGevreyM τ σ (c.partSize i) ≤
            extendedGevreyM τ σ n * Real.exp (-τ * Δ * Real.log (n : ℝ)) := by
          have hpos_p : ∀ i : Fin c.length, 0 < extendedGevreyM τ σ (c.partSize i) := fun i ↦
            extendedGevreyM_pos τ σ _
          have hlog_eq : ∏ i : Fin c.length, extendedGevreyM τ σ (c.partSize i) =
              Real.exp (∑ i : Fin c.length, Real.log (extendedGevreyM τ σ (c.partSize i))) := by
            rw [Real.exp_sum]
            exact Finset.prod_congr rfl fun i _ ↦ (Real.exp_log (hpos_p i)).symm
          have hsum_log : ∑ i : Fin c.length, Real.log (extendedGevreyM τ σ (c.partSize i)) ≤
              Real.log (extendedGevreyM τ σ n) - τ * Δ * Real.log (n : ℝ) := by
            have hle_i : ∀ i : Fin c.length, Real.log (extendedGevreyM τ σ (c.partSize i)) ≤
                τ * (c.partSize i : ℝ) ^ σ * Real.log (n : ℝ) := by
              intro i
              rw [log_extendedGevreyM]
              have hpi_le : c.partSize i ≤ n := by
                have := Finset.single_le_sum (f := c.partSize)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
                linarith [orderedFinpartition_sum_partSize c]
              have hlog_i : Real.log (c.partSize i : ℝ) ≤ Real.log (n : ℝ) :=
                Real.log_le_log (Nat.cast_pos.mpr (c.partSize_pos i)) (by exact_mod_cast hpi_le)
              exact mul_le_mul_of_nonneg_left hlog_i (by positivity)
            calc
              ∑ i : Fin c.length, Real.log (extendedGevreyM τ σ (c.partSize i))
                  ≤ ∑ i : Fin c.length, τ * (c.partSize i : ℝ) ^ σ * Real.log (n : ℝ) :=
                    Finset.sum_le_sum fun i _ ↦ hle_i i
              _ = τ * Spow * Real.log (n : ℝ) := by
                    simp only [Spow, Finset.mul_sum, Finset.sum_mul, mul_assoc]
              _ = τ * (n : ℝ) ^ σ * Real.log (n : ℝ) - τ * Δ * Real.log (n : ℝ) := by
                    dsimp only [Δ]; ring
              _ = Real.log (extendedGevreyM τ σ n) - τ * Δ * Real.log (n : ℝ) := by
                    rw [log_extendedGevreyM]
          rw [hlog_eq]
          refine (Real.exp_le_exp.mpr hsum_log).trans_eq ?_
          rw [Real.exp_sub, Real.exp_log (extendedGevreyM_pos τ σ n), div_eq_mul_inv,
            ← Real.exp_neg]
          congr 2; ring
        have hexp_comb : Real.exp (Lr * Δ) * Real.exp (-τ * Δ * Real.log (n : ℝ)) ≤ Em := by
          dsimp only [Em]
          rw [← Real.exp_add, Real.exp_le_exp]
          have hadd : Lr * Δ + (-τ * Δ * Real.log (n : ℝ)) = Δ * (Lr - τ * Real.log (n : ℝ)) := by
            ring
          rw [hadd]
          have h1 : Δ * (Lr - τ * Real.log (n : ℝ)) ≤ Δ * (- ((τ / 2) * Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith) hΔ0
          have h2 : Δ * (- ((τ / 2) * Real.log (n : ℝ))) ≤
              (c_σ * (m : ℝ) * (n : ℝ) ^ (σ - 1)) * (- ((τ / 2) * Real.log (n : ℝ))) := by
            have h3 := mul_le_mul_of_nonneg_right hgap
              (by positivity : 0 ≤ (τ / 2) * Real.log (n : ℝ))
            linarith
          linarith [h1.trans h2]
        have hprod_split : ∏ i : Fin c.length,
            (C₀ * r ^ ((c.partSize i : ℝ) ^ σ) * extendedGevreyM τ σ (c.partSize i)) =
            (∏ _i : Fin c.length, C₀) * (∏ i : Fin c.length, r ^ ((c.partSize i : ℝ) ^ σ)) *
              (∏ i : Fin c.length, extendedGevreyM τ σ (c.partSize i)) := by
          simp only [Finset.prod_mul_distrib]
        let P_ub : ℝ := (C₀' ^ 2) ^ m * (r ^ ((n : ℝ) ^ σ) * Real.exp (Lr * Δ)) *
          (extendedGevreyM τ σ n * Real.exp (-τ * Δ * Real.log (n : ℝ)))
        have hP_ub_nn : 0 ≤ P_ub :=
          mul_nonneg (by positivity) (mul_nonneg (extendedGevreyM_pos _ _ _).le (by positivity))
        have hprod_bd : (∏ _i : Fin c.length, C₀) *
            (∏ i : Fin c.length, r ^ ((c.partSize i : ℝ) ^ σ)) *
            (∏ i : Fin c.length, extendedGevreyM τ σ (c.partSize i)) ≤ P_ub :=
          mul_le_mul (mul_le_mul hC₀_prod hr_prod
            (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity))
            hM_prod (Finset.prod_nonneg fun _ _ ↦ (extendedGevreyM_pos _ _ _).le) (by positivity)
        have hmul1 : M * (c.length.factorial : ℝ) *
            ((∏ _i : Fin c.length, C₀) * (∏ i : Fin c.length, r ^ ((c.partSize i : ℝ) ^ σ)) *
              (∏ i : Fin c.length, extendedGevreyM τ σ (c.partSize i))) ≤
            M * (n : ℝ) ^ (m + 1) * P_ub :=
          mul_le_mul (mul_le_mul_of_nonneg_left hfact hM.le) hprod_bd
            (mul_nonneg (mul_nonneg (by positivity) (by positivity))
              (Finset.prod_nonneg fun _ _ ↦ (extendedGevreyM_pos _ _ _).le))
            (by positivity)
        have hrew : M * (n : ℝ) ^ (m + 1) * P_ub = M0 * ((n : ℝ) ^ (m + 1) * (C₀' ^ 2) ^ m *
            (Real.exp (Lr * Δ) * Real.exp (-τ * Δ * Real.log (n : ℝ)))) := by
          dsimp only [M0, P_ub]; ring
        have hmul2 : M0 * ((n : ℝ) ^ (m + 1) * (C₀' ^ 2) ^ m *
              (Real.exp (Lr * Δ) * Real.exp (-τ * Δ * Real.log (n : ℝ)))) ≤
            M0 * ((n : ℝ) ^ (m + 1) * (C₀' ^ 2) ^ m * Em) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_comb (by positivity)) hM0_nn
        dsimp only [term]
        rw [hprod_split]
        exact hmul1.trans (hrew ▸ hmul2)
      have hcard_exp : (n : ℝ) ^ (2 * m + 2) * ((n : ℝ) ^ (m + 1) * (C₀' ^ 2) ^ m * Em) ≤
          (1 / 2 : ℝ) ^ m := by
        have hn_pow : (n : ℝ) ^ (2 * m + 2) * (n : ℝ) ^ (m + 1) ≤ (n : ℝ) ^ (6 * m) := by
          rw [← pow_add]
          exact pow_le_pow_right₀ (by linarith) (by omega : 2 * m + 2 + (m + 1) ≤ 6 * m)
        have hn6_exp : (n : ℝ) ^ (6 * m) = Real.exp ((m : ℝ) * (6 * Real.log (n : ℝ))) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos, Nat.cast_mul, Nat.cast_ofNat]
          ring_nf
        have hC_exp : (C₀' ^ 2) ^ m = Real.exp ((m : ℝ) * LC) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity : 0 < C₀' ^ 2), mul_comm]
        have hhalf_exp : (1 / 2 : ℝ) ^ m = Real.exp ((m : ℝ) * (-Real.log 2)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div,
            Real.log_inv, mul_comm]
        dsimp only [Em]
        calc
          (n : ℝ) ^ (2 * m + 2) * ((n : ℝ) ^ (m + 1) * (C₀' ^ 2) ^ m *
              Real.exp (- (τ / 2) * c_σ * (m : ℝ) * (n : ℝ) ^ (σ - 1) * Real.log (n : ℝ)))
              = ((n : ℝ) ^ (2 * m + 2) * (n : ℝ) ^ (m + 1)) * (C₀' ^ 2) ^ m *
                  Real.exp (- (τ / 2) * c_σ * (m : ℝ) * (n : ℝ) ^ (σ - 1) *
                    Real.log (n : ℝ)) := by ring
          _ ≤ (n : ℝ) ^ (6 * m) * (C₀' ^ 2) ^ m *
                  Real.exp (- (τ / 2) * c_σ * (m : ℝ) * (n : ℝ) ^ (σ - 1) *
                    Real.log (n : ℝ)) := by gcongr
          _ = Real.exp ((m : ℝ) * (6 * Real.log (n : ℝ) + LC -
                  (τ / 2) * c_σ * (n : ℝ) ^ (σ - 1) * Real.log (n : ℝ))) := by
                rw [hn6_exp, hC_exp, ← Real.exp_add, ← Real.exp_add]
                congr 1; ring
          _ ≤ Real.exp ((m : ℝ) * (-Real.log 2)) := by
                rw [Real.exp_le_exp]
                exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)
          _ = (1 / 2 : ℝ) ^ m := hhalf_exp.symm
      calc
        ∑ c ∈ Sm, term c
            ≤ ∑ _ ∈ Sm, M0 * ((n : ℝ) ^ (m + 1) * (C₀' ^ 2) ^ m * Em) :=
              Finset.sum_le_sum hterm_c
        _ = M0 * ((Sm.card : ℝ) * ((n : ℝ) ^ (m + 1) * (C₀' ^ 2) ^ m * Em)) := by
              simp [nsmul_eq_mul]; ring
        _ ≤ M0 * ((n : ℝ) ^ (2 * m + 2) * ((n : ℝ) ^ (m + 1) * (C₀' ^ 2) ^ m * Em)) := by
              gcongr
              exact_mod_cast hSm_card
        _ ≤ M0 * (1 / 2 : ℝ) ^ m := mul_le_mul_of_nonneg_left hcard_exp hM0_nn
    have hS₂_le : ∑ c ∈ S₂, term c ≤ M0 := by
      calc
        ∑ c ∈ S₂, term c
            = ∑ m ∈ Finset.Icc 1 (n - 1),
                ∑ c ∈ S₂.filter (fun c ↦ n - Finset.univ.sup c.partSize = m), term c := hfib
        _ ≤ ∑ m ∈ Finset.Icc 1 (n - 1), M0 * (1 / 2 : ℝ) ^ m := Finset.sum_le_sum hslice
        _ = M0 * ∑ m ∈ Finset.Icc 1 (n - 1), (1 / 2 : ℝ) ^ m := (Finset.mul_sum _ _ _).symm
        _ ≤ M0 * 1 := mul_le_mul_of_nonneg_left (sum_one_half_pow_le_one (n - 1)) hM0_nn
        _ = M0 := mul_one _
    rw [hsplit_sum]
    dsimp only [M0] at hS₁_le hS₂_le
    linarith [hS₁_le, hS₂_le]
  let finMax : ℝ := (Finset.range N₀).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
    fun n ↦ B n / (r ^ ((n : ℝ) ^ σ) * extendedGevreyM τ σ n)
  refine ⟨max (M * C₀ + M) finMax, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun n x hx ↦ ?_⟩
  refine (hB n x hx).trans ?_
  by_cases hn : N₀ ≤ n
  · refine (hasymp n hn).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le _))
      (extendedGevreyM_pos τ σ n).le
  · have hmem : n ∈ Finset.range N₀ := Finset.mem_range.mpr (by omega)
    have hden : 0 < r ^ ((n : ℝ) ^ σ) * extendedGevreyM τ σ n :=
      mul_pos (Real.rpow_pos_of_pos hr _) (extendedGevreyM_pos τ σ n)
    have hle : B n / (r ^ ((n : ℝ) ^ σ) * extendedGevreyM τ σ n) ≤ max (M * C₀ + M) finMax :=
      (Finset.le_sup' (fun k ↦ B k / (r ^ ((k : ℝ) ^ σ) * extendedGevreyM τ σ k)) hmem).trans
        (le_max_right _ _)
    exact ((div_le_iff₀ hden).mp hle).trans_eq (by ring)

end CoreBound

/-! ### 5. Main Superposition Theorems (Proposition 2.4 `iii)`) -/

section MainTheorems

variable {d : ℕ} {τ σ : ℝ}

/-- Proposition 2.4 `iii)` (Roumieu): $\mathcal{E}_{\{\tau,\sigma\}}(\mathbb{R}^d;\mathbb{C})$
is closed under left composition with any entire function $F : \mathbb{C} \to \mathbb{C}$ for
$\tau > 0$ and $\sigma > 1$. -/
theorem ExtendedGevreyRoumieu.comp_entire (hτ : 0 < τ) (hσ : 1 < σ)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {f : (Fin d → ℝ) → ℂ}
    (hf : ExtendedGevreyRoumieu τ σ f) : ExtendedGevreyRoumieu τ σ (F ∘ f) := by
  have hσ1 : 1 ≤ σ := hσ.le
  have hFr : ContDiff ℝ ∞ F := hF.contDiff.restrict_scalars ℝ
  refine ⟨hFr.comp hf.1, fun K hK ↦ ?_⟩
  obtain ⟨C₀, hC₀, h₀, hh₀, hbd⟩ := hf.2 K hK
  let r : ℝ := max ((max (d : ℝ) 1) * h₀) 1
  have hr : 0 < r := zero_lt_one.trans_le (le_max_right _ _)
  have hfd : ∀ (p : ℕ), ∀ x ∈ K, ‖iteratedFDeriv ℝ p f x‖ ≤
      C₀ * r ^ ((p : ℝ) ^ σ) * extendedGevreyM τ σ p := by
    intro p x hx
    have hnorm := norm_iteratedFDeriv_le_of_partialDerivVec (n := p)
      (B := C₀ * h₀ ^ ((p : ℝ) ^ σ) * extendedGevreyM τ σ p)
      (hf.1.contDiffAt.of_le (by simp)) (fun α hα ↦ hα ▸ hbd α x hx)
    have hdp : (d : ℝ) ^ p ≤ (max (d : ℝ) 1) ^ ((p : ℝ) ^ σ) := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg d) (le_max_left _ 1) p).trans ?_
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (le_max_right _ 1) ?_
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp [Real.zero_rpow (zero_lt_one.trans hσ).ne']
      · exact (Real.rpow_one (p : ℝ)).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp) hσ1)
    have hrpow : (max (d : ℝ) 1 * h₀) ^ ((p : ℝ) ^ σ) ≤ r ^ ((p : ℝ) ^ σ) :=
      Real.rpow_le_rpow (by positivity) (le_max_left _ 1) (by positivity)
    calc
      ‖iteratedFDeriv ℝ p f x‖
          ≤ (d : ℝ) ^ p * (C₀ * h₀ ^ ((p : ℝ) ^ σ) * extendedGevreyM τ σ p) := hnorm
      _ ≤ (max (d : ℝ) 1) ^ ((p : ℝ) ^ σ) * (C₀ * h₀ ^ ((p : ℝ) ^ σ) * extendedGevreyM τ σ p) :=
          mul_le_mul_of_nonneg_right hdp
            (mul_nonneg (mul_nonneg hC₀.le (by positivity)) (extendedGevreyM_pos τ σ p).le)
      _ = C₀ * (max (d : ℝ) 1 * h₀) ^ ((p : ℝ) ^ σ) * extendedGevreyM τ σ p := by
          rw [Real.mul_rpow (by positivity) hh₀.le]; ring
      _ ≤ C₀ * r ^ ((p : ℝ) ^ σ) * extendedGevreyM τ σ p :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hC₀.le)
            (extendedGevreyM_pos τ σ p).le
  obtain ⟨C, hC, hcomp⟩ := exists_const_comp_entire_bound hτ hσ hF hf.1 hK hC₀ hr hfd
  exact ⟨C, hC, r, hr, fun α x hx ↦
    (norm_partialDerivVec_le_norm_iteratedFDeriv α (F ∘ f) x).trans (hcomp α.degree x hx)⟩

/-- Proposition 2.4 `iii)` (Beurling): $\mathcal{E}_{(\tau,\sigma)}(\mathbb{R}^d;\mathbb{C})$
is closed under left composition with any entire function $F : \mathbb{C} \to \mathbb{C}$ for
$\tau > 0$ and $\sigma > 1$. -/
theorem ExtendedGevreyBeurling.comp_entire (hτ : 0 < τ) (hσ : 1 < σ)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {f : (Fin d → ℝ) → ℂ}
    (hf : ExtendedGevreyBeurling τ σ f) : ExtendedGevreyBeurling τ σ (F ∘ f) := by
  have hσ1 : 1 ≤ σ := hσ.le
  have hFr : ContDiff ℝ ∞ F := hF.contDiff.restrict_scalars ℝ
  refine ⟨hFr.comp hf.1, fun K hK h hh ↦ ?_⟩
  let r : ℝ := min h 1
  have hr : 0 < r := lt_min hh zero_lt_one
  let d' : ℝ := max (d : ℝ) 1
  have hd' : 0 < d' := zero_lt_one.trans_le (le_max_right _ _)
  let h₀ : ℝ := r / d'
  have hh₀ : 0 < h₀ := div_pos hr hd'
  obtain ⟨C₀, hC₀, hbd⟩ := hf.2 K hK h₀ hh₀
  have hfd : ∀ (p : ℕ), ∀ x ∈ K, ‖iteratedFDeriv ℝ p f x‖ ≤
      C₀ * r ^ ((p : ℝ) ^ σ) * extendedGevreyM τ σ p := by
    intro p x hx
    have hnorm := norm_iteratedFDeriv_le_of_partialDerivVec (n := p)
      (B := C₀ * h₀ ^ ((p : ℝ) ^ σ) * extendedGevreyM τ σ p)
      (hf.1.contDiffAt.of_le (by simp)) (fun α hα ↦ hα ▸ hbd α x hx)
    have hdp : (d : ℝ) ^ p ≤ d' ^ ((p : ℝ) ^ σ) := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg d) (le_max_left _ 1) p).trans ?_
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (le_max_right _ 1) ?_
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp [Real.zero_rpow (zero_lt_one.trans hσ).ne']
      · exact (Real.rpow_one (p : ℝ)).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp) hσ1)
    calc
      ‖iteratedFDeriv ℝ p f x‖
          ≤ (d : ℝ) ^ p * (C₀ * h₀ ^ ((p : ℝ) ^ σ) * extendedGevreyM τ σ p) := hnorm
      _ ≤ d' ^ ((p : ℝ) ^ σ) * (C₀ * h₀ ^ ((p : ℝ) ^ σ) * extendedGevreyM τ σ p) :=
          mul_le_mul_of_nonneg_right hdp
            (mul_nonneg (mul_nonneg hC₀.le (by positivity)) (extendedGevreyM_pos τ σ p).le)
      _ = C₀ * (d' * h₀) ^ ((p : ℝ) ^ σ) * extendedGevreyM τ σ p := by
          rw [Real.mul_rpow hd'.le hh₀.le]; ring
      _ = C₀ * r ^ ((p : ℝ) ^ σ) * extendedGevreyM τ σ p := by
          simp only [h₀, mul_div_cancel₀ _ hd'.ne']
  obtain ⟨C, hC, hcomp⟩ := exists_const_comp_entire_bound hτ hσ hF hf.1 hK hC₀ hr hfd
  refine ⟨C, hC, fun α x hx ↦ ?_⟩
  refine (norm_partialDerivVec_le_norm_iteratedFDeriv α (F ∘ f) x).trans
    ((hcomp α.degree x hx).trans ?_)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC.le)
    (extendedGevreyM_pos τ σ α.degree).le
  exact Real.rpow_le_rpow hr.le (min_le_left h 1) (by positivity)

/-- Proposition 2.4 `iii)` (Roumieu intersection): $\mathcal{E}_{\{\sigma\}}(\mathbb{R}^d;
\mathbb{C})$ is closed under left composition with entire functions for $\sigma > 1$. -/
theorem ExtendedGevreyRoumieuInter.comp_entire (hσ : 1 < σ)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {f : (Fin d → ℝ) → ℂ}
    (hf : ExtendedGevreyRoumieuInter σ f) : ExtendedGevreyRoumieuInter σ (F ∘ f) :=
  fun τ hτ ↦ (hf τ hτ).comp_entire hτ hσ hF

/-- Proposition 2.4 `iii)` (Beurling intersection): $\mathcal{E}_{(\sigma)}(\mathbb{R}^d;
\mathbb{C})$ is closed under left composition with entire functions for $\sigma > 1$. -/
theorem ExtendedGevreyBeurlingInter.comp_entire (hσ : 1 < σ)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {f : (Fin d → ℝ) → ℂ}
    (hf : ExtendedGevreyBeurlingInter σ f) : ExtendedGevreyBeurlingInter σ (F ∘ f) :=
  fun τ hτ ↦ (hf τ hτ).comp_entire hτ hσ hF

/-- Real-part superposition of a real-valued $\mathcal{E}_{\{\tau,\sigma\}}$ function with an
entire function $F : \mathbb{C} \to \mathbb{C}$. -/
theorem ExtendedGevreyRoumieu.comp_re_of_entire (hτ : 0 < τ) (hσ : 1 < σ)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {f : (Fin d → ℝ) → ℝ}
    (hf : ExtendedGevreyRoumieu τ σ f) :
    ExtendedGevreyRoumieu τ σ (fun x ↦ (F (f x : ℂ)).re) :=
  ((hf.comp_continuousLinearMap Complex.ofRealCLM).comp_entire hτ hσ hF).comp_continuousLinearMap
    Complex.reCLM

/-- Real-part superposition of a real-valued $\mathcal{E}_{(\tau,\sigma)}$ function with an
entire function $F : \mathbb{C} \to \mathbb{C}$. -/
theorem ExtendedGevreyBeurling.comp_re_of_entire (hτ : 0 < τ) (hσ : 1 < σ)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {f : (Fin d → ℝ) → ℝ}
    (hf : ExtendedGevreyBeurling τ σ f) :
    ExtendedGevreyBeurling τ σ (fun x ↦ (F (f x : ℂ)).re) :=
  ((hf.comp_continuousLinearMap Complex.ofRealCLM).comp_entire hτ hσ hF).comp_continuousLinearMap
    Complex.reCLM

/-- Real-part superposition in $\mathcal{E}_{\{\sigma\}}$. -/
theorem ExtendedGevreyRoumieuInter.comp_re_of_entire (hσ : 1 < σ)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {f : (Fin d → ℝ) → ℝ}
    (hf : ExtendedGevreyRoumieuInter σ f) :
    ExtendedGevreyRoumieuInter σ (fun x ↦ (F (f x : ℂ)).re) :=
  fun τ hτ ↦ (hf τ hτ).comp_re_of_entire hτ hσ hF

/-- Real-part superposition in $\mathcal{E}_{(\sigma)}$. -/
theorem ExtendedGevreyBeurlingInter.comp_re_of_entire (hσ : 1 < σ)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {f : (Fin d → ℝ) → ℝ}
    (hf : ExtendedGevreyBeurlingInter σ f) :
    ExtendedGevreyBeurlingInter σ (fun x ↦ (F (f x : ℂ)).re) :=
  fun τ hτ ↦ (hf τ hτ).comp_re_of_entire hτ hσ hF

/-- Real-valued superposition in $\mathcal{E}_{\{\tau,\sigma\}}$ for a function $g : \mathbb{R}
\to \mathbb{R}$ extending to an entire function $F : \mathbb{C} \to \mathbb{C}$. -/
theorem ExtendedGevreyRoumieu.comp_real_of_entire (hτ : 0 < τ) (hσ : 1 < σ)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {g : ℝ → ℝ}
    (hg : ∀ t : ℝ, (g t : ℂ) = F (t : ℂ)) {f : (Fin d → ℝ) → ℝ}
    (hf : ExtendedGevreyRoumieu τ σ f) : ExtendedGevreyRoumieu τ σ (g ∘ f) := by
  have hfun : g ∘ f = fun x ↦ (F (f x : ℂ)).re := by
    ext x
    rw [Function.comp_apply, ← Complex.ofReal_re (g (f x)), hg (f x)]
  exact hfun ▸ hf.comp_re_of_entire hτ hσ hF

/-- Real-valued superposition in $\mathcal{E}_{(\tau,\sigma)}$ for a function $g : \mathbb{R}
\to \mathbb{R}$ extending to an entire function $F : \mathbb{C} \to \mathbb{C}$. -/
theorem ExtendedGevreyBeurling.comp_real_of_entire (hτ : 0 < τ) (hσ : 1 < σ)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {g : ℝ → ℝ}
    (hg : ∀ t : ℝ, (g t : ℂ) = F (t : ℂ)) {f : (Fin d → ℝ) → ℝ}
    (hf : ExtendedGevreyBeurling τ σ f) : ExtendedGevreyBeurling τ σ (g ∘ f) := by
  have hfun : g ∘ f = fun x ↦ (F (f x : ℂ)).re := by
    ext x
    rw [Function.comp_apply, ← Complex.ofReal_re (g (f x)), hg (f x)]
  exact hfun ▸ hf.comp_re_of_entire hτ hσ hF

/-- Real-valued superposition in $\mathcal{E}_{\{\sigma\}}$. -/
theorem ExtendedGevreyRoumieuInter.comp_real_of_entire (hσ : 1 < σ)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {g : ℝ → ℝ}
    (hg : ∀ t : ℝ, (g t : ℂ) = F (t : ℂ)) {f : (Fin d → ℝ) → ℝ}
    (hf : ExtendedGevreyRoumieuInter σ f) : ExtendedGevreyRoumieuInter σ (g ∘ f) :=
  fun τ hτ ↦ (hf τ hτ).comp_real_of_entire hτ hσ hF hg

/-- Real-valued superposition in $\mathcal{E}_{(\sigma)}$. -/
theorem ExtendedGevreyBeurlingInter.comp_real_of_entire (hσ : 1 < σ)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {g : ℝ → ℝ}
    (hg : ∀ t : ℝ, (g t : ℂ) = F (t : ℂ)) {f : (Fin d → ℝ) → ℝ}
    (hf : ExtendedGevreyBeurlingInter σ f) : ExtendedGevreyBeurlingInter σ (g ∘ f) :=
  fun τ hτ ↦ (hf τ hτ).comp_real_of_entire hτ hσ hF hg

end MainTheorems

/-! ### 6. Trigonometric, Exponential, and 1D Convenience Wrappers -/

section ElementaryWrappers

variable {d : ℕ} {τ σ : ℝ}

theorem ExtendedGevreyRoumieu.sin (hτ : 0 < τ) (hσ : 1 < σ) {f : (Fin d → ℝ) → ℝ}
    (hf : ExtendedGevreyRoumieu τ σ f) :
    ExtendedGevreyRoumieu τ σ (fun x ↦ Real.sin (f x)) :=
  hf.comp_real_of_entire hτ hσ Complex.differentiable_sin Complex.ofReal_sin

theorem ExtendedGevreyBeurling.sin (hτ : 0 < τ) (hσ : 1 < σ) {f : (Fin d → ℝ) → ℝ}
    (hf : ExtendedGevreyBeurling τ σ f) :
    ExtendedGevreyBeurling τ σ (fun x ↦ Real.sin (f x)) :=
  hf.comp_real_of_entire hτ hσ Complex.differentiable_sin Complex.ofReal_sin

theorem ExtendedGevreyRoumieuInter.sin (hσ : 1 < σ) {f : (Fin d → ℝ) → ℝ}
    (hf : ExtendedGevreyRoumieuInter σ f) :
    ExtendedGevreyRoumieuInter σ (fun x ↦ Real.sin (f x)) :=
  fun τ hτ ↦ (hf τ hτ).sin hτ hσ

theorem ExtendedGevreyBeurlingInter.sin (hσ : 1 < σ) {f : (Fin d → ℝ) → ℝ}
    (hf : ExtendedGevreyBeurlingInter σ f) :
    ExtendedGevreyBeurlingInter σ (fun x ↦ Real.sin (f x)) :=
  fun τ hτ ↦ (hf τ hτ).sin hτ hσ

theorem ExtendedGevreyRoumieu.cos (hτ : 0 < τ) (hσ : 1 < σ) {f : (Fin d → ℝ) → ℝ}
    (hf : ExtendedGevreyRoumieu τ σ f) :
    ExtendedGevreyRoumieu τ σ (fun x ↦ Real.cos (f x)) :=
  hf.comp_real_of_entire hτ hσ Complex.differentiable_cos Complex.ofReal_cos

theorem ExtendedGevreyBeurling.cos (hτ : 0 < τ) (hσ : 1 < σ) {f : (Fin d → ℝ) → ℝ}
    (hf : ExtendedGevreyBeurling τ σ f) :
    ExtendedGevreyBeurling τ σ (fun x ↦ Real.cos (f x)) :=
  hf.comp_real_of_entire hτ hσ Complex.differentiable_cos Complex.ofReal_cos

theorem ExtendedGevreyRoumieuInter.cos (hσ : 1 < σ) {f : (Fin d → ℝ) → ℝ}
    (hf : ExtendedGevreyRoumieuInter σ f) :
    ExtendedGevreyRoumieuInter σ (fun x ↦ Real.cos (f x)) :=
  fun τ hτ ↦ (hf τ hτ).cos hτ hσ

theorem ExtendedGevreyBeurlingInter.cos (hσ : 1 < σ) {f : (Fin d → ℝ) → ℝ}
    (hf : ExtendedGevreyBeurlingInter σ f) :
    ExtendedGevreyBeurlingInter σ (fun x ↦ Real.cos (f x)) :=
  fun τ hτ ↦ (hf τ hτ).cos hτ hσ

theorem ExtendedGevreyRoumieu.exp (hτ : 0 < τ) (hσ : 1 < σ) {f : (Fin d → ℝ) → ℝ}
    (hf : ExtendedGevreyRoumieu τ σ f) :
    ExtendedGevreyRoumieu τ σ (fun x ↦ Real.exp (f x)) :=
  hf.comp_real_of_entire hτ hσ Complex.differentiable_exp Complex.ofReal_exp

theorem ExtendedGevreyBeurling.exp (hτ : 0 < τ) (hσ : 1 < σ) {f : (Fin d → ℝ) → ℝ}
    (hf : ExtendedGevreyBeurling τ σ f) :
    ExtendedGevreyBeurling τ σ (fun x ↦ Real.exp (f x)) :=
  hf.comp_real_of_entire hτ hσ Complex.differentiable_exp Complex.ofReal_exp

theorem ExtendedGevreyRoumieuInter.exp (hσ : 1 < σ) {f : (Fin d → ℝ) → ℝ}
    (hf : ExtendedGevreyRoumieuInter σ f) :
    ExtendedGevreyRoumieuInter σ (fun x ↦ Real.exp (f x)) :=
  fun τ hτ ↦ (hf τ hτ).exp hτ hσ

theorem ExtendedGevreyBeurlingInter.exp (hσ : 1 < σ) {f : (Fin d → ℝ) → ℝ}
    (hf : ExtendedGevreyBeurlingInter σ f) :
    ExtendedGevreyBeurlingInter σ (fun x ↦ Real.exp (f x)) :=
  fun τ hτ ↦ (hf τ hτ).exp hτ hσ

theorem ExtendedGevreyRoumieu.cexp (hτ : 0 < τ) (hσ : 1 < σ) {f : (Fin d → ℝ) → ℂ}
    (hf : ExtendedGevreyRoumieu τ σ f) :
    ExtendedGevreyRoumieu τ σ (fun x ↦ Complex.exp (f x)) :=
  hf.comp_entire hτ hσ Complex.differentiable_exp

theorem ExtendedGevreyBeurling.cexp (hτ : 0 < τ) (hσ : 1 < σ) {f : (Fin d → ℝ) → ℂ}
    (hf : ExtendedGevreyBeurling τ σ f) :
    ExtendedGevreyBeurling τ σ (fun x ↦ Complex.exp (f x)) :=
  hf.comp_entire hτ hσ Complex.differentiable_exp

theorem ExtendedGevreyRoumieuInter.cexp (hσ : 1 < σ) {f : (Fin d → ℝ) → ℂ}
    (hf : ExtendedGevreyRoumieuInter σ f) :
    ExtendedGevreyRoumieuInter σ (fun x ↦ Complex.exp (f x)) :=
  fun τ hτ ↦ (hf τ hτ).cexp hτ hσ

theorem ExtendedGevreyBeurlingInter.cexp (hσ : 1 < σ) {f : (Fin d → ℝ) → ℂ}
    (hf : ExtendedGevreyBeurlingInter σ f) :
    ExtendedGevreyBeurlingInter σ (fun x ↦ Complex.exp (f x)) :=
  fun τ hτ ↦ (hf τ hτ).cexp hτ hσ

theorem ExtendedGevreyRoumieu.sin_comp (hτ : 0 < τ) (hσ : 1 < σ) {f : ℝ → ℝ}
    (hf : ExtendedGevreyRoumieu τ σ (fun1D f)) :
    ExtendedGevreyRoumieu τ σ (fun1D (fun t ↦ Real.sin (f t))) :=
  hf.sin hτ hσ

theorem ExtendedGevreyBeurling.sin_comp (hτ : 0 < τ) (hσ : 1 < σ) {f : ℝ → ℝ}
    (hf : ExtendedGevreyBeurling τ σ (fun1D f)) :
    ExtendedGevreyBeurling τ σ (fun1D (fun t ↦ Real.sin (f t))) :=
  hf.sin hτ hσ

theorem ExtendedGevreyRoumieuInter.sin_comp (hσ : 1 < σ) {f : ℝ → ℝ}
    (hf : ExtendedGevreyRoumieuInter σ (fun1D f)) :
    ExtendedGevreyRoumieuInter σ (fun1D (fun t ↦ Real.sin (f t))) :=
  hf.sin hσ

theorem ExtendedGevreyBeurlingInter.sin_comp (hσ : 1 < σ) {f : ℝ → ℝ}
    (hf : ExtendedGevreyBeurlingInter σ (fun1D f)) :
    ExtendedGevreyBeurlingInter σ (fun1D (fun t ↦ Real.sin (f t))) :=
  hf.sin hσ

theorem ExtendedGevreyRoumieu.cos_comp (hτ : 0 < τ) (hσ : 1 < σ) {f : ℝ → ℝ}
    (hf : ExtendedGevreyRoumieu τ σ (fun1D f)) :
    ExtendedGevreyRoumieu τ σ (fun1D (fun t ↦ Real.cos (f t))) :=
  hf.cos hτ hσ

theorem ExtendedGevreyBeurling.cos_comp (hτ : 0 < τ) (hσ : 1 < σ) {f : ℝ → ℝ}
    (hf : ExtendedGevreyBeurling τ σ (fun1D f)) :
    ExtendedGevreyBeurling τ σ (fun1D (fun t ↦ Real.cos (f t))) :=
  hf.cos hτ hσ

theorem ExtendedGevreyRoumieuInter.cos_comp (hσ : 1 < σ) {f : ℝ → ℝ}
    (hf : ExtendedGevreyRoumieuInter σ (fun1D f)) :
    ExtendedGevreyRoumieuInter σ (fun1D (fun t ↦ Real.cos (f t))) :=
  hf.cos hσ

theorem ExtendedGevreyBeurlingInter.cos_comp (hσ : 1 < σ) {f : ℝ → ℝ}
    (hf : ExtendedGevreyBeurlingInter σ (fun1D f)) :
    ExtendedGevreyBeurlingInter σ (fun1D (fun t ↦ Real.cos (f t))) :=
  hf.cos hσ

theorem ExtendedGevreyRoumieu.exp_comp (hτ : 0 < τ) (hσ : 1 < σ) {f : ℝ → ℝ}
    (hf : ExtendedGevreyRoumieu τ σ (fun1D f)) :
    ExtendedGevreyRoumieu τ σ (fun1D (fun t ↦ Real.exp (f t))) :=
  hf.exp hτ hσ

theorem ExtendedGevreyBeurling.exp_comp (hτ : 0 < τ) (hσ : 1 < σ) {f : ℝ → ℝ}
    (hf : ExtendedGevreyBeurling τ σ (fun1D f)) :
    ExtendedGevreyBeurling τ σ (fun1D (fun t ↦ Real.exp (f t))) :=
  hf.exp hτ hσ

theorem ExtendedGevreyRoumieuInter.exp_comp (hσ : 1 < σ) {f : ℝ → ℝ}
    (hf : ExtendedGevreyRoumieuInter σ (fun1D f)) :
    ExtendedGevreyRoumieuInter σ (fun1D (fun t ↦ Real.exp (f t))) :=
  hf.exp hσ

theorem ExtendedGevreyBeurlingInter.exp_comp (hσ : 1 < σ) {f : ℝ → ℝ}
    (hf : ExtendedGevreyBeurlingInter σ (fun1D f)) :
    ExtendedGevreyBeurlingInter σ (fun1D (fun t ↦ Real.exp (f t))) :=
  hf.exp hσ

theorem ExtendedGevreyRoumieu.complex_exp_comp (hτ : 0 < τ) (hσ : 1 < σ) {f : ℝ → ℂ}
    (hf : ExtendedGevreyRoumieu τ σ (fun1D f)) :
    ExtendedGevreyRoumieu τ σ (fun1D (fun t ↦ Complex.exp (f t))) :=
  hf.cexp hτ hσ

theorem ExtendedGevreyBeurling.complex_exp_comp (hτ : 0 < τ) (hσ : 1 < σ) {f : ℝ → ℂ}
    (hf : ExtendedGevreyBeurling τ σ (fun1D f)) :
    ExtendedGevreyBeurling τ σ (fun1D (fun t ↦ Complex.exp (f t))) :=
  hf.cexp hτ hσ

theorem ExtendedGevreyRoumieuInter.complex_exp_comp (hσ : 1 < σ) {f : ℝ → ℂ}
    (hf : ExtendedGevreyRoumieuInter σ (fun1D f)) :
    ExtendedGevreyRoumieuInter σ (fun1D (fun t ↦ Complex.exp (f t))) :=
  hf.cexp hσ

theorem ExtendedGevreyBeurlingInter.complex_exp_comp (hσ : 1 < σ) {f : ℝ → ℂ}
    (hf : ExtendedGevreyBeurlingInter σ (fun1D f)) :
    ExtendedGevreyBeurlingInter σ (fun1D (fun t ↦ Complex.exp (f t))) :=
  hf.cexp hσ

end ElementaryWrappers

end Papers.arxiv_2402_16426
