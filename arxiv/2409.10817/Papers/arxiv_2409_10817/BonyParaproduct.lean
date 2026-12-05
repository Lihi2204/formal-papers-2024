module

public import Papers.arxiv_2409_10817.DyadicSynthesis

import PaperLib.Analysis.ParadifferentialPropagation.Paraproduct
import PaperLib.Analysis.ParadifferentialPropagation.SpectralPairing
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Bony's Paraproduct, Resonant Product, and Proposition 2.2 (`arXiv:2409.10817v1`)

This module formalizes Bony's paraproduct $f \prec g$, resonant product $f \odot g$, and
Proposition 2.2 (`prp:paraproduct`, citing \cite[Theorems 2.82 and 2.85]{BCD11}) from Section 2
of Masato Hoshino's *"A note on the Taylor estimates of iterated paraproducts"*
(`arXiv:2409.10817v1`):

* `distrMul`: canonical $L^p$-consistent product of tempered distributions in $\mathcal{S}'$.
* `bonyParaproduct`, `bonyResonant`, `bonyMul`: $f \prec g$, $f \odot g$, and the full Bony sum
  $f \prec g + g \prec f + f \odot g$.
* `bonyParaproduct_memLPBesov_of_pos`, `bonyParaproduct_memLPBesov_of_neg`,
  `bonyResonant_memLPBesov`: Proposition 2.2 (`prp:paraproduct`), using the sharp repaired
  integrability index $q_2$ in the $\alpha > 0$ case (`q = q₂` when $\alpha > 0$; see
  `README.md#formalization-notes` for why $1/q = 1/q_1 + 1/q_2$ only holds when $q_1 = \infty$ or
  $\alpha < 0$).
-/

public section

noncomputable section

open Distribution Filter FourierTransform MeasureTheory Metric ProbabilityTheory
open SchwartzMap TauCeti TemperedDistribution Topology
open scoped ContDiff ENNReal NNReal SchwartzMap

namespace Papers.arxiv_2409_10817

section DistrMul

variable {d : ℕ}

private def lpHolderProd {p₁ p₂ : ℝ≥0∞} (p : ℝ≥0∞) [p₁.HolderTriple p₂ p]
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    (uL : Lp ℂ p₁ (volume : Measure (CoordinateSpace d)))
    (vL : Lp ℂ p₂ (volume : Measure (CoordinateSpace d))) :
    𝓢'(CoordinateSpace d, ℂ) :=
  ((ContinuousLinearMap.mul ℂ ℂ).holderL volume p₁ p₂ p uL vL :
    Lp ℂ p (volume : Measure (CoordinateSpace d)))

private theorem opNorm_mul_le_one :
    ‖(ContinuousLinearMap.mul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦ by
      simp

private theorem lpHolderProd_congr {p₁ p₂ p p₁' p₂' p' : ℝ≥0∞}
    [p₁.HolderTriple p₂ p] [p₁'.HolderTriple p₂' p']
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    [Fact (1 ≤ p₁')] [Fact (1 ≤ p₂')] [Fact (1 ≤ p')]
    {uL : Lp ℂ p₁ (volume : Measure (CoordinateSpace d))}
    {vL : Lp ℂ p₂ (volume : Measure (CoordinateSpace d))}
    {uL' : Lp ℂ p₁' (volume : Measure (CoordinateSpace d))}
    {vL' : Lp ℂ p₂' (volume : Measure (CoordinateSpace d))}
    (hu : (uL : 𝓢'(CoordinateSpace d, ℂ)) = (uL' : 𝓢'(CoordinateSpace d, ℂ)))
    (hv : (vL : 𝓢'(CoordinateSpace d, ℂ)) = (vL' : 𝓢'(CoordinateSpace d, ℂ))) :
    lpHolderProd p uL vL = lpHolderProd p' uL' vL' := by
  have hae_u : (uL : CoordinateSpace d → ℂ) =ᵐ[volume] (uL' : CoordinateSpace d → ℂ) :=
    Lp.ae_eq_of_toTemperedDistribution_apply_eq uL
      ((Lp.memLp uL').locallyIntegrable (Fact.out : 1 ≤ p₁')) fun ψ ↦ by
      rw [hu, Lp.toTemperedDistribution_apply]
  have hae_v : (vL : CoordinateSpace d → ℂ) =ᵐ[volume] (vL' : CoordinateSpace d → ℂ) :=
    Lp.ae_eq_of_toTemperedDistribution_apply_eq vL
      ((Lp.memLp vL').locallyIntegrable (Fact.out : 1 ≤ p₂')) fun ψ ↦ by
      rw [hv, Lp.toTemperedDistribution_apply]
  ext ψ
  simp only [lpHolderProd, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := p) uL vL,
    (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := p') uL' vL',
    hae_u, hae_v] with x hx₁ hx₂ hxu hxv
  dsimp only [ContinuousLinearMap.mul_apply'] at hx₁ hx₂
  rw [ContinuousLinearMap.holderL_apply_apply, ContinuousLinearMap.holderL_apply_apply,
    hx₁, hx₂, hxu, hxv]

private def HasLpMulRep (u v : 𝓢'(CoordinateSpace d, ℂ)) : Prop :=
  ∃ (p₁ p₂ p : ℝ≥0∞) (_ : p₁.HolderTriple p₂ p) (_ : Fact (1 ≤ p₁)) (_ : Fact (1 ≤ p₂))
      (_ : Fact (1 ≤ p)) (uL : Lp ℂ p₁ (volume : Measure (CoordinateSpace d)))
      (vL : Lp ℂ p₂ (volume : Measure (CoordinateSpace d))),
      (uL : 𝓢'(CoordinateSpace d, ℂ)) = u ∧ (vL : 𝓢'(CoordinateSpace d, ℂ)) = v

/-- Canonical product of tempered distributions represented in conjugate $L^{p_1} \times L^{p_2}$
spaces (matching `BonyDecomposition.lpHolder` cleanly across exponents). -/
def distrMul (u v : 𝓢'(CoordinateSpace d, ℂ)) : 𝓢'(CoordinateSpace d, ℂ) := by
  classical
  exact if h : HasLpMulRep u v then
    let p₁ := h.choose
    let p₂ := h.choose_spec.choose
    let p := h.choose_spec.choose_spec.choose
    have : p₁.HolderTriple p₂ p := h.choose_spec.choose_spec.choose_spec.choose
    have : Fact (1 ≤ p₁) := h.choose_spec.choose_spec.choose_spec.choose_spec.choose
    have : Fact (1 ≤ p₂) := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
    have : Fact (1 ≤ p) :=
      h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
    let hrest :=
      h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    lpHolderProd p hrest.choose hrest.choose_spec.choose
  else 0

/-- Identification of `distrMul u v` with `(mul.holderL ... uL vL : 𝓢')` for any $L^{p_1}$ and
$L^{p_2}$ representatives `uL`, `vL`. -/
theorem distrMul_eq_holderL {p₁ p₂ p : ℝ≥0∞} [hp : p₁.HolderTriple p₂ p]
    [hp₁ : Fact (1 ≤ p₁)] [hp₂ : Fact (1 ≤ p₂)] [hp₀ : Fact (1 ≤ p)]
    {uL : Lp ℂ p₁ (volume : Measure (CoordinateSpace d))}
    {vL : Lp ℂ p₂ (volume : Measure (CoordinateSpace d))}
    {u v : 𝓢'(CoordinateSpace d, ℂ)}
    (hu : (uL : 𝓢'(CoordinateSpace d, ℂ)) = u)
    (hv : (vL : 𝓢'(CoordinateSpace d, ℂ)) = v) :
    distrMul u v =
      ((ContinuousLinearMap.mul ℂ ℂ).holderL volume p₁ p₂ p uL vL :
        Lp ℂ p (volume : Measure (CoordinateSpace d))) := by
  classical
  have hrep : HasLpMulRep u v := ⟨p₁, p₂, p, hp, hp₁, hp₂, hp₀, uL, vL, hu, hv⟩
  dsimp only [distrMul]
  rw [dite_eq_left_of_eq_true (eq_true hrep)]
  let p₁' := hrep.choose
  let p₂' := hrep.choose_spec.choose
  let p' := hrep.choose_spec.choose_spec.choose
  have : p₁'.HolderTriple p₂' p' := hrep.choose_spec.choose_spec.choose_spec.choose
  have : Fact (1 ≤ p₁') := hrep.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have : Fact (1 ≤ p₂') := hrep.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have : Fact (1 ≤ p') :=
    hrep.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hrest :=
    hrep.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hu' : (hrest.choose : 𝓢'(CoordinateSpace d, ℂ)) = (uL : 𝓢'(CoordinateSpace d, ℂ)) :=
    hrest.choose_spec.choose_spec.1.trans hu.symm
  have hv' : (hrest.choose_spec.choose : 𝓢'(CoordinateSpace d, ℂ)) =
      (vL : 𝓢'(CoordinateSpace d, ℂ)) :=
    hrest.choose_spec.choose_spec.2.trans hv.symm
  exact lpHolderProd_congr hu' hv'

/-- Pointwise multiplication identification of `distrMul` for $L^\infty$ functions. -/
theorem distrMul_eq_mul_of_memLp {f g : CoordinateSpace d → ℂ}
    (hf : MemLp f ∞ (volume : Measure (CoordinateSpace d)))
    (hg : MemLp g ∞ (volume : Measure (CoordinateSpace d)))
    (hfg : MemLp (fun x ↦ f x * g x) ∞ (volume : Measure (CoordinateSpace d))) :
    distrMul (hf.toLp f : 𝓢'(CoordinateSpace d, ℂ)) (hg.toLp g : 𝓢'(CoordinateSpace d, ℂ)) =
      (hfg.toLp (fun x ↦ f x * g x) : 𝓢'(CoordinateSpace d, ℂ)) := by
  rw [distrMul_eq_holderL (p₁ := ∞) (p₂ := ∞) (p := ∞) (uL := hf.toLp f) (vL := hg.toLp g)
    rfl rfl]
  congr 1
  refine Lp.ext ?_
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := ∞)
    (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp, hfg.coeFn_toLp] with
    x hx hxf hxg hxfg
  dsimp only [ContinuousLinearMap.mul_apply'] at hx
  rw [ContinuousLinearMap.holderL_apply_apply, hx, hxf, hxg, hxfg]

/-- Commutativity of `distrMul`. -/
theorem distrMul_comm (u v : 𝓢'(CoordinateSpace d, ℂ)) : distrMul u v = distrMul v u := by
  classical
  by_cases huv : HasLpMulRep u v
  · obtain ⟨p₁, p₂, p, hp, hp₁, hp₂, hp₀, uL, vL, hu, hv⟩ := huv
    have : p₂.HolderTriple p₁ p := ⟨by rw [add_comm, hp.inv_add_inv_eq_inv]⟩
    rw [distrMul_eq_holderL (p := p) hu hv, distrMul_eq_holderL (p := p) hv hu]
    ext ψ
    simp only [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := p) uL vL,
      (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := p) vL uL] with x hx₁ hx₂
    dsimp only [ContinuousLinearMap.mul_apply'] at hx₁ hx₂
    rw [ContinuousLinearMap.holderL_apply_apply, ContinuousLinearMap.holderL_apply_apply,
      hx₁, hx₂, mul_comm]
  · have hvu : ¬ HasLpMulRep v u := fun h ↦ by
      obtain ⟨p₁, p₂, p, hp, hp₁, hp₂, hp₀, vL, uL, hv, hu⟩ := h
      exact huv ⟨p₂, p₁, p, ⟨by rw [add_comm, hp.inv_add_inv_eq_inv]⟩,
        hp₂, hp₁, hp₀, uL, vL, hu, hv⟩
    dsimp only [distrMul]
    rw [dite_eq_right_of_eq_false (eq_false huv), dite_eq_right_of_eq_false (eq_false hvu)]

end DistrMul

section BonyDefsAndSpectral

variable {d : ℕ}

/-- The $n$-th dyadic block of Bony's paraproduct $f \prec g$, equal to
$\sum_{m < n - 1} \Delta_{m - 1} f \, \Delta_{n - 1} g$ for $n \ge 2$ and $0$ for $n < 2$. -/
@[expose]
def bonyParaproductTerm (χ ϱ : CoordinateSpace d → ℝ) (f g : 𝓢'(CoordinateSpace d, ℂ))
    (n : ℕ) : 𝓢'(CoordinateSpace d, ℂ) :=
  if n < 2 then 0
  else distrMul (∑ m ∈ Finset.range (n - 1), lpBlock χ ϱ ((m : ℤ) - 1) f)
    (lpBlock χ ϱ ((n : ℤ) - 1) g)

/-- Definition unfolding of `bonyParaproductTerm`. -/
theorem bonyParaproductTerm_def (χ ϱ : CoordinateSpace d → ℝ) (f g : 𝓢'(CoordinateSpace d, ℂ))
    (n : ℕ) :
    bonyParaproductTerm χ ϱ f g n =
      if n < 2 then 0
      else distrMul (∑ m ∈ Finset.range (n - 1), lpBlock χ ϱ ((m : ℤ) - 1) f)
        (lpBlock χ ϱ ((n : ℤ) - 1) g) :=
  rfl

/-- Bony's paraproduct $f \prec g := \sum_{i < j - 1} \Delta_i f \, \Delta_j g$ in
$\mathcal{S}'(\mathbb{R}^d, \mathbb{C})$. -/
@[expose]
def bonyParaproduct (χ ϱ : CoordinateSpace d → ℝ) (f g : 𝓢'(CoordinateSpace d, ℂ)) :
    𝓢'(CoordinateSpace d, ℂ) :=
  Filter.limUnder Filter.atTop (fun N : ℕ ↦ ∑ n ∈ Finset.range N, bonyParaproductTerm χ ϱ f g n)

/-- The $n$-th dyadic block of Bony's resonant product $f \odot g$, summing over $|i - j| \le 1$
with $j = n - 1$ and $i = m - 1$. -/
@[expose]
def bonyResonantTerm (χ ϱ : CoordinateSpace d → ℝ) (f g : 𝓢'(CoordinateSpace d, ℂ))
    (n : ℕ) : 𝓢'(CoordinateSpace d, ℂ) :=
  ∑ m ∈ Finset.Ico (n - 1) (n + 2),
    distrMul (lpBlock χ ϱ ((n : ℤ) - 1) f) (lpBlock χ ϱ ((m : ℤ) - 1) g)

/-- Definition unfolding of `bonyResonantTerm`. -/
theorem bonyResonantTerm_def (χ ϱ : CoordinateSpace d → ℝ) (f g : 𝓢'(CoordinateSpace d, ℂ))
    (n : ℕ) :
    bonyResonantTerm χ ϱ f g n =
      ∑ m ∈ Finset.Ico (n - 1) (n + 2),
        distrMul (lpBlock χ ϱ ((n : ℤ) - 1) f) (lpBlock χ ϱ ((m : ℤ) - 1) g) :=
  rfl

/-- Bony's resonant product $f \odot g := \sum_{|i - j| \le 1} \Delta_i f \, \Delta_j g$ in
$\mathcal{S}'(\mathbb{R}^d, \mathbb{C})$. -/
@[expose]
def bonyResonant (χ ϱ : CoordinateSpace d → ℝ) (f g : 𝓢'(CoordinateSpace d, ℂ)) :
    𝓢'(CoordinateSpace d, ℂ) :=
  Filter.limUnder Filter.atTop (fun N : ℕ ↦ ∑ n ∈ Finset.range N, bonyResonantTerm χ ϱ f g n)

/-- Full Bony bilinear product $f \prec g + g \prec f + f \odot g$. -/
@[expose]
def bonyMul (χ ϱ : CoordinateSpace d → ℝ) (f g : 𝓢'(CoordinateSpace d, ℂ)) :
    𝓢'(CoordinateSpace d, ℂ) :=
  bonyParaproduct χ ϱ f g + bonyParaproduct χ ϱ g f + bonyResonant χ ϱ f g

/-- Definition unfolding of `bonyMul`. -/
theorem bonyMul_def (χ ϱ : CoordinateSpace d → ℝ) (f g : 𝓢'(CoordinateSpace d, ℂ)) :
    bonyMul χ ϱ f g = bonyParaproduct χ ϱ f g + bonyParaproduct χ ϱ g f + bonyResonant χ ϱ f g :=
  rfl

private def lpParaproductBlock {p₁ p₂ : ℝ≥0∞} (p : ℝ≥0∞) [p₁.HolderTriple p₂ p]
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    (fBlk : ℕ → Lp ℂ p₁ (volume : Measure (CoordinateSpace d)))
    (gBlk : ℕ → Lp ℂ p₂ (volume : Measure (CoordinateSpace d))) (n : ℕ) :
    Lp ℂ p (volume : Measure (CoordinateSpace d)) :=
  if n < 2 then 0
  else (ContinuousLinearMap.mul ℂ ℂ).holderL volume p₁ p₂ p
    (∑ m ∈ Finset.range (n - 1), fBlk m) (gBlk n)

private theorem lpParaproductBlock_toDistr {χ ϱ : CoordinateSpace d → ℝ}
    {p₁ p₂ p : ℝ≥0∞} [p₁.HolderTriple p₂ p] [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    {f g : 𝓢'(CoordinateSpace d, ℂ)}
    {fBlk : ℕ → Lp ℂ p₁ (volume : Measure (CoordinateSpace d))}
    {gBlk : ℕ → Lp ℂ p₂ (volume : Measure (CoordinateSpace d))}
    (hf : ∀ m : ℕ, lpBlock χ ϱ ((m : ℤ) - 1) f = fBlk m)
    (hg : ∀ n : ℕ, lpBlock χ ϱ ((n : ℤ) - 1) g = gBlk n) (n : ℕ) :
    (lpParaproductBlock p fBlk gBlk n : 𝓢'(CoordinateSpace d, ℂ)) =
      bonyParaproductTerm χ ϱ f g n := by
  dsimp only [lpParaproductBlock, bonyParaproductTerm]
  split_ifs with hn
  · exact Lp.toTemperedDistribution_zero
  · symm
    refine distrMul_eq_holderL ?_ (hg n).symm
    rw [Lp.toTemperedDistribution_sum]
    exact Finset.sum_congr rfl fun m _ ↦ (hf m).symm

private theorem isVanishingOn_finsetSum {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Finset ι} {T : ι → 𝓢'(CoordinateSpace d, F)} {U : Set (CoordinateSpace d)}
    (h : ∀ i ∈ A, IsVanishingOn (T i) U) :
    IsVanishingOn (∑ i ∈ A, T i : 𝓢'(CoordinateSpace d, F)) U := by
  intro ψ hψ
  rw [_root_.sum_apply]
  exact Finset.sum_eq_zero fun i hi ↦ h i hi ψ hψ

/-- Annular spectral localization of `lpParaproductBlock`: vanishes on
`ball 0 ((1 / 24) * 2 ^ n) ∪ (closedBall 0 ((5 / 3) * 2 ^ n))ᶜ`. -/
private theorem isVanishingOn_fourier_lpParaproductBlock {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {p₁ p₂ p : ℝ≥0∞} [p₁.HolderTriple p₂ p]
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    {f g : 𝓢'(CoordinateSpace d, ℂ)}
    {fBlk : ℕ → Lp ℂ p₁ (volume : Measure (CoordinateSpace d))}
    {gBlk : ℕ → Lp ℂ p₂ (volume : Measure (CoordinateSpace d))}
    (hf : ∀ m : ℕ, lpBlock χ ϱ ((m : ℤ) - 1) f = fBlk m)
    (hg : ∀ n : ℕ, lpBlock χ ϱ ((n : ℤ) - 1) g = gBlk n) (n : ℕ) :
    IsVanishingOn
      (𝓕 ((lpParaproductBlock p fBlk gBlk n :
        Lp ℂ p (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ)) :
        𝓢'(CoordinateSpace d, ℂ))
      (ball 0 ((1 / 24 : ℝ) * 2 ^ n) ∪ (closedBall 0 ((5 / 3 : ℝ) * 2 ^ n))ᶜ) := by
  dsimp only [lpParaproductBlock]
  split_ifs with hn
  · rw [Lp.toTemperedDistribution_zero,
      ← fourierCLM_apply (R := ℂ) (E := 𝓢'(CoordinateSpace d, ℂ))
        (F := 𝓢'(CoordinateSpace d, ℂ)), map_zero]
    exact fun _ _ ↦ rfl
  push Not at hn
  let R₁ : ℝ := (1 / 3 : ℝ) * 2 ^ n
  let R₀ : ℝ := (3 / 8 : ℝ) * 2 ^ n
  let R₂ : ℝ := (4 / 3 : ℝ) * 2 ^ n
  have h2n : (0 : ℝ) < 2 ^ n := pow_pos two_pos n
  have hf_sum : IsVanishingOn
      (𝓕 ((∑ m ∈ Finset.range (n - 1), fBlk m :
        Lp ℂ p₁ (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ)) :
        𝓢'(CoordinateSpace d, ℂ))
      (closedBall 0 R₁)ᶜ := by
    rw [Lp.toTemperedDistribution_sum,
      show (𝓕 (∑ m ∈ Finset.range (n - 1), (fBlk m : 𝓢'(CoordinateSpace d, ℂ))) :
          𝓢'(CoordinateSpace d, ℂ)) =
        ∑ m ∈ Finset.range (n - 1), (𝓕 (fBlk m : 𝓢'(CoordinateSpace d, ℂ)) :
          𝓢'(CoordinateSpace d, ℂ))
        from map_sum (fourierCLM ℂ 𝓢'(CoordinateSpace d, ℂ)) _ _]
    refine isVanishingOn_finsetSum fun m hm ↦ ?_
    have hm_le : m ≤ n - 2 := by have := Finset.mem_range.1 hm; omega
    rw [← hf m]
    refine (isVanishingOn_fourier_lpBlock_shifted hLP m f).mono
      (Set.compl_subset_compl.2 (closedBall_subset_closedBall ?_))
    calc (4 / 3 : ℝ) * 2 ^ m ≤ (4 / 3 : ℝ) * 2 ^ (n - 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hm_le) (by norm_num)
      _ = (1 / 3 : ℝ) * (2 ^ (n - 2) * 2 ^ 2) := by ring
      _ = R₁ := by rw [← pow_add, show n - 2 + 2 = n by omega]
  have hn0 : (0 : ℤ) ≤ (n : ℤ) - 1 := by omega
  have hpow_pred : (2 : ℝ) ^ ((n : ℤ) - 1) = (1 / 2 : ℝ) * 2 ^ n := by
    rw [show ((n : ℤ) - 1 : ℤ) = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast]
    conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ]
    ring
  have hg_ann : IsVanishingOn
      (𝓕 (gBlk n : 𝓢'(CoordinateSpace d, ℂ)) : 𝓢'(CoordinateSpace d, ℂ))
      (ball 0 R₀ ∪ (closedBall 0 R₂)ᶜ) := by
    have h0 := isVanishingOn_fourier_lpBlock_nonneg hLP hn0 g
    rw [hg n, hpow_pred] at h0
    rwa [show (3 / 4 : ℝ) * ((1 / 2 : ℝ) * 2 ^ n) = R₀ by dsimp only [R₀]; ring,
      show (8 / 3 : ℝ) * ((1 / 2 : ℝ) * 2 ^ n) = R₂ by dsimp only [R₂]; ring] at h0
  have hvan := TemperedDistribution.isVanishingOn_fourier_holderL_annulus
    (p := p) (ContinuousLinearMap.mul ℂ ℂ) (by dsimp only [R₁]; positivity)
    (by dsimp only [R₂]; positivity) (by dsimp only [R₁, R₀]; nlinarith)
    hf_sum (hg_ann.mono Set.subset_union_right) (hg_ann.mono Set.subset_union_left)
  refine hvan.mono (Set.union_subset_union (ball_subset_ball ?_)
    (Set.compl_subset_compl.2 (closedBall_subset_closedBall ?_)))
  · dsimp only [R₀, R₁]; linarith
  · dsimp only [R₁, R₂]; linarith

private def lpResonantTerm {p₁ p₂ : ℝ≥0∞} (p : ℝ≥0∞) [p₁.HolderTriple p₂ p]
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    (fBlk : ℕ → Lp ℂ p₁ (volume : Measure (CoordinateSpace d)))
    (gBlk : ℕ → Lp ℂ p₂ (volume : Measure (CoordinateSpace d))) (n : ℕ) :
    Lp ℂ p (volume : Measure (CoordinateSpace d)) :=
  ∑ m ∈ Finset.Ico (n - 1) (n + 2), (ContinuousLinearMap.mul ℂ ℂ).holderL volume p₁ p₂ p
    (fBlk n) (gBlk m)

private theorem lpResonantTerm_toDistr {χ ϱ : CoordinateSpace d → ℝ}
    {p₁ p₂ p : ℝ≥0∞} [p₁.HolderTriple p₂ p] [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    {f g : 𝓢'(CoordinateSpace d, ℂ)}
    {fBlk : ℕ → Lp ℂ p₁ (volume : Measure (CoordinateSpace d))}
    {gBlk : ℕ → Lp ℂ p₂ (volume : Measure (CoordinateSpace d))}
    (hf : ∀ n : ℕ, lpBlock χ ϱ ((n : ℤ) - 1) f = fBlk n)
    (hg : ∀ m : ℕ, lpBlock χ ϱ ((m : ℤ) - 1) g = gBlk m) (n : ℕ) :
    (lpResonantTerm p fBlk gBlk n : 𝓢'(CoordinateSpace d, ℂ)) = bonyResonantTerm χ ϱ f g n := by
  dsimp only [lpResonantTerm, bonyResonantTerm]
  rw [Lp.toTemperedDistribution_sum]
  exact Finset.sum_congr rfl fun m _ ↦ (distrMul_eq_holderL (hf n).symm (hg m).symm).symm

/-- Closed-ball spectral localization of `lpResonantTerm`: vanishes outside
`closedBall 0 (4 * 2 ^ n)`. -/
private theorem isVanishingOn_fourier_lpResonantTerm {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {p₁ p₂ p : ℝ≥0∞} [p₁.HolderTriple p₂ p]
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    {f g : 𝓢'(CoordinateSpace d, ℂ)}
    {fBlk : ℕ → Lp ℂ p₁ (volume : Measure (CoordinateSpace d))}
    {gBlk : ℕ → Lp ℂ p₂ (volume : Measure (CoordinateSpace d))}
    (hf : ∀ n : ℕ, lpBlock χ ϱ ((n : ℤ) - 1) f = fBlk n)
    (hg : ∀ m : ℕ, lpBlock χ ϱ ((m : ℤ) - 1) g = gBlk m) (n : ℕ) :
    IsVanishingOn
      (𝓕 ((lpResonantTerm p fBlk gBlk n :
        Lp ℂ p (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ)) :
        𝓢'(CoordinateSpace d, ℂ))
      (closedBall 0 ((4 : ℝ) * 2 ^ n))ᶜ := by
  dsimp only [lpResonantTerm]
  rw [Lp.toTemperedDistribution_sum,
    show (𝓕 (∑ m ∈ Finset.Ico (n - 1) (n + 2),
        ((ContinuousLinearMap.mul ℂ ℂ).holderL volume p₁ p₂ p (fBlk n) (gBlk m) :
          𝓢'(CoordinateSpace d, ℂ))) : 𝓢'(CoordinateSpace d, ℂ)) =
      ∑ m ∈ Finset.Ico (n - 1) (n + 2),
        (𝓕 ((ContinuousLinearMap.mul ℂ ℂ).holderL volume p₁ p₂ p (fBlk n) (gBlk m) :
          𝓢'(CoordinateSpace d, ℂ)) : 𝓢'(CoordinateSpace d, ℂ))
      from map_sum (fourierCLM ℂ 𝓢'(CoordinateSpace d, ℂ)) _ _]
  refine isVanishingOn_finsetSum fun m hm ↦ ?_
  have hm_le : m ≤ n + 1 := by have := Finset.mem_Ico.1 hm; omega
  have hf_n : IsVanishingOn
      (𝓕 (fBlk n : 𝓢'(CoordinateSpace d, ℂ)) : 𝓢'(CoordinateSpace d, ℂ))
      (closedBall 0 ((4 / 3 : ℝ) * 2 ^ n))ᶜ :=
    hf n ▸ isVanishingOn_fourier_lpBlock_shifted hLP n f
  have hg_m : IsVanishingOn
      (𝓕 (gBlk m : 𝓢'(CoordinateSpace d, ℂ)) : 𝓢'(CoordinateSpace d, ℂ))
      (closedBall 0 ((8 / 3 : ℝ) * 2 ^ n))ᶜ := by
    rw [← hg m]
    refine (isVanishingOn_fourier_lpBlock_shifted hLP m g).mono
      (Set.compl_subset_compl.2 (closedBall_subset_closedBall ?_))
    calc (4 / 3 : ℝ) * 2 ^ m ≤ (4 / 3 : ℝ) * 2 ^ (n + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hm_le) (by norm_num)
      _ = (8 / 3 : ℝ) * 2 ^ n := by rw [pow_succ]; ring
  refine (TemperedDistribution.isVanishingOn_fourier_holderL_closedBall_compl
    (ContinuousLinearMap.mul ℂ ℂ) (by positivity) (by positivity) hf_n hg_m).mono ?_
  exact Set.compl_subset_compl.2 (closedBall_subset_closedBall (by linarith))

end BonyDefsAndSpectral

section Prop22

variable {d : ℕ}

private theorem lpBesovNorm_eq_norm_weights {χ ϱ : CoordinateSpace d → ℝ} {α : ℝ}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {u : 𝓢'(CoordinateSpace d, ℂ)}
    {f : ℕ → Lp ℂ p (volume : Measure (CoordinateSpace d))}
    (hf : ∀ n : ℕ, lpBlock χ ϱ ((n : ℤ) - 1) u = f n)
    {bf : lp (fun _ : ℕ ↦ ℝ) q}
    (hbf : ∀ n : ℕ, bf n = (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) * ‖f n‖) :
    ‖bf‖ = lpBesovNorm χ ϱ α p q u := by
  have hmem : Memℓp (fun n : ℕ ↦ (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) * ‖f n‖) q := by
    refine (lp.memℓp bf).mono fun n ↦ ?_
    rw [hbf n, Real.norm_of_nonneg (by positivity)]
  let v : lp (fun _ : ℕ ↦ Lp ℂ p (volume : Measure (CoordinateSpace d))) q :=
    ⟨fun n ↦ (((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) : ℝ) : ℂ) • f n,
      hmem.mono fun n ↦ le_of_eq (by rw [norm_smul, Complex.norm_of_nonneg (by positivity)])⟩
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  symm
  refine (lpBesovNorm_eq_of_witness v fun n ↦ ?_).trans (le_antisymm
    (lp.norm_mono hq0 fun n ↦ ?_) (lp.norm_mono hq0 fun n ↦ ?_))
  · rw [Lp.toTemperedDistribution_smul, hf n]
  · change ‖(((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) : ℝ) : ℂ) • f n‖ ≤ ‖bf n‖
    rw [norm_smul, Complex.norm_of_nonneg (by positivity), ← hbf n,
      Real.norm_of_nonneg (by rw [hbf n]; positivity)]
  · change ‖bf n‖ ≤ ‖(((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) : ℝ) : ℂ) • f n‖
    rw [norm_smul, Complex.norm_of_nonneg (by positivity), ← hbf n,
      Real.norm_of_nonneg (by rw [hbf n]; positivity)]

/-- Boundedness of Bony's paraproduct for positive regularity $\alpha > 0$: $(f, g) \mapsto
f \prec g$ maps $B^\alpha_{p_1, q_1} \times B^\beta_{p_2, q_2} \to B^\beta_{p, q_2}$ continuously
whenever $1/p = 1/p_1 + 1/p_2$. -/
theorem bonyParaproduct_memLPBesov_of_pos {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {α β : ℝ} (hα : 0 < α)
    {p₁ p₂ p q₁ q₂ : ℝ≥0∞} [p₁.HolderTriple p₂ p]
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f g : 𝓢'(CoordinateSpace d, ℂ)},
      MemLPBesov χ ϱ α p₁ q₁ f → MemLPBesov χ ϱ β p₂ q₂ g →
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, bonyParaproductTerm χ ϱ f g n)
          atTop (𝓝 (bonyParaproduct χ ϱ f g)) ∧
        MemLPBesov χ ϱ β p q₂ (bonyParaproduct χ ϱ f g) ∧
        lpBesovNorm χ ϱ β p q₂ (bonyParaproduct χ ϱ f g) ≤
          C * lpBesovNorm χ ϱ α p₁ q₁ f * lpBesovNorm χ ϱ β p₂ q₂ g := by
  obtain ⟨C₀, hC₀, hsyn⟩ :=
    exists_annular_synthesis_memLPBesov hLP (c₁ := 1 / 24) (c₂ := 5 / 3) (by norm_num) β
  have hrα : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hα)
  let Kα : ℝ := (2 : ℝ) ^ α * (1 - (2 : ℝ) ^ (-α))⁻¹
  have hKα0 : 0 ≤ Kα := mul_nonneg (by positivity) (inv_nonneg.2 (sub_nonneg.2 hrα.le))
  refine ⟨C₀ * Kα, mul_nonneg hC₀ hKα0, fun {f g} hf hg ↦ ?_⟩
  obtain ⟨fBlk, hfBlk, _⟩ := memLPBesov_iff.1 hf
  obtain ⟨gBlk, hgBlk, hgmem⟩ := memLPBesov_iff.1 hg
  let w : ℕ → Lp ℂ p (volume : Measure (CoordinateSpace d)) := lpParaproductBlock p fBlk gBlk
  let bg : lp (fun _ : ℕ ↦ ℝ) q₂ :=
    ⟨fun n ↦ (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * β) * ‖gBlk n‖,
      hgmem.mono fun _ ↦ le_of_eq (Real.norm_of_nonneg (by positivity))⟩
  let b : lp (fun _ : ℕ ↦ ℝ) q₂ := (Kα * lpBesovNorm χ ϱ α p₁ q₁ f) • bg
  have hlow (n : ℕ) :
      ‖∑ m ∈ Finset.range (n - 1), fBlk m‖ ≤ Kα * lpBesovNorm χ ϱ α p₁ q₁ f := by
    calc ‖∑ m ∈ Finset.range (n - 1), fBlk m‖
        ≤ ∑ m ∈ Finset.range (n - 1), ‖fBlk m‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range (n - 1),
            ((2 : ℝ) ^ α * lpBesovNorm χ ϱ α p₁ q₁ f) * ((2 : ℝ) ^ (-α)) ^ m := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have hm := rpow_mul_norm_lpBlock_le hf hfBlk m
          have hfm : ‖fBlk m‖ ≤ (2 : ℝ) ^ (-(((m : ℤ) - 1 : ℝ) * α)) *
              lpBesovNorm χ ϱ α p₁ q₁ f := by
            calc ‖fBlk m‖ = (2 : ℝ) ^ (-(((m : ℤ) - 1 : ℝ) * α)) *
                    ((2 : ℝ) ^ (((m : ℤ) - 1 : ℝ) * α) * ‖fBlk m‖) := by
                  rw [← mul_assoc, ← Real.rpow_add two_pos]; simp
              _ ≤ (2 : ℝ) ^ (-(((m : ℤ) - 1 : ℝ) * α)) * lpBesovNorm χ ϱ α p₁ q₁ f :=
                  mul_le_mul_of_nonneg_left hm (by positivity)
          refine hfm.trans_eq ?_
          rw [← Real.rpow_mul_natCast zero_le_two]
          have hexp : (2 : ℝ) ^ (-(((m : ℤ) - 1 : ℝ) * α)) =
              (2 : ℝ) ^ α * (2 : ℝ) ^ (-α * (m : ℝ)) := by
            rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
          rw [hexp]; ring
      _ ≤ ∑' m : ℕ, ((2 : ℝ) ^ α * lpBesovNorm χ ϱ α p₁ q₁ f) * ((2 : ℝ) ^ (-α)) ^ m :=
          ((summable_geometric_of_lt_one (by positivity) hrα).mul_left _).sum_le_tsum _
            fun _ _ ↦ mul_nonneg (mul_nonneg (by positivity)
              (lpBesovNorm_nonneg χ ϱ α p₁ q₁ f)) (by positivity)
      _ = Kα * lpBesovNorm χ ϱ α p₁ q₁ f := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hrα]
          dsimp only [Kα]; ring
  have hwb (n : ℕ) : (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * β) * ‖w n‖ ≤ b n := by
    change (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * β) * ‖w n‖ ≤
      Kα * lpBesovNorm χ ϱ α p₁ q₁ f * ((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * β) * ‖gBlk n‖)
    dsimp only [w, lpParaproductBlock]
    split_ifs with hn
    · rw [norm_zero, mul_zero]
      exact mul_nonneg (mul_nonneg hKα0 (lpBesovNorm_nonneg χ ϱ α p₁ q₁ f)) (by positivity)
    · rw [ContinuousLinearMap.holderL_apply_apply]
      have hbd := ((ContinuousLinearMap.mul ℂ ℂ).norm_holder_apply_apply_le (r := p)
        (∑ m ∈ Finset.range (n - 1), fBlk m) (gBlk n)).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right opNorm_mul_le_one (norm_nonneg _)) (norm_nonneg _))
      rw [one_mul] at hbd
      calc (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * β) *
            ‖(ContinuousLinearMap.mul ℂ ℂ).holder p
              (∑ m ∈ Finset.range (n - 1), fBlk m) (gBlk n)‖
          ≤ (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * β) *
              (‖∑ m ∈ Finset.range (n - 1), fBlk m‖ * ‖gBlk n‖) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
        _ ≤ (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * β) * ((Kα * lpBesovNorm χ ϱ α p₁ q₁ f) * ‖gBlk n‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hlow n) (norm_nonneg _))
              (by positivity)
        _ = Kα * lpBesovNorm χ ϱ α p₁ q₁ f * ((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * β) * ‖gBlk n‖) := by
            ring
  obtain ⟨U, hU_lim, hU_mem, hU_norm⟩ := hsyn w b (by dsimp only [w, lpParaproductBlock]; simp)
    (isVanishingOn_fourier_lpParaproductBlock hLP hfBlk hgBlk) hwb
  have hlim_eq : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, bonyParaproductTerm χ ϱ f g n)
      atTop (𝓝 U) := hU_lim.congr fun N ↦
    Finset.sum_congr rfl fun n _ ↦ lpParaproductBlock_toDistr hfBlk hgBlk n
  have hU_eq : U = bonyParaproduct χ ϱ f g := hlim_eq.limUnder_eq.symm
  rw [← hU_eq]
  refine ⟨hlim_eq, hU_mem, hU_norm.trans ?_⟩
  have hbg_norm : ‖bg‖ = lpBesovNorm χ ϱ β p₂ q₂ g :=
    lpBesovNorm_eq_norm_weights hgBlk fun _ ↦ rfl
  rw [show b = (Kα * lpBesovNorm χ ϱ α p₁ q₁ f) • bg from rfl, norm_smul,
    Real.norm_of_nonneg (mul_nonneg hKα0 (lpBesovNorm_nonneg χ ϱ α p₁ q₁ f)), hbg_norm]
  exact le_of_eq (by ring)

/-- Boundedness of Bony's paraproduct for negative regularity $\alpha < 0$: $(f, g) \mapsto
f \prec g$ maps $B^\alpha_{p_1, q_1} \times B^\beta_{p_2, q_2} \to B^{\alpha + \beta}_{p, q}$
continuously whenever $1/p = 1/p_1 + 1/p_2$ and $1/q = 1/q_1 + 1/q_2$. -/
theorem bonyParaproduct_memLPBesov_of_neg {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {α β : ℝ} (hα : α < 0)
    {p₁ p₂ p q₁ q₂ q : ℝ≥0∞} [p₁.HolderTriple p₂ p] [q₁.HolderTriple q₂ q]
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f g : 𝓢'(CoordinateSpace d, ℂ)},
      MemLPBesov χ ϱ α p₁ q₁ f → MemLPBesov χ ϱ β p₂ q₂ g →
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, bonyParaproductTerm χ ϱ f g n)
          atTop (𝓝 (bonyParaproduct χ ϱ f g)) ∧
        MemLPBesov χ ϱ (α + β) p q (bonyParaproduct χ ϱ f g) ∧
        lpBesovNorm χ ϱ (α + β) p q (bonyParaproduct χ ϱ f g) ≤
          C * lpBesovNorm χ ϱ α p₁ q₁ f * lpBesovNorm χ ϱ β p₂ q₂ g := by
  obtain ⟨C₀, hC₀, hsyn⟩ :=
    exists_annular_synthesis_memLPBesov hLP (c₁ := 1 / 24) (c₂ := 5 / 3) (by norm_num) (α + β)
  have hrα : (2 : ℝ) ^ α < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hα
  have hsum_α : Summable (fun r : ℕ ↦ ((2 : ℝ) ^ α) ^ r) :=
    summable_geometric_of_lt_one (by positivity) hrα
  have htsum_α : ∑' r : ℕ, ((2 : ℝ) ^ α) ^ r = (1 - (2 : ℝ) ^ α)⁻¹ :=
    tsum_geometric_of_lt_one (by positivity) hrα
  refine ⟨C₀ * (1 - (2 : ℝ) ^ α)⁻¹, mul_nonneg hC₀ (inv_nonneg.2 (sub_nonneg.2 hrα.le)),
    fun {f g} hf hg ↦ ?_⟩
  obtain ⟨fBlk, hfBlk, hfmem⟩ := memLPBesov_iff.1 hf
  obtain ⟨gBlk, hgBlk, hgmem⟩ := memLPBesov_iff.1 hg
  let bf : lp (fun _ : ℕ ↦ ℝ) q₁ :=
    ⟨fun m ↦ (2 : ℝ) ^ (((m : ℤ) - 1 : ℝ) * α) * ‖fBlk m‖,
      hfmem.mono fun _ ↦ le_of_eq (Real.norm_of_nonneg (by positivity))⟩
  let bg : lp (fun _ : ℕ ↦ ℝ) q₂ :=
    ⟨fun n ↦ (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * β) * ‖gBlk n‖,
      hgmem.mono fun _ ↦ le_of_eq (Real.norm_of_nonneg (by positivity))⟩
  obtain ⟨Wf, hWf_norm, hWf_pt⟩ := exists_lp_forward_shift_le
    (fun r ↦ pow_nonneg (by positivity) r) hsum_α bf (fun _ ↦ by positivity)
  obtain ⟨prodSeq, hprod_apply, hprod_le⟩ :=
    TauCeti.BesovSpace.exists_lp_mul_le (q := q) 1 zero_le_one Wf bg
  let w : ℕ → Lp ℂ p (volume : Measure (CoordinateSpace d)) := lpParaproductBlock p fBlk gBlk
  have hwb (n : ℕ) : (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * (α + β)) * ‖w n‖ ≤ prodSeq n := by
    rw [hprod_apply n, one_mul]
    dsimp only [w, lpParaproductBlock]
    split_ifs with hn
    · rw [norm_zero, mul_zero]
      have hWnn : 0 ≤ Wf n :=
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (by positivity)).trans
          (hWf_pt n 2)
      exact mul_nonneg hWnn (by positivity)
    · push Not at hn
      have hlow_le : (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) *
          ‖∑ m ∈ Finset.range (n - 1), fBlk m‖ ≤ Wf n := by
        have hsub : Finset.range (n - 1) ⊆ Finset.range (n - 2 + 1) :=
          Finset.range_mono (by omega)
        calc (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) * ‖∑ m ∈ Finset.range (n - 1), fBlk m‖
            ≤ (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) * ∑ m ∈ Finset.range (n - 1), ‖fBlk m‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
          _ ≤ (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) *
                ∑ m ∈ Finset.range (n - 2 + 1), ‖fBlk m‖ :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _)
                (by positivity)
          _ = ∑ m ∈ Finset.range (n - 2 + 1), ((2 : ℝ) ^ α) ^ (n - m) * bf m := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m hm ↦ ?_
              have hmn : m ≤ n := by have := Finset.mem_range.1 hm; omega
              dsimp only [bf]
              rw [← Real.rpow_mul_natCast zero_le_two, ← mul_assoc, ← Real.rpow_add two_pos]
              congr 2
              rw [Nat.cast_sub hmn]
              push_cast
              ring
          _ ≤ Wf n := hWf_pt n 2
      rw [ContinuousLinearMap.holderL_apply_apply]
      have hbd := ((ContinuousLinearMap.mul ℂ ℂ).norm_holder_apply_apply_le (r := p)
        (∑ m ∈ Finset.range (n - 1), fBlk m) (gBlk n)).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right opNorm_mul_le_one (norm_nonneg _)) (norm_nonneg _))
      rw [one_mul] at hbd
      have hexp : (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * (α + β)) =
          (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) * (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * β) := by
        rw [← Real.rpow_add two_pos]; congr 1; ring
      rw [hexp]
      calc (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) * (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * β) *
            ‖(ContinuousLinearMap.mul ℂ ℂ).holder p
              (∑ m ∈ Finset.range (n - 1), fBlk m) (gBlk n)‖
          ≤ (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) * (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * β) *
              (‖∑ m ∈ Finset.range (n - 1), fBlk m‖ * ‖gBlk n‖) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = ((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) * ‖∑ m ∈ Finset.range (n - 1), fBlk m‖) * bg n :=
            by dsimp only [bg]; ring
        _ ≤ Wf n * bg n := mul_le_mul_of_nonneg_right hlow_le (by positivity)
  obtain ⟨U, hU_lim, hU_mem, hU_norm⟩ :=
    hsyn w prodSeq (by dsimp only [w, lpParaproductBlock]; simp)
      (isVanishingOn_fourier_lpParaproductBlock hLP hfBlk hgBlk) hwb
  have hlim_eq : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, bonyParaproductTerm χ ϱ f g n)
      atTop (𝓝 U) := hU_lim.congr fun N ↦
    Finset.sum_congr rfl fun n _ ↦ lpParaproductBlock_toDistr hfBlk hgBlk n
  have hU_eq : U = bonyParaproduct χ ϱ f g := hlim_eq.limUnder_eq.symm
  rw [← hU_eq]
  refine ⟨hlim_eq, hU_mem, hU_norm.trans ?_⟩
  have hbf_norm : ‖bf‖ = lpBesovNorm χ ϱ α p₁ q₁ f :=
    lpBesovNorm_eq_norm_weights hfBlk fun _ ↦ rfl
  have hbg_norm : ‖bg‖ = lpBesovNorm χ ϱ β p₂ q₂ g :=
    lpBesovNorm_eq_norm_weights hgBlk fun _ ↦ rfl
  rw [htsum_α, hbf_norm] at hWf_norm
  rw [hbg_norm] at hprod_le
  have hprod_bd : ‖prodSeq‖ ≤ (1 - (2 : ℝ) ^ α)⁻¹ * lpBesovNorm χ ϱ α p₁ q₁ f *
      lpBesovNorm χ ϱ β p₂ q₂ g := by
    calc ‖prodSeq‖ ≤ 1 * ‖Wf‖ * lpBesovNorm χ ϱ β p₂ q₂ g := hprod_le
      _ = ‖Wf‖ * lpBesovNorm χ ϱ β p₂ q₂ g := by rw [one_mul]
      _ ≤ ((1 - (2 : ℝ) ^ α)⁻¹ * lpBesovNorm χ ϱ α p₁ q₁ f) * lpBesovNorm χ ϱ β p₂ q₂ g :=
          mul_le_mul_of_nonneg_right hWf_norm (lpBesovNorm_nonneg χ ϱ β p₂ q₂ g)
  exact (mul_le_mul_of_nonneg_left hprod_bd hC₀).trans_eq (by ring)

/-- Boundedness of Bony's resonant product for positive sum regularity $\alpha + \beta > 0$:
$(f, g) \mapsto f \odot g$ maps $B^\alpha_{p_1, q_1} \times B^\beta_{p_2, q_2} \to
B^{\alpha + \beta}_{p, q}$ continuously whenever $1/p = 1/p_1 + 1/p_2$ and
$1/q = 1/q_1 + 1/q_2$. -/
theorem bonyResonant_memLPBesov {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {α β : ℝ} (hαβ : 0 < α + β) {p₁ p₂ p q₁ q₂ q : ℝ≥0∞}
    [p₁.HolderTriple p₂ p] [q₁.HolderTriple q₂ q]
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f g : 𝓢'(CoordinateSpace d, ℂ)},
      MemLPBesov χ ϱ α p₁ q₁ f → MemLPBesov χ ϱ β p₂ q₂ g →
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, bonyResonantTerm χ ϱ f g n)
          atTop (𝓝 (bonyResonant χ ϱ f g)) ∧
        MemLPBesov χ ϱ (α + β) p q (bonyResonant χ ϱ f g) ∧
        lpBesovNorm χ ϱ (α + β) p q (bonyResonant χ ϱ f g) ≤
          C * lpBesovNorm χ ϱ α p₁ q₁ f * lpBesovNorm χ ϱ β p₂ q₂ g := by
  obtain ⟨C₀, hC₀, hsyn⟩ := exists_ball_synthesis_memLPBesov hLP (c := 4) hαβ
  refine ⟨C₀ * (4 * (2 : ℝ) ^ |β|), mul_nonneg hC₀ (by positivity), fun {f g} hf hg ↦ ?_⟩
  obtain ⟨fBlk, hfBlk, hfmem⟩ := memLPBesov_iff.1 hf
  obtain ⟨gBlk, hgBlk, hgmem⟩ := memLPBesov_iff.1 hg
  let bf : lp (fun _ : ℕ ↦ ℝ) q₁ :=
    ⟨fun n ↦ (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) * ‖fBlk n‖,
      hfmem.mono fun _ ↦ le_of_eq (Real.norm_of_nonneg (by positivity))⟩
  let bg : lp (fun _ : ℕ ↦ ℝ) q₂ :=
    ⟨fun m ↦ (2 : ℝ) ^ (((m : ℤ) - 1 : ℝ) * β) * ‖gBlk m‖,
      hgmem.mono fun _ ↦ le_of_eq (Real.norm_of_nonneg (by positivity))⟩
  let win : lp (fun _ : ℕ ↦ ℝ) q₂ :=
    ⟨fun n ↦ ∑ m ∈ Finset.Ico (n - 2) (n + 2), bg m, (lp.memℓp bg).sum_Ico_sub_add 2⟩
  obtain ⟨prodSeq, hprod_apply, hprod_le⟩ :=
    TauCeti.BesovSpace.exists_lp_mul_le (q := q) ((2 : ℝ) ^ |β|) (by positivity) bf win
  let w : ℕ → Lp ℂ p (volume : Measure (CoordinateSpace d)) := lpResonantTerm p fBlk gBlk
  have hwb (n : ℕ) : (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * (α + β)) * ‖w n‖ ≤ prodSeq n := by
    rw [hprod_apply n]
    dsimp only [w, lpResonantTerm]
    have hexp : (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * (α + β)) =
        (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) * (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * β) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    have hsub : Finset.Ico (n - 1) (n + 2) ⊆ Finset.Ico (n - 2) (n + 2) :=
      Finset.Ico_subset_Ico (by omega) le_rfl
    have hterm (m : ℕ) (hm : m ∈ Finset.Ico (n - 1) (n + 2)) :
        (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * β) *
          ‖(ContinuousLinearMap.mul ℂ ℂ).holderL volume p₁ p₂ p (fBlk n) (gBlk m)‖ ≤
          (2 : ℝ) ^ |β| * ‖fBlk n‖ * bg m := by
      have hm' := Finset.mem_Ico.1 hm
      have hpow : (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * β) ≤
          (2 : ℝ) ^ |β| * (2 : ℝ) ^ (((m : ℤ) - 1 : ℝ) * β) := by
        rw [mul_comm (((n : ℤ) - 1 : ℝ)) β, mul_comm (((m : ℤ) - 1 : ℝ)) β,
          show (|β| : ℝ) = |β| * 1 from (mul_one _).symm]
        refine Real.rpow_mul_le_rpow_abs_mul_mul_rpow_mul one_le_two β ?_
        rw [abs_sub_le_iff]
        have h1 : ((n : ℤ) - 1 : ℝ) - ((m : ℤ) - 1 : ℝ) ≤ 1 := by
          exact_mod_cast (by omega : ((n : ℤ) - 1) - ((m : ℤ) - 1) ≤ 1)
        have h2 : ((m : ℤ) - 1 : ℝ) - ((n : ℤ) - 1 : ℝ) ≤ 1 := by
          exact_mod_cast (by omega : ((m : ℤ) - 1) - ((n : ℤ) - 1) ≤ 1)
        exact ⟨h1, h2⟩
      rw [ContinuousLinearMap.holderL_apply_apply]
      have hbd := ((ContinuousLinearMap.mul ℂ ℂ).norm_holder_apply_apply_le (r := p)
        (fBlk n) (gBlk m)).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right opNorm_mul_le_one (norm_nonneg _)) (norm_nonneg _))
      rw [one_mul] at hbd
      dsimp only [bg]
      calc (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * β) *
            ‖(ContinuousLinearMap.mul ℂ ℂ).holder p (fBlk n) (gBlk m)‖
          ≤ ((2 : ℝ) ^ |β| * (2 : ℝ) ^ (((m : ℤ) - 1 : ℝ) * β)) * (‖fBlk n‖ * ‖gBlk m‖) :=
            mul_le_mul hpow hbd (norm_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ |β| * ‖fBlk n‖ * ((2 : ℝ) ^ (((m : ℤ) - 1 : ℝ) * β) * ‖gBlk m‖) := by ring
    calc (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * (α + β)) *
          ‖∑ m ∈ Finset.Ico (n - 1) (n + 2),
            (ContinuousLinearMap.mul ℂ ℂ).holderL volume p₁ p₂ p (fBlk n) (gBlk m)‖
        ≤ (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) *
            ((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * β) *
              ∑ m ∈ Finset.Ico (n - 1) (n + 2),
                ‖(ContinuousLinearMap.mul ℂ ℂ).holderL volume p₁ p₂ p (fBlk n) (gBlk m)‖) := by
          rw [hexp, mul_assoc]
          gcongr
          exact norm_sum_le _ _
      _ = (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) *
            ∑ m ∈ Finset.Ico (n - 1) (n + 2),
              (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * β) *
                ‖(ContinuousLinearMap.mul ℂ ℂ).holderL volume p₁ p₂ p (fBlk n) (gBlk m)‖ := by
          rw [Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) *
            ∑ m ∈ Finset.Ico (n - 1) (n + 2), (2 : ℝ) ^ |β| * ‖fBlk n‖ * bg m :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ ≤ (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) *
            ∑ m ∈ Finset.Ico (n - 2) (n + 2), (2 : ℝ) ^ |β| * ‖fBlk n‖ * bg m :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity) (by positivity)
      _ = (2 : ℝ) ^ |β| * (bf n * win n) := by
          dsimp only [bf, win]
          rw [← Finset.mul_sum]
          ring
  obtain ⟨U, hU_lim, hU_mem, hU_norm⟩ :=
    hsyn w prodSeq (isVanishingOn_fourier_lpResonantTerm hLP hfBlk hgBlk) hwb
  have hlim_eq : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, bonyResonantTerm χ ϱ f g n)
      atTop (𝓝 (U : 𝓢'(CoordinateSpace d, ℂ))) := hU_lim.congr fun N ↦
    Finset.sum_congr rfl fun n _ ↦ lpResonantTerm_toDistr hfBlk hgBlk n
  have hU_eq : (U : 𝓢'(CoordinateSpace d, ℂ)) = bonyResonant χ ϱ f g := hlim_eq.limUnder_eq.symm
  rw [← hU_eq]
  refine ⟨hlim_eq, hU_mem, hU_norm.trans ?_⟩
  have hbf_norm : ‖bf‖ = lpBesovNorm χ ϱ α p₁ q₁ f :=
    lpBesovNorm_eq_norm_weights hfBlk fun _ ↦ rfl
  have hbg_norm : ‖bg‖ = lpBesovNorm χ ϱ β p₂ q₂ g :=
    lpBesovNorm_eq_norm_weights hgBlk fun _ ↦ rfl
  have hwin_norm : ‖win‖ ≤ 4 * lpBesovNorm χ ϱ β p₂ q₂ g := by
    have h1 : ‖win‖ ≤ 2 * (2 : ℕ) * ‖bg‖ :=
      lp.norm_le_of_forall_eq_sum_Ico_sub_add 2 fun _ ↦ rfl
    rw [hbg_norm] at h1
    exact h1.trans_eq (by norm_num)
  have hprod_bd : ‖prodSeq‖ ≤ (4 * (2 : ℝ) ^ |β|) *
      lpBesovNorm χ ϱ α p₁ q₁ f * lpBesovNorm χ ϱ β p₂ q₂ g := by
    calc ‖prodSeq‖ ≤ (2 : ℝ) ^ |β| * ‖bf‖ * ‖win‖ := hprod_le
      _ ≤ (2 : ℝ) ^ |β| * lpBesovNorm χ ϱ α p₁ q₁ f * (4 * lpBesovNorm χ ϱ β p₂ q₂ g) := by
          rw [hbf_norm]
          exact mul_le_mul_of_nonneg_left hwin_norm
            (mul_nonneg (by positivity) (lpBesovNorm_nonneg χ ϱ α p₁ q₁ f))
      _ = (4 * (2 : ℝ) ^ |β|) * lpBesovNorm χ ϱ α p₁ q₁ f * lpBesovNorm χ ϱ β p₂ q₂ g := by ring
  exact (mul_le_mul_of_nonneg_left hprod_bd hC₀).trans_eq (by ring)

end Prop22

end Papers.arxiv_2409_10817
