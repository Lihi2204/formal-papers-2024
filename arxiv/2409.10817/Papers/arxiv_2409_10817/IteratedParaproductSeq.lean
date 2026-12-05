module

public import Papers.arxiv_2409_10817.BesovRegularity

import PaperLib.Analysis.ParadifferentialPropagation.SpectralPairing
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Iterated Paraproduct Block Sequences and Formal Derivative Definitions (`arXiv:2409.10817v1`, §2)

This module formalizes the iterated paraproduct block sequences and recursive multi-component
formal derivatives from Section 2 (Definition 2.3 `dfn:simpleparaproduct`, Remark 2.4
`rem:<j-N`, and Definition 2.5 `dfn:Omega`) of Masato Hoshino's *"A note on the Taylor estimates
of iterated paraproducts"* (`arXiv:2409.10817v1`) for an arbitrary low-pass offset `N : ℕ`
(`N = 0` for `{f^{<j} g^j}`, `N = 1` for Bony's paraproduct `{f^{<j-1} g^j}`):

* `partialSumLt`, `bpairProd`, `iteratedProd`: low-pass partial sum $f^{< j - N}$ and
  iterated paraproduct block sequences $(\boldsymbol{f}_a, \dots, \boldsymbol{f}_{b-1})_N$.
* `isDyadicBlockSeq_bpairProd`, `isDyadicBlockSeq_iteratedProd`: dyadic block membership
  and norm bounds in $\mathbb{B}^{\alpha_{b-1}}$.
* `alphaSum`, `IsNonIntInterval`: interval regularity sums and non-integrality condition `(2.2)`
  (`\eqref{assump}`).
* `DSeq`, `DFunc`, `CSeq`, `FSeq`: recursive formal derivative pieces $D_{[a, b)}^{k, j}$,
  sums $D_{[a, b)}^k$, commutator remainders $C_{[a, b)}^{k, j}$, and auxiliary Leibniz tensors
  $F_{[a, b)}^{k, j}$, together with their defining recurrence equations.
-/

public section

noncomputable section

open Distribution Filter FourierTransform MeasureTheory Metric ProbabilityTheory
open SchwartzMap TauCeti TemperedDistribution Topology
open scoped ContDiff ENNReal NNReal SchwartzMap

namespace Papers.arxiv_2409_10817

section IteratedProd

variable {d : ℕ}

/-- Low-pass partial sum $a^{< j - N}(x) := \sum_{i < j - N} a^i(x)$ (`eq:abstractparaproduct2`
and Remark `rem:<j-N>`). -/
@[expose]
def partialSumLt (N : ℕ) (a : ℕ → CoordinateSpace d → ℂ) (j : ℕ)
    (x : CoordinateSpace d) : ℂ :=
  ∑ i ∈ Finset.range (j - N), a i x

/-- Binary paraproduct sequence $(f, g)_N^j(x) := f^{< j - N}(x) g^j(x)$. -/
@[expose]
def bpairProd (N : ℕ) (f g : ℕ → CoordinateSpace d → ℂ) (j : ℕ)
    (x : CoordinateSpace d) : ℂ :=
  partialSumLt N f j x * g j x

/-- Pointwise evaluation of `partialSumLt`. -/
@[simp]
theorem partialSumLt_apply (N : ℕ) (a : ℕ → CoordinateSpace d → ℂ) (j : ℕ)
    (x : CoordinateSpace d) :
    partialSumLt N a j x = ∑ i ∈ Finset.range (j - N), a i x := by
  rfl

/-- Pointwise evaluation of `bpairProd`. -/
@[simp]
theorem bpairProd_apply (N : ℕ) (f g : ℕ → CoordinateSpace d → ℂ) (j : ℕ)
    (x : CoordinateSpace d) :
    bpairProd N f g j x = partialSumLt N f j x * g j x := by
  rfl

private theorem coeFn_lp_sum' (s : Finset ℕ)
    (g : ℕ → Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
    ((∑ i ∈ s, g i : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
      CoordinateSpace d → ℂ) =ᵐ[volume] fun x ↦ ∑ i ∈ s, (g i : CoordinateSpace d → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ ∞ volume] with x hx
    exact hx.trans (by simp)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (g i) (∑ j ∈ s, g j), ih] with x hadd hih
    rw [hadd, Pi.add_apply, hih, Finset.sum_insert hi]

private theorem isVanishingOn_finsetSum' {ι : Type*} {A : Finset ι}
    {T : ι → 𝓢'(CoordinateSpace d, ℂ)} {U : Set (CoordinateSpace d)}
    (h : ∀ i ∈ A, IsVanishingOn (T i) U) :
    IsVanishingOn (∑ i ∈ A, T i : 𝓢'(CoordinateSpace d, ℂ)) U := by
  intro ψ hψ
  rw [_root_.sum_apply]
  exact Finset.sum_eq_zero fun i hi ↦ h i hi ψ hψ

/-- Dyadic block closure of `bpairProd`: if `f ∈ 𝔹^α(R₁)` (`α > 0`) and `g ∈ 𝔹^β(R₂)`, then
`bpairProd N f g ∈ 𝔹^β(R₁ + R₂)` with `‖(f, g)_N‖_β ≤ (1 - 2^(-α))⁻¹ * ‖f‖_α * ‖g‖_β`. -/
theorem isDyadicBlockSeq_bpairProd (N : ℕ) {R₁ R₂ α β : ℝ} (hα : 0 < α)
    {f g : ℕ → CoordinateSpace d → ℂ} (hf : IsDyadicBlockSeq R₁ α ∞ ∞ f)
    (hg : IsDyadicBlockSeq R₂ β ∞ ∞ g) :
    IsDyadicBlockSeq (R₁ + R₂) β ∞ ∞ (bpairProd N f g) ∧
      dyadicNorm β ∞ ∞ (bpairProd N f g) ≤
        (1 - (2 : ℝ) ^ (-α))⁻¹ * dyadicNorm α ∞ ∞ f * dyadicNorm β ∞ ∞ g := by
  have hR₁ : 0 < R₁ := hf.1
  have hR₂ : 0 < R₂ := hg.1
  have hR : 0 < R₁ + R₂ := add_pos hR₁ hR₂
  have hrα : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hα)
  let Kα : ℝ := (1 - (2 : ℝ) ^ (-α))⁻¹
  have hKα0 : 0 ≤ Kα := inv_nonneg.2 (sub_nonneg.2 hrα.le)
  have hlow_le (j : ℕ) (x : CoordinateSpace d) :
      ‖partialSumLt N f j x‖ ≤ Kα * dyadicNorm α ∞ ∞ f := by
    rw [partialSumLt_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ Finset.range (j - N), ‖f i x‖
        ≤ ∑ i ∈ Finset.range (j - N), dyadicNorm α ∞ ∞ f * ((2 : ℝ) ^ (-α)) ^ i := by
          refine Finset.sum_le_sum fun i _ ↦ (norm_dyadicBlock_le hf i x).trans_eq ?_
          rw [← Real.rpow_mul_natCast zero_le_two, mul_comm (-α) (i : ℝ), mul_neg, mul_comm]
      _ ≤ ∑' i : ℕ, dyadicNorm α ∞ ∞ f * ((2 : ℝ) ^ (-α)) ^ i :=
          ((summable_geometric_of_lt_one (by positivity) hrα).mul_left _).sum_le_tsum _
            fun _ _ ↦ mul_nonneg (dyadicNorm_nonneg _ _ _ _) (by positivity)
      _ = Kα * dyadicNorm α ∞ ∞ f := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hrα, mul_comm]
  have hcd (j : ℕ) : ContDiff ℝ ∞ (bpairProd N f g j) :=
    (ContDiff.sum fun i _ ↦ hf.2.1 i).mul (hg.2.1 j)
  let M : ℝ := Kα * dyadicNorm α ∞ ∞ f * dyadicNorm β ∞ ∞ g
  have hM0 : 0 ≤ M := mul_nonneg (mul_nonneg hKα0 (dyadicNorm_nonneg _ _ _ _))
    (dyadicNorm_nonneg _ _ _ _)
  have hbd (j : ℕ) (x : CoordinateSpace d) :
      ‖bpairProd N f g j x‖ ≤ M * (2 : ℝ) ^ (-((j : ℝ) * β)) := by
    rw [bpairProd_apply, norm_mul]
    exact (mul_le_mul (hlow_le j x) (norm_dyadicBlock_le hg j x) (norm_nonneg _)
      (mul_nonneg hKα0 (dyadicNorm_nonneg _ _ _ _))).trans_eq (by dsimp only [M]; ring)
  have hvan : ∀ (j : ℕ) (w : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))),
      (w : CoordinateSpace d → ℂ) =ᵐ[volume] bpairProd N f g j →
      IsVanishingOn (𝓕 (w : 𝓢'(CoordinateSpace d, ℂ)) : 𝓢'(CoordinateSpace d, ℂ))
        (closedBall (0 : CoordinateSpace d) ((R₁ + R₂) * 2 ^ j))ᶜ := by
    intro j w hw
    obtain ⟨_, _, uf, hae_f, hvan_f, _⟩ := hf
    obtain ⟨_, _, ug, hae_g, hvan_g, _⟩ := hg
    have hw_holder : w = (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ ∞ ∞
        (∑ i ∈ Finset.range (j - N), uf i) (ug j) := by
      refine Lp.ext ?_
      have hae_u : ∀ᵐ x ∂volume, ∀ i ∈ Finset.range (j - N),
          (uf i : CoordinateSpace d → ℂ) x = f i x :=
        ae_all_iff.2 fun i ↦ (hae_f i).mono fun x hx _ ↦ hx
      filter_upwards [hw, (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := ∞)
        (∑ i ∈ Finset.range (j - N), uf i) (ug j),
        coeFn_lp_sum' (Finset.range (j - N)) uf, hae_g j, hae_u] with
        x hwx hx hsum hgx hux
      dsimp only [ContinuousLinearMap.mul_apply'] at hx
      rw [hwx, ContinuousLinearMap.holderL_apply_apply, hx, hsum, hgx,
        bpairProd_apply, partialSumLt_apply]
      congr 1
      exact Finset.sum_congr rfl fun i hi ↦ (hux i hi).symm
    have hlow_van : IsVanishingOn
        (𝓕 ((∑ i ∈ Finset.range (j - N), uf i :
          Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ)) :
          𝓢'(CoordinateSpace d, ℂ))
        (closedBall (0 : CoordinateSpace d) (R₁ * 2 ^ j))ᶜ := by
      rw [Lp.toTemperedDistribution_sum,
        show (𝓕 (∑ i ∈ Finset.range (j - N), (uf i : 𝓢'(CoordinateSpace d, ℂ))) :
            𝓢'(CoordinateSpace d, ℂ)) =
          ∑ i ∈ Finset.range (j - N), (𝓕 (uf i : 𝓢'(CoordinateSpace d, ℂ)) :
            𝓢'(CoordinateSpace d, ℂ))
          from map_sum (fourierCLM ℂ 𝓢'(CoordinateSpace d, ℂ)) _ _]
      refine isVanishingOn_finsetSum' fun i hi ↦ ?_
      have hij : i ≤ j := by have := Finset.mem_range.1 hi; omega
      exact (hvan_f i).mono (Set.compl_subset_compl.2 (closedBall_subset_closedBall
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hij) hR₁.le)))
    have hg_van : IsVanishingOn (𝓕 (ug j : 𝓢'(CoordinateSpace d, ℂ)) :
        𝓢'(CoordinateSpace d, ℂ)) (closedBall (0 : CoordinateSpace d) (R₂ * 2 ^ j))ᶜ :=
      hvan_g j
    rw [hw_holder]
    refine (TemperedDistribution.isVanishingOn_fourier_holderL_closedBall_compl (p := ∞)
      (ContinuousLinearMap.mul ℂ ℂ) (by positivity) (by positivity) hlow_van hg_van).mono ?_
    exact Set.compl_subset_compl.2 (closedBall_subset_closedBall (le_of_eq (by ring)))
  exact isDyadicBlockSeq_and_dyadicNorm_le_of_top hR hM0 hcd hbd hvan

/-- Iterated paraproduct sequence $(\boldsymbol{f}_a, \dots, \boldsymbol{f}_{a + \text{len}})_N$
indexed by `len = b - a - 1`. -/
@[expose]
def iteratedProdLen (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ) :
    ℕ → ℕ → ℕ → CoordinateSpace d → ℂ
  | a, 0 => f a
  | a, len + 1 => bpairProd N (iteratedProdLen N f a len) (f (a + len + 1))

/-- Base step for `iteratedProdLen`. -/
@[simp]
theorem iteratedProdLen_zero (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ) (a : ℕ) :
    iteratedProdLen N f a 0 = f a :=
  rfl

/-- Successor step for `iteratedProdLen`. -/
@[simp]
theorem iteratedProdLen_succ (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ) (a len : ℕ) :
    iteratedProdLen N f a (len + 1) = bpairProd N (iteratedProdLen N f a len) (f (a + len + 1)) :=
  rfl

/-- Iterated paraproduct sequence $(\boldsymbol{f}_a, \dots, \boldsymbol{f}_{b-1})_N$ over the
half-open interval `[a, b)` (`0` when `b ≤ a`). -/
@[expose]
def iteratedProd (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ) (a b : ℕ) :
    ℕ → CoordinateSpace d → ℂ :=
  if a < b then iteratedProdLen N f a (b - a - 1) else 0

/-- Definition unfolding of `iteratedProd`. -/
theorem iteratedProd_def (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ) (a b : ℕ) :
    iteratedProd N f a b = if a < b then iteratedProdLen N f a (b - a - 1) else 0 :=
  rfl

/-- Singleton evaluation `iteratedProd N f a (a + 1) = f a`. -/
@[simp]
theorem iteratedProd_singleton (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ) (a : ℕ) :
    iteratedProd N f a (a + 1) = f a := by
  simp [iteratedProd]

/-- Recursive step `iteratedProd N f a (b + 1) = bpairProd N (iteratedProd N f a b) (f b)` for
`a < b`. -/
theorem iteratedProd_succ (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ) {a b : ℕ} (hab : a < b) :
    iteratedProd N f a (b + 1) = bpairProd N (iteratedProd N f a b) (f b) := by
  have h1 : a < b + 1 := by omega
  have hsub : b + 1 - a - 1 = (b - a - 1) + 1 := by omega
  have hidx : a + (b - a - 1) + 1 = b := by omega
  simp only [iteratedProd, h1, hab, ↓reduceIte, hsub, iteratedProdLen, hidx]

/-- Smoothness of every block `iteratedProd N f a b j` when each input block is `C^∞`. -/
theorem contDiff_iteratedProd (N : ℕ) {f : ℕ → ℕ → CoordinateSpace d → ℂ} {a b : ℕ}
    (hf : ∀ i ∈ Finset.Ico a b, ∀ j : ℕ, ContDiff ℝ ∞ (f i j)) (j : ℕ) :
    ContDiff ℝ ∞ (iteratedProd N f a b j) := by
  by_cases hab : a < b
  · obtain ⟨len, rfl⟩ : ∃ len : ℕ, b = a + len + 1 := ⟨b - a - 1, by omega⟩
    induction len generalizing j with
    | zero =>
      rw [add_zero, iteratedProd_singleton]
      exact hf a (Finset.mem_Ico.2 ⟨le_rfl, Nat.lt_succ_self a⟩) j
    | succ len ih =>
      rw [show a + (len + 1) + 1 = (a + len + 1) + 1 by omega,
        iteratedProd_succ N f (by omega)]
      change ContDiff ℝ ∞ (fun x ↦
        (∑ i ∈ Finset.range (j - N), iteratedProd N f a (a + len + 1) i x) *
          f (a + len + 1) j x)
      refine (ContDiff.sum fun i _ ↦ ?_).mul
        (hf (a + len + 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩) j)
      exact ih i (fun k hk j' ↦ hf k (Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 hk).1,
        by have := (Finset.mem_Ico.1 hk).2; omega⟩) j') (by omega)
  · simp only [iteratedProd, hab, ↓reduceIte]; exact contDiff_zero_fun

/-- Interval regularity sum $\alpha_{[a, b)} := \sum_{i = a}^{b - 1} \alpha_i$. -/
@[expose]
def alphaSum (α : ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico a b, α i

/-- Definition unfolding of `alphaSum`. -/
theorem alphaSum_def (α : ℕ → ℝ) (a b : ℕ) :
    alphaSum α a b = ∑ i ∈ Finset.Ico a b, α i :=
  rfl

/-- Additive splitting $\alpha_{[a, m)} + \alpha_{[m, b)} = \alpha_{[a, b)}$ for `a ≤ m ≤ b`. -/
theorem alphaSum_split (α : ℕ → ℝ) {a m b : ℕ} (ham : a ≤ m) (hmb : m ≤ b) :
    alphaSum α a m + alphaSum α m b = alphaSum α a b := by
  rw [alphaSum, alphaSum, alphaSum, Finset.sum_Ico_consecutive _ ham hmb]

/-- Positivity of `alphaSum α a b` for `a < b` when `α i > 0` on `[a, b)`. -/
theorem alphaSum_pos {α : ℕ → ℝ} {a b : ℕ} (hα : ∀ i ∈ Finset.Ico a b, 0 < α i) (hab : a < b) :
    0 < alphaSum α a b :=
  Finset.sum_pos hα (Finset.nonempty_Ico.2 hab)

/-- Singleton value `alphaSum α a (a + 1) = α a`. -/
@[simp]
theorem alphaSum_singleton (α : ℕ → ℝ) (a : ℕ) : alphaSum α a (a + 1) = α a := by
  simp [alphaSum]

/-- Non-integrality condition on `[a₀, b₀)`: $\alpha_{[a, b)} \notin \mathbb{N}$ for all
nonempty subintervals `[a, b) ⊆ [a₀, b₀)`. -/
@[expose]
def IsNonIntInterval (α : ℕ → ℝ) (a₀ b₀ : ℕ) : Prop :=
  ∀ a b : ℕ, a₀ ≤ a → a < b → b ≤ b₀ → ∀ n : ℕ, alphaSum α a b ≠ n

/-- Normalization coefficient $\prod_{i=a}^{b-2} (1 - 2^{-\alpha_i})^{-1}$ for `iteratedProd`. -/
@[expose]
def iterProdCoeff (α : ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∏ i ∈ Finset.Ico a (b - 1), (1 - (2 : ℝ) ^ (-(α i)))⁻¹

/-- Nonnegativity of `iterProdCoeff α a b` for positive exponents `α i > 0`. -/
theorem iterProdCoeff_nonneg {α : ℕ → ℝ} {a b : ℕ}
    (hα : ∀ i ∈ Finset.Ico a b, 0 < α i) : 0 ≤ iterProdCoeff α a b := by
  refine Finset.prod_nonneg fun i hi ↦ inv_nonneg.2 (sub_nonneg.2 ?_)
  have hi_lt : i < b := by have := (Finset.mem_Ico.1 hi).2; omega
  exact (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (neg_neg_of_pos (hα i (Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 hi).1, hi_lt⟩)))).le

/-- Membership and multilinear norm bound for `iteratedProd N f a b` in
$\mathbb{B}^{\alpha_{b-1}}$. -/
theorem isDyadicBlockSeq_iteratedProd (N : ℕ) {R α : ℕ → ℝ} {f : ℕ → ℕ → CoordinateSpace d → ℂ}
    {a b : ℕ} (hab : a < b) (hα : ∀ i ∈ Finset.Ico a b, 0 < α i)
    (hf : ∀ i ∈ Finset.Ico a b, IsDyadicBlockSeq (R i) (α i) ∞ ∞ (f i)) :
    IsDyadicBlockSeq (∑ i ∈ Finset.Ico a b, R i) (α (b - 1)) ∞ ∞ (iteratedProd N f a b) ∧
      dyadicNorm (α (b - 1)) ∞ ∞ (iteratedProd N f a b) ≤
        iterProdCoeff α a b * ∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i) := by
  obtain ⟨len, rfl⟩ : ∃ len : ℕ, b = a + len + 1 := ⟨b - a - 1, by omega⟩
  induction len with
  | zero =>
    rw [add_zero, iteratedProd_singleton, Nat.add_sub_cancel]
    have ha := hf a (Finset.mem_Ico.2 ⟨le_rfl, Nat.lt_succ_self a⟩)
    simpa [iterProdCoeff] using ha
  | succ len ih =>
    have hb_eq : a + (len + 1) + 1 = (a + len + 1) + 1 := by omega
    have hprev_lt : a < a + len + 1 := by omega
    have hsub : Finset.Ico a (a + len + 1) ⊆ Finset.Ico a (a + (len + 1) + 1) :=
      Finset.Ico_subset_Ico_right (by omega)
    obtain ⟨hseq_prev, hnorm_prev⟩ :=
      ih hprev_lt (fun i hi ↦ hα i (hsub hi)) (fun i hi ↦ hf i (hsub hi))
    have hlast := hf (a + len + 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
    have hα_prev : 0 < α (a + len) := hα (a + len) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
    rw [show a + len + 1 - 1 = a + len by omega] at hseq_prev hnorm_prev
    rw [hb_eq, iteratedProd_succ N f hprev_lt, Nat.add_sub_cancel]
    obtain ⟨hseq, hnorm⟩ := isDyadicBlockSeq_bpairProd N hα_prev hseq_prev hlast
    have hR_eq : (∑ i ∈ Finset.Ico a (a + len + 1), R i) + R (a + len + 1) =
        ∑ i ∈ Finset.Ico a ((a + len + 1) + 1), R i := by
      symm
      exact Finset.sum_Ico_succ_top (by omega : a ≤ a + len + 1) R
    rw [hR_eq] at hseq
    refine ⟨hseq, hnorm.trans ?_⟩
    have hinv0 : 0 ≤ (1 - (2 : ℝ) ^ (-α (a + len)))⁻¹ :=
      inv_nonneg.2 (sub_nonneg.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
        (neg_neg_of_pos hα_prev)).le)
    have hdn0 : 0 ≤ dyadicNorm (α (a + len + 1)) ∞ ∞ (f (a + len + 1)) :=
      dyadicNorm_nonneg _ _ _ _
    have hcoeff_eq : (1 - (2 : ℝ) ^ (-α (a + len)))⁻¹ * iterProdCoeff α a (a + len + 1) =
        iterProdCoeff α a ((a + len + 1) + 1) := by
      dsimp only [iterProdCoeff]
      rw [show a + len + 1 + 1 - 1 = a + len + 1 by omega,
        show a + len + 1 - 1 = a + len by omega,
        Finset.prod_Ico_succ_top (by omega : a ≤ a + len)
          (fun i ↦ (1 - (2 : ℝ) ^ (-(α i)))⁻¹),
        mul_comm]
    have hprod_eq : (∏ i ∈ Finset.Ico a (a + len + 1), dyadicNorm (α i) ∞ ∞ (f i)) *
        dyadicNorm (α (a + len + 1)) ∞ ∞ (f (a + len + 1)) =
        ∏ i ∈ Finset.Ico a ((a + len + 1) + 1), dyadicNorm (α i) ∞ ∞ (f i) := by
      symm
      exact Finset.prod_Ico_succ_top (by omega : a ≤ a + len + 1)
        (fun i ↦ dyadicNorm (α i) ∞ ∞ (f i))
    calc (1 - (2 : ℝ) ^ (-α (a + len)))⁻¹ *
          dyadicNorm (α (a + len)) ∞ ∞ (iteratedProd N f a (a + len + 1)) *
          dyadicNorm (α (a + len + 1)) ∞ ∞ (f (a + len + 1))
        ≤ (1 - (2 : ℝ) ^ (-α (a + len)))⁻¹ *
            (iterProdCoeff α a (a + len + 1) *
              ∏ i ∈ Finset.Ico a (a + len + 1), dyadicNorm (α i) ∞ ∞ (f i)) *
            dyadicNorm (α (a + len + 1)) ∞ ∞ (f (a + len + 1)) := by
          gcongr
      _ = ((1 - (2 : ℝ) ^ (-α (a + len)))⁻¹ * iterProdCoeff α a (a + len + 1)) *
            ((∏ i ∈ Finset.Ico a (a + len + 1), dyadicNorm (α i) ∞ ∞ (f i)) *
              dyadicNorm (α (a + len + 1)) ∞ ∞ (f (a + len + 1))) := by ring
      _ = _ := by rw [hcoeff_eq, hprod_eq]

end IteratedProd

section FormalDerivativeDefs

variable {d : ℕ}

/-- Length-indexed recursive helper defining the dyadic derivative pieces $D_{[a, b)}^{k, j}(x)$
with `b = a + len + 1`. -/
@[expose]
def DSeqLen (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ) (α : ℕ → ℝ) :
    ℕ → ℕ → MultiIndex d → ℕ → CoordinateSpace d → ℂ
  | a, 0, k, j, x => partialDeriv k (f a j) x
  | a, len + 1, k, j, x =>
      let b := a + len + 2
      partialDeriv k (iteratedProdLen N f a (len + 1) j) x -
        ∑ m ∈ (Finset.Ico (a + 1) b).attach,
          ∑ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦
              (k₁.degree : ℝ) < alphaSum α a m.1 ∧ alphaSum α m.1 b ≤ ((k - k₁).degree : ℝ)),
            (MultiIndex.choose k k₁ : ℝ) •
              ((∑' i : ℕ, DSeqLen N f α a (m.1 - a - 1) k₁ i x) *
                DSeqLen N f α m.1 (b - m.1 - 1) (k - k₁) j x)
termination_by _ len _ _ _ => len
decreasing_by
  · have hm := Finset.mem_Ico.1 m.2; omega
  · have hm := Finset.mem_Ico.1 m.2; omega

/-- Dyadic formal derivative piece $D_{[a, b)}^{k, j}(x)$ on `[a, b)`. -/
@[expose]
def DSeq (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ) (α : ℕ → ℝ)
    (a b : ℕ) (k : MultiIndex d) (j : ℕ) (x : CoordinateSpace d) : ℂ :=
  if a < b then DSeqLen N f α a (b - a - 1) k j x else 0

/-- Formal iterated derivative $D_{[a, b)}^k(x) := \sum_{j = 0}^\infty D_{[a, b)}^{k, j}(x)$. -/
@[expose]
def DFunc (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ) (α : ℕ → ℝ)
    (a b : ℕ) (k : MultiIndex d) (x : CoordinateSpace d) : ℂ :=
  ∑' j : ℕ, DSeq N f α a b k j x

/-- Definition unfolding of `DFunc`. -/
theorem DFunc_def (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ) (α : ℕ → ℝ)
    (a b : ℕ) (k : MultiIndex d) (x : CoordinateSpace d) :
    DFunc N f α a b k x = ∑' j : ℕ, DSeq N f α a b k j x :=
  rfl

/-- Length-indexed recursive helper defining the commutator remainder coefficients
$C_{[a, b)}^{k, j}(x)$ with low-pass offset `N` and `b = a + len + 1`. -/
@[expose]
def CSeqLen (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ) (α : ℕ → ℝ) :
    ℕ → ℕ → MultiIndex d → ℕ → CoordinateSpace d → ℂ
  | a, len, k, j, x =>
      let b := a + len + 1
      partialDeriv k (partialSumLt N (iteratedProdLen N f a len) j) x -
        (if (k.degree : ℝ) < alphaSum α a b then
          ∑' i : ℕ, DSeqLen N f α a len k i x else 0) -
        ∑ m ∈ (Finset.Ico (a + 1) b).attach,
          ∑ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦ (k₁.degree : ℝ) < alphaSum α a m.1),
            (MultiIndex.choose k k₁ : ℝ) •
              ((∑' i : ℕ, DSeqLen N f α a (m.1 - a - 1) k₁ i x) *
                CSeqLen N f α m.1 (b - m.1 - 1) (k - k₁) j x)
termination_by _ len _ _ _ => len
decreasing_by
  have hm := Finset.mem_Ico.1 m.2; omega

/-- Commutator remainder coefficient $C_{[a, b)}^{k, j}(x)$ on `[a, b)`. -/
@[expose]
def CSeq (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ) (α : ℕ → ℝ)
    (a b : ℕ) (k : MultiIndex d) (j : ℕ) (x : CoordinateSpace d) : ℂ :=
  if a < b then CSeqLen N f α a (b - a - 1) k j x else 0

/-- Auxiliary Leibniz tensor $F_{[a, b)}^{k, j}$: equals $\partial^k f_a^j$ when `b = a + 1`, and
$\sum_{k_1 + k_2 = k} \binom{k}{k_1} C_{[a, b-1)}^{k_1, j} \partial^{k_2} f_{b-1}^j$ when
`a + 1 < b`. -/
@[expose]
def FSeq (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ) (α : ℕ → ℝ)
    (a b : ℕ) (k : MultiIndex d) (j : ℕ) (x : CoordinateSpace d) : ℂ :=
  if a < b then
    if a + 1 < b then
      ∑ k₁ ∈ MultiIndex.iicFinset k, (MultiIndex.choose k k₁ : ℝ) •
        (CSeq N f α a (b - 1) k₁ j x * partialDeriv (k - k₁) (f (b - 1) j) x)
    else partialDeriv k (f a j) x
  else 0

/-- On a singleton interval `[a, a + 1)`, `DSeq` equals `partialDeriv k (f a j)`. -/
theorem DSeq_singleton (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ) (α : ℕ → ℝ)
    (a : ℕ) (k : MultiIndex d) (j : ℕ) (x : CoordinateSpace d) :
    DSeq N f α a (a + 1) k j x = partialDeriv k (f a j) x := by
  simp [DSeq, DSeqLen]

/-- Recursive expansion of `DSeq` for `a + 1 < b`. -/
theorem DSeq_eq (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ) (α : ℕ → ℝ)
    {a b : ℕ} (hab : a + 1 < b) (k : MultiIndex d) (j : ℕ) (x : CoordinateSpace d) :
    DSeq N f α a b k j x =
      partialDeriv k (iteratedProd N f a b j) x -
        ∑ m ∈ Finset.Ico (a + 1) b,
          ∑ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦
              (k₁.degree : ℝ) < alphaSum α a m ∧ alphaSum α m b ≤ ((k - k₁).degree : ℝ)),
            (MultiIndex.choose k k₁ : ℝ) •
              (DFunc N f α a m k₁ x * DSeq N f α m b (k - k₁) j x) := by
  obtain ⟨len, rfl⟩ : ∃ len : ℕ, b = a + len + 2 := ⟨b - a - 2, by omega⟩
  have h1 : a < a + len + 2 := by omega
  have h2 : a + len + 2 - a - 1 = len + 1 := by omega
  have hD : DSeq N f α a (a + len + 2) k j x = DSeqLen N f α a (len + 1) k j x := by
    simp [DSeq, h1, h2]
  rw [hD, DSeqLen]
  have hprod : iteratedProdLen N f a (len + 1) j = iteratedProd N f a (a + len + 2) j := by
    simp [iteratedProd, h1, h2]
  rw [hprod]
  congr 1
  rw [← Finset.sum_attach (Finset.Ico (a + 1) (a + len + 2))]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ ?_
  have hm := Finset.mem_Ico.1 m.2
  have hD1 : (∑' i : ℕ, DSeqLen N f α a (m.1 - a - 1) k₁ i x) = DFunc N f α a m.1 k₁ x := by
    refine tsum_congr fun i ↦ ?_
    have hm1 : a < m.1 := by omega
    simp [DSeq, hm1]
  have hD2 : DSeqLen N f α m.1 (a + len + 2 - m.1 - 1) (k - k₁) j x =
      DSeq N f α m.1 (a + len + 2) (k - k₁) j x := by
    have hm2 : m.1 < a + len + 2 := hm.2
    simp [DSeq, hm2]
  rw [hD1, hD2]

/-- Recursive expansion of `CSeq` for `a < b`. -/
theorem CSeq_eq (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ) (α : ℕ → ℝ)
    {a b : ℕ} (hab : a < b) (k : MultiIndex d) (j : ℕ) (x : CoordinateSpace d) :
    CSeq N f α a b k j x =
      partialDeriv k (partialSumLt N (iteratedProd N f a b) j) x -
        (if (k.degree : ℝ) < alphaSum α a b then DFunc N f α a b k x else 0) -
        ∑ m ∈ Finset.Ico (a + 1) b,
          ∑ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦ (k₁.degree : ℝ) < alphaSum α a m),
            (MultiIndex.choose k k₁ : ℝ) •
              (DFunc N f α a m k₁ x * CSeq N f α m b (k - k₁) j x) := by
  obtain ⟨len, rfl⟩ : ∃ len : ℕ, b = a + len + 1 := ⟨b - a - 1, by omega⟩
  have h1 : a < a + len + 1 := by omega
  have hsub : a + len + 1 - a - 1 = len := by omega
  have hC : CSeq N f α a (a + len + 1) k j x = CSeqLen N f α a len k j x := by
    simp [CSeq, h1, hsub]
  rw [hC, CSeqLen]
  have hprod : partialSumLt N (iteratedProdLen N f a len) j =
      partialSumLt N (iteratedProd N f a (a + len + 1)) j := by
    funext z
    simp [partialSumLt, iteratedProd, h1, hsub]
  have hDF : (∑' i : ℕ, DSeqLen N f α a len k i x) = DFunc N f α a (a + len + 1) k x := by
    refine tsum_congr fun i ↦ ?_
    simp [DSeq, h1, hsub]
  rw [hprod, hDF]
  congr 1
  rw [← Finset.sum_attach (Finset.Ico (a + 1) (a + len + 1))]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ ?_
  have hm := Finset.mem_Ico.1 m.2
  have hD1 : (∑' i : ℕ, DSeqLen N f α a (m.1 - a - 1) k₁ i x) = DFunc N f α a m.1 k₁ x := by
    refine tsum_congr fun i ↦ ?_
    have hm1 : a < m.1 := by omega
    simp [DSeq, hm1]
  have hC2 : CSeqLen N f α m.1 (a + len + 1 - m.1 - 1) (k - k₁) j x =
      CSeq N f α m.1 (a + len + 1) (k - k₁) j x := by
    have hm2 : m.1 < a + len + 1 := hm.2
    simp [CSeq, hm2]
  rw [hD1, hC2]

/-- On `[a, a + 1)`, `FSeq` equals `partialDeriv k (f a j)`. -/
@[simp]
theorem FSeq_singleton (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ) (α : ℕ → ℝ)
    (a : ℕ) (k : MultiIndex d) (j : ℕ) (x : CoordinateSpace d) :
    FSeq N f α a (a + 1) k j x = partialDeriv k (f a j) x := by
  simp [FSeq]

/-- On `[b - 1, b)` with `a + 1 < b`, `FSeq` equals `partialDeriv k (f (b - 1) j)`. -/
theorem FSeq_pred_succ (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ) (α : ℕ → ℝ)
    {a b : ℕ} (hab : a + 1 < b) (k : MultiIndex d) (j : ℕ) (x : CoordinateSpace d) :
    FSeq N f α (b - 1) b k j x = partialDeriv k (f (b - 1) j) x := by
  have h1 : b - 1 < b := by omega
  have h2 : ¬ (b - 1) + 1 < b := by omega
  simp [FSeq, h1, h2]

/-- Leibniz expansion of `FSeq` on `[a, b)` when `a + 1 < b`. -/
theorem FSeq_eq (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ) (α : ℕ → ℝ)
    {a b : ℕ} (hab : a + 1 < b) (k : MultiIndex d) (j : ℕ) (x : CoordinateSpace d) :
    FSeq N f α a b k j x =
      ∑ k₁ ∈ MultiIndex.iicFinset k, (MultiIndex.choose k k₁ : ℝ) •
        (CSeq N f α a (b - 1) k₁ j x * partialDeriv (k - k₁) (f (b - 1) j) x) := by
  have h1 : a < b := by omega
  simp [FSeq, h1, hab]

end FormalDerivativeDefs

end Papers.arxiv_2409_10817
