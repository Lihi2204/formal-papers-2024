module

public import Papers.arxiv_2409_10817.AbstractTaylorEstimate
public import Papers.arxiv_2409_10817.BonyDecomp

import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Besov Derivatives, `D^k(f, g)`, and Theorem 1.1(1) (`arXiv:2409.10817v1`, Sections 1–2)

This module proves the supremum-quotient corollary of Theorem 2.8 (`thm:abstractparaproduct`),
Littlewood–Paley / Besov derivative closure, and the two-component Taylor estimate Theorem 1.1(1)
together with the formula `\eqref{eq:D(f,g)}` for `D^k(f, g)` of Masato Hoshino's *"A note on the
Taylor estimates of iterated paraproducts"* (`arXiv:2409.10817v1`):

* `iteratedRemainder_iSup_div_le`: supremum-quotient form of **Theorem 2.8**
  (`thm:abstractparaproduct`, `main.tex` lines 459–465).
* `pairSeq`, `tripleSeq`, `tendsto_sum_memLp_toDistr`: sequence and dominated
  tempered-distribution convergence helpers.
* `lpBlock_partialDerivDistr_comm`, `partialDerivDistr_memLPBesov`: commutation of
  Littlewood–Paley blocks with `∂^k` and boundedness `∂^k : B^s_{∞, ∞} → B^{s - |k|}_{∞, ∞}`.
* `DTwoFunc`, `DTwoFunc_continuous_and_bound`, `DTwoFunc_toDistr_eq`: bounded continuous formal
  derivative $D^k(f, g)$ (`\eqref{eq:D(f,g)}`, `main.tex` line 108).
* `omegaTwo`, `norm_omegaTwo_le`: **Theorem 1.1(1)** (`\eqref{mainthm1}`, `main.tex` lines
  100–114).
-/

@[expose] public section

noncomputable section

open Distribution Filter FourierTransform MeasureTheory Metric ProbabilityTheory
open SchwartzMap TauCeti TemperedDistribution Topology
open scoped ContDiff Convolution ENNReal LineDeriv NNReal SchwartzMap

namespace Papers.arxiv_2409_10817

section SequenceAndSumHelpers

variable {d : ℕ} {α : Type*}

/-- Supremum quotient bound for the iterated Taylor remainder $\Omega_{[a, b)}(y, x) /
\|y - x\|^{\alpha_{[a, b)}}$ of band-limited dyadic block sequences on $[a, b)$. -/
theorem iteratedRemainder_iSup_div_le (N : ℕ) {R α : ℕ → ℝ} {a₀ b₀ a b : ℕ}
    (ha0 : a₀ ≤ a) (hab : a < b) (hb0 : b ≤ b₀)
    (hR : ∀ i ∈ Finset.Ico a₀ b₀, 0 < R i)
    (hα : ∀ i ∈ Finset.Ico a₀ b₀, 0 < α i)
    (hNI : IsNonIntInterval α a₀ b₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f : ℕ → ℕ → CoordinateSpace d → ℂ},
        (∀ i ∈ Finset.Ico a b, IsDyadicBlockSeq (R i) (α i) ∞ ∞ (f i)) →
        (∀ x y : CoordinateSpace d,
          ‖iteratedRemainder N f α a b y x‖ / ‖y - x‖ ^ alphaSum α a b ≤
            C * (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i))) ∧
        (⨆ (x : CoordinateSpace d) (y : CoordinateSpace d),
          ‖iteratedRemainder N f α a b y x‖ / ‖y - x‖ ^ alphaSum α a b) ≤
          C * (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) := by
  obtain ⟨C, hC0, hpt⟩ := norm_iteratedRemainder_le (d := d) N ha0 hab hb0 hR hα hNI
  have hα_pos : 0 < alphaSum α a b :=
    alphaSum_pos (fun i hi ↦ hα i (Finset.Ico_subset_Ico ha0 hb0 hi)) hab
  refine ⟨C, hC0, fun {f} hf ↦ ?_⟩
  have hB : 0 ≤ C * (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) :=
    mul_nonneg hC0 (Finset.prod_nonneg fun _ _ ↦ dyadicNorm_nonneg _ _ _ _)
  have hdiv (x y : CoordinateSpace d) :
      ‖iteratedRemainder N f α a b y x‖ / ‖y - x‖ ^ alphaSum α a b ≤
        C * (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) := by
    rcases eq_or_lt_of_le (norm_nonneg (y - x)) with hr0 | hr_pos
    · rw [← hr0, Real.zero_rpow hα_pos.ne', div_zero]
      exact hB
    · exact (div_le_iff₀ (Real.rpow_pos_of_pos hr_pos _)).2 (hpt hf y x)
  refine ⟨hdiv, ?_⟩
  have hbdd_x : ∀ x : CoordinateSpace d,
      BddAbove (Set.range fun y : CoordinateSpace d ↦
        ‖iteratedRemainder N f α a b y x‖ / ‖y - x‖ ^ alphaSum α a b) := fun x ↦
    ⟨_, Set.forall_mem_range.2 fun y ↦ hdiv x y⟩
  have hsup_x (x : CoordinateSpace d) :
      (⨆ y : CoordinateSpace d, ‖iteratedRemainder N f α a b y x‖ / ‖y - x‖ ^ alphaSum α a b) ≤
        C * (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) :=
    ciSup_le fun y ↦ hdiv x y
  rcases isEmpty_or_nonempty (CoordinateSpace d) with hempty | hne
  · simp [hB]
  · exact ciSup_le hsup_x

/-- Two-element sequence `(a, b)` indexed on `ℕ`. -/
def pairSeq (a b : α) : ℕ → α :=
  fun i ↦ if i = 0 then a else b

/-- Definition unfolding of `pairSeq`. -/
theorem pairSeq_def (a b : α) (i : ℕ) : pairSeq a b i = if i = 0 then a else b :=
  rfl

/-- Evaluation of `pairSeq` at index `0`. -/
@[simp]
theorem pairSeq_zero (a b : α) : pairSeq a b 0 = a := rfl

/-- Evaluation of `pairSeq` at index `1`. -/
@[simp]
theorem pairSeq_one (a b : α) : pairSeq a b 1 = b := rfl

/-- Three-element sequence `(a, b, c)` indexed on `ℕ`. -/
def tripleSeq (a b c : α) : ℕ → α :=
  fun i ↦ if i = 0 then a else if i = 1 then b else c

/-- Definition unfolding of `tripleSeq`. -/
theorem tripleSeq_def (a b c : α) (i : ℕ) :
    tripleSeq a b c i = if i = 0 then a else if i = 1 then b else c :=
  rfl

/-- Evaluation of `tripleSeq` at index `0`. -/
@[simp]
theorem tripleSeq_zero (a b c : α) : tripleSeq a b c 0 = a := rfl

/-- Evaluation of `tripleSeq` at index `1`. -/
@[simp]
theorem tripleSeq_one (a b c : α) : tripleSeq a b c 1 = b := rfl

/-- Evaluation of `tripleSeq` at index `2`. -/
@[simp]
theorem tripleSeq_two (a b c : α) : tripleSeq a b c 2 = c := rfl

/-- Almost-everywhere evaluation of a finite sum in `Lp ℂ ∞`. -/
theorem coeFn_lp_finsetSum (s : Finset ℕ)
    (g : ℕ → Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
    ((∑ j ∈ s, g j : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) : CoordinateSpace d → ℂ) =ᵐ[
      volume] fun x ↦ ∑ j ∈ s, (g j : CoordinateSpace d → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℂ ∞ volume] with x hx; exact hx.trans (by simp)
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    filter_upwards [Lp.coeFn_add (g j) (∑ i ∈ s, g i), ih] with x hadd hih
    rw [hadd, Pi.add_apply, hih, Finset.sum_insert hj]

/-- Almost-everywhere evaluation of a finite sum over `MultiIndex d` in `Lp ℂ ∞`. -/
theorem coeFn_lp_finsetSum_multiIndex (s : Finset (MultiIndex d))
    (g : MultiIndex d → Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
    ((∑ k ∈ s, g k : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) : CoordinateSpace d → ℂ) =ᵐ[
      volume] fun x ↦ ∑ k ∈ s, (g k : CoordinateSpace d → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℂ ∞ volume] with x hx; exact hx.trans (by simp)
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    filter_upwards [Lp.coeFn_add (g k) (∑ i ∈ s, g i), ih] with x hadd hih
    rw [hadd, Pi.add_apply, hih, Finset.sum_insert hk]

/-- Convergence of partial sums of exponentially decaying continuous `L^∞` blocks in `𝓢'`. -/
theorem tendsto_sum_memLp_toDistr {u : ℕ → CoordinateSpace d → ℂ} {U : CoordinateSpace d → ℂ}
    {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcont : ∀ j : ℕ, Continuous (u j)) (hbd : ∀ j x, ‖u j x‖ ≤ C * r ^ j)
    (hsum : ∀ x : CoordinateSpace d, HasSum (fun j ↦ u j x) (U x))
    (hmem_u : ∀ j : ℕ, MemLp (u j) ∞ (volume : Measure (CoordinateSpace d)))
    (hmem_U : MemLp U ∞ (volume : Measure (CoordinateSpace d))) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N,
        (((hmem_u j).toLp (u j) : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
          𝓢'(CoordinateSpace d, ℂ)))
      atTop (𝓝 ((hmem_U.toLp U : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
        𝓢'(CoordinateSpace d, ℂ))) := by
  refine PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 fun ψ ↦ ?_
  have hdom : Tendsto (fun N : ℕ ↦
      ∫ x : CoordinateSpace d, ψ x • ∑ j ∈ Finset.range N, u j x)
      atTop (𝓝 (∫ x : CoordinateSpace d, ψ x • U x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖ψ x‖ * (C * (1 - r)⁻¹))
      (fun N ↦ ψ.continuous.aestronglyMeasurable.smul
        (continuous_finsetSum (Finset.range N) fun j _ ↦ hcont j).aestronglyMeasurable)
      (ψ.integrable.norm.mul_const _) (fun N ↦ .of_forall fun x ↦ ?_)
      (.of_forall fun x ↦ ?_)
    · rw [norm_smul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc ‖∑ j ∈ Finset.range N, u j x‖ ≤ ∑ j ∈ Finset.range N, ‖u j x‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range N, C * r ^ j := Finset.sum_le_sum fun j _ ↦ hbd j x
        _ ≤ ∑' j : ℕ, C * r ^ j :=
            ((summable_geometric_of_lt_one hr0 hr1).mul_left C).sum_le_tsum _
              fun _ _ ↦ mul_nonneg hC (pow_nonneg hr0 _)
        _ = C * (1 - r)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    · exact tendsto_const_nhds.smul (hsum x).tendsto_sum_nat
  have hlhs (N : ℕ) : (∑ j ∈ Finset.range N,
      (((hmem_u j).toLp (u j) : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
        𝓢'(CoordinateSpace d, ℂ))) ψ =
      ∫ x : CoordinateSpace d, ψ x • ∑ j ∈ Finset.range N, u j x := by
    rw [← Lp.toTemperedDistribution_sum, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    have hae : ∀ᵐ x ∂volume, ∀ j ∈ Finset.range N,
        ((hmem_u j).toLp (u j) : CoordinateSpace d → ℂ) x = u j x :=
      ae_all_iff.2 fun j ↦ (hmem_u j).coeFn_toLp.mono fun x hx _ ↦ hx
    filter_upwards [coeFn_lp_finsetSum (Finset.range N) (fun j ↦ (hmem_u j).toLp (u j)),
      hae] with x hsum_x hx
    rw [hsum_x]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ hx j hj
  have hrhs : ((hmem_U.toLp U : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
      𝓢'(CoordinateSpace d, ℂ)) ψ = ∫ x : CoordinateSpace d, ψ x • U x := by
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (hmem_U.coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only; rw [hx]
  rw [hrhs]
  exact hdom.congr fun N ↦ (hlhs N).symm

end SequenceAndSumHelpers

section BesovPartialDeriv

variable {d : ℕ}

private theorem lineDerivOp_eq_fourierMultiplierCLM (m : CoordinateSpace d)
    (u : 𝓢'(CoordinateSpace d, ℂ)) :
    (∂_{m} u : 𝓢'(CoordinateSpace d, ℂ)) =
      (2 * Real.pi * Complex.I) •
        TemperedDistribution.fourierMultiplierCLM ℂ
          (fun x : CoordinateSpace d ↦ ((inner ℝ x m : ℝ) : ℂ)) u := by
  symm
  rw [TemperedDistribution.fourierMultiplierCLM_apply, ← FourierTransform.fourierInv_smul,
    ← TemperedDistribution.fourier_lineDerivOp_eq, FourierTransform.fourierInv_fourier_eq]

/-- Commutativity of Littlewood–Paley blocks with directional derivatives on `𝓢'`. -/
theorem lpBlock_lineDerivOp_comm {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    (j : ℤ) (m : CoordinateSpace d) (u : 𝓢'(CoordinateSpace d, ℂ)) :
    lpBlock χ ϱ j (∂_{m} u) = ∂_{m} (lpBlock χ ϱ j u) := by
  have hm : (fun x : CoordinateSpace d ↦ ((inner ℝ x m : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp ((innerSL ℝ).flip m).hasTemperateGrowth
  rw [lineDerivOp_eq_fourierMultiplierCLM m u, lineDerivOp_eq_fourierMultiplierCLM m _,
    map_smul, lpBlock_fourierMultiplierCLM_comm hLP hm j u]

/-- Commutativity of Littlewood–Paley blocks `Δ_j` with multi-index derivatives `∂^k` on `𝓢'`. -/
theorem lpBlock_partialDerivDistr_comm {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    (j : ℤ) (k : MultiIndex d) (u : 𝓢'(CoordinateSpace d, ℂ)) :
    lpBlock χ ϱ j (partialDerivDistr k u) = partialDerivDistr k (lpBlock χ ϱ j u) := by
  rw [partialDerivDistr_def]
  induction multiIndexToWord k with
  | nil => simp
  | cons i is ih =>
    simp only [partialDerivWordDistr_cons, ContinuousLinearMap.comp_apply,
      LineDeriv.lineDerivOpCLM_apply]
    rw [lpBlock_lineDerivOp_comm hLP, ih]

private theorem norm_partialDeriv_lpSmoothSeq_le {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {s : ℝ} {u : 𝓢'(CoordinateSpace d, ℂ)}
    (hu : MemLPBesov χ ϱ s ∞ ∞ u) {uBlk : ℕ → Lp ℂ ∞ (volume : Measure (CoordinateSpace d))}
    (huBlk : ∀ n : ℕ, lpBlock χ ϱ ((n : ℤ) - 1) u = uBlk n) (k : MultiIndex d) (n : ℕ)
    (x : CoordinateSpace d) :
    ‖partialDeriv k (lpSmoothSeq hLP uBlk n) x‖ ≤
      bernsteinConst d k * (8 / 3 : ℝ) ^ k.degree * lpBesovNorm χ ϱ s ∞ ∞ u *
        (2 : ℝ) ^ (-(((n : ℤ) - 1 : ℝ) * (s - k.degree))) := by
  have huSeq := isDyadicBlockSeq_lpSmoothSeq hLP hu huBlk
  have hpd := isDyadicBlockSeq_partialDerivSeq k huSeq.1
  have hbd := norm_dyadicBlock_le hpd.1 n x
  have hexp : (2 : ℝ) ^ (-((n : ℝ) * (s - k.degree))) =
      (2 : ℝ) ^ (-(s - k.degree)) * (2 : ℝ) ^ (-(((n : ℤ) - 1 : ℝ) * (s - k.degree))) := by
    rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
  have hpow : (2 : ℝ) ^ (-(s - k.degree)) * (4 / 3 : ℝ) ^ k.degree * (2 : ℝ) ^ s =
      (8 / 3 : ℝ) ^ k.degree := by
    calc (2 : ℝ) ^ (-(s - k.degree)) * (4 / 3 : ℝ) ^ k.degree * (2 : ℝ) ^ s
        = ((2 : ℝ) ^ (-(s - k.degree)) * (2 : ℝ) ^ s) * (4 / 3 : ℝ) ^ k.degree := by ring
      _ = (2 : ℝ) ^ (k.degree : ℝ) * (4 / 3 : ℝ) ^ k.degree := by
          rw [← Real.rpow_add two_pos, show -(s - (k.degree : ℝ)) + s = k.degree by ring]
      _ = (2 : ℝ) ^ k.degree * (4 / 3 : ℝ) ^ k.degree := by rw [Real.rpow_natCast]
      _ = (8 / 3 : ℝ) ^ k.degree := by rw [← mul_pow]; norm_num
  have hdn : dyadicNorm (s - k.degree) ∞ ∞ (partialDerivSeq k (lpSmoothSeq hLP uBlk)) ≤
      bernsteinConst d k * (4 / 3 : ℝ) ^ k.degree * ((2 : ℝ) ^ s * lpBesovNorm χ ϱ s ∞ ∞ u) :=
    hpd.2.trans (mul_le_mul_of_nonneg_left huSeq.2
      (mul_nonneg (bernsteinConst_nonneg d k) (by positivity)))
  calc ‖partialDeriv k (lpSmoothSeq hLP uBlk n) x‖
      ≤ (2 : ℝ) ^ (-((n : ℝ) * (s - k.degree))) *
          dyadicNorm (s - k.degree) ∞ ∞ (partialDerivSeq k (lpSmoothSeq hLP uBlk)) := hbd
    _ ≤ (2 : ℝ) ^ (-((n : ℝ) * (s - k.degree))) *
          (bernsteinConst d k * (4 / 3 : ℝ) ^ k.degree *
            ((2 : ℝ) ^ s * lpBesovNorm χ ϱ s ∞ ∞ u)) :=
        mul_le_mul_of_nonneg_left hdn (by positivity)
    _ = bernsteinConst d k * ((2 : ℝ) ^ (-(s - k.degree)) * (4 / 3 : ℝ) ^ k.degree * (2 : ℝ) ^ s) *
          lpBesovNorm χ ϱ s ∞ ∞ u * (2 : ℝ) ^ (-(((n : ℤ) - 1 : ℝ) * (s - k.degree))) := by
        rw [hexp]; ring
    _ = _ := by rw [hpow]

/-- Identification of `lpBlock χ ϱ (n - 1) (partialDerivDistr k u)` with the `toLp` of
`partialDeriv k (lpSmoothSeq hLP uBlk n)`. -/
theorem lpBlock_partialDerivDistr_toLp_eq {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {s : ℝ} {u : 𝓢'(CoordinateSpace d, ℂ)}
    (hu : MemLPBesov χ ϱ s ∞ ∞ u) {uBlk : ℕ → Lp ℂ ∞ (volume : Measure (CoordinateSpace d))}
    (huBlk : ∀ n : ℕ, lpBlock χ ϱ ((n : ℤ) - 1) u = uBlk n) (k : MultiIndex d) (n : ℕ)
    (hmem_dn : MemLp (partialDeriv k (lpSmoothSeq hLP uBlk n)) ∞ volume) :
    lpBlock χ ϱ ((n : ℤ) - 1) (partialDerivDistr k u) =
      ((hmem_dn.toLp (partialDeriv k (lpSmoothSeq hLP uBlk n)) :
        Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ)) := by
  have huSeq := isDyadicBlockSeq_lpSmoothSeq hLP hu huBlk
  rw [lpBlock_partialDerivDistr_comm hLP, huBlk n]
  have hmem_f := memLp_dyadicBlock huSeq.1 n
  have hvan_n : IsVanishingOn (𝓕 (uBlk n : 𝓢'(CoordinateSpace d, ℂ)) :
      𝓢'(CoordinateSpace d, ℂ)) (closedBall (0 : CoordinateSpace d) ((4 / 3 : ℝ) * 2 ^ n))ᶜ := by
    rw [← huBlk n]; exact isVanishingOn_fourier_lpBlock_shifted hLP n u
  have hae_uf : (uBlk n : CoordinateSpace d → ℂ) =ᵐ[volume] lpSmoothSeq hLP uBlk n := by
    rw [lpSmoothSeq_apply]
    exact (smoothBandRep_ae_eq (by positivity) hvan_n).symm
  have huf_eq : uBlk n = hmem_f.toLp (lpSmoothSeq hLP uBlk n) :=
    Lp.ext (hae_uf.trans hmem_f.coeFn_toLp.symm)
  have hb_list : ∀ M : List (Fin d), M.length ≤ k.degree →
      ∃ B : ℝ, ∀ x : CoordinateSpace d,
        ‖TauCeti.coordinateDeriv M (lpSmoothSeq hLP uBlk n) x‖ ≤ B := by
    intro M _
    let kM : MultiIndex d := fun i ↦ M.count i
    refine ⟨bernsteinConst d kM * (8 / 3 : ℝ) ^ kM.degree * lpBesovNorm χ ϱ s ∞ ∞ u *
      (2 : ℝ) ^ (-(((n : ℤ) - 1 : ℝ) * (s - kM.degree))), fun x ↦ ?_⟩
    rw [coordinateDeriv_eq_partialDeriv_count M ((huSeq.1.2.1 n).of_le (by exact_mod_cast le_top))]
    exact norm_partialDeriv_lpSmoothSeq_le hLP hu huBlk kM n x
  nth_rw 1 [huf_eq]
  exact partialDerivDistr_toDistr_eq_partialDeriv k
    ((huSeq.1.2.1 n).of_le (by exact_mod_cast le_top)) hb_list hmem_f hmem_dn

/-- Continuity and boundedness of `partialDerivDistr k : B^s_{∞, ∞} → B^{s - |k|}_{∞, ∞}` for
arbitrary `s : ℝ` and `k : MultiIndex d`. -/
theorem partialDerivDistr_memLPBesov {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    (s : ℝ) (k : MultiIndex d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : 𝓢'(CoordinateSpace d, ℂ)}, MemLPBesov χ ϱ s ∞ ∞ u →
        MemLPBesov χ ϱ (s - k.degree) ∞ ∞ (partialDerivDistr k u) ∧
          lpBesovNorm χ ϱ (s - k.degree) ∞ ∞ (partialDerivDistr k u) ≤
            C * lpBesovNorm χ ϱ s ∞ ∞ u := by
  let C : ℝ := bernsteinConst d k * (8 / 3 : ℝ) ^ k.degree
  have hC0 : 0 ≤ C := mul_nonneg (bernsteinConst_nonneg d k) (by positivity)
  refine ⟨C, hC0, fun {u} hu ↦ ?_⟩
  obtain ⟨uBlk, huBlk, _⟩ := memLPBesov_iff.1 hu
  have hpd := isDyadicBlockSeq_partialDerivSeq k (isDyadicBlockSeq_lpSmoothSeq hLP hu huBlk).1
  have hmem_dn : ∀ n : ℕ, MemLp (partialDeriv k (lpSmoothSeq hLP uBlk n)) ∞ volume :=
    fun n ↦ memLp_dyadicBlock hpd.1 n
  let g : ℕ → Lp ℂ ∞ (volume : Measure (CoordinateSpace d)) :=
    fun n ↦ (hmem_dn n).toLp (partialDeriv k (lpSmoothSeq hLP uBlk n))
  refine memLPBesov_and_norm_le_of_top g
    (fun n ↦ lpBlock_partialDerivDistr_toLp_eq hLP hu huBlk k n (hmem_dn n)) fun n ↦ ?_
  have hgn : ‖g n‖ ≤ C * lpBesovNorm χ ϱ s ∞ ∞ u *
      (2 : ℝ) ^ (-(((n : ℤ) - 1 : ℝ) * (s - k.degree))) :=
    Lp.norm_top_le_of_ae_bound
      (mul_nonneg (mul_nonneg hC0 (lpBesovNorm_nonneg _ _ _ _ _ u)) (by positivity))
      ((hmem_dn n).coeFn_toLp.mono fun x hx ↦ by
        rw [hx]; exact norm_partialDeriv_lpSmoothSeq_le hLP hu huBlk k n x)
  calc (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * (s - k.degree)) * ‖g n‖
      ≤ (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * (s - k.degree)) *
          (C * lpBesovNorm χ ϱ s ∞ ∞ u *
            (2 : ℝ) ^ (-(((n : ℤ) - 1 : ℝ) * (s - k.degree)))) :=
        mul_le_mul_of_nonneg_left hgn (by positivity)
    _ = C * lpBesovNorm χ ϱ s ∞ ∞ u *
          ((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * (s - k.degree)) *
            (2 : ℝ) ^ (-(((n : ℤ) - 1 : ℝ) * (s - k.degree)))) := by ring
    _ = C * lpBesovNorm χ ϱ s ∞ ∞ u := by
        rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, mul_one]

end BesovPartialDeriv

section Theorem11Part1

variable {d : ℕ}

private theorem isNonIntInterval_pair {α β : ℝ}
    (hα_not : ∀ n : ℕ, α ≠ n) (hβ_not : ∀ n : ℕ, β ≠ n)
    (hαβ_not : ∀ n : ℕ, α + β ≠ n) :
    IsNonIntInterval (pairSeq α β) 0 2 := by
  intro a b ha0 hab hb0 n
  rcases (by omega : a = 0 ∧ b = 1 ∨ a = 0 ∧ b = 2 ∨ a = 1 ∧ b = 2) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa [alphaSum_singleton] using hα_not n
  · rw [alphaSum_def, show Finset.Ico 0 2 = {0, 1} from rfl, Finset.sum_pair (by decide)]
    simpa using hαβ_not n
  · simpa [alphaSum_singleton] using hβ_not n

/-- Canonical formal derivative $D^k(f, g)$ of the two-component paraproduct $f \prec g$. -/
def DTwoFunc {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {α β : ℝ} {f g : 𝓢'(CoordinateSpace d, ℂ)}
    (hf : MemLPBesov χ ϱ α ∞ ∞ f) (hg : MemLPBesov χ ϱ β ∞ ∞ g)
    (k : MultiIndex d) : CoordinateSpace d → ℂ :=
  let fSeq := lpSmoothSeq hLP (memLPBesov_iff.1 hf).choose
  let gSeq := lpSmoothSeq hLP (memLPBesov_iff.1 hg).choose
  DFunc 1 (pairSeq fSeq gSeq) (pairSeq α β) 0 2 k

/-- Definition unfolding of `DTwoFunc`. -/
theorem DTwoFunc_def {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {α β : ℝ} {f g : 𝓢'(CoordinateSpace d, ℂ)}
    (hf : MemLPBesov χ ϱ α ∞ ∞ f) (hg : MemLPBesov χ ϱ β ∞ ∞ g)
    (k : MultiIndex d) :
    DTwoFunc hLP hf hg k =
      DFunc 1 (pairSeq (lpSmoothSeq hLP (memLPBesov_iff.1 hf).choose)
        (lpSmoothSeq hLP (memLPBesov_iff.1 hg).choose)) (pairSeq α β) 0 2 k :=
  rfl

/-- Two-component Taylor remainder $\Omega^{\alpha, \beta}(f, g)(y, x)$ of $f \prec g$. -/
def omegaTwo {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {f g : 𝓢'(CoordinateSpace d, ℂ)}
    (hf : MemLPBesov χ ϱ α ∞ ∞ f) (hg : MemLPBesov χ ϱ β ∞ ∞ g)
    (y x : CoordinateSpace d) : ℂ :=
  let hfg : MemLPBesov χ ϱ β ∞ ∞ (bonyParaproduct χ ϱ f g) :=
    ((bonyParaproduct_memLPBesov_of_pos hLP hα).choose_spec.2 hf hg).2.1
  besovRep hLP hβ hfg y -
    ∑ k ∈ multiIndexLt d (α + β),
      ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) • DTwoFunc hLP hf hg k x -
    ∑ k ∈ multiIndexLt d α,
      ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
        (partialDeriv k (besovRep hLP hα hf) x * taylorRemainder β (besovRep hLP hβ hg) y x)

/-- Definition unfolding of `omegaTwo`. -/
theorem omegaTwo_def {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {f g : 𝓢'(CoordinateSpace d, ℂ)}
    (hf : MemLPBesov χ ϱ α ∞ ∞ f) (hg : MemLPBesov χ ϱ β ∞ ∞ g)
    (y x : CoordinateSpace d) :
    omegaTwo hLP hα hβ hf hg y x =
      besovRep hLP hβ ((bonyParaproduct_memLPBesov_of_pos hLP hα).choose_spec.2 hf hg).2.1 y -
        ∑ k ∈ multiIndexLt d (α + β),
          ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) • DTwoFunc hLP hf hg k x -
        ∑ k ∈ multiIndexLt d α,
          ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
            (partialDeriv k (besovRep hLP hα hf) x *
              taylorRemainder β (besovRep hLP hβ hg) y x) :=
  rfl

/-- Continuity and uniform bound for `D^k(f, g)` when `|k| < α + β`. -/
theorem DTwoFunc_continuous_and_bound {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hα_not : ∀ n : ℕ, α ≠ n) (hβ_not : ∀ n : ℕ, β ≠ n)
    (hαβ_not : ∀ n : ℕ, α + β ≠ n)
    {k : MultiIndex d} (hk : (k.degree : ℝ) < α + β) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f g : 𝓢'(CoordinateSpace d, ℂ)}
        (hf : MemLPBesov χ ϱ α ∞ ∞ f) (hg : MemLPBesov χ ϱ β ∞ ∞ g),
        Continuous (DTwoFunc hLP hf hg k) ∧
          ∀ x : CoordinateSpace d,
            ‖DTwoFunc hLP hf hg k x‖ ≤
              C * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g := by
  have hR : ∀ i ∈ Finset.Ico 0 2, (0 : ℝ) < pairSeq (4 / 3 : ℝ) (4 / 3 : ℝ) i := fun i _ ↦ by
    dsimp [pairSeq]; split_ifs <;> norm_num
  have hαp : ∀ i ∈ Finset.Ico 0 2, 0 < pairSeq α β i := fun i hi ↦ by
    have := Finset.mem_Ico.1 hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> [exact hα; exact hβ]
  have hNI := isNonIntInterval_pair hα_not hβ_not hαβ_not
  have hsum_ab : alphaSum (pairSeq α β) 0 2 = α + β := by
    rw [alphaSum_def, show Finset.Ico 0 2 = {0, 1} from rfl, Finset.sum_pair (by decide)]; rfl
  obtain ⟨C₀, θ, hC₀, hθ, hDF⟩ :=
    DFunc_continuous_and_bound (d := d) 1 le_rfl (by decide) le_rfl hR hαp hNI
      (by rwa [hsum_ab])
  have hr : (2 : ℝ) ^ (-θ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hθ)
  let K : ℝ := (1 - (2 : ℝ) ^ (-θ))⁻¹ * C₀ * ((2 : ℝ) ^ α * (2 : ℝ) ^ β)
  have hK0 : 0 ≤ K :=
    mul_nonneg (mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hr.le)) hC₀) (by positivity)
  refine ⟨K, hK0, fun {f g} hf hg ↦ ?_⟩
  let fBlk := (memLPBesov_iff.1 hf).choose
  let gBlk := (memLPBesov_iff.1 hg).choose
  have hfSeq := isDyadicBlockSeq_lpSmoothSeq hLP hf (memLPBesov_iff.1 hf).choose_spec.1
  have hgSeq := isDyadicBlockSeq_lpSmoothSeq hLP hg (memLPBesov_iff.1 hg).choose_spec.1
  have hseq : ∀ i ∈ Finset.Ico 0 2,
      IsDyadicBlockSeq (pairSeq (4 / 3 : ℝ) (4 / 3 : ℝ) i) (pairSeq α β i) ∞ ∞
        (pairSeq (lpSmoothSeq hLP fBlk) (lpSmoothSeq hLP gBlk) i) := fun i hi ↦ by
    have := Finset.mem_Ico.1 hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> [exact hfSeq.1; exact hgSeq.1]
  have hres := hDF hseq
  refine ⟨hres.2.2.1, fun x ↦ (hres.2.2.2 x).trans ?_⟩
  have hprod : ∏ i ∈ Finset.Ico 0 2, dyadicNorm (pairSeq α β i) ∞ ∞
        (pairSeq (lpSmoothSeq hLP fBlk) (lpSmoothSeq hLP gBlk) i) =
      dyadicNorm α ∞ ∞ (lpSmoothSeq hLP fBlk) * dyadicNorm β ∞ ∞ (lpSmoothSeq hLP gBlk) := by
    rw [show Finset.Ico 0 2 = {0, 1} from rfl, Finset.prod_pair (by decide)]; rfl
  rw [hprod]
  have h1 := mul_le_mul hfSeq.2 hgSeq.2 (dyadicNorm_nonneg _ _ _ _)
    (mul_nonneg (by positivity) (lpBesovNorm_nonneg _ _ _ _ _ f))
  calc (1 - (2 : ℝ) ^ (-θ))⁻¹ * C₀ *
        (dyadicNorm α ∞ ∞ (lpSmoothSeq hLP fBlk) * dyadicNorm β ∞ ∞ (lpSmoothSeq hLP gBlk))
      ≤ (1 - (2 : ℝ) ^ (-θ))⁻¹ * C₀ *
          (((2 : ℝ) ^ α * lpBesovNorm χ ϱ α ∞ ∞ f) *
            ((2 : ℝ) ^ β * lpBesovNorm χ ϱ β ∞ ∞ g)) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hr.le)) hC₀)
    _ = K * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g := by dsimp [K]; ring

/-- **Distributional characterization of `D^k(f, g)`**:
for `|k| < α + β`, `D^k(f, g)` represents
`∂^k(f ≺ g) - ∑_{k₁ + k₂ = k, |k₁| < α, |k₂| ≥ β} (k choose k₁) ∂^{k₁} f · ∂^{k₂} g`. -/
theorem DTwoFunc_toDistr_eq {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hα_not : ∀ n : ℕ, α ≠ n) (hβ_not : ∀ n : ℕ, β ≠ n)
    (hαβ_not : ∀ n : ℕ, α + β ≠ n)
    {f g : 𝓢'(CoordinateSpace d, ℂ)}
    (hf : MemLPBesov χ ϱ α ∞ ∞ f) (hg : MemLPBesov χ ϱ β ∞ ∞ g)
    {k : MultiIndex d} (hk : (k.degree : ℝ) < α + β)
    (hmem : MemLp (DTwoFunc hLP hf hg k) ∞ volume) :
    (hmem.toLp (DTwoFunc hLP hf hg k) : 𝓢'(CoordinateSpace d, ℂ)) =
      partialDerivDistr k (bonyParaproduct χ ϱ f g) -
        ∑ k₁ ∈ (MultiIndex.iicFinset k).filter
            (fun k₁ ↦ (k₁.degree : ℝ) < α ∧ β ≤ ((k - k₁).degree : ℝ)),
          (MultiIndex.choose k k₁ : ℂ) •
            bonyMul χ ϱ (partialDerivDistr k₁ f) (partialDerivDistr (k - k₁) g) := by
  let fBlk := (memLPBesov_iff.1 hf).choose
  let gBlk := (memLPBesov_iff.1 hg).choose
  have hfBlk := (memLPBesov_iff.1 hf).choose_spec.1
  have hgBlk := (memLPBesov_iff.1 hg).choose_spec.1
  let fSeq := lpSmoothSeq hLP fBlk
  let gSeq := lpSmoothSeq hLP gBlk
  have hfSeq := isDyadicBlockSeq_lpSmoothSeq hLP hf hfBlk
  have hgSeq := isDyadicBlockSeq_lpSmoothSeq hLP hg hgBlk
  let F := pairSeq fSeq gSeq
  let αSeq := pairSeq α β
  have hR : ∀ i ∈ Finset.Ico 0 2, (0 : ℝ) < pairSeq (4 / 3 : ℝ) (4 / 3 : ℝ) i := fun i _ ↦ by
    dsimp [pairSeq]; split_ifs <;> norm_num
  have hαp : ∀ i ∈ Finset.Ico 0 2, 0 < αSeq i := fun i hi ↦ by
    have := Finset.mem_Ico.1 hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> [exact hα; exact hβ]
  have hNI := isNonIntInterval_pair hα_not hβ_not hαβ_not
  have hsum_ab : alphaSum αSeq 0 2 = α + β := by
    rw [alphaSum_def, show Finset.Ico 0 2 = {0, 1} from rfl, Finset.sum_pair (by decide)]; rfl
  have hseq : ∀ i ∈ Finset.Ico 0 2,
      IsDyadicBlockSeq (pairSeq (4 / 3 : ℝ) (4 / 3 : ℝ) i) (αSeq i) ∞ ∞ (F i) := fun i hi ↦ by
    have := Finset.mem_Ico.1 hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> [exact hfSeq.1; exact hgSeq.1]
  obtain ⟨C₀, θ, hC₀, hθ, hDF⟩ :=
    DFunc_continuous_and_bound (d := d) 1 le_rfl (by decide) le_rfl hR hαp hNI
      (by rwa [hsum_ab])
  have hDF_spec := hDF hseq
  have hcont_Dseq (j : ℕ) : Continuous (DSeq 1 F αSeq 0 2 k j) := by
    refine continuous_DSeq 1 αSeq (fun i hi m ↦ ?_) (fun a' b' k' ha0 hab hb0 _ hk' ↦ ?_)
      1 0 2 k j le_rfl (by decide) le_rfl rfl le_rfl
    · have := Finset.mem_Ico.1 hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact hfSeq.1.2.1 m
      · exact hgSeq.1.2.1 m
    · exact ((DFunc_continuous_and_bound (d := d) 1 ha0 hab hb0 hR hαp hNI hk').choose_spec
        |>.choose_spec.2.2 (fun i hi ↦ hseq i (Finset.Ico_subset_Ico ha0 hb0 hi))).2.2.1
  let B₀ : ℝ := C₀ * ∏ i ∈ Finset.Ico 0 2, dyadicNorm (αSeq i) ∞ ∞ (F i)
  have hB₀ : 0 ≤ B₀ := mul_nonneg hC₀ (Finset.prod_nonneg fun _ _ ↦ dyadicNorm_nonneg _ _ _ _)
  have hmem_Dseq (j : ℕ) : MemLp (DSeq 1 F αSeq 0 2 k j) ∞ volume :=
    memLp_top_of_bound (hcont_Dseq j).aestronglyMeasurable
      (B₀ * (2 : ℝ) ^ (-((j : ℝ) * θ))) (.of_forall (hDF_spec.1 j))
  have hr : (2 : ℝ) ^ (-θ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hθ)
  have hD_lim : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N,
      (((hmem_Dseq j).toLp (DSeq 1 F αSeq 0 2 k j) :
        Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ)))
      atTop (𝓝 (hmem.toLp (DTwoFunc hLP hf hg k) : 𝓢'(CoordinateSpace d, ℂ))) :=
    tendsto_sum_memLp_toDistr hB₀ (by positivity) hr hcont_Dseq
      (fun j x ↦ (hDF_spec.1 j x).trans_eq (by
        rw [← Real.rpow_mul_natCast zero_le_two, mul_comm (-θ) (j : ℝ), mul_neg, mul_comm]))
      (fun x ↦ (hDF_spec.2.1 x).hasSum) hmem_Dseq hmem
  have hw_eq : (fun j x ↦ (∑ i ∈ Finset.range (j - 1), fSeq i x) * gSeq j x) =
      iteratedProd 1 F 0 2 := by
    ext j x
    rw [iteratedProd_def, show (2 - 0 - 1 : ℕ) = 1 by decide,
      ite_eq_left_of_eq_true _ _ (eq_true (by decide : 0 < 2)),
      iteratedProdLen_succ, bpairProd_apply, partialSumLt_apply, iteratedProdLen_zero]
    rfl
  obtain ⟨hw0, hbony_eq0⟩ := bonyParaproduct_toDistr_eq_dyadicSum hLP hα hβ hf hg hfBlk hgBlk
  have hw : IsDyadicBlockSeq (8 / 3) β ∞ ∞ (iteratedProd 1 F 0 2) := hw_eq ▸ hw0
  have hbony_eq :
      ((dyadicSumLp hβ hw : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
        𝓢'(CoordinateSpace d, ℂ)) = bonyParaproduct χ ϱ f g := by
    rw [← hbony_eq0]; congr 1
  have hpd_w := isDyadicBlockSeq_partialDerivSeq k hw
  have hlim_pd : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N,
      ((dyadicBlockLp hpd_w.1 j : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
        𝓢'(CoordinateSpace d, ℂ)))
      atTop (𝓝 (partialDerivDistr k (bonyParaproduct χ ϱ f g))) := by
    simpa only [hbony_eq] using tendsto_sum_partialDerivSeq_toDistr hβ hw k
  let S := (MultiIndex.iicFinset k).filter
    (fun k₁ ↦ (k₁.degree : ℝ) < α ∧ β ≤ ((k - k₁).degree : ℝ))
  have hDF01_eq (k₁ : MultiIndex d) (hk₁ : (k₁.degree : ℝ) < α) :
      DFunc 1 F αSeq 0 1 k₁ = partialDeriv k₁ (dyadicSum fSeq) := by
    ext x
    exact DFunc_singleton_eq (d := d) 1 (R := pairSeq (4 / 3 : ℝ) (4 / 3 : ℝ)) (α := αSeq)
      (a := 0) hα (f := F) (hseq 0 (by decide)) hk₁ x
  have hDF01_mem (k₁ : MultiIndex d) (hk₁ : (k₁.degree : ℝ) < α) :
      MemLp (DFunc 1 F αSeq 0 1 k₁) ∞ (volume : Measure (CoordinateSpace d)) := by
    rw [hDF01_eq k₁ hk₁]
    exact memLp_top_of_bound
      ((contDiff_partialDeriv_of_le (m := (0 : ℕ∞))
        (contDiff_dyadicSum hα hfSeq.1 (m := k₁.degree) hk₁) k₁
        (le_of_eq (zero_add _))).continuous).aestronglyMeasurable
      ((1 - (2 : ℝ) ^ (-(α - k₁.degree)))⁻¹ *
        (bernsteinConst d k₁ * (4 / 3 : ℝ) ^ k₁.degree) * dyadicNorm α ∞ ∞ fSeq)
      (.of_forall (norm_partialDeriv_dyadicSum_le hα hfSeq.1 hk₁))
  have hDF01_distr (k₁ : MultiIndex d) (hk₁ : (k₁.degree : ℝ) < α) :
      ((hDF01_mem k₁ hk₁).toLp (DFunc 1 F αSeq 0 1 k₁) : 𝓢'(CoordinateSpace d, ℂ)) =
        partialDerivDistr k₁ f := by
    have hf_rep := besovRep_eq_dyadicSum hLP hα hf hfBlk
    obtain ⟨hrep_mem, hrep_eq⟩ := memLp_besovRep_and_toDistr_eq hLP hα hf
    have hlp_f : (dyadicSumLp hα hfSeq.1 : 𝓢'(CoordinateSpace d, ℂ)) = f := by
      have hlp_eq : (dyadicSumLp hα hfSeq.1 : Lp ℂ ∞ volume) =
          hrep_mem.toLp (besovRep hLP hα hf) := by
        refine Lp.ext ((dyadicSumLp_ae_eq hα hfSeq.1).trans ?_)
        rw [← hf_rep]
        exact hrep_mem.coeFn_toLp.symm
      rw [hlp_eq, hrep_eq]
    have hmem_pd : MemLp (partialDeriv k₁ (dyadicSum fSeq)) ∞ volume := by
      simpa only [hDF01_eq k₁ hk₁] using hDF01_mem k₁ hk₁
    rw [← hlp_f, partialDeriv_dyadicSum_toDistr_eq hα hfSeq.1 hk₁ hmem_pd]
    congr 1
    exact Lp.ext <| (hDF01_mem k₁ hk₁).coeFn_toLp.trans
      (EventuallyEq.trans (ae_of_all _ fun x ↦ congrFun (hDF01_eq k₁ hk₁) x)
        hmem_pd.coeFn_toLp.symm)
  have hpd_g_seq := fun (k₂ : MultiIndex d) ↦ isDyadicBlockSeq_partialDerivSeq k₂ hgSeq.1
  have hlim_term (k₁ : MultiIndex d) (hk₁S : k₁ ∈ S) :
      Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N,
        (MultiIndex.choose k k₁ : ℂ) •
          distrMul (partialDerivDistr k₁ f)
            (lpBlock χ ϱ ((j : ℤ) - 1) (partialDerivDistr (k - k₁) g)))
      atTop (𝓝 ((MultiIndex.choose k k₁ : ℂ) •
        bonyMul χ ϱ (partialDerivDistr k₁ f) (partialDerivDistr (k - k₁) g))) := by
    have hk₁_le := MultiIndex.mem_iicFinset_iff.1 (Finset.mem_filter.1 hk₁S).1
    have hk₁_lt := (Finset.mem_filter.1 hk₁S).2.1
    have hs₁ : 0 < α - k₁.degree := sub_pos.2 hk₁_lt
    have hs_add : 0 < (α - k₁.degree) + (β - (k - k₁).degree) := by
      have hdeg : k₁.degree + (k - k₁).degree = k.degree := by
        rw [MultiIndex.degree_sub hk₁_le]
        have hle : k₁.degree ≤ k.degree := Finset.sum_le_sum fun i _ ↦ hk₁_le i
        omega
      have : (k₁.degree : ℝ) + ((k - k₁).degree : ℝ) = (k.degree : ℝ) := by exact_mod_cast hdeg
      linarith
    have hdu := (partialDerivDistr_memLPBesov hLP α k₁).choose_spec.2 hf
    have hdv := (partialDerivDistr_memLPBesov hLP β (k - k₁)).choose_spec.2 hg
    let gBlk_d : ℕ → Lp ℂ ∞ (volume : Measure (CoordinateSpace d)) := fun j ↦
      (memLp_dyadicBlock (hpd_g_seq (k - k₁)).1 j).toLp (partialDeriv (k - k₁) (gSeq j))
    have hgBlk_d (j : ℕ) : lpBlock χ ϱ ((j : ℤ) - 1) (partialDerivDistr (k - k₁) g) = gBlk_d j :=
      lpBlock_partialDerivDistr_toLp_eq hLP hg hgBlk (k - k₁) j
        (memLp_dyadicBlock (hpd_g_seq (k - k₁)).1 j)
    have hsub := tendsto_sum_distrMul_of_pos_add hLP hs₁ hs_add hdu.1 hdv.1 hgBlk_d
    rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
    intro φ
    have hφ := (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.1 hsub φ).const_smul
      (MultiIndex.choose k k₁ : ℂ)
    refine hφ.congr fun N ↦ ?_
    simp [Finset.mul_sum, hgBlk_d]
  have hsum_lim : Tendsto (fun N : ℕ ↦ ∑ k₁ ∈ S, ∑ j ∈ Finset.range N,
      (MultiIndex.choose k k₁ : ℂ) •
        distrMul (partialDerivDistr k₁ f)
          (lpBlock χ ϱ ((j : ℤ) - 1) (partialDerivDistr (k - k₁) g)))
      atTop (𝓝 (∑ k₁ ∈ S, (MultiIndex.choose k k₁ : ℂ) •
        bonyMul χ ϱ (partialDerivDistr k₁ f) (partialDerivDistr (k - k₁) g))) := by
    suffices h : ∀ T ⊆ S, Tendsto (fun N : ℕ ↦ ∑ k₁ ∈ T, ∑ j ∈ Finset.range N,
        (MultiIndex.choose k k₁ : ℂ) •
          distrMul (partialDerivDistr k₁ f)
            (lpBlock χ ϱ ((j : ℤ) - 1) (partialDerivDistr (k - k₁) g)))
        atTop (𝓝 (∑ k₁ ∈ T, (MultiIndex.choose k k₁ : ℂ) •
          bonyMul χ ϱ (partialDerivDistr k₁ f) (partialDerivDistr (k - k₁) g))) from
      h S Finset.Subset.rfl
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hsub
      simp_rw [Finset.sum_insert ha]
      exact (hlim_term a (hsub (Finset.mem_insert_self a s))).add
        (ih fun b hb ↦ hsub (Finset.mem_insert_of_mem hb))
  have hlim_rhs : Tendsto (fun N : ℕ ↦
      ∑ j ∈ Finset.range N, ((dyadicBlockLp hpd_w.1 j :
          Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ)) -
        ∑ k₁ ∈ S, ∑ j ∈ Finset.range N, (MultiIndex.choose k k₁ : ℂ) •
          distrMul (partialDerivDistr k₁ f)
            (lpBlock χ ϱ ((j : ℤ) - 1) (partialDerivDistr (k - k₁) g)))
      atTop (𝓝 (partialDerivDistr k (bonyParaproduct χ ϱ f g) -
        ∑ k₁ ∈ S, (MultiIndex.choose k k₁ : ℂ) •
          bonyMul χ ϱ (partialDerivDistr k₁ f) (partialDerivDistr (k - k₁) g))) :=
    hlim_pd.sub hsum_lim
  have hseq_eq (N : ℕ) :
      (∑ j ∈ Finset.range N,
        (((hmem_Dseq j).toLp (DSeq 1 F αSeq 0 2 k j) :
          Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ))) =
      ∑ j ∈ Finset.range N, ((dyadicBlockLp hpd_w.1 j :
          Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ)) -
        ∑ k₁ ∈ S, ∑ j ∈ Finset.range N, (MultiIndex.choose k k₁ : ℂ) •
          distrMul (partialDerivDistr k₁ f)
            (lpBlock χ ϱ ((j : ℤ) - 1) (partialDerivDistr (k - k₁) g)) := by
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let hmem_g (k₂ : MultiIndex d) :
        MemLp (partialDeriv k₂ (gSeq j)) ∞ (volume : Measure (CoordinateSpace d)) :=
      memLp_dyadicBlock (hpd_g_seq k₂).1 j
    let hmem_w :
        MemLp (partialDeriv k (iteratedProd 1 F 0 2 j)) ∞
          (volume : Measure (CoordinateSpace d)) :=
      memLp_dyadicBlock hpd_w.1 j
    let termLp : MultiIndex d → Lp ℂ ∞ (volume : Measure (CoordinateSpace d)) := fun k₁ ↦
      if hk₁ : (k₁.degree : ℝ) < α then
        (MultiIndex.choose k k₁ : ℂ) •
          (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ ∞ ∞
            ((hDF01_mem k₁ hk₁).toLp (DFunc 1 F αSeq 0 1 k₁))
            ((hmem_g (k - k₁)).toLp (partialDeriv (k - k₁) (gSeq j)))
      else 0
    have hsum_term :
        ∑ k₁ ∈ S, (MultiIndex.choose k k₁ : ℂ) •
          distrMul (partialDerivDistr k₁ f)
            (lpBlock χ ϱ ((j : ℤ) - 1) (partialDerivDistr (k - k₁) g)) =
          ((∑ k₁ ∈ S, termLp k₁ : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
            𝓢'(CoordinateSpace d, ℂ)) := by
      rw [Lp.toTemperedDistribution_sum]
      refine Finset.sum_congr rfl fun k₁ hk₁S ↦ ?_
      have hk₁_lt := (Finset.mem_filter.1 hk₁S).2.1
      rw [← hDF01_distr k₁ hk₁_lt,
        lpBlock_partialDerivDistr_toLp_eq hLP hg hgBlk (k - k₁) j (hmem_g (k - k₁)),
        distrMul_eq_holderL (p₁ := ∞) (p₂ := ∞) (p := ∞) rfl rfl,
        ← Lp.toTemperedDistribution_smul]
      congr 1
      dsimp only [termLp]
      rw [dite_eq_left hk₁_lt]
    have hdiff_lp : ∑ k₁ ∈ S, termLp k₁ =
        hmem_w.toLp (partialDeriv k (iteratedProd 1 F 0 2 j)) -
          (hmem_Dseq j).toLp (DSeq 1 F αSeq 0 2 k j) := by
      refine Lp.ext ?_
      have hae_t : ∀ᵐ x ∂volume, ∀ k₁ ∈ S,
          (termLp k₁ : CoordinateSpace d → ℂ) x =
            (MultiIndex.choose k k₁ : ℂ) *
              (DFunc 1 F αSeq 0 1 k₁ x * partialDeriv (k - k₁) (gSeq j) x) := by
        rw [ae_all_iff]
        intro k₁
        by_cases hk₁ : (k₁.degree : ℝ) < α
        · filter_upwards [Lp.coeFn_smul (MultiIndex.choose k k₁ : ℂ)
              ((ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ ∞ ∞
                ((hDF01_mem k₁ hk₁).toLp (DFunc 1 F αSeq 0 1 k₁))
                ((hmem_g (k - k₁)).toLp (partialDeriv (k - k₁) (gSeq j)))),
            (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := ∞)
              ((hDF01_mem k₁ hk₁).toLp (DFunc 1 F αSeq 0 1 k₁))
              ((hmem_g (k - k₁)).toLp (partialDeriv (k - k₁) (gSeq j))),
            (hDF01_mem k₁ hk₁).coeFn_toLp, (hmem_g (k - k₁)).coeFn_toLp] with
            x hsmul hhold h1 h2 _
          dsimp only [termLp, ContinuousLinearMap.mul_apply'] at hsmul hhold ⊢
          rw [dite_eq_left hk₁, hsmul, Pi.smul_apply,
            ContinuousLinearMap.holderL_apply_apply, hhold, h1, h2, smul_eq_mul]
        · exact .of_forall fun x hx ↦ absurd (Finset.mem_filter.1 hx).2.1 hk₁
      filter_upwards [coeFn_lp_finsetSum_multiIndex S termLp, hae_t,
        Lp.coeFn_sub
          (hmem_w.toLp (partialDeriv k (iteratedProd 1 F 0 2 j)))
          ((hmem_Dseq j).toLp (DSeq 1 F αSeq 0 2 k j)),
        hmem_w.coeFn_toLp, (hmem_Dseq j).coeFn_toLp] with
        x hsum_x htx hsub hpdx hDx
      rw [hsum_x, Finset.sum_congr rfl fun k₁ hk₁S ↦ htx k₁ hk₁S, hsub, Pi.sub_apply, hpdx, hDx]
      have hDeq := DSeq_eq (d := d) 1 F αSeq (by decide : 0 + 1 < 2) k j x
      rw [hDeq, show Finset.Ico 1 2 = {1} from rfl, Finset.sum_singleton]
      simp only [alphaSum_singleton, αSeq, pairSeq_zero, pairSeq_one, DSeq_singleton]
      have hsum_cast :
          ∑ k₁ ∈ S, (MultiIndex.choose k k₁ : ℂ) *
              (DFunc 1 F αSeq 0 1 k₁ x * partialDeriv (k - k₁) (gSeq j) x) =
            ∑ k₁ ∈ S, (MultiIndex.choose k k₁ : ℝ) •
              (DFunc 1 F αSeq 0 1 k₁ x * partialDeriv (k - k₁) (F 1 j) x) :=
        Finset.sum_congr rfl fun k₁ _ ↦ by rw [Complex.real_smul]; rfl
      rw [hsum_cast]
      abel
    have hw_blk_eq :
        dyadicBlockLp hpd_w.1 j = hmem_w.toLp (partialDeriv k (iteratedProd 1 F 0 2 j)) :=
      Lp.ext ((dyadicBlockLp_ae_eq hpd_w.1 j).trans hmem_w.coeFn_toLp.symm)
    rw [hsum_term, hdiff_lp, Lp.toTemperedDistribution_sub, ← hw_blk_eq]
    abel
  exact tendsto_nhds_unique (hD_lim.congr hseq_eq) hlim_rhs

/-- **Two-component Taylor remainder bound**:
for $\alpha, \beta \in (0, \infty) \setminus \mathbb{N}$ with $\alpha + \beta \notin \mathbb{N}$,
`‖\Omega^{\alpha, \beta}(f, g)(y, x)‖ ≤
  C ‖f‖_{B^\alpha_{∞,∞}} ‖g‖_{B^\beta_{∞,∞}} ‖y - x‖^{α+β}`. -/
theorem norm_omegaTwo_le {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hα_not : ∀ n : ℕ, α ≠ n) (hβ_not : ∀ n : ℕ, β ≠ n)
    (hαβ_not : ∀ n : ℕ, α + β ≠ n) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f g : 𝓢'(CoordinateSpace d, ℂ)}
        (hf : MemLPBesov χ ϱ α ∞ ∞ f) (hg : MemLPBesov χ ϱ β ∞ ∞ g)
        (y x : CoordinateSpace d),
        ‖omegaTwo hLP hα hβ hf hg y x‖ ≤
          C * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g * ‖y - x‖ ^ (α + β) := by
  have hR : ∀ i ∈ Finset.Ico 0 2, (0 : ℝ) < pairSeq (4 / 3 : ℝ) (4 / 3 : ℝ) i := fun i _ ↦ by
    dsimp [pairSeq]; split_ifs <;> norm_num
  have hαp : ∀ i ∈ Finset.Ico 0 2, 0 < pairSeq α β i := fun i hi ↦ by
    have := Finset.mem_Ico.1 hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> [exact hα; exact hβ]
  have hNI := isNonIntInterval_pair hα_not hβ_not hαβ_not
  obtain ⟨C₀, hC₀, hrem⟩ :=
    norm_iteratedRemainder_le (d := d) 1 le_rfl (by decide) le_rfl hR hαp hNI
  refine ⟨C₀ * ((2 : ℝ) ^ α * (2 : ℝ) ^ β),
    mul_nonneg hC₀ (by positivity), fun {f g} hf hg y x ↦ ?_⟩
  let fBlk := (memLPBesov_iff.1 hf).choose
  let gBlk := (memLPBesov_iff.1 hg).choose
  have hfBlk := (memLPBesov_iff.1 hf).choose_spec.1
  have hgBlk := (memLPBesov_iff.1 hg).choose_spec.1
  let fSeq := lpSmoothSeq hLP fBlk
  let gSeq := lpSmoothSeq hLP gBlk
  have hfSeq := isDyadicBlockSeq_lpSmoothSeq hLP hf hfBlk
  have hgSeq := isDyadicBlockSeq_lpSmoothSeq hLP hg hgBlk
  let F := pairSeq fSeq gSeq
  let αSeq := pairSeq α β
  have hseq : ∀ i ∈ Finset.Ico 0 2,
      IsDyadicBlockSeq (pairSeq (4 / 3 : ℝ) (4 / 3 : ℝ) i) (αSeq i) ∞ ∞ (F i) := fun i hi ↦ by
    have := Finset.mem_Ico.1 hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> [exact hfSeq.1; exact hgSeq.1]
  have hw_eq : (fun j x ↦ (∑ i ∈ Finset.range (j - 1), fSeq i x) * gSeq j x) =
      iteratedProd 1 F 0 2 := by
    ext j z
    rw [iteratedProd_def, show (2 - 0 - 1 : ℕ) = 1 by decide,
      ite_eq_left_of_eq_true _ _ (eq_true (by decide : 0 < 2)),
      iteratedProdLen_succ, bpairProd_apply, partialSumLt_apply, iteratedProdLen_zero]
    rfl
  obtain ⟨hw0, hbony_eq0⟩ := bonyParaproduct_toDistr_eq_dyadicSum hLP hα hβ hf hg hfBlk hgBlk
  have hw : IsDyadicBlockSeq (8 / 3) β ∞ ∞ (iteratedProd 1 F 0 2) := hw_eq ▸ hw0
  have hbony_eq :
      ((dyadicSumLp hβ hw : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
        𝓢'(CoordinateSpace d, ℂ)) = bonyParaproduct χ ϱ f g := by
    rw [← hbony_eq0]; congr 1
  let hfg : MemLPBesov χ ϱ β ∞ ∞ (bonyParaproduct χ ϱ f g) :=
    ((bonyParaproduct_memLPBesov_of_pos hLP hα).choose_spec.2 hf hg).2.1
  have hrep_fg : dyadicSum (iteratedProd 1 F 0 2) = besovRep hLP hβ hfg := by
    refine besovRep_eq_of_memLp hLP hβ hfg
      (contDiff_dyadicSum hβ hw (m := 0) (by simpa using hβ)).continuous
      (memLp_dyadicSum hβ hw) ?_
    rw [← hbony_eq]; congr 1
    exact Lp.ext ((memLp_dyadicSum hβ hw).coeFn_toLp.trans (dyadicSumLp_ae_eq hβ hw).symm)
  have hf_rep : dyadicSum fSeq = besovRep hLP hα hf := (besovRep_eq_dyadicSum hLP hα hf hfBlk).symm
  have hg_rep : dyadicSum gSeq = besovRep hLP hβ hg := (besovRep_eq_dyadicSum hLP hβ hg hgBlk).symm
  have hsum_ab : alphaSum αSeq 0 2 = α + β := by
    rw [alphaSum_def, show Finset.Ico 0 2 = {0, 1} from rfl, Finset.sum_pair (by decide)]; rfl
  have hDF01_eq (k : MultiIndex d) (hk : (k.degree : ℝ) < α) :
      DFunc 1 F αSeq 0 1 k = partialDeriv k (dyadicSum fSeq) := by
    ext z
    exact DFunc_singleton_eq (d := d) 1 (R := pairSeq (4 / 3 : ℝ) (4 / 3 : ℝ)) (α := αSeq)
      (a := 0) hα (f := F) (hseq 0 (by decide)) hk z
  have hrem12_eq :
      iteratedRemainder 1 F αSeq 1 2 y x = taylorRemainder β (dyadicSum gSeq) y x := by
    exact iteratedRemainder_singleton (d := d) 1 (R := pairSeq (4 / 3 : ℝ) (4 / 3 : ℝ))
      (α := αSeq) (a := 1) hβ (f := F) (hseq 1 (by decide)) y x
  have hω_eq : omegaTwo hLP hα hβ hf hg y x = iteratedRemainder 1 F αSeq 0 2 y x := by
    rw [iteratedRemainder_eq 1 F αSeq (by decide : 0 + 1 < 2) y x,
      show Finset.Ico 1 2 = {1} from rfl, Finset.sum_singleton, hrep_fg]
    have hpoly02 : iteratedPoly 1 F αSeq 0 2 y x =
        ∑ k ∈ multiIndexLt d (α + β),
          ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) • DTwoFunc hLP hf hg k x := by
      simp only [iteratedPoly_def, hsum_ab, DTwoFunc]; rfl
    have hpoly01 : iteratedPoly 1 F αSeq 0 1 y x =
        ∑ k ∈ multiIndexLt d α,
          ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
            partialDeriv k (besovRep hLP hα hf) x := by
      simp only [iteratedPoly_def, alphaSum_singleton, αSeq, pairSeq_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hDF01_eq k (mem_multiIndexLt_iff.1 hk), hf_rep]
    have hrem12 : iteratedRemainder 1 F αSeq 1 2 y x =
        taylorRemainder β (besovRep hLP hβ hg) y x := by
      rw [hrem12_eq, hg_rep]
    rw [omegaTwo, hpoly02, hpoly01, hrem12, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_mul_assoc]
  rw [hω_eq]
  refine (hrem hseq y x).trans ?_
  have hprod : ∏ i ∈ Finset.Ico 0 2, dyadicNorm (αSeq i) ∞ ∞ (F i) =
      dyadicNorm α ∞ ∞ fSeq * dyadicNorm β ∞ ∞ gSeq := by
    rw [show Finset.Ico 0 2 = {0, 1} from rfl, Finset.prod_pair (by decide)]; rfl
  rw [hsum_ab, hprod]
  have h1 := mul_le_mul hfSeq.2 hgSeq.2 (dyadicNorm_nonneg _ _ _ _)
    (mul_nonneg (by positivity) (lpBesovNorm_nonneg _ _ _ _ _ f))
  calc C₀ * (dyadicNorm α ∞ ∞ fSeq * dyadicNorm β ∞ ∞ gSeq) * ‖y - x‖ ^ (α + β)
      ≤ C₀ * (((2 : ℝ) ^ α * lpBesovNorm χ ϱ α ∞ ∞ f) *
          ((2 : ℝ) ^ β * lpBesovNorm χ ϱ β ∞ ∞ g)) * ‖y - x‖ ^ (α + β) := by
        gcongr
    _ = C₀ * ((2 : ℝ) ^ α * (2 : ℝ) ^ β) *
          lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g * ‖y - x‖ ^ (α + β) := by ring

end Theorem11Part1

end Papers.arxiv_2409_10817
