module

public import PaperLib.Analysis.FunctionalSpaces.Basic
public import Papers.arxiv_2409_10817.LittlewoodPaley

import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Littlewood–Paley Besov Spaces and Equivalence with `TauCeti.BesovSpace` (`arXiv:2409.10817v1`)

This module formalizes the Besov spaces $B_{p, q}^\alpha$ from Definition 2.1 (`dfn:paraproduct`)
of Masato Hoshino's *"A note on the Taylor estimates of iterated paraproducts"*
(`arXiv:2409.10817v1`) and proves equivalence and bilateral norm comparison with
`TauCeti.BesovSpace`:

* `MemLPBesov`, `lpBesovNorm`: Besov membership $u \in B_{p, q}^\alpha$ and norm
  $\|\{2^{j \alpha} \|\Delta_j u\|_{L^p}\}_{j = -1}^\infty\|_{\ell^q}$.
* `rpow_mul_norm_lpBlock_le`, `memLPBesov_and_norm_le_of_lp`, `memLPBesov_and_norm_le_of_top`:
  single-block and `lp`-majorization API.
* `exists_lpBlock_bump_overlap_offset`: finite dyadic overlap between `(χ, ϱ)`-blocks and
  `ContDiffBump` Littlewood–Paley blocks.
* `exists_lpBesovNorm_equiv_besov`, `memLPBesov_iff_memBesov`: equivalence and bilateral linear
  norm comparison between `MemLPBesov` and `TauCeti.BesovSpace`.
-/

@[expose] public section

noncomputable section

open Distribution Filter FourierTransform MeasureTheory Metric ProbabilityTheory
open SchwartzMap TauCeti TemperedDistribution Topology
open scoped ContDiff ENNReal NNReal SchwartzMap

namespace Papers.arxiv_2409_10817

section BesovEquivalence

variable {d : ℕ}

/-- Littlewood–Paley Besov space membership predicate `u ∈ B^α_{p, q}`:
$\{2^{j \alpha} \|\Delta_j u\|_{L^p}\}_{j = -1}^\infty \in \ell^q$. -/
def MemLPBesov (χ ϱ : CoordinateSpace d → ℝ) (α : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : 𝓢'(CoordinateSpace d, ℂ)) : Prop :=
  ∃ v : lp (fun _ : ℕ ↦ Lp ℂ p (volume : Measure (CoordinateSpace d))) q,
    ∀ n : ℕ, (v n : 𝓢'(CoordinateSpace d, ℂ)) =
      (((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) : ℝ) : ℂ) • lpBlock χ ϱ ((n : ℤ) - 1) u

/-- Characterization of `MemLPBesov` in terms of `Lᵖ` representatives `f n` and `Memℓp`. -/
theorem memLPBesov_iff {χ ϱ : CoordinateSpace d → ℝ} {α : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : 𝓢'(CoordinateSpace d, ℂ)} :
    MemLPBesov χ ϱ α p q u ↔
      ∃ f : ℕ → Lp ℂ p (volume : Measure (CoordinateSpace d)),
        (∀ n : ℕ, lpBlock χ ϱ ((n : ℤ) - 1) u = f n) ∧
          Memℓp (fun n : ℕ ↦ (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) * ‖f n‖) q := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨fun n ↦ (((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) : ℝ) : ℂ)⁻¹ • v n, fun n ↦ ?_,
      (lp.memℓp v).norm.mono fun n ↦ le_of_eq ?_⟩
    · rw [Lp.toTemperedDistribution_smul, hv,
        inv_smul_smul₀ (Complex.ofReal_ne_zero.2 (by positivity))]
    · rw [Real.norm_of_nonneg (by positivity), norm_smul, norm_inv,
        Complex.norm_of_nonneg (by positivity), mul_inv_cancel_left₀ (by positivity)]
  · rintro ⟨f, hf, hmem⟩
    refine ⟨⟨fun n ↦ (((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) : ℝ) : ℂ) • f n,
      hmem.mono fun n ↦ le_of_eq ?_⟩, fun n ↦ ?_⟩
    · rw [norm_smul, Complex.norm_of_nonneg (by positivity)]
    · change Lp.toTemperedDistribution ((((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) : ℝ) : ℂ) • f n) = _
      rw [hf n]; exact Lp.toTemperedDistribution_smul _ (f n)

/-- Besov norm $\|u\|_{B^\alpha_{p, q}} := \|\{2^{j\alpha} \|\Delta_j u\|_{L^p}\}_{j=-1}^\infty
\|_{\ell^q}$ guarded by `MemLPBesov`. -/
def lpBesovNorm (χ ϱ : CoordinateSpace d → ℝ) (α : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : 𝓢'(CoordinateSpace d, ℂ)) : ℝ := by
  classical exact if hu : MemLPBesov χ ϱ α p q u then ‖hu.choose‖ else 0

/-- Nonnegativity of `lpBesovNorm`. -/
theorem lpBesovNorm_nonneg (χ ϱ : CoordinateSpace d → ℝ) (α : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] (u : 𝓢'(CoordinateSpace d, ℂ)) :
    0 ≤ lpBesovNorm χ ϱ α p q u := by
  dsimp only [lpBesovNorm]
  split_ifs with hu
  · exact lp.norm_nonneg' hu.choose
  · exact le_rfl

private theorem lpBesovNorm_eq_norm_choose {χ ϱ : CoordinateSpace d → ℝ} {α : ℝ}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] {u : 𝓢'(CoordinateSpace d, ℂ)}
    (hu : MemLPBesov χ ϱ α p q u) :
    lpBesovNorm χ ϱ α p q u = ‖hu.choose‖ := by
  dsimp only [lpBesovNorm]
  split_ifs
  rfl

private theorem lp_eq_of_toDistr_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : Lp ℂ p (volume : Measure (CoordinateSpace d))}
    (h : (f : 𝓢'(CoordinateSpace d, ℂ)) = (g : 𝓢'(CoordinateSpace d, ℂ))) : f = g :=
  LinearMap.ker_eq_bot.1
    (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := (volume : Measure (CoordinateSpace d)))
      (p := p))
    (by simpa only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply] using h)

/-- Uniqueness of the `lp` witness in `MemLPBesov`, evaluating `lpBesovNorm`. -/
theorem lpBesovNorm_eq_of_witness {χ ϱ : CoordinateSpace d → ℝ} {α : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] {u : 𝓢'(CoordinateSpace d, ℂ)}
    (v : lp (fun _ : ℕ ↦ Lp ℂ p (volume : Measure (CoordinateSpace d))) q)
    (hv : ∀ n : ℕ, (v n : 𝓢'(CoordinateSpace d, ℂ)) =
      (((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) : ℝ) : ℂ) • lpBlock χ ϱ ((n : ℤ) - 1) u) :
    lpBesovNorm χ ϱ α p q u = ‖v‖ := by
  have hu : MemLPBesov χ ϱ α p q u := ⟨v, hv⟩
  rw [lpBesovNorm_eq_norm_choose hu]
  congr 1
  exact Subtype.ext <| funext fun n ↦ lp_eq_of_toDistr_eq (by rw [hu.choose_spec n, hv n])

/-- Evaluation of `lpBesovNorm` for `q = ∞` as `⨆ n, 2^{(n-1)α} ‖Δ_{n-1} u‖_{L^p}`. -/
theorem lpBesovNorm_eq_ciSup {χ ϱ : CoordinateSpace d → ℝ} {α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : 𝓢'(CoordinateSpace d, ℂ)} (hu : MemLPBesov χ ϱ α p ∞ u)
    {f : ℕ → Lp ℂ p (volume : Measure (CoordinateSpace d))}
    (hf : ∀ n : ℕ, lpBlock χ ϱ ((n : ℤ) - 1) u = f n) :
    lpBesovNorm χ ϱ α p ∞ u = ⨆ n : ℕ, (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) * ‖f n‖ := by
  obtain ⟨f₀, hf₀, hmem⟩ := memLPBesov_iff.1 hu
  have hfeq : f₀ = f := funext fun n ↦ lp_eq_of_toDistr_eq (by rw [← hf₀ n, hf n])
  subst hfeq
  let v : lp (fun _ : ℕ ↦ Lp ℂ p (volume : Measure (CoordinateSpace d))) ∞ :=
    ⟨fun n ↦ (((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) : ℝ) : ℂ) • f₀ n, by
      refine hmem.mono fun n ↦ le_of_eq ?_
      rw [norm_smul, Complex.norm_of_nonneg (by positivity)]⟩
  rw [lpBesovNorm_eq_of_witness v (fun n ↦ by
      change Lp.toTemperedDistribution ((((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) : ℝ) : ℂ) • f₀ n) = _
      rw [Lp.toTemperedDistribution_smul, hf n]),
    lp.norm_eq_ciSup]
  refine iSup_congr fun n ↦ ?_
  change ‖(((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) : ℝ) : ℂ) • f₀ n‖ = _
  rw [norm_smul, Complex.norm_of_nonneg (by positivity)]

/-- Evaluation of `lpBesovNorm` for `q < ∞`. -/
theorem lpBesovNorm_eq_tsum_rpow {χ ϱ : CoordinateSpace d → ℝ} {α : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hq : q ≠ (∞ : ℝ≥0∞)) {u : 𝓢'(CoordinateSpace d, ℂ)}
    (hu : MemLPBesov χ ϱ α p q u)
    {f : ℕ → Lp ℂ p (volume : Measure (CoordinateSpace d))}
    (hf : ∀ n : ℕ, lpBlock χ ϱ ((n : ℤ) - 1) u = f n) :
    lpBesovNorm χ ϱ α p q u =
      (∑' n : ℕ, ((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) * ‖f n‖) ^ q.toReal) ^ (1 / q.toReal) := by
  obtain ⟨f₀, hf₀, hmem⟩ := memLPBesov_iff.1 hu
  have hfeq : f₀ = f := funext fun n ↦ lp_eq_of_toDistr_eq (by rw [← hf₀ n, hf n])
  subst hfeq
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq
  let v : lp (fun _ : ℕ ↦ Lp ℂ p (volume : Measure (CoordinateSpace d))) q :=
    ⟨fun n ↦ (((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) : ℝ) : ℂ) • f₀ n, by
      refine hmem.mono fun n ↦ le_of_eq ?_
      rw [norm_smul, Complex.norm_of_nonneg (by positivity)]⟩
  rw [lpBesovNorm_eq_of_witness v (fun n ↦ by
      change Lp.toTemperedDistribution ((((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) : ℝ) : ℂ) • f₀ n) = _
      rw [Lp.toTemperedDistribution_smul, hf n]),
    lp.norm_eq_tsum_rpow hq0]
  congr 1
  refine tsum_congr fun n ↦ ?_
  change ‖(((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) : ℝ) : ℂ) • f₀ n‖ ^ q.toReal = _
  rw [norm_smul, Complex.norm_of_nonneg (by positivity)]

/-- Single-block weighted bound `2^{(n-1)α} ‖Δ_{n-1} u‖_{L^p} ≤ lpBesovNorm χ ϱ α p q u`. -/
theorem rpow_mul_norm_lpBlock_le {χ ϱ : CoordinateSpace d → ℝ} {α : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] {u : 𝓢'(CoordinateSpace d, ℂ)}
    (hu : MemLPBesov χ ϱ α p q u)
    {f : ℕ → Lp ℂ p (volume : Measure (CoordinateSpace d))}
    (hf : ∀ n : ℕ, lpBlock χ ϱ ((n : ℤ) - 1) u = f n) (n : ℕ) :
    (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) * ‖f n‖ ≤ lpBesovNorm χ ϱ α p q u := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rw [lpBesovNorm_eq_norm_choose hu]
  have hfn : ((((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) : ℝ) : ℂ)⁻¹ • hu.choose n) = f n :=
    lp_eq_of_toDistr_eq <| by
      rw [Lp.toTemperedDistribution_smul, hu.choose_spec n,
        inv_smul_smul₀ (Complex.ofReal_ne_zero.2 (by positivity)), hf n]
  have hnorm : ‖hu.choose n‖ = (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) * ‖f n‖ := by
    rw [← hfn, norm_smul, norm_inv, Complex.norm_of_nonneg (by positivity),
      mul_inv_cancel_left₀ (by positivity)]
  rw [← hnorm]
  exact lp.norm_apply_le_norm hq0 hu.choose n

/-- Majorization lemma for `MemLPBesov` and `lpBesovNorm` from any `lp (fun _ ↦ ℝ) q` bound. -/
theorem memLPBesov_and_norm_le_of_lp {χ ϱ : CoordinateSpace d → ℝ} {α : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] {u : 𝓢'(CoordinateSpace d, ℂ)}
    (f : ℕ → Lp ℂ p (volume : Measure (CoordinateSpace d)))
    (hf : ∀ n : ℕ, lpBlock χ ϱ ((n : ℤ) - 1) u = f n) (w : lp (fun _ : ℕ ↦ ℝ) q)
    (hw : ∀ n : ℕ, (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) * ‖f n‖ ≤ w n) :
    MemLPBesov χ ϱ α p q u ∧ lpBesovNorm χ ϱ α p q u ≤ ‖w‖ := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hmem : Memℓp (fun n : ℕ ↦ (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) * ‖f n‖) q := by
    refine (lp.memℓp w).mono fun n ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact hw n
  have hu : MemLPBesov χ ϱ α p q u := memLPBesov_iff.2 ⟨f, hf, hmem⟩
  let v : lp (fun _ : ℕ ↦ Lp ℂ p (volume : Measure (CoordinateSpace d))) q :=
    ⟨fun n ↦ (((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) : ℝ) : ℂ) • f n, hmem.mono fun n ↦ le_of_eq <| by
      rw [norm_smul, Complex.norm_of_nonneg (by positivity)]⟩
  refine ⟨hu, ?_⟩
  rw [lpBesovNorm_eq_of_witness v (fun n ↦ by
      change Lp.toTemperedDistribution ((((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) : ℝ) : ℂ) • f n) = _
      rw [Lp.toTemperedDistribution_smul, hf n])]
  refine lp.norm_mono hq0 fun n ↦ ?_
  change ‖(((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) : ℝ) : ℂ) • f n‖ ≤ ‖w n‖
  rw [norm_smul, Complex.norm_of_nonneg (by positivity)]
  exact (hw n).trans (le_abs_self (w n))

/-- Majorization lemma for `MemLPBesov` and `lpBesovNorm` when `q = ∞`. -/
theorem memLPBesov_and_norm_le_of_top {χ ϱ : CoordinateSpace d → ℝ} {α : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {u : 𝓢'(CoordinateSpace d, ℂ)}
    (f : ℕ → Lp ℂ p (volume : Measure (CoordinateSpace d)))
    (hf : ∀ n : ℕ, lpBlock χ ϱ ((n : ℤ) - 1) u = f n) {C : ℝ}
    (hbd : ∀ n : ℕ, (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) * ‖f n‖ ≤ C) :
    MemLPBesov χ ϱ α p ∞ u ∧ lpBesovNorm χ ϱ α p ∞ u ≤ C := by
  have hu : MemLPBesov χ ϱ α p ∞ u :=
    memLPBesov_iff.2 ⟨f, hf, memℓp_infty_iff.2 ⟨C, Set.forall_mem_range.2 fun n ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hbd n⟩⟩
  refine ⟨hu, ?_⟩
  rw [lpBesovNorm_eq_ciSup hu hf]
  exact ciSup_le hbd

/-- Zero distribution belongs to `B^α_{p, q}` with zero norm. -/
theorem memLPBesov_zero (χ ϱ : CoordinateSpace d → ℝ) (α : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] :
    MemLPBesov χ ϱ α p q (0 : 𝓢'(CoordinateSpace d, ℂ)) :=
  ⟨0, fun _ ↦ by
    change Lp.toTemperedDistribution (0 : Lp ℂ p volume) = _
    rw [Lp.toTemperedDistribution_zero, map_zero, smul_zero]⟩

/-- The Besov norm of the zero distribution vanishes. -/
@[simp]
theorem lpBesovNorm_zero (χ ϱ : CoordinateSpace d → ℝ) (α : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] :
    lpBesovNorm χ ϱ α p q (0 : 𝓢'(CoordinateSpace d, ℂ)) = 0 := by
  rw [lpBesovNorm_eq_of_witness (0 : lp _ q) (fun _ ↦ by
      change Lp.toTemperedDistribution (0 : Lp ℂ p volume) = _
      rw [Lp.toTemperedDistribution_zero, map_zero, smul_zero]),
    lp.norm_zero]

/-- Addition closure and triangle inequality for `MemLPBesov` and `lpBesovNorm`. -/
theorem memLPBesov_add {χ ϱ : CoordinateSpace d → ℝ} {α : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] {u v : 𝓢'(CoordinateSpace d, ℂ)}
    (hu : MemLPBesov χ ϱ α p q u) (hv : MemLPBesov χ ϱ α p q v) :
    MemLPBesov χ ϱ α p q (u + v) ∧
      lpBesovNorm χ ϱ α p q (u + v) ≤ lpBesovNorm χ ϱ α p q u + lpBesovNorm χ ϱ α p q v := by
  refine ⟨⟨hu.choose + hv.choose, fun n ↦ by
    rw [lp.coeFn_add, Pi.add_apply, Lp.toTemperedDistribution_add, hu.choose_spec n,
      hv.choose_spec n, map_add, smul_add]⟩, ?_⟩
  rw [lpBesovNorm_eq_of_witness (hu.choose + hv.choose) (fun n ↦ by
    rw [lp.coeFn_add, Pi.add_apply, Lp.toTemperedDistribution_add, hu.choose_spec n,
      hv.choose_spec n, map_add, smul_add]),
    lpBesovNorm_eq_norm_choose hu, lpBesovNorm_eq_norm_choose hv]
  exact norm_add_le _ _

/-- Complex scalar homogeneity of `MemLPBesov` and `lpBesovNorm`. -/
theorem memLPBesov_smul {χ ϱ : CoordinateSpace d → ℝ} {α : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] {u : 𝓢'(CoordinateSpace d, ℂ)} (c : ℂ) (hu : MemLPBesov χ ϱ α p q u) :
    MemLPBesov χ ϱ α p q (c • u) ∧
      lpBesovNorm χ ϱ α p q (c • u) = ‖c‖ * lpBesovNorm χ ϱ α p q u := by
  refine ⟨⟨c • hu.choose, fun n ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, Lp.toTemperedDistribution_smul, hu.choose_spec n,
      map_smul, smul_comm]⟩, ?_⟩
  rw [lpBesovNorm_eq_of_witness (c • hu.choose) (fun n ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, Lp.toTemperedDistribution_smul, hu.choose_spec n,
      map_smul, smul_comm]),
    lpBesovNorm_eq_norm_choose hu, norm_smul]

/-- Finite overlap between `(lpBlock χ ϱ (n - 1))` and `TauCeti`'s `littlewoodPaleyBlock ℂ φ m`.
-/
theorem exists_lpBlock_bump_overlap_offset {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) (φ : ContDiffBump (0 : CoordinateSpace d)) :
    ∃ L : ℕ, 1 ≤ L ∧
      (∀ n m : ℕ, n + L ≤ m →
        lpBlock χ ϱ ((n : ℤ) - 1) ∘L littlewoodPaleyBlock ℂ φ m = 0 ∧
          littlewoodPaleyBlock ℂ φ m ∘L lpBlock χ ϱ ((n : ℤ) - 1) = 0) ∧
      (∀ n m : ℕ, m + L ≤ n →
        lpBlock χ ϱ ((n : ℤ) - 1) ∘L littlewoodPaleyBlock ℂ φ m = 0 ∧
          littlewoodPaleyBlock ℂ φ m ∘L lpBlock χ ϱ ((n : ℤ) - 1) = 0) := by
  obtain ⟨k₁, hk₁⟩ := pow_unbounded_of_one_lt ((4 / 3 : ℝ) / φ.rIn) (one_lt_two (α := ℝ))
  obtain ⟨k₂, hk₂⟩ := pow_unbounded_of_one_lt (φ.rOut / (3 / 8 : ℝ)) (one_lt_two (α := ℝ))
  have hk₁' : (4 / 3 : ℝ) ≤ 2 ^ k₁ * φ.rIn := ((div_lt_iff₀ φ.rIn_pos).1 hk₁).le
  have hk₂' : φ.rOut ≤ (3 / 8 : ℝ) * 2 ^ k₂ :=
    ((div_lt_iff₀ (by norm_num : (0 : ℝ) < 3 / 8)).1 hk₂).le.trans_eq (mul_comm _ _)
  refine ⟨max k₁ k₂ + 2, by omega, fun n m hnm ↦ ?_, fun n m hmn ↦ ?_⟩
  · have hmul : ∀ ξ : CoordinateSpace d,
        lpSymbol χ ϱ ((n : ℤ) - 1) ξ * φ.inhomogeneousLittlewoodPaley m ξ = 0 := by
      intro ξ
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_add_one.2 (by omega)
      rcases le_or_gt ‖ξ‖ (2 ^ m' * φ.rIn) with hξ | hξ
      · rw [φ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le hξ, mul_zero]
      · suffices h0 : lpSymbol χ ϱ ((n : ℤ) - 1) ξ = 0 by rw [h0, zero_mul]
        have hle : (4 / 3 : ℝ) * 2 ^ n ≤ ‖ξ‖ := by
          calc (4 / 3 : ℝ) * 2 ^ n ≤ 2 ^ k₁ * φ.rIn * 2 ^ n := by gcongr
            _ = 2 ^ (n + k₁) * φ.rIn := by rw [pow_add]; ring
            _ ≤ 2 ^ m' * φ.rIn :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) φ.rIn_pos.le
            _ ≤ ‖ξ‖ := hξ.le
        rcases eq_or_ne n 0 with rfl | hn0
        · exact lpSymbol_neg_one_eq_zero_of_le_norm hLP (by simpa using hle)
        · have hn1 : (0 : ℤ) ≤ (n : ℤ) - 1 := by omega
          refine lpSymbol_nonneg_eq_zero_of_le_norm hLP hn1 (le_trans ?_ hle)
          have hp : (2 : ℝ) ^ ((n : ℤ) - 1) = (2 : ℝ) ^ (n - 1) := by
            rw [show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast]
          rw [hp]
          conv_rhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn0), pow_succ]
          linarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (n - 1)]
    have hn_tg := (hasCompactSupport_lpSymbol hLP ((n : ℤ) - 1)).hasTemperateGrowth
      (contDiff_lpSymbol hLP ((n : ℤ) - 1))
    have hm_tg := φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley m
    have hz₁ : ((fun ξ ↦ (φ.inhomogeneousLittlewoodPaley m ξ : ℂ)) *
        fun ξ ↦ (lpSymbol χ ϱ ((n : ℤ) - 1) ξ : ℂ)) = 0 := by
      ext ξ; rw [Pi.mul_apply, Pi.zero_apply, ← Complex.ofReal_mul, mul_comm, hmul ξ,
        Complex.ofReal_zero]
    have hz₂ : ((fun ξ ↦ (lpSymbol χ ϱ ((n : ℤ) - 1) ξ : ℂ)) *
        fun ξ ↦ (φ.inhomogeneousLittlewoodPaley m ξ : ℂ)) = 0 := by
      ext ξ; rw [Pi.mul_apply, Pi.zero_apply, ← Complex.ofReal_mul, hmul ξ, Complex.ofReal_zero]
    rw [lpBlock_def, littlewoodPaleyBlock_eq_fourierMultiplierCLM,
      TemperedDistribution.fourierMultiplierCLM_compL_fourierMultiplierCLM hm_tg hn_tg,
      TemperedDistribution.fourierMultiplierCLM_compL_fourierMultiplierCLM hn_tg hm_tg, hz₁, hz₂,
      show (0 : CoordinateSpace d → ℂ) = fun _ ↦ 0 from rfl,
      TemperedDistribution.fourierMultiplierCLM_const, zero_smul]
    exact ⟨rfl, rfl⟩
  · have hn1 : 1 ≤ n := by omega
    have hnn : (0 : ℤ) ≤ (n : ℤ) - 1 := by omega
    have hmul : ∀ ξ : CoordinateSpace d,
        lpSymbol χ ϱ ((n : ℤ) - 1) ξ * φ.inhomogeneousLittlewoodPaley m ξ = 0 := by
      intro ξ
      rcases le_or_gt (2 ^ m * φ.rOut) ‖ξ‖ with hξ | hξ
      · rw [φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm hξ, mul_zero]
      · suffices h0 : lpSymbol χ ϱ ((n : ℤ) - 1) ξ = 0 by rw [h0, zero_mul]
        refine lpSymbol_nonneg_eq_zero_of_norm_le hLP hnn (hξ.le.trans ?_)
        have hp : (2 : ℝ) ^ ((n : ℤ) - 1) = (2 : ℝ) ^ (n - 1) := by
          rw [show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast]
        rw [hp]
        calc (2 : ℝ) ^ m * φ.rOut ≤ 2 ^ m * ((3 / 8 : ℝ) * 2 ^ k₂) := by gcongr
          _ = (3 / 8 : ℝ) * 2 ^ (m + k₂) := by rw [pow_add]; ring
          _ ≤ (3 / 4 : ℝ) * 2 ^ (n - 1) :=
              mul_le_mul (by norm_num) (pow_le_pow_right₀ one_le_two (by omega))
                (by positivity) (by norm_num)
    have hn_tg := (hasCompactSupport_lpSymbol hLP ((n : ℤ) - 1)).hasTemperateGrowth
      (contDiff_lpSymbol hLP ((n : ℤ) - 1))
    have hm_tg := φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley m
    have hz₁ : ((fun ξ ↦ (φ.inhomogeneousLittlewoodPaley m ξ : ℂ)) *
        fun ξ ↦ (lpSymbol χ ϱ ((n : ℤ) - 1) ξ : ℂ)) = 0 := by
      ext ξ; rw [Pi.mul_apply, Pi.zero_apply, ← Complex.ofReal_mul, mul_comm, hmul ξ,
        Complex.ofReal_zero]
    have hz₂ : ((fun ξ ↦ (lpSymbol χ ϱ ((n : ℤ) - 1) ξ : ℂ)) *
        fun ξ ↦ (φ.inhomogeneousLittlewoodPaley m ξ : ℂ)) = 0 := by
      ext ξ; rw [Pi.mul_apply, Pi.zero_apply, ← Complex.ofReal_mul, hmul ξ, Complex.ofReal_zero]
    rw [lpBlock_def, littlewoodPaleyBlock_eq_fourierMultiplierCLM,
      TemperedDistribution.fourierMultiplierCLM_compL_fourierMultiplierCLM hm_tg hn_tg,
      TemperedDistribution.fourierMultiplierCLM_compL_fourierMultiplierCLM hn_tg hm_tg, hz₁, hz₂,
      show (0 : CoordinateSpace d → ℂ) = fun _ ↦ 0 from rfl,
      TemperedDistribution.fourierMultiplierCLM_const, zero_smul]
    exact ⟨rfl, rfl⟩

private theorem rpow_sub_le_abs_mul (α a b R : ℝ) (hR : |a - b| ≤ R) :
    (2 : ℝ) ^ (a * α) ≤ (2 : ℝ) ^ (|α| * R) * (2 : ℝ) ^ (b * α) := by
  rw [← Real.rpow_add two_pos]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have hab : (a - b) * α ≤ |α| * R :=
    (le_abs_self _).trans (by
      rw [abs_mul, mul_comm |a - b|]
      exact mul_le_mul_of_nonneg_left hR (abs_nonneg _))
  linarith

/-- Each `(χ, ϱ)`-block decomposes as a bounded finite window sum of `φ`-blocks and vice versa,
giving **equivalence and bilateral norm comparison** between `MemLPBesov` and `TauCeti.BesovSpace`.
-/
theorem exists_lpBesovNorm_equiv_besov {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) (φ : ContDiffBump (0 : CoordinateSpace d)) (α : ℝ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      (∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : 𝓢'(CoordinateSpace d, ℂ)),
        (MemLPBesov χ ϱ α p q u ↔ u.MemBesov φ α p q)) ∧
      (∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : TauCeti.BesovSpace ℂ φ α p q),
        lpBesovNorm χ ϱ α p q u.toDistr ≤ C₂ * ‖u‖) ∧
      (∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {u : 𝓢'(CoordinateSpace d, ℂ)}
        (hu : u.MemBesov φ α p q),
        ‖hu.toBesovSpace‖ ≤ C₁ * lpBesovNorm χ ϱ α p q u) := by
  obtain ⟨L, hL1, hL_lo, hL_hi⟩ := exists_lpBlock_bump_overlap_offset hLP φ
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_lpBlock_eq_and_norm_le hLP
  obtain ⟨K₂, hK₂⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le (F := ℂ) φ
  let C₂ : ℝ := max K₁ 1 * (2 : ℝ) ^ (|α| * (L + 1)) * (2 * L)
  let C₁ : ℝ := max K₂ 1 * (2 : ℝ) ^ (|α| * (L + 1)) * (2 * L)
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  have hto_lp : ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (u : TauCeti.BesovSpace ℂ φ α p q),
      MemLPBesov χ ϱ α p q u.toDistr ∧ lpBesovNorm χ ϱ α p q u.toDistr ≤ C₂ * ‖u‖ := by
    intro p q _ _ u
    choose g hg hg_le using fun n m ↦ hK₁ (p := p) ((n : ℤ) - 1) (u.block m)
    let f : ℕ → Lp ℂ p (volume : Measure (CoordinateSpace d)) :=
      fun n ↦ ∑ m ∈ Finset.Ico (n - L) (n + L), g n m
    have hf : ∀ n : ℕ, lpBlock χ ϱ ((n : ℤ) - 1) u.toDistr = f n := by
      intro n
      have hlim := ((lpBlock χ ϱ ((n : ℤ) - 1)).continuous.tendsto u.toDistr).comp
        (tendsto_sum_littlewoodPaleyBlock φ u.toDistr)
      refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_ge_atTop (n + L)] with N hN
      dsimp only [Function.comp_apply, f]
      rw [map_sum, Lp.toTemperedDistribution_sum]
      symm
      calc ∑ m ∈ Finset.range N,
              lpBlock χ ϱ ((n : ℤ) - 1) (littlewoodPaleyBlock ℂ φ m u.toDistr)
          = ∑ m ∈ Finset.Ico (n - L) (n + L),
              lpBlock χ ϱ ((n : ℤ) - 1) (littlewoodPaleyBlock ℂ φ m u.toDistr) := by
            symm
            refine Finset.sum_subset
              (fun m hm ↦ Finset.mem_range.2 ((Finset.mem_Ico.1 hm).2.trans_le hN)) ?_
            intro m _ hmIco
            rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hmIco
            rcases hmIco with hml | hmr
            · exact (DFunLike.congr_fun (hL_hi n m (by omega)).1 u.toDistr).trans (by simp)
            · exact (DFunLike.congr_fun (hL_lo n m (by omega)).1 u.toDistr).trans (by simp)
        _ = ∑ m ∈ Finset.Ico (n - L) (n + L), (g n m : 𝓢'(CoordinateSpace d, ℂ)) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← u.coe_block m, hg n m]
    let bu : lp (fun _ : ℕ ↦ ℝ) q := ⟨fun m ↦ ‖u.weightedBlocks m‖, (lp.memℓp _).norm⟩
    let win : lp (fun _ : ℕ ↦ ℝ) q :=
      ⟨fun n ↦ ∑ m ∈ Finset.Ico (n - L) (n + L), bu m, (lp.memℓp bu).sum_Ico_sub_add L⟩
    let w : lp (fun _ : ℕ ↦ ℝ) q := (max K₁ 1 * (2 : ℝ) ^ (|α| * (L + 1))) • win
    have hw : ∀ n : ℕ, (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) * ‖f n‖ ≤ w n := by
      intro n
      change (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) * ‖f n‖ ≤
        max K₁ 1 * (2 : ℝ) ^ (|α| * (L + 1)) * ∑ m ∈ Finset.Ico (n - L) (n + L),
          ‖u.weightedBlocks m‖
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hm' := Finset.mem_Ico.1 hm
      have habs : |(((n : ℤ) - 1 : ℝ) - (m : ℝ))| ≤ (L + 1 : ℝ) := by
        rw [abs_sub_le_iff]
        constructor
        · have h : (n : ℤ) - 1 - (m : ℤ) ≤ (L : ℤ) + 1 := by omega
          exact_mod_cast h
        · have h : (m : ℤ) - ((n : ℤ) - 1) ≤ (L : ℤ) + 1 := by omega
          exact_mod_cast h
      have hrp := rpow_sub_le_abs_mul α ((n : ℤ) - 1 : ℝ) m (L + 1) habs
      have hgm : ‖g n m‖ ≤ max K₁ 1 * ‖u.block m‖ :=
        (hg_le n m).trans (mul_le_mul_of_nonneg_right (le_max_left K₁ 1) (norm_nonneg _))
      calc (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) * ‖g n m‖
          ≤ ((2 : ℝ) ^ (|α| * (L + 1)) * (2 : ℝ) ^ ((m : ℝ) * α)) * (max K₁ 1 * ‖u.block m‖) :=
            mul_le_mul hrp hgm (norm_nonneg _) (by positivity)
        _ = max K₁ 1 * (2 : ℝ) ^ (|α| * (L + 1)) * ((2 : ℝ) ^ (α * m) * ‖u.block m‖) := by
            rw [mul_comm (m : ℝ) α]; ring
        _ = max K₁ 1 * (2 : ℝ) ^ (|α| * (L + 1)) * ‖u.weightedBlocks m‖ := by
            rw [u.norm_weightedBlocks_apply]
    obtain ⟨hmem, hnorm⟩ := memLPBesov_and_norm_le_of_lp f hf w hw
    refine ⟨hmem, hnorm.trans ?_⟩
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    have hwin_norm : ‖win‖ ≤ 2 * L * ‖u‖ := by
      refine (lp.norm_le_of_forall_eq_sum_Ico_sub_add L fun _ ↦ rfl).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← u.norm_weightedBlocks]
      exact lp.norm_mono hq0 fun _ ↦ (norm_norm _).le
    rw [show w = (max K₁ 1 * (2 : ℝ) ^ (|α| * (L + 1))) • win from rfl, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hwin_norm (by positivity)).trans_eq (by dsimp only [C₂]; ring)
  have hfrom_lp : ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {u : 𝓢'(CoordinateSpace d, ℂ)},
      MemLPBesov χ ϱ α p q u →
      ∃ hu : u.MemBesov φ α p q, ‖hu.toBesovSpace‖ ≤ C₁ * lpBesovNorm χ ϱ α p q u := by
    intro p q _ _ u huLP
    obtain ⟨f, hf, _⟩ := memLPBesov_iff.1 huLP
    choose g hg hg_le using fun m n ↦ hK₂ (p := p) m (f n)
    let f' : ℕ → Lp ℂ p (volume : Measure (CoordinateSpace d)) :=
      fun m ↦ ∑ n ∈ Finset.Ico (m - L) (m + L), g m n
    have hf' : ∀ m : ℕ, littlewoodPaleyBlock ℂ φ m u = f' m := by
      intro m
      have hlim := ((littlewoodPaleyBlock ℂ φ m).continuous.tendsto u).comp
        (tendsto_sum_lpBlock hLP u)
      refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_ge_atTop (m + L)] with N hN
      dsimp only [Function.comp_apply, f']
      rw [map_sum, Lp.toTemperedDistribution_sum]
      symm
      calc ∑ n ∈ Finset.range N, littlewoodPaleyBlock ℂ φ m (lpBlock χ ϱ ((n : ℤ) - 1) u)
          = ∑ n ∈ Finset.Ico (m - L) (m + L),
              littlewoodPaleyBlock ℂ φ m (lpBlock χ ϱ ((n : ℤ) - 1) u) := by
            symm
            refine Finset.sum_subset
              (fun n hn ↦ Finset.mem_range.2 ((Finset.mem_Ico.1 hn).2.trans_le hN)) ?_
            intro n _ hnIco
            rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hnIco
            rcases hnIco with hnl | hnr
            · exact (DFunLike.congr_fun (hL_lo n m (by omega)).2 u).trans (by simp)
            · exact (DFunLike.congr_fun (hL_hi n m (by omega)).2 u).trans (by simp)
        _ = ∑ n ∈ Finset.Ico (m - L) (m + L), (g m n : 𝓢'(CoordinateSpace d, ℂ)) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [hf n, hg m n]
    let bf : lp (fun _ : ℕ ↦ ℝ) q := ⟨fun n ↦ ‖huLP.choose n‖, (lp.memℓp _).norm⟩
    let win : lp (fun _ : ℕ ↦ ℝ) q :=
      ⟨fun m ↦ ∑ n ∈ Finset.Ico (m - L) (m + L), bf n, (lp.memℓp bf).sum_Ico_sub_add L⟩
    have hbf_apply : ∀ n : ℕ,
        bf n = (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) * ‖f n‖ := by
      intro n
      have heq : ((((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) : ℝ) : ℂ)⁻¹ • huLP.choose n) = f n :=
        lp_eq_of_toDistr_eq <| by
          rw [Lp.toTemperedDistribution_smul, huLP.choose_spec n,
            inv_smul_smul₀ (Complex.ofReal_ne_zero.2 (by positivity)), hf n]
      change ‖huLP.choose n‖ = _
      rw [← heq, norm_smul, norm_inv, Complex.norm_of_nonneg (by positivity),
        mul_inv_cancel_left₀ (by positivity)]
    have hmem_ell : Memℓp (fun m : ℕ ↦ (2 : ℝ) ^ (α * m) * ‖f' m‖) q := by
      refine ((lp.memℓp win).const_mul (max K₂ 1 * (2 : ℝ) ^ (|α| * (L + 1)))).mono fun m ↦ ?_
      rw [Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
      change _ ≤ max K₂ 1 * (2 : ℝ) ^ (|α| * (L + 1)) * ∑ n ∈ Finset.Ico (m - L) (m + L), bf n
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn' := Finset.mem_Ico.1 hn
      have habs : |(m : ℝ) - ((n : ℤ) - 1 : ℝ)| ≤ (L + 1 : ℝ) := by
        rw [abs_sub_le_iff]
        constructor
        · have h : (m : ℤ) - ((n : ℤ) - 1) ≤ (L : ℤ) + 1 := by omega
          exact_mod_cast h
        · have h : ((n : ℤ) - 1) - (m : ℤ) ≤ (L : ℤ) + 1 := by omega
          exact_mod_cast h
      have hrp := rpow_sub_le_abs_mul α m ((n : ℤ) - 1 : ℝ) (L + 1) habs
      have hgn : ‖g m n‖ ≤ max K₂ 1 * ‖f n‖ :=
        (hg_le m n).trans (mul_le_mul_of_nonneg_right (le_max_left K₂ 1) (norm_nonneg _))
      calc (2 : ℝ) ^ (α * m) * ‖g m n‖
          = (2 : ℝ) ^ ((m : ℝ) * α) * ‖g m n‖ := by rw [mul_comm α m]
        _ ≤ ((2 : ℝ) ^ (|α| * (L + 1)) * (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α)) *
              (max K₂ 1 * ‖f n‖) := mul_le_mul hrp hgn (norm_nonneg _) (by positivity)
        _ = max K₂ 1 * (2 : ℝ) ^ (|α| * (L + 1)) * bf n := by rw [hbf_apply n]; ring
    have huB : u.MemBesov φ α p q := memBesov_iff.2 ⟨f', hf', hmem_ell⟩
    refine ⟨huB, ?_⟩
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    let vB := huB.toBesovSpace
    have hvB_blk : ∀ m : ℕ, vB.block m = f' m := fun m ↦
      lp_eq_of_toDistr_eq <| by
        rw [vB.coe_block, huB.toDistr_toBesovSpace, hf' m]
    have hwin_norm : ‖win‖ ≤ 2 * L * lpBesovNorm χ ϱ α p q u := by
      refine (lp.norm_le_of_forall_eq_sum_Ico_sub_add L fun _ ↦ rfl).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [lpBesovNorm_eq_norm_choose huLP]
      exact lp.norm_mono hq0 fun _ ↦ (norm_norm _).le
    calc ‖vB‖ = ‖vB.weightedBlocks‖ := (vB.norm_weightedBlocks).symm
      _ ≤ ‖(max K₂ 1 * (2 : ℝ) ^ (|α| * (L + 1))) • win‖ := by
          refine lp.norm_mono hq0 fun m ↦ ?_
          rw [vB.norm_weightedBlocks_apply, hvB_blk m, lp.coeFn_smul, Pi.smul_apply, norm_smul,
            Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg
              (Finset.sum_nonneg fun _ _ ↦ by dsimp only [bf]; exact norm_nonneg _)]
          refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
          change _ ≤ max K₂ 1 * (2 : ℝ) ^ (|α| * (L + 1)) * ∑ n ∈ Finset.Ico (m - L) (m + L), bf n
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn' := Finset.mem_Ico.1 hn
          have habs : |(m : ℝ) - ((n : ℤ) - 1 : ℝ)| ≤ (L + 1 : ℝ) := by
            rw [abs_sub_le_iff]
            constructor
            · have h : (m : ℤ) - ((n : ℤ) - 1) ≤ (L : ℤ) + 1 := by omega
              exact_mod_cast h
            · have h : ((n : ℤ) - 1) - (m : ℤ) ≤ (L : ℤ) + 1 := by omega
              exact_mod_cast h
          have hrp := rpow_sub_le_abs_mul α m ((n : ℤ) - 1 : ℝ) (L + 1) habs
          have hgn : ‖g m n‖ ≤ max K₂ 1 * ‖f n‖ :=
            (hg_le m n).trans (mul_le_mul_of_nonneg_right (le_max_left K₂ 1) (norm_nonneg _))
          calc (2 : ℝ) ^ (α * m) * ‖g m n‖
              = (2 : ℝ) ^ ((m : ℝ) * α) * ‖g m n‖ := by rw [mul_comm α m]
            _ ≤ ((2 : ℝ) ^ (|α| * (L + 1)) * (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α)) *
                  (max K₂ 1 * ‖f n‖) := mul_le_mul hrp hgn (norm_nonneg _) (by positivity)
            _ = max K₂ 1 * (2 : ℝ) ^ (|α| * (L + 1)) * bf n := by rw [hbf_apply n]; ring
      _ = max K₂ 1 * (2 : ℝ) ^ (|α| * (L + 1)) * ‖win‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ max K₂ 1 * (2 : ℝ) ^ (|α| * (L + 1)) * (2 * L * lpBesovNorm χ ϱ α p q u) :=
          mul_le_mul_of_nonneg_left hwin_norm (by positivity)
      _ = C₁ * lpBesovNorm χ ϱ α p q u := by dsimp only [C₁]; ring
  refine ⟨C₁, C₂, hC₁, hC₂, ?_, fun u ↦ (hto_lp u).2, fun {p q} _ _ {u} hu ↦ ?_⟩
  · intro p q _ _ u
    exact ⟨fun huLP ↦ (hfrom_lp huLP).1,
      fun huB ↦ by simpa only [huB.toDistr_toBesovSpace] using (hto_lp huB.toBesovSpace).1⟩
  · have hmem : MemLPBesov χ ϱ α p q u := by
      simpa only [hu.toDistr_toBesovSpace] using (hto_lp hu.toBesovSpace).1
    have hres := hfrom_lp hmem
    have heq : hres.choose.toBesovSpace = hu.toBesovSpace :=
      TauCeti.BesovSpace.ext (hres.choose.toDistr_toBesovSpace.trans hu.toDistr_toBesovSpace.symm)
    simpa only [heq] using hres.choose_spec

/-- Equivalence between `MemLPBesov` and `TemperedDistribution.MemBesov` for any
`IsLPPartition` and `ContDiffBump`. -/
theorem memLPBesov_iff_memBesov {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    (φ : ContDiffBump (0 : CoordinateSpace d)) (α : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (u : 𝓢'(CoordinateSpace d, ℂ)) :
    MemLPBesov χ ϱ α p q u ↔ u.MemBesov φ α p q :=
  let ⟨_, _, _, _, hequiv, _, _⟩ := exists_lpBesovNorm_equiv_besov hLP φ α
  hequiv u

end BesovEquivalence

end Papers.arxiv_2409_10817
