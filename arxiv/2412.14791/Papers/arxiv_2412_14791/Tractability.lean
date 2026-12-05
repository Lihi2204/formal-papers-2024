module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanting Lu, Heping Wang, "Average case
   tractability of multivariate approximation with Gevrey type kernels", arXiv:2412.14791v1,
   https://arxiv.org/abs/2412.14791v1, DOI: https://doi.org/10.1016/j.jco.2025.101957. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Tractability Notions and Abstract Complexity Lemmas

Defines error criteria (`ABS`, `NOR`), information complexity `n^{X, ★}(ε, d)`,
all notions of algebraic tractability (`ALG-SPT`, `ALG-PT`, `ALG-QPT`, `ALG-UWT`, `ALG-WT`,
`ALG-(s,t)-WT`), the curse of dimensionality, exponential convergence (`EXP`, `UEXP`,
and their exponents), and all notions of exponential tractability (`EXP-SPT`, `EXP-PT`,
`EXP-QPT`, `EXP-UWT`, `EXP-WT`, `EXP-(s,t)-WT`).

Also proves the standard implication hierarchy between tractability notions, congruence
transfer lemmas, and the abstract forms of Lemmas 3.2 and 3.3.

## Main declarations

- `ErrorCriterion`, `criValue`, `infoComplexity`
- `IsAlgSPT`, `IsAlgPT`, `IsAlgQPT`, `IsAlgWeaklyTractableST`, `IsAlgWT`, `IsAlgUWT`,
  `SuffersCurseOfDim`
- `IsExpConv`, `expConvExponent`, `IsUExpConv`
- `IsExpSPT`, `IsExpPT`, `IsExpQPT`, `IsExpWeaklyTractableST`, `IsExpWT`, `IsExpUWT`
- `algWeaklyTractableST_of_rpow_sum_tendsto` (abstract Lemma 3.2)
- `infoComplexity_nor_ge_of_antitone_tail` (abstract Lemma 3.3)

## Source correspondence

Section 2.2 eqs. (2.1.10), (2.33); Section 2.3; Section 3 Lemmas 3.2 (`\label{l3.4.2}`) and
3.3 (`\label{l3.4.3}`, `\label{3.1}`) in `main.tex`
(`arXiv:2412.14791`).
-/

public section

open Filter Topology

namespace Papers.arxiv_2412_14791

/-- Error criterion: absolute (`abs`) or normalized (`nor`). -/
inductive ErrorCriterion : Type
  | abs
  | nor
  deriving DecidableEq, Repr

/-- The reference value `CRI_d^X`: `1` for `ABS`, initial error `e0` for `NOR`. -/
def criValue (e0 : ℝ) : ErrorCriterion → ℝ
  | .abs => 1
  | .nor => e0

@[simp] lemma criValue_abs (e0 : ℝ) : criValue e0 .abs = 1 := by rfl
@[simp] lemma criValue_nor (e0 : ℝ) : criValue e0 .nor = e0 := by rfl

/-- Information complexity `n^{X, ★}(ε, d) = inf { n ∈ ℕ | e^X(n, d) ≤ ε · CRI_d^X }`. -/
noncomputable def infoComplexity (err : ℕ → ℕ → ℝ) (cri : ErrorCriterion)
    (ε : ℝ) (d : ℕ) : ℕ :=
  sInf {n : ℕ | err n d ≤ ε * criValue (err 0 d) cri}

lemma infoComplexity_def (err : ℕ → ℕ → ℝ) (cri : ErrorCriterion) (ε : ℝ) (d : ℕ) :
    infoComplexity err cri ε d = sInf {n : ℕ | err n d ≤ ε * criValue (err 0 d) cri} := by rfl

lemma infoComplexity_congr {err₁ err₂ : ℕ → ℕ → ℝ} (h : ∀ n d, err₁ n d = err₂ n d)
    (cri : ErrorCriterion) (ε : ℝ) (d : ℕ) :
    infoComplexity err₁ cri ε d = infoComplexity err₂ cri ε d := by
  simp [infoComplexity, h]

/-- Comparison `n^{NOR}(ε, d) ≤ n^{ABS}(ε, d)` whenever the initial error satisfies
`1 ≤ e(0, d)`. -/
lemma infoComplexity_nor_le_abs {err : ℕ → ℕ → ℝ} {ε : ℝ} {d : ℕ}
    (hε : 0 < ε) (h0 : 1 ≤ err 0 d)
    (hne : {n : ℕ | err n d ≤ ε}.Nonempty) :
    infoComplexity err .nor ε d ≤ infoComplexity err .abs ε d := by
  rw [infoComplexity, infoComplexity]
  apply Nat.sInf_le
  have hmem : sInf {n : ℕ | err n d ≤ ε * criValue (err 0 d) .abs} ∈
      {n : ℕ | err n d ≤ ε * criValue (err 0 d) .abs} := by
    apply Nat.sInf_mem
    simpa [criValue] using hne
  simp only [Set.mem_ofPred_eq, criValue, mul_one] at hmem ⊢
  exact hmem.trans (le_mul_of_one_le_right hε.le h0)

/-- The filter `ε⁻¹ + d → ∞` over `(d, ε)` with `d ≥ 1` and `ε ∈ (0, 1)`. -/
noncomputable def tractabilityFilter :
    Filter ({d : ℕ // 1 ≤ d} × {ε : ℝ // ε ∈ Set.Ioo (0 : ℝ) 1}) :=
  Filter.comap (fun p ↦ (p.2.1 : ℝ)⁻¹ + (p.1.1 : ℝ)) atTop

lemma tendsto_tractabilityFilter_iff {f : ℝ → ℕ → ℝ} {L : ℝ} :
    Tendsto (fun p : {d : ℕ // 1 ≤ d} × {ε : ℝ // ε ∈ Set.Ioo (0 : ℝ) 1} ↦ f p.2.1 p.1.1)
      tractabilityFilter (𝓝 L) ↔
    ∀ δ > 0, ∃ M : ℝ, ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 < ε → ε < 1 →
      M ≤ ε⁻¹ + (d : ℝ) → |f ε d - L| < δ := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro h δ hδ
    have hev := h δ hδ
    rw [tractabilityFilter, Filter.eventually_comap] at hev
    rcases Filter.eventually_atTop.mp hev with ⟨M, hM⟩
    refine ⟨M, fun d hd ε hε0 hε1 hge ↦ ?_⟩
    have := hM (ε⁻¹ + (d : ℝ)) hge ⟨⟨d, hd⟩, ⟨ε, hε0, hε1⟩⟩ rfl
    simpa [Real.dist_eq] using this
  · intro h δ hδ
    rcases h δ hδ with ⟨M, hM⟩
    rw [tractabilityFilter, Filter.eventually_comap]
    refine Filter.eventually_atTop.mpr ⟨M, fun b hb p hp ↦ ?_⟩
    rw [← hp] at hb
    simpa [Real.dist_eq] using hM p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2 hb

/-! ### Algebraic tractability notions (Section 2.3) -/

/-- Algebraic strongly polynomially tractable (ALG-SPT). -/
def IsAlgSPT (n : ℝ → ℕ → ℕ) : Prop :=
  ∃ C > (0 : ℝ), ∃ p ≥ (0 : ℝ), ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 →
    (n ε d : ℝ) ≤ C * ε ^ (-p)

/-- Algebraic polynomially tractable (ALG-PT). -/
def IsAlgPT (n : ℝ → ℕ → ℕ) : Prop :=
  ∃ C > (0 : ℝ), ∃ p ≥ (0 : ℝ), ∃ q ≥ (0 : ℝ), ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 →
    (n ε d : ℝ) ≤ C * (d : ℝ) ^ q * ε ^ (-p)

/-- Algebraic quasi-polynomially tractable (ALG-QPT). -/
def IsAlgQPT (n : ℝ → ℕ → ℕ) : Prop :=
  ∃ C > (0 : ℝ), ∃ t ≥ (0 : ℝ), ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 →
    (n ε d : ℝ) ≤ C * Real.exp (t * (1 + Real.log d) * (1 + Real.log ε⁻¹))

/-- Algebraic `(s, t)`-weakly tractable (ALG-`(s,t)`-WT) for `s, t > 0`. -/
def IsAlgWeaklyTractableST (n : ℝ → ℕ → ℕ) (s t : ℝ) : Prop :=
  Tendsto
    (fun p : {d : ℕ // 1 ≤ d} × {ε : ℝ // ε ∈ Set.Ioo (0 : ℝ) 1} ↦
      Real.log (max 1 (n p.2.1 p.1.1 : ℝ)) / ((p.2.1 : ℝ) ^ (-s) + (p.1.1 : ℝ) ^ t))
    tractabilityFilter (𝓝 0)

/-- Algebraic weakly tractable (ALG-WT), i.e., ALG-`(1,1)`-WT. -/
def IsAlgWT (n : ℝ → ℕ → ℕ) : Prop :=
  IsAlgWeaklyTractableST n 1 1

/-- Algebraic uniformly weakly tractable (ALG-UWT). -/
def IsAlgUWT (n : ℝ → ℕ → ℕ) : Prop :=
  ∀ σ > (0 : ℝ), ∀ τ > (0 : ℝ), IsAlgWeaklyTractableST n σ τ

/-- Curse of dimensionality: `n(ε, d) ≥ C (1 + c)^d` for all `0 < ε ≤ ε₀` and
infinitely many `d`. -/
def SuffersCurseOfDim (n : ℝ → ℕ → ℕ) : Prop :=
  ∃ C > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ε < 1 →
    {d : ℕ | 1 ≤ d ∧ C * (1 + c) ^ d ≤ (n ε d : ℝ)}.Infinite

/-! ### Exponential convergence and EXP-tractability notions (Section 2.3) -/

/-- Exponential convergence (EXP) of a multivariate error sequence. -/
def IsExpConv (err : ℕ → ℕ → ℝ) : Prop :=
  ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∃ p C C₁ : ℕ → ℝ,
    (∀ d ≥ 1, 0 < p d ∧ 0 < C d ∧ 0 < C₁ d) ∧
    ∀ d ≥ 1, ∀ n : ℕ, err n d ≤ C d * q ^ (((n : ℝ) / C₁ d) ^ (p d))

/-- The exponent of exponential convergence `p^{*, X}(d)` at dimension `d`. -/
noncomputable def expConvExponent (err : ℕ → ℕ → ℝ) (d : ℕ) : ℝ :=
  sSup {r : ℝ | 0 < r ∧ ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ), ∃ C₁ > (0 : ℝ),
    ∀ n : ℕ, err n d ≤ C * q ^ (((n : ℝ) / C₁) ^ r)}

/-- Uniform exponential convergence (UEXP). -/
def IsUExpConv (err : ℕ → ℕ → ℝ) : Prop :=
  ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∃ p > (0 : ℝ), ∃ C C₁ : ℕ → ℝ,
    (∀ d ≥ 1, 0 < C d ∧ 0 < C₁ d) ∧
    ∀ d ≥ 1, ∀ n : ℕ, err n d ≤ C d * q ^ (((n : ℝ) / C₁ d) ^ p)

/-- Exponential strongly polynomially tractable (EXP-SPT). -/
def IsExpSPT (n : ℝ → ℕ → ℕ) : Prop :=
  ∃ C > (0 : ℝ), ∃ p ≥ (0 : ℝ), ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 →
    (n ε d : ℝ) ≤ C * (1 + Real.log ε⁻¹) ^ p

/-- Exponential polynomially tractable (EXP-PT). -/
def IsExpPT (n : ℝ → ℕ → ℕ) : Prop :=
  ∃ C > (0 : ℝ), ∃ p ≥ (0 : ℝ), ∃ q ≥ (0 : ℝ), ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 →
    (n ε d : ℝ) ≤ C * (d : ℝ) ^ q * (1 + Real.log ε⁻¹) ^ p

/-- Exponential quasi-polynomially tractable (EXP-QPT). -/
def IsExpQPT (n : ℝ → ℕ → ℕ) : Prop :=
  ∃ C > (0 : ℝ), ∃ t ≥ (0 : ℝ), ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 →
    (n ε d : ℝ) ≤ C * Real.exp (t * (1 + Real.log d) * (1 + Real.log (1 + Real.log ε⁻¹)))

/-- Exponential `(s, t)`-weakly tractable (EXP-`(s,t)`-WT) for `s, t > 0`. -/
def IsExpWeaklyTractableST (n : ℝ → ℕ → ℕ) (s t : ℝ) : Prop :=
  Tendsto
    (fun p : {d : ℕ // 1 ≤ d} × {ε : ℝ // ε ∈ Set.Ioo (0 : ℝ) 1} ↦
      Real.log (max 1 (n p.2.1 p.1.1 : ℝ)) /
        ((1 + Real.log (p.2.1 : ℝ)⁻¹) ^ s + (p.1.1 : ℝ) ^ t))
    tractabilityFilter (𝓝 0)

/-- Exponential weakly tractable (EXP-WT), i.e., EXP-`(1,1)`-WT. -/
def IsExpWT (n : ℝ → ℕ → ℕ) : Prop :=
  IsExpWeaklyTractableST n 1 1

/-- Exponential uniformly weakly tractable (EXP-UWT). -/
def IsExpUWT (n : ℝ → ℕ → ℕ) : Prop :=
  ∀ σ > (0 : ℝ), ∀ τ > (0 : ℝ), IsExpWeaklyTractableST n σ τ

/-! ### Unfolding & characterization lemmas -/

lemma isAlgSPT_iff (n : ℝ → ℕ → ℕ) :
    IsAlgSPT n ↔
    ∃ C > (0 : ℝ), ∃ p ≥ (0 : ℝ), ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 →
      (n ε d : ℝ) ≤ C * ε ^ (-p) := by rfl

lemma isAlgPT_iff (n : ℝ → ℕ → ℕ) :
    IsAlgPT n ↔
    ∃ C > (0 : ℝ), ∃ p ≥ (0 : ℝ), ∃ q ≥ (0 : ℝ), ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 →
      (n ε d : ℝ) ≤ C * (d : ℝ) ^ q * ε ^ (-p) := by rfl

lemma isAlgQPT_iff (n : ℝ → ℕ → ℕ) :
    IsAlgQPT n ↔
    ∃ C > (0 : ℝ), ∃ t ≥ (0 : ℝ), ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 →
      (n ε d : ℝ) ≤ C * Real.exp (t * (1 + Real.log d) * (1 + Real.log ε⁻¹)) := by rfl

lemma isAlgWT_iff (n : ℝ → ℕ → ℕ) : IsAlgWT n ↔ IsAlgWeaklyTractableST n 1 1 := by rfl

lemma isAlgUWT_iff (n : ℝ → ℕ → ℕ) :
    IsAlgUWT n ↔ ∀ σ > (0 : ℝ), ∀ τ > (0 : ℝ), IsAlgWeaklyTractableST n σ τ := by rfl

lemma suffersCurseOfDim_iff (n : ℝ → ℕ → ℕ) :
    SuffersCurseOfDim n ↔
    ∃ C > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ε < 1 →
      {d : ℕ | 1 ≤ d ∧ C * (1 + c) ^ d ≤ (n ε d : ℝ)}.Infinite := by rfl

lemma isExpConv_iff (err : ℕ → ℕ → ℝ) :
    IsExpConv err ↔
    ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∃ p C C₁ : ℕ → ℝ,
      (∀ d ≥ 1, 0 < p d ∧ 0 < C d ∧ 0 < C₁ d) ∧
      ∀ d ≥ 1, ∀ n : ℕ, err n d ≤ C d * q ^ (((n : ℝ) / C₁ d) ^ (p d)) := by rfl

lemma expConvExponent_def (err : ℕ → ℕ → ℝ) (d : ℕ) :
    expConvExponent err d =
      sSup {r : ℝ | 0 < r ∧ ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ), ∃ C₁ > (0 : ℝ),
        ∀ n : ℕ, err n d ≤ C * q ^ (((n : ℝ) / C₁) ^ r)} := by rfl

lemma isUExpConv_iff (err : ℕ → ℕ → ℝ) :
    IsUExpConv err ↔
    ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∃ p > (0 : ℝ), ∃ C C₁ : ℕ → ℝ,
      (∀ d ≥ 1, 0 < C d ∧ 0 < C₁ d) ∧
      ∀ d ≥ 1, ∀ n : ℕ, err n d ≤ C d * q ^ (((n : ℝ) / C₁ d) ^ p) := by rfl

lemma isExpSPT_iff (n : ℝ → ℕ → ℕ) :
    IsExpSPT n ↔
    ∃ C > (0 : ℝ), ∃ p ≥ (0 : ℝ), ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 →
      (n ε d : ℝ) ≤ C * (1 + Real.log ε⁻¹) ^ p := by rfl

lemma isExpPT_iff (n : ℝ → ℕ → ℕ) :
    IsExpPT n ↔
    ∃ C > (0 : ℝ), ∃ p ≥ (0 : ℝ), ∃ q ≥ (0 : ℝ), ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 →
      (n ε d : ℝ) ≤ C * (d : ℝ) ^ q * (1 + Real.log ε⁻¹) ^ p := by rfl

lemma isExpQPT_iff (n : ℝ → ℕ → ℕ) :
    IsExpQPT n ↔
    ∃ C > (0 : ℝ), ∃ t ≥ (0 : ℝ), ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 →
      (n ε d : ℝ) ≤ C * Real.exp (t * (1 + Real.log d) * (1 + Real.log (1 + Real.log ε⁻¹))) := by
  rfl

lemma isExpWT_iff (n : ℝ → ℕ → ℕ) : IsExpWT n ↔ IsExpWeaklyTractableST n 1 1 := by rfl

lemma isExpUWT_iff (n : ℝ → ℕ → ℕ) :
    IsExpUWT n ↔ ∀ σ > (0 : ℝ), ∀ τ > (0 : ℝ), IsExpWeaklyTractableST n σ τ := by rfl

lemma isAlgSPT_congr {n₁ n₂ : ℝ → ℕ → ℕ}
    (h : ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 → n₁ ε d = n₂ ε d) :
    IsAlgSPT n₁ ↔ IsAlgSPT n₂ := by
  simp only [isAlgSPT_iff]
  exact exists_congr fun C ↦ and_congr_right fun _ ↦ exists_congr fun p ↦
    and_congr_right fun _ ↦ forall₂_congr fun d hd ↦ forall₃_congr fun ε hε0 hε1 ↦ by
      rw [h d hd ε hε0 hε1]

lemma isAlgPT_congr {n₁ n₂ : ℝ → ℕ → ℕ}
    (h : ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 → n₁ ε d = n₂ ε d) :
    IsAlgPT n₁ ↔ IsAlgPT n₂ := by
  simp only [isAlgPT_iff]
  exact exists_congr fun C ↦ and_congr_right fun _ ↦ exists_congr fun p ↦
    and_congr_right fun _ ↦ exists_congr fun q ↦ and_congr_right fun _ ↦
      forall₂_congr fun d hd ↦ forall₃_congr fun ε hε0 hε1 ↦ by rw [h d hd ε hε0 hε1]

lemma isAlgQPT_congr {n₁ n₂ : ℝ → ℕ → ℕ}
    (h : ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 → n₁ ε d = n₂ ε d) :
    IsAlgQPT n₁ ↔ IsAlgQPT n₂ := by
  simp only [isAlgQPT_iff]
  exact exists_congr fun C ↦ and_congr_right fun _ ↦ exists_congr fun t ↦
    and_congr_right fun _ ↦ forall₂_congr fun d hd ↦ forall₃_congr fun ε hε0 hε1 ↦ by
      rw [h d hd ε hε0 hε1]

lemma isAlgWeaklyTractableST_congr {n₁ n₂ : ℝ → ℕ → ℕ} {s t : ℝ}
    (h : ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 → n₁ ε d = n₂ ε d) :
    IsAlgWeaklyTractableST n₁ s t ↔ IsAlgWeaklyTractableST n₂ s t := by
  simp only [IsAlgWeaklyTractableST]
  exact tendsto_congr fun p ↦ by rw [h p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2]

lemma isAlgWT_congr {n₁ n₂ : ℝ → ℕ → ℕ}
    (h : ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 → n₁ ε d = n₂ ε d) :
    IsAlgWT n₁ ↔ IsAlgWT n₂ :=
  isAlgWeaklyTractableST_congr h

lemma isAlgUWT_congr {n₁ n₂ : ℝ → ℕ → ℕ}
    (h : ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 → n₁ ε d = n₂ ε d) :
    IsAlgUWT n₁ ↔ IsAlgUWT n₂ := by
  simp only [isAlgUWT_iff]
  exact forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ isAlgWeaklyTractableST_congr h

lemma suffersCurseOfDim_congr {n₁ n₂ : ℝ → ℕ → ℕ}
    (h : ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 → n₁ ε d = n₂ ε d) :
    SuffersCurseOfDim n₁ ↔ SuffersCurseOfDim n₂ := by
  simp only [suffersCurseOfDim_iff]
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ exists_congr fun ε₀ ↦
    and_congr_right fun _ ↦ exists_congr fun c ↦ and_congr_right fun _ ↦
      forall₄_congr fun ε hε0 _ hε1 ↦ ?_
  have hset : {d : ℕ | 1 ≤ d ∧ C * (1 + c) ^ d ≤ (n₁ ε d : ℝ)} =
      {d : ℕ | 1 ≤ d ∧ C * (1 + c) ^ d ≤ (n₂ ε d : ℝ)} := by
    ext d
    simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun hd ↦ by rw [h d hd ε hε0 hε1]
  rw [hset]

lemma isExpConv_congr {err₁ err₂ : ℕ → ℕ → ℝ} (h : ∀ d ≥ 1, ∀ n, err₁ n d = err₂ n d) :
    IsExpConv err₁ ↔ IsExpConv err₂ := by
  simp only [isExpConv_iff]
  exact exists_congr fun q ↦ and_congr_right fun _ ↦ exists_congr fun p ↦
    exists_congr fun C ↦ exists_congr fun C₁ ↦ and_congr_right fun _ ↦
      forall₂_congr fun d hd ↦ forall_congr' fun n ↦ by rw [h d hd n]

lemma expConvExponent_congr {err₁ err₂ : ℕ → ℕ → ℝ} {d : ℕ} (h : ∀ n, err₁ n d = err₂ n d) :
    expConvExponent err₁ d = expConvExponent err₂ d := by
  simp only [expConvExponent_def, h]

lemma isUExpConv_congr {err₁ err₂ : ℕ → ℕ → ℝ} (h : ∀ d ≥ 1, ∀ n, err₁ n d = err₂ n d) :
    IsUExpConv err₁ ↔ IsUExpConv err₂ := by
  simp only [isUExpConv_iff]
  exact exists_congr fun q ↦ and_congr_right fun _ ↦ exists_congr fun p ↦
    and_congr_right fun _ ↦ exists_congr fun C ↦ exists_congr fun C₁ ↦
      and_congr_right fun _ ↦ forall₂_congr fun d hd ↦ forall_congr' fun n ↦ by rw [h d hd n]

lemma isExpSPT_congr {n₁ n₂ : ℝ → ℕ → ℕ}
    (h : ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 → n₁ ε d = n₂ ε d) :
    IsExpSPT n₁ ↔ IsExpSPT n₂ := by
  simp only [isExpSPT_iff]
  exact exists_congr fun C ↦ and_congr_right fun _ ↦ exists_congr fun p ↦
    and_congr_right fun _ ↦ forall₂_congr fun d hd ↦ forall₃_congr fun ε hε0 hε1 ↦ by
      rw [h d hd ε hε0 hε1]

lemma isExpPT_congr {n₁ n₂ : ℝ → ℕ → ℕ}
    (h : ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 → n₁ ε d = n₂ ε d) :
    IsExpPT n₁ ↔ IsExpPT n₂ := by
  simp only [isExpPT_iff]
  exact exists_congr fun C ↦ and_congr_right fun _ ↦ exists_congr fun p ↦
    and_congr_right fun _ ↦ exists_congr fun q ↦ and_congr_right fun _ ↦
      forall₂_congr fun d hd ↦ forall₃_congr fun ε hε0 hε1 ↦ by rw [h d hd ε hε0 hε1]

lemma isExpQPT_congr {n₁ n₂ : ℝ → ℕ → ℕ}
    (h : ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 → n₁ ε d = n₂ ε d) :
    IsExpQPT n₁ ↔ IsExpQPT n₂ := by
  simp only [isExpQPT_iff]
  exact exists_congr fun C ↦ and_congr_right fun _ ↦ exists_congr fun t ↦
    and_congr_right fun _ ↦ forall₂_congr fun d hd ↦ forall₃_congr fun ε hε0 hε1 ↦ by
      rw [h d hd ε hε0 hε1]

lemma isExpWeaklyTractableST_congr {n₁ n₂ : ℝ → ℕ → ℕ} {s t : ℝ}
    (h : ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 → n₁ ε d = n₂ ε d) :
    IsExpWeaklyTractableST n₁ s t ↔ IsExpWeaklyTractableST n₂ s t := by
  simp only [IsExpWeaklyTractableST]
  exact tendsto_congr fun p ↦ by rw [h p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2]

lemma isExpWT_congr {n₁ n₂ : ℝ → ℕ → ℕ}
    (h : ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 → n₁ ε d = n₂ ε d) :
    IsExpWT n₁ ↔ IsExpWT n₂ :=
  isExpWeaklyTractableST_congr h

lemma isExpUWT_congr {n₁ n₂ : ℝ → ℕ → ℕ}
    (h : ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 → n₁ ε d = n₂ ε d) :
    IsExpUWT n₁ ↔ IsExpUWT n₂ := by
  simp only [isExpUWT_iff]
  exact forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ isExpWeaklyTractableST_congr h

lemma isAlgWeaklyTractableST_iff {n : ℝ → ℕ → ℕ} {s t : ℝ} :
    IsAlgWeaklyTractableST n s t ↔
    ∀ δ > 0, ∃ M : ℝ, ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 < ε → ε < 1 →
      M ≤ ε⁻¹ + (d : ℝ) →
      Real.log (max 1 (n ε d : ℝ)) / (ε ^ (-s) + (d : ℝ) ^ t) < δ := by
  have h := tendsto_tractabilityFilter_iff
    (f := fun ε d ↦ Real.log (max 1 (n ε d : ℝ)) / (ε ^ (-s) + (d : ℝ) ^ t)) (L := 0)
  rw [IsAlgWeaklyTractableST, h]
  constructor
  · intro h1 δ hδ
    rcases h1 δ hδ with ⟨M, hM⟩
    refine ⟨M, fun d hd ε hε0 hε1 hge ↦ ?_⟩
    have hlt := hM d hd ε hε0 hε1 hge
    have hf0 : 0 ≤ Real.log (max 1 (n ε d : ℝ)) / (ε ^ (-s) + (d : ℝ) ^ t) :=
      div_nonneg (Real.log_nonneg (le_max_left _ _))
        (add_nonneg (Real.rpow_nonneg hε0.le _) (Real.rpow_nonneg (Nat.cast_nonneg d) _))
    rwa [sub_zero, abs_of_nonneg hf0] at hlt
  · intro h1 δ hδ
    rcases h1 δ hδ with ⟨M, hM⟩
    refine ⟨M, fun d hd ε hε0 hε1 hge ↦ ?_⟩
    have hf0 : 0 ≤ Real.log (max 1 (n ε d : ℝ)) / (ε ^ (-s) + (d : ℝ) ^ t) :=
      div_nonneg (Real.log_nonneg (le_max_left _ _))
        (add_nonneg (Real.rpow_nonneg hε0.le _) (Real.rpow_nonneg (Nat.cast_nonneg d) _))
    rw [sub_zero, abs_of_nonneg hf0]
    exact hM d hd ε hε0 hε1 hge

lemma isExpWeaklyTractableST_iff {n : ℝ → ℕ → ℕ} {s t : ℝ} :
    IsExpWeaklyTractableST n s t ↔
    ∀ δ > 0, ∃ M : ℝ, ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 < ε → ε < 1 →
      M ≤ ε⁻¹ + (d : ℝ) →
      Real.log (max 1 (n ε d : ℝ)) / ((1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t) < δ := by
  have h := tendsto_tractabilityFilter_iff
    (f := fun ε d ↦ Real.log (max 1 (n ε d : ℝ)) / ((1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t))
    (L := 0)
  rw [IsExpWeaklyTractableST, h]
  constructor
  · intro h1 δ hδ
    rcases h1 δ hδ with ⟨M, hM⟩
    refine ⟨M, fun d hd ε hε0 hε1 hge ↦ ?_⟩
    have hlt := hM d hd ε hε0 hε1 hge
    have hlog : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε0).mpr hε1.le)
    have hf0 : 0 ≤ Real.log (max 1 (n ε d : ℝ)) / ((1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t) :=
      div_nonneg (Real.log_nonneg (le_max_left _ _))
        (add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (Nat.cast_nonneg d) _))
    rwa [sub_zero, abs_of_nonneg hf0] at hlt
  · intro h1 δ hδ
    rcases h1 δ hδ with ⟨M, hM⟩
    refine ⟨M, fun d hd ε hε0 hε1 hge ↦ ?_⟩
    have hlog : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε0).mpr hε1.le)
    have hf0 : 0 ≤ Real.log (max 1 (n ε d : ℝ)) / ((1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t) :=
      div_nonneg (Real.log_nonneg (le_max_left _ _))
        (add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (Nat.cast_nonneg d) _))
    rw [sub_zero, abs_of_nonneg hf0]
    exact hM d hd ε hε0 hε1 hge

lemma isAlgWeaklyTractableST_of_le {n₁ n₂ : ℝ → ℕ → ℕ} {s t : ℝ}
    (hle : ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 → n₁ ε d ≤ n₂ ε d)
    (h₂ : IsAlgWeaklyTractableST n₂ s t) : IsAlgWeaklyTractableST n₁ s t := by
  refine squeeze_zero (fun p ↦ ?_) (fun p ↦ ?_) h₂
  · apply div_nonneg (Real.log_nonneg (le_max_left _ _))
    exact add_nonneg (Real.rpow_nonneg p.2.2.1.le _) (Real.rpow_nonneg (Nat.cast_nonneg p.1.1) _)
  · apply div_le_div_of_nonneg_right _
      (add_nonneg (Real.rpow_nonneg p.2.2.1.le _) (Real.rpow_nonneg (Nat.cast_nonneg p.1.1) _))
    exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      (max_le_max_left 1 (Nat.cast_le.mpr (hle p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)))

lemma isExpWeaklyTractableST_of_le {n₁ n₂ : ℝ → ℕ → ℕ} {s t : ℝ}
    (hle : ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 → n₁ ε d ≤ n₂ ε d)
    (h₂ : IsExpWeaklyTractableST n₂ s t) : IsExpWeaklyTractableST n₁ s t := by
  refine squeeze_zero (fun p ↦ ?_) (fun p ↦ ?_) h₂
  · have hlog : 0 ≤ Real.log (p.2.1 : ℝ)⁻¹ :=
      Real.log_nonneg ((one_le_inv₀ p.2.2.1).mpr p.2.2.2.le)
    exact div_nonneg (Real.log_nonneg (le_max_left _ _))
      (add_nonneg (Real.rpow_nonneg (by linarith) s) (Real.rpow_nonneg (Nat.cast_nonneg p.1.1) t))
  · have hlog : 0 ≤ Real.log (p.2.1 : ℝ)⁻¹ :=
      Real.log_nonneg ((one_le_inv₀ p.2.2.1).mpr p.2.2.2.le)
    apply div_le_div_of_nonneg_right _
      (add_nonneg (Real.rpow_nonneg (by linarith) s) (Real.rpow_nonneg (Nat.cast_nonneg p.1.1) t))
    exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      (max_le_max_left 1 (Nat.cast_le.mpr (hle p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)))

/-! ### Implication hierarchy (Section 2.3) -/

lemma isAlgPT_of_isAlgSPT {n : ℝ → ℕ → ℕ} (h : IsAlgSPT n) : IsAlgPT n := by
  rcases h with ⟨C, hC, p, hp, hle⟩
  refine ⟨C, hC, p, hp, 0, le_rfl, fun d hd ε hε0 hε1 ↦ ?_⟩
  simpa [Real.rpow_zero] using hle d hd ε hε0 hε1

lemma isAlgQPT_of_isAlgPT {n : ℝ → ℕ → ℕ} (h : IsAlgPT n) : IsAlgQPT n := by
  rcases h with ⟨C, hC, p, hp, q, hq, hle⟩
  refine ⟨C, hC, max p q, le_max_of_le_left hp, fun d hd ε hε0 hε1 ↦ ?_⟩
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg hd1
  have hlogε : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε0).mpr hε1.le)
  calc (n ε d : ℝ) ≤ C * (d : ℝ) ^ q * ε ^ (-p) := hle d hd ε hε0 hε1
    _ = C * Real.exp (q * Real.log d + p * Real.log ε⁻¹) := by
        rw [Real.exp_add, mul_assoc]
        congr 1
        rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < d),
          Real.rpow_def_of_pos hε0, Real.log_inv]
        congr 1 <;> ring_nf
    _ ≤ C * Real.exp (max p q * (1 + Real.log d) * (1 + Real.log ε⁻¹)) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC.le
        have h1 : q * Real.log d ≤ max p q * Real.log d :=
          mul_le_mul_of_nonneg_right (le_max_right p q) hlogd
        have h2 : p * Real.log ε⁻¹ ≤ max p q * Real.log ε⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_left p q) hlogε
        have h3 : 0 ≤ max p q := le_max_of_le_left hp
        nlinarith [mul_nonneg hlogd hlogε]

/-- Helper: `(log u)^k / u^δ → 0` as `u → ∞` for `δ > 0`. -/
private lemma tendsto_log_rpow_div_rpow_zero {k δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun u : ℝ ↦ (Real.log u) ^ k / u ^ δ) atTop (𝓝 0) := by
  simpa using isLittleO_log_rpow_rpow_atTop k hδ |>.tendsto_div_nhds_zero

lemma isAlgUWT_of_isAlgQPT {n : ℝ → ℕ → ℕ} (h : IsAlgQPT n) : IsAlgUWT n := by
  rcases h with ⟨C, hC, t, ht, hle⟩
  intro σ hσ τ hτ
  rw [isAlgWeaklyTractableST_iff]
  intro δ hδ
  have hlim : Tendsto (fun u : ℝ ↦
      (Real.log (max 1 C) + t * (1 + Real.log u / τ) * (1 + Real.log u / σ)) / u) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ Real.log (max 1 C) / u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using tendsto_log_rpow_div_rpow_zero (k := 1) (δ := 1) zero_lt_one
    have h3 : Tendsto (fun u : ℝ ↦ (Real.log u) ^ (2 : ℝ) / u) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using tendsto_log_rpow_div_rpow_zero (k := 2) (δ := 1) zero_lt_one
    have h4 : Tendsto (fun u : ℝ ↦ t / u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hcomb := (((h1.add h4).add (h2.const_mul (t / σ))).add (h2.const_mul (t / τ))).add
      (h3.const_mul (t / (σ * τ)))
    simp only [mul_zero, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with u hu
    have hsq : (Real.log u) ^ (2 : ℝ) = Real.log u * Real.log u := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
    rw [hsq]
    field_simp [hσ.ne', hτ.ne', (zero_lt_one.trans hu).ne']
    ring
  rcases (Metric.tendsto_nhds.mp hlim δ hδ) |> Filter.eventually_atTop.mp with ⟨U₀, hU₀⟩
  set U : ℝ := max 2 U₀
  refine ⟨2 * max (U ^ (1 / σ)) (U ^ (1 / τ)), fun d hd ε hε0 hε1 hge ↦ ?_⟩
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hεinv : 1 < ε⁻¹ := (one_lt_inv₀ hε0).mpr hε1
  set u : ℝ := ε ^ (-σ) + (d : ℝ) ^ τ
  have hu_ge : U ≤ u := by
    have hmax : max (U ^ (1 / σ)) (U ^ (1 / τ)) ≤ ε⁻¹ ∨
        max (U ^ (1 / σ)) (U ^ (1 / τ)) ≤ (d : ℝ) := by
      by_contra hboth
      push Not at hboth
      linarith
    rcases hmax with h1 | h2
    · have h1' : U ^ (1 / σ) ≤ ε⁻¹ := (le_max_left _ _).trans h1
      have hpow := Real.rpow_le_rpow (by positivity) h1' hσ.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hσ.ne', Real.rpow_one,
        Real.inv_rpow hε0.le, ← Real.rpow_neg hε0.le] at hpow
      exact hpow.trans (le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) τ))
    · have h2' : U ^ (1 / τ) ≤ (d : ℝ) := (le_max_right _ _).trans h2
      have hpow := Real.rpow_le_rpow (by positivity) h2' hτ.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hτ.ne', Real.rpow_one] at hpow
      exact hpow.trans (le_add_of_nonneg_left (Real.rpow_nonneg hε0.le (-σ)))
  have hu_pos : 0 < u :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 2) ((le_max_left 2 U₀).trans hu_ge)
  have hlogd : Real.log d ≤ Real.log u / τ := by
    rw [le_div_iff₀ hτ, mul_comm, ← Real.log_rpow (by positivity : (0 : ℝ) < d)]
    exact Real.log_le_log (Real.rpow_pos_of_pos (by positivity) τ)
      (le_add_of_nonneg_left (Real.rpow_nonneg hε0.le (-σ)))
  have hlogε : Real.log ε⁻¹ ≤ Real.log u / σ := by
    rw [le_div_iff₀ hσ, mul_comm, ← Real.log_rpow (by positivity : (0 : ℝ) < ε⁻¹),
      Real.inv_rpow hε0.le, ← Real.rpow_neg hε0.le]
    exact Real.log_le_log (Real.rpow_pos_of_pos hε0 (-σ))
      (le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) τ))
  have hnum : Real.log (max 1 (n ε d : ℝ)) ≤
      Real.log (max 1 C) + t * (1 + Real.log u / τ) * (1 + Real.log u / σ) := by
    have hbound : max 1 (n ε d : ℝ) ≤
        max 1 C * Real.exp (t * (1 + Real.log d) * (1 + Real.log ε⁻¹)) := by
      apply max_le
      · calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ max 1 C * Real.exp (t * (1 + Real.log d) * (1 + Real.log ε⁻¹)) := by
              apply mul_le_mul (le_max_left _ _) _ zero_le_one
                (le_trans zero_le_one (le_max_left _ _))
              rw [Real.one_le_exp_iff]
              exact mul_nonneg (mul_nonneg ht (by linarith [Real.log_nonneg hd1]))
                (by linarith [Real.log_nonneg hεinv.le])
      · exact (hle d hd ε hε0 hε1).trans
          (mul_le_mul_of_nonneg_right (le_max_right 1 C) (Real.exp_pos _).le)
    calc Real.log (max 1 (n ε d : ℝ))
        ≤ Real.log (max 1 C * Real.exp (t * (1 + Real.log d) * (1 + Real.log ε⁻¹))) :=
          Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hbound
      _ = Real.log (max 1 C) + t * (1 + Real.log d) * (1 + Real.log ε⁻¹) := by
          rw [Real.log_mul (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne' (Real.exp_pos _).ne',
            Real.log_exp]
      _ ≤ Real.log (max 1 C) + t * (1 + Real.log u / τ) * (1 + Real.log u / σ) := by
          gcongr
          · linarith [Real.log_nonneg hεinv.le]
          · exact mul_nonneg ht (by linarith [Real.log_nonneg hd1, hlogd])
  have hU := hU₀ u ((le_max_right 2 U₀).trans hu_ge)
  rw [Real.dist_eq, sub_zero] at hU
  calc Real.log (max 1 (n ε d : ℝ)) / u
      ≤ (Real.log (max 1 C) + t * (1 + Real.log u / τ) * (1 + Real.log u / σ)) / u :=
        div_le_div_of_nonneg_right hnum hu_pos.le
    _ ≤ |(Real.log (max 1 C) + t * (1 + Real.log u / τ) * (1 + Real.log u / σ)) / u| :=
        le_abs_self _
    _ < δ := hU

lemma isAlgWeaklyTractableST_of_mono {n : ℝ → ℕ → ℕ} {s₁ s₂ t₁ t₂ : ℝ}
    (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂) (h : IsAlgWeaklyTractableST n s₁ t₁) :
    IsAlgWeaklyTractableST n s₂ t₂ := by
  refine squeeze_zero (fun p ↦ ?_) (fun p ↦ ?_) h
  · exact div_nonneg (Real.log_nonneg (le_max_left _ _))
      (add_nonneg (Real.rpow_nonneg p.2.2.1.le _) (Real.rpow_nonneg (Nat.cast_nonneg p.1.1) _))
  · have hd1 : (1 : ℝ) ≤ (p.1.1 : ℝ) := by exact_mod_cast p.1.2
    have hε1 : (1 : ℝ) ≤ (p.2.1 : ℝ)⁻¹ := (one_le_inv₀ p.2.2.1).mpr p.2.2.2.le
    have h1 : (p.2.1 : ℝ) ^ (-s₁) ≤ (p.2.1 : ℝ) ^ (-s₂) := by
      rw [Real.rpow_neg p.2.2.1.le, Real.rpow_neg p.2.2.1.le,
        ← Real.inv_rpow p.2.2.1.le, ← Real.inv_rpow p.2.2.1.le]
      exact Real.rpow_le_rpow_of_exponent_le hε1 hs
    have h2 : (p.1.1 : ℝ) ^ t₁ ≤ (p.1.1 : ℝ) ^ t₂ :=
      Real.rpow_le_rpow_of_exponent_le hd1 ht
    exact div_le_div_of_nonneg_left (Real.log_nonneg (le_max_left _ _))
      (add_pos (Real.rpow_pos_of_pos p.2.2.1 _) (Real.rpow_pos_of_pos (by positivity) _))
      (add_le_add h1 h2)

lemma isExpWeaklyTractableST_of_mono {n : ℝ → ℕ → ℕ} {s₁ s₂ t₁ t₂ : ℝ}
    (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂) (h : IsExpWeaklyTractableST n s₁ t₁) :
    IsExpWeaklyTractableST n s₂ t₂ := by
  refine squeeze_zero (fun p ↦ ?_) (fun p ↦ ?_) h
  · have hlog : 0 ≤ Real.log (p.2.1 : ℝ)⁻¹ :=
      Real.log_nonneg ((one_le_inv₀ p.2.2.1).mpr p.2.2.2.le)
    exact div_nonneg (Real.log_nonneg (le_max_left _ _))
      (add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (Nat.cast_nonneg p.1.1) _))
  · have hd1 : (1 : ℝ) ≤ (p.1.1 : ℝ) := by exact_mod_cast p.1.2
    have hlog : 0 ≤ Real.log (p.2.1 : ℝ)⁻¹ :=
      Real.log_nonneg ((one_le_inv₀ p.2.2.1).mpr p.2.2.2.le)
    have h1 : (1 + Real.log (p.2.1 : ℝ)⁻¹) ^ s₁ ≤ (1 + Real.log (p.2.1 : ℝ)⁻¹) ^ s₂ :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hs
    have h2 : (p.1.1 : ℝ) ^ t₁ ≤ (p.1.1 : ℝ) ^ t₂ :=
      Real.rpow_le_rpow_of_exponent_le hd1 ht
    exact div_le_div_of_nonneg_left (Real.log_nonneg (le_max_left _ _))
      (add_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by positivity) _))
      (add_le_add h1 h2)

lemma isAlgWeaklyTractableST_of_isExpWeaklyTractableST {n : ℝ → ℕ → ℕ} {s t : ℝ}
    (hs : 0 < s) (h : IsExpWeaklyTractableST n s t) : IsAlgWeaklyTractableST n s t := by
  refine squeeze_zero (fun p ↦ ?_) (fun p ↦ ?_) h
  · exact div_nonneg (Real.log_nonneg (le_max_left _ _))
      (add_nonneg (Real.rpow_nonneg p.2.2.1.le _) (Real.rpow_nonneg (Nat.cast_nonneg p.1.1) _))
  · have hlog : 0 ≤ Real.log (p.2.1 : ℝ)⁻¹ :=
      Real.log_nonneg ((one_le_inv₀ p.2.2.1).mpr p.2.2.2.le)
    have hle_inv : 1 + Real.log (p.2.1 : ℝ)⁻¹ ≤ (p.2.1 : ℝ)⁻¹ := by
      have := Real.log_le_sub_one_of_pos (inv_pos.mpr p.2.2.1)
      linarith
    have hpow : (1 + Real.log (p.2.1 : ℝ)⁻¹) ^ s ≤ (p.2.1 : ℝ) ^ (-s) := by
      rw [Real.rpow_neg p.2.2.1.le, ← Real.inv_rpow p.2.2.1.le]
      exact Real.rpow_le_rpow (by linarith) hle_inv hs.le
    exact div_le_div_of_nonneg_left (Real.log_nonneg (le_max_left _ _))
      (add_pos (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr p.1.2) _))
      (add_le_add hpow le_rfl)

lemma isExpPT_of_isExpSPT {n : ℝ → ℕ → ℕ} (h : IsExpSPT n) : IsExpPT n := by
  rcases h with ⟨C, hC, p, hp, hle⟩
  refine ⟨C, hC, p, hp, 0, le_rfl, fun d hd ε hε0 hε1 ↦ ?_⟩
  simpa [Real.rpow_zero] using hle d hd ε hε0 hε1

lemma isExpQPT_of_isExpPT {n : ℝ → ℕ → ℕ} (h : IsExpPT n) : IsExpQPT n := by
  rcases h with ⟨C, hC, p, hp, q, hq, hle⟩
  refine ⟨C, hC, max p q, le_max_of_le_left hp, fun d hd ε hε0 hε1 ↦ ?_⟩
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hL1 : 1 ≤ 1 + Real.log ε⁻¹ := by
    linarith [Real.log_nonneg ((one_le_inv₀ hε0).mpr hε1.le)]
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg hd1
  have hlogL : 0 ≤ Real.log (1 + Real.log ε⁻¹) := Real.log_nonneg hL1
  calc (n ε d : ℝ) ≤ C * (d : ℝ) ^ q * (1 + Real.log ε⁻¹) ^ p := hle d hd ε hε0 hε1
    _ = C * Real.exp (q * Real.log d + p * Real.log (1 + Real.log ε⁻¹)) := by
        rw [Real.exp_add, mul_assoc]
        congr 1
        rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < d),
          Real.rpow_def_of_pos (by linarith : (0 : ℝ) < 1 + Real.log ε⁻¹)]
        congr 1 <;> ring_nf
    _ ≤ C * Real.exp (max p q * (1 + Real.log d) * (1 + Real.log (1 + Real.log ε⁻¹))) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC.le
        have h1 : q * Real.log d ≤ max p q * Real.log d :=
          mul_le_mul_of_nonneg_right (le_max_right p q) hlogd
        have h2 : p * Real.log (1 + Real.log ε⁻¹) ≤ max p q * Real.log (1 + Real.log ε⁻¹) :=
          mul_le_mul_of_nonneg_right (le_max_left p q) hlogL
        have h3 : 0 ≤ max p q := le_max_of_le_left hp
        nlinarith [mul_nonneg hlogd hlogL]

lemma isExpUWT_of_isExpQPT {n : ℝ → ℕ → ℕ} (h : IsExpQPT n) : IsExpUWT n := by
  rcases h with ⟨C, hC, t, ht, hle⟩
  intro σ hσ τ hτ
  rw [isExpWeaklyTractableST_iff]
  intro δ hδ
  have hlim : Tendsto (fun u : ℝ ↦
      (Real.log (max 1 C) + t * (1 + Real.log u / τ) * (1 + Real.log u / σ)) / u) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ Real.log (max 1 C) / u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using tendsto_log_rpow_div_rpow_zero (k := 1) (δ := 1) zero_lt_one
    have h3 : Tendsto (fun u : ℝ ↦ (Real.log u) ^ (2 : ℝ) / u) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using tendsto_log_rpow_div_rpow_zero (k := 2) (δ := 1) zero_lt_one
    have h4 : Tendsto (fun u : ℝ ↦ t / u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hcomb := (((h1.add h4).add (h2.const_mul (t / σ))).add (h2.const_mul (t / τ))).add
      (h3.const_mul (t / (σ * τ)))
    simp only [mul_zero, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with u hu
    have hsq : (Real.log u) ^ (2 : ℝ) = Real.log u * Real.log u := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
    rw [hsq]
    field_simp [hσ.ne', hτ.ne', (zero_lt_one.trans hu).ne']
    ring
  rcases (Metric.tendsto_nhds.mp hlim δ hδ) |> Filter.eventually_atTop.mp with ⟨U₀, hU₀⟩
  set U : ℝ := max 2 U₀
  refine ⟨2 * max (Real.exp (U ^ (1 / σ))) (U ^ (1 / τ)), fun d hd ε hε0 hε1 hge ↦ ?_⟩
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hL1 : 1 ≤ 1 + Real.log ε⁻¹ := by
    linarith [Real.log_nonneg ((one_le_inv₀ hε0).mpr hε1.le)]
  set u : ℝ := (1 + Real.log ε⁻¹) ^ σ + (d : ℝ) ^ τ
  have hu_ge : U ≤ u := by
    have hmax : max (Real.exp (U ^ (1 / σ))) (U ^ (1 / τ)) ≤ ε⁻¹ ∨
        max (Real.exp (U ^ (1 / σ))) (U ^ (1 / τ)) ≤ (d : ℝ) := by
      by_contra hboth
      push Not at hboth
      linarith
    rcases hmax with h1 | h2
    · have h1' : Real.exp (U ^ (1 / σ)) ≤ ε⁻¹ := (le_max_left _ _).trans h1
      have hlog : U ^ (1 / σ) ≤ 1 + Real.log ε⁻¹ := by
        have := Real.log_le_log (Real.exp_pos _) h1'
        rw [Real.log_exp] at this
        linarith
      have hpow := Real.rpow_le_rpow (by positivity) hlog hσ.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hσ.ne', Real.rpow_one] at hpow
      exact hpow.trans (le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) τ))
    · have h2' : U ^ (1 / τ) ≤ (d : ℝ) := (le_max_right _ _).trans h2
      have hpow := Real.rpow_le_rpow (by positivity) h2' hτ.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hτ.ne', Real.rpow_one] at hpow
      exact hpow.trans (le_add_of_nonneg_left (Real.rpow_nonneg (by linarith) σ))
  have hu_pos : 0 < u :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 2) ((le_max_left 2 U₀).trans hu_ge)
  have hlogd : Real.log d ≤ Real.log u / τ := by
    rw [le_div_iff₀ hτ, mul_comm, ← Real.log_rpow (by positivity : (0 : ℝ) < d)]
    exact Real.log_le_log (Real.rpow_pos_of_pos (by positivity) τ)
      (le_add_of_nonneg_left (Real.rpow_nonneg (by linarith) σ))
  have hlogL : Real.log (1 + Real.log ε⁻¹) ≤ Real.log u / σ := by
    rw [le_div_iff₀ hσ, mul_comm, ← Real.log_rpow (by linarith : (0 : ℝ) < 1 + Real.log ε⁻¹)]
    exact Real.log_le_log (Real.rpow_pos_of_pos (by linarith) σ)
      (le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) τ))
  have hnum : Real.log (max 1 (n ε d : ℝ)) ≤
      Real.log (max 1 C) + t * (1 + Real.log u / τ) * (1 + Real.log u / σ) := by
    have hbound : max 1 (n ε d : ℝ) ≤
        max 1 C * Real.exp (t * (1 + Real.log d) * (1 + Real.log (1 + Real.log ε⁻¹))) := by
      apply max_le
      · calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ max 1 C * Real.exp (t * (1 + Real.log d) * (1 + Real.log (1 + Real.log ε⁻¹))) := by
              apply mul_le_mul (le_max_left _ _) _ zero_le_one
                (le_trans zero_le_one (le_max_left _ _))
              rw [Real.one_le_exp_iff]
              exact mul_nonneg (mul_nonneg ht (by linarith [Real.log_nonneg hd1]))
                (by linarith [Real.log_nonneg hL1])
      · exact (hle d hd ε hε0 hε1).trans
          (mul_le_mul_of_nonneg_right (le_max_right 1 C) (Real.exp_pos _).le)
    calc Real.log (max 1 (n ε d : ℝ))
        ≤ Real.log (max 1 C *
            Real.exp (t * (1 + Real.log d) * (1 + Real.log (1 + Real.log ε⁻¹)))) :=
          Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hbound
      _ = Real.log (max 1 C) + t * (1 + Real.log d) * (1 + Real.log (1 + Real.log ε⁻¹)) := by
          rw [Real.log_mul (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne' (Real.exp_pos _).ne',
            Real.log_exp]
      _ ≤ Real.log (max 1 C) + t * (1 + Real.log u / τ) * (1 + Real.log u / σ) := by
          gcongr
          · linarith [Real.log_nonneg hL1]
          · exact mul_nonneg ht (by linarith [Real.log_nonneg hd1, hlogd])
  have hU := hU₀ u ((le_max_right 2 U₀).trans hu_ge)
  rw [Real.dist_eq, sub_zero] at hU
  calc Real.log (max 1 (n ε d : ℝ)) / u
      ≤ (Real.log (max 1 C) + t * (1 + Real.log u / τ) * (1 + Real.log u / σ)) / u :=
        div_le_div_of_nonneg_right hnum hu_pos.le
    _ ≤ |(Real.log (max 1 C) + t * (1 + Real.log u / τ) * (1 + Real.log u / σ)) / u| :=
        le_abs_self _
    _ < δ := hU

lemma not_suffersCurseOfDim_of_isAlgWT {n : ℝ → ℕ → ℕ} (hwt : IsAlgWT n) :
    ¬ SuffersCurseOfDim n := by
  rintro ⟨C, hC, ε₀, hε₀, c, hc, hinf⟩
  set ε : ℝ := min (ε₀ / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_le : ε ≤ ε₀ := (min_le_left _ _).trans (by linarith)
  have hε_lt : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hS := hinf ε hε_pos hε_le hε_lt
  have hlogc : 0 < Real.log (1 + c) := Real.log_pos (by linarith)
  rw [IsAlgWT, isAlgWeaklyTractableST_iff] at hwt
  rcases hwt (Real.log (1 + c) / 2) (by positivity) with ⟨M, hM⟩
  set B : ℕ := ⌈(2 * (|Real.log C| + ε⁻¹ * Real.log (1 + c))) / Real.log (1 + c)⌉₊
  set D : ℕ := max 1 (max ⌈M⌉₊ B + 1)
  obtain ⟨d, ⟨hd1, hnd⟩, hdD⟩ := hS.exists_gt D
  have hgeM : M ≤ ε⁻¹ + (d : ℝ) := by
    have h1 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
    have h2 : (⌈M⌉₊ : ℝ) ≤ (d : ℝ) := by
      have : ⌈M⌉₊ ≤ d := le_trans (le_trans (le_max_left _ _) (Nat.le_succ _))
        (le_trans (le_max_right 1 _) hdD.le)
      exact_mod_cast this
    linarith [inv_pos.mpr hε_pos]
  have hbound := hM d hd1 ε hε_pos hε_lt hgeM
  rw [Real.rpow_neg_one, Real.rpow_one] at hbound
  have hlogn : Real.log C + (d : ℝ) * Real.log (1 + c) ≤ Real.log (max 1 (n ε d : ℝ)) := by
    have hpos : 0 < C * (1 + c) ^ d := mul_pos hC (pow_pos (by linarith) d)
    calc Real.log C + (d : ℝ) * Real.log (1 + c)
        = Real.log (C * (1 + c) ^ d) := by
          rw [Real.log_mul hC.ne' (pow_pos (by linarith) d).ne', Real.log_pow]
      _ ≤ Real.log (max 1 (n ε d : ℝ)) :=
          Real.log_le_log hpos (hnd.trans (le_max_right _ _))
  have hbig : (2 * (|Real.log C| + ε⁻¹ * Real.log (1 + c))) / Real.log (1 + c) < (d : ℝ) := by
    have h1 : (2 * (|Real.log C| + ε⁻¹ * Real.log (1 + c))) / Real.log (1 + c) ≤ (B : ℝ) :=
      Nat.le_ceil _
    have h2 : B < d := by
      have : B ≤ D :=
        le_trans (le_trans (le_max_right _ _) (Nat.le_succ _)) (le_max_right 1 _)
      exact lt_of_le_of_lt this hdD
    exact lt_of_le_of_lt h1 (by exact_mod_cast h2)
  have hbig' : 2 * (|Real.log C| + ε⁻¹ * Real.log (1 + c)) < (d : ℝ) * Real.log (1 + c) := by
    rwa [div_lt_iff₀ hlogc] at hbig
  have hden : 0 < ε⁻¹ + (d : ℝ) := by positivity
  rw [div_lt_iff₀ hden] at hbound
  have hCneg : -|Real.log C| ≤ Real.log C := neg_abs_le _
  have hbound2 : 2 * Real.log (max 1 (n ε d : ℝ)) <
      ε⁻¹ * Real.log (1 + c) + (d : ℝ) * Real.log (1 + c) := by
    have hmul : Real.log (1 + c) / 2 * (ε⁻¹ + (d : ℝ)) =
        (ε⁻¹ * Real.log (1 + c) + (d : ℝ) * Real.log (1 + c)) / 2 := by ring
    linarith
  linarith [mul_nonneg (inv_nonneg.mpr hε_pos.le) hlogc.le]

/-! ### Abstract Lemmas 3.2 and 3.3 (Section 3) -/

/-- Tail bound for a nonincreasing sequence in `ℓ^τ` (`0 < τ < 1`):
`∑_{j ≥ n} λ_j ≤ (τ / (1 - τ)) * (∑_j λ_j^τ)^{1/τ} * n^{1 - 1/τ}` for `n ≥ 1`. -/
lemma tail_tsum_le_of_antitone_rpow {lam : ℕ → ℝ} {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hnonneg : ∀ j, 0 ≤ lam j) (hanti : Antitone lam)
    (hsumτ : Summable fun j ↦ (lam j) ^ τ) (n : ℕ) (hn : 1 ≤ n) :
    (∑' j : ℕ, lam (n + j)) ≤
      (τ / (1 - τ)) * (∑' j : ℕ, (lam j) ^ τ) ^ (1 / τ) * (n : ℝ) ^ (1 - 1 / τ) := by
  set S : ℝ := ∑' j : ℕ, (lam j) ^ τ
  have hS : 0 ≤ S := tsum_nonneg fun j ↦ Real.rpow_nonneg (hnonneg j) τ
  have hterm : ∀ k : ℕ, lam k ≤ (S / (k + 1 : ℝ)) ^ (1 / τ) := by
    intro k
    have hle : ((k + 1 : ℕ) : ℝ) * (lam k) ^ τ ≤ S := by
      have hfin : ∑ j ∈ Finset.range (k + 1), (lam k) ^ τ ≤
          ∑ j ∈ Finset.range (k + 1), (lam j) ^ τ := by
        apply Finset.sum_le_sum
        intro j hj
        exact Real.rpow_le_rpow (hnonneg k)
          (hanti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) hτ0.le
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hfin
      exact hfin.trans (hsumτ.sum_le_tsum (Finset.range (k + 1)) fun j _ ↦
        Real.rpow_nonneg (hnonneg j) τ)
    have hdiv : (lam k) ^ τ ≤ S / (k + 1 : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < k + 1), mul_comm]
      simpa [Nat.cast_add, Nat.cast_one] using hle
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hnonneg k) τ) hdiv (one_div_pos.mpr hτ0).le
    rwa [← Real.rpow_mul (hnonneg k), mul_one_div_cancel hτ0.ne', Real.rpow_one] at hpow
  set α : ℝ := 1 / τ - 1
  have hα : 0 < α := by
    have : 1 < 1 / τ := (one_lt_div hτ0).mpr hτ1
    linarith
  have htelesc : ∀ k : ℕ, 1 ≤ k →
      ((k + 1 : ℝ)) ^ (-1 / τ) ≤ (1 / α) * ((k : ℝ) ^ (-α) - (k + 1 : ℝ) ^ (-α)) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hratio_pos : 0 < (k + 1 : ℝ) / (k : ℝ) := div_pos hk1_pos hk_pos
    have hlog_ge : 1 / (k + 1 : ℝ) ≤ Real.log ((k + 1 : ℝ) / (k : ℝ)) := by
      have h1 := Real.one_sub_inv_le_log_of_pos hratio_pos
      have h2 : 1 - ((k + 1 : ℝ) / (k : ℝ))⁻¹ = 1 / (k + 1 : ℝ) := by
        field_simp [hk_pos.ne', hk1_pos.ne']
        ring
      linarith
    have hexp_ge : 1 + α / (k + 1 : ℝ) ≤ ((k + 1 : ℝ) / (k : ℝ)) ^ α := by
      calc 1 + α / (k + 1 : ℝ)
          = α / (k + 1 : ℝ) + 1 := add_comm _ _
        _ ≤ Real.exp (α / (k + 1 : ℝ)) := Real.add_one_le_exp _
        _ ≤ Real.exp (α * Real.log ((k + 1 : ℝ) / (k : ℝ))) := by
            apply Real.exp_le_exp.mpr
            calc α / (k + 1 : ℝ) = α * (1 / (k + 1 : ℝ)) := by ring
              _ ≤ α * Real.log ((k + 1 : ℝ) / (k : ℝ)) := mul_le_mul_of_nonneg_left hlog_ge hα.le
        _ = ((k + 1 : ℝ) / (k : ℝ)) ^ α := by
            rw [Real.rpow_def_of_pos hratio_pos, mul_comm]
    have hmul := mul_le_mul_of_nonneg_right hexp_ge (Real.rpow_nonneg hk1_pos.le (-α))
    have hratio_mul : ((k + 1 : ℝ) / (k : ℝ)) ^ α * (k + 1 : ℝ) ^ (-α) = (k : ℝ) ^ (-α) := by
      rw [Real.div_rpow hk1_pos.le hk_pos.le, div_mul_eq_mul_div,
        ← Real.rpow_add hk1_pos, add_neg_cancel, Real.rpow_zero, one_div, Real.rpow_neg hk_pos.le]
    have hstep : α / (k + 1 : ℝ) * (k + 1 : ℝ) ^ (-α) = α * (k + 1 : ℝ) ^ (-1 / τ) := by
      have hexp : -1 / τ = (-1 : ℝ) + (-α) := by simp only [α]; ring
      rw [hexp, Real.rpow_add hk1_pos, Real.rpow_neg_one]
      ring
    rw [hratio_mul, add_mul, one_mul, hstep] at hmul
    rw [one_div_mul_eq_div, le_div_iff₀ hα]
    linarith
  have hhas_diff : HasSum
      (fun j : ℕ ↦ ((n + j : ℕ) : ℝ) ^ (-α) - ((n + j + 1 : ℕ) : ℝ) ^ (-α))
      ((n : ℝ) ^ (-α)) := by
    have htend : Tendsto (fun N : ℕ ↦ ((n + N : ℕ) : ℝ) ^ (-α)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ ((N + n : ℕ) : ℝ) ^ (-α)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hα).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat n))
      exact h1.congr fun N ↦ by simp [add_comm]
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ N : ℕ,
          ∑ j ∈ Finset.range N, (((n + j : ℕ) : ℝ) ^ (-α) - ((n + j + 1 : ℕ) : ℝ) ^ (-α)) =
          (n : ℝ) ^ (-α) - ((n + N : ℕ) : ℝ) ^ (-α) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          have h1 : n + (N + 1) = n + N + 1 := by omega
          rw [h1]
          ring
      simp_rw [hpart]
      simpa using tendsto_const_nhds.sub htend
    · intro j
      have hpos : (0 : ℝ) < ((n + j : ℕ) : ℝ) := by positivity
      have hle : ((n + j : ℕ) : ℝ) ≤ ((n + j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      have := Real.rpow_le_rpow hpos.le hle hα.le
      rw [sub_nonneg, Real.rpow_neg (by positivity), Real.rpow_neg hpos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hpos _) this
  have hsum_major : Summable fun j : ℕ ↦
      (S ^ (1 / τ) / α) * (((n + j : ℕ) : ℝ) ^ (-α) - ((n + j + 1 : ℕ) : ℝ) ^ (-α)) :=
    (hhas_diff.mul_left (S ^ (1 / τ) / α)).summable
  have hbound_j : ∀ j : ℕ, lam (n + j) ≤
      (S ^ (1 / τ) / α) * (((n + j : ℕ) : ℝ) ^ (-α) - ((n + j + 1 : ℕ) : ℝ) ^ (-α)) := by
    intro j
    calc lam (n + j) ≤ (S / ((n + j : ℕ) + 1 : ℝ)) ^ (1 / τ) := hterm (n + j)
      _ = S ^ (1 / τ) * (((n + j : ℕ) + 1 : ℝ)) ^ (-1 / τ) := by
          rw [Real.div_rpow hS (by positivity), div_eq_mul_inv, neg_div,
            Real.rpow_neg (by positivity)]
      _ ≤ S ^ (1 / τ) *
            ((1 / α) * (((n + j : ℕ) : ℝ) ^ (-α) - ((n + j + 1 : ℕ) : ℝ) ^ (-α))) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hS _)
          simpa [Nat.cast_add, Nat.cast_one] using htelesc (n + j) (by omega)
      _ = (S ^ (1 / τ) / α) * (((n + j : ℕ) : ℝ) ^ (-α) - ((n + j + 1 : ℕ) : ℝ) ^ (-α)) := by
          ring
  have hsum_lam : Summable fun j : ℕ ↦ lam (n + j) :=
    Summable.of_nonneg_of_le (fun j ↦ hnonneg (n + j)) hbound_j hsum_major
  calc (∑' j : ℕ, lam (n + j))
      ≤ ∑' j : ℕ,
          (S ^ (1 / τ) / α) * (((n + j : ℕ) : ℝ) ^ (-α) - ((n + j + 1 : ℕ) : ℝ) ^ (-α)) :=
        hsum_lam.tsum_le_tsum hbound_j hsum_major
    _ = (S ^ (1 / τ) / α) * (n : ℝ) ^ (-α) := (hhas_diff.mul_left (S ^ (1 / τ) / α)).tsum_eq
    _ = (τ / (1 - τ)) * S ^ (1 / τ) * (n : ℝ) ^ (1 - 1 / τ) := by
        have hαeq : -α = 1 - 1 / τ := by simp only [α]; ring
        have hdiv : 1 / α = τ / (1 - τ) := by
          simp only [α]
          field_simp [hτ0.ne', (sub_pos.mpr hτ1).ne']
        rw [hαeq, div_eq_mul_inv, ← one_div, hdiv]
        ring

/-- Sufficient trace-power condition for algebraic `(s, t)`-weak tractability: if there exists
`τ ∈ (0, 1)` such that `ln ((∑_j λ_{d,j}^τ)^{1/τ} / CRI_d^2) / d^t → 0`, then ALG-`(s, t)`-WT
holds for all `s > 0`. -/
theorem algWeaklyTractableST_of_rpow_sum_tendsto
    {lam : ℕ → ℕ → ℝ} {cri : ErrorCriterion} {t : ℝ} (ht : 0 < t)
    (hnonneg : ∀ d ≥ 1, ∀ j, 0 ≤ lam d j)
    (hanti : ∀ d ≥ 1, Antitone (lam d))
    (hcri_pos : ∀ d ≥ 1, 0 < criValue (Real.sqrt (∑' j : ℕ, lam d j)) cri)
    (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hsumτ : ∀ d ≥ 1, Summable fun j ↦ (lam d j) ^ τ)
    (hlim : Tendsto (fun d : ℕ ↦
      Real.log ((∑' j : ℕ, (lam d j) ^ τ) ^ (1 / τ) /
        (criValue (Real.sqrt (∑' j : ℕ, lam d j)) cri) ^ 2) / (d : ℝ) ^ t) atTop (𝓝 0))
    {s : ℝ} (hs : 0 < s) :
    IsAlgWeaklyTractableST
      (infoComplexity (fun n d ↦ Real.sqrt (∑' j : ℕ, lam d (n + j))) cri) s t := by
  set err : ℕ → ℕ → ℝ := fun n d ↦ Real.sqrt (∑' j : ℕ, lam d (n + j))
  set γ : ℝ := τ / (1 - τ)
  have hγ : 0 < γ := div_pos hτ0 (sub_pos.mpr hτ1)
  set a : ℕ → ℝ := fun d ↦
    max 0 (Real.log ((∑' j : ℕ, (lam d j) ^ τ) ^ (1 / τ) /
      (criValue (Real.sqrt (∑' j : ℕ, lam d j)) cri) ^ 2))
  have ha_lim : Tendsto (fun d : ℕ ↦ a d / (d : ℝ) ^ t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hlim.norm)
    filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    have hdt : (0 : ℝ) < (d : ℝ) ^ t := Real.rpow_pos_of_pos (by positivity) t
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (le_max_left _ _) hdt.le), abs_of_pos hdt]
    apply div_le_div_of_nonneg_right _ hdt.le
    simp only [one_div]
    exact max_le (abs_nonneg _) (le_abs_self _)
  have hn_bound : ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 →
      Real.log (max 1 (infoComplexity err cri ε d : ℝ)) ≤
        Real.log 2 + γ * (|Real.log γ| + a d + 2 * Real.log ε⁻¹) := by
    intro d hd ε hε0 hε1
    set C_d : ℝ := criValue (Real.sqrt (∑' j : ℕ, lam d j)) cri
    have hCd : 0 < C_d := hcri_pos d hd
    set S_d : ℝ := (∑' j : ℕ, (lam d j) ^ τ) ^ (1 / τ)
    have hSd : 0 ≤ S_d :=
      Real.rpow_nonneg (tsum_nonneg fun j ↦ Real.rpow_nonneg (hnonneg d hd j) τ) _
    set X : ℝ := (γ * (S_d / C_d ^ 2) * ε⁻¹ ^ 2) ^ γ
    have hX : 0 ≤ X := Real.rpow_nonneg (by positivity) γ
    set m : ℕ := max 1 ⌈X⌉₊
    have hm_pos : 1 ≤ m := le_max_left _ _
    have hm_ge : X ≤ (m : ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast le_max_right 1 ⌈X⌉₊)
    have herr_m : err m d ≤ ε * criValue (err 0 d) cri := by
      have herr0 : err 0 d = Real.sqrt (∑' j : ℕ, lam d j) := by simp [err]
      rw [herr0]
      change Real.sqrt (∑' j : ℕ, lam d (m + j)) ≤ ε * C_d
      rw [Real.sqrt_le_left (by positivity)]
      have htail := tail_tsum_le_of_antitone_rpow hτ0 hτ1 (hnonneg d hd) (hanti d hd)
        (hsumτ d hd) m hm_pos
      calc (∑' j : ℕ, lam d (m + j))
          ≤ γ * S_d * (m : ℝ) ^ (1 - 1 / τ) := htail
        _ ≤ γ * S_d * X ^ (1 - 1 / τ) := by
            by_cases hX0 : X = 0
            · have hSd0 : S_d = 0 := by
                by_contra hne
                have hpos : 0 < γ * (S_d / C_d ^ 2) * ε⁻¹ ^ 2 :=
                  mul_pos (mul_pos hγ
                    (div_pos (lt_of_le_of_ne hSd (Ne.symm hne)) (sq_pos_of_pos hCd)))
                    (sq_pos_of_pos (inv_pos.mpr hε0))
                exact (Real.rpow_pos_of_pos hpos γ).ne' hX0
              simp [hSd0]
            · have hXpos : 0 < X := lt_of_le_of_ne hX (Ne.symm hX0)
              apply mul_le_mul_of_nonneg_left _ (mul_nonneg hγ.le hSd)
              have hexp : 1 - 1 / τ = -(1 / γ) := by
                simp only [γ]; field_simp [hτ0.ne', (sub_pos.mpr hτ1).ne']; ring
              rw [hexp, Real.rpow_neg (by positivity), Real.rpow_neg hXpos.le]
              exact inv_anti₀ (Real.rpow_pos_of_pos hXpos _)
                (Real.rpow_le_rpow hXpos.le hm_ge (one_div_pos.mpr hγ).le)
        _ ≤ (ε * C_d) ^ 2 := by
            by_cases hSd0 : S_d = 0
            · simp only [hSd0, mul_zero, zero_mul]; positivity
            · have hSd_pos : 0 < S_d := lt_of_le_of_ne hSd (Ne.symm hSd0)
              have hbase_pos : 0 < γ * (S_d / C_d ^ 2) * ε⁻¹ ^ 2 := by positivity
              have hexp : γ * (1 - 1 / τ) = -1 := by
                simp only [γ]; field_simp [hτ0.ne', (sub_pos.mpr hτ1).ne']; ring
              rw [show X ^ (1 - 1 / τ) = (γ * (S_d / C_d ^ 2) * ε⁻¹ ^ 2) ^ (-1 : ℝ) by
                simp only [X]; rw [← Real.rpow_mul hbase_pos.le, hexp]]
              rw [Real.rpow_neg_one]
              field_simp [hγ.ne', hSd_pos.ne', hCd.ne', hε0.ne']
              exact le_rfl
    have hinf_le : infoComplexity err cri ε d ≤ m := Nat.sInf_le herr_m
    have hmax_le : max 1 (infoComplexity err cri ε d : ℝ) ≤ 2 * max 1 X := by
      have hm_le : (m : ℝ) ≤ 2 * max 1 X := by
        simp only [m]
        push_cast
        apply max_le
        · linarith [le_max_left (1 : ℝ) X]
        · have hceil : (⌈X⌉₊ : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one hX).le
          linarith [le_max_left (1 : ℝ) X, le_max_right (1 : ℝ) X]
      exact max_le (by linarith [le_max_left (1 : ℝ) X]) ((Nat.cast_le.mpr hinf_le).trans hm_le)
    calc Real.log (max 1 (infoComplexity err cri ε d : ℝ))
        ≤ Real.log (2 * max 1 X) :=
          Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le
      _ = Real.log 2 + Real.log (max 1 X) :=
          Real.log_mul (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
      _ ≤ Real.log 2 + γ * (|Real.log γ| + a d + 2 * Real.log ε⁻¹) := by
          gcongr
          by_cases hX1 : X ≤ 1
          · rw [max_eq_left hX1, Real.log_one]
            exact mul_nonneg hγ.le (add_nonneg (add_nonneg (abs_nonneg _) (le_max_left _ _))
              (mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_inv₀ hε0).mpr hε1.le))))
          · push Not at hX1
            rw [max_eq_right hX1.le]
            have hXpos : 0 < X := lt_trans zero_lt_one hX1
            have hbase_pos : 0 < γ * (S_d / C_d ^ 2) * ε⁻¹ ^ 2 := by
              by_contra hle
              push Not at hle
              have h0 : γ * (S_d / C_d ^ 2) * ε⁻¹ ^ 2 = 0 :=
                le_antisymm hle (by positivity)
              simp only [X, h0, Real.zero_rpow hγ.ne'] at hXpos
              exact lt_irrefl 0 hXpos
            have hSd_pos : 0 < S_d / C_d ^ 2 := by
              by_contra hle; push Not at hle
              have h0 : S_d / C_d ^ 2 = 0 := le_antisymm hle (by positivity)
              simp [h0] at hbase_pos
            rw [show Real.log X = γ * Real.log (γ * (S_d / C_d ^ 2) * ε⁻¹ ^ 2) by
              simp only [X]; rw [Real.log_rpow hbase_pos]]
            apply mul_le_mul_of_nonneg_left _ hγ.le
            rw [Real.log_mul (mul_pos hγ hSd_pos).ne' (sq_pos_of_pos (inv_pos.mpr hε0)).ne',
              Real.log_mul hγ.ne' hSd_pos.ne', Real.log_pow]
            push_cast
            have h1 : Real.log γ ≤ |Real.log γ| := le_abs_self _
            have h2 : Real.log (S_d / C_d ^ 2) ≤ a d := le_max_right 0 _
            linarith
  rw [isAlgWeaklyTractableST_iff]
  intro δ hδ
  have hlog_lim : Tendsto (fun u : ℝ ↦
      (Real.log 2 + γ * |Real.log γ| + 2 * γ / s * Real.log u) / u) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ (Real.log 2 + γ * |Real.log γ|) / u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun u : ℝ ↦ (2 * γ / s) * (Real.log u / u)) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using
        (tendsto_log_rpow_div_rpow_zero (k := 1) (δ := 1) zero_lt_one).const_mul (2 * γ / s)
    simpa [add_div, mul_div_assoc] using h1.add h2
  obtain ⟨U₀, hU₀⟩ :=
    Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hlog_lim (δ / 2) (by positivity))
  obtain ⟨D₀, hD₀⟩ :=
    Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp ha_lim (δ / (2 * γ)) (by positivity))
  set A_max : ℝ := ∑ j ∈ Finset.range (D₀ + 1), a j
  have hA_ge : ∀ d ≤ D₀, a d ≤ A_max := fun d hd ↦
    Finset.single_le_sum (f := a) (fun j _ ↦ le_max_left 0 _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))
  set U₁ : ℝ := max 2 (max U₀ (2 * γ * A_max / δ + 1))
  refine ⟨(D₀ : ℝ) + 2 * max (U₁ ^ (1 / s)) (U₁ ^ (1 / t)), fun d hd ε hε0 hε1 hge ↦ ?_⟩
  set u : ℝ := ε ^ (-s) + (d : ℝ) ^ t
  have hu_ge : U₁ ≤ u := by
    have hmax : max (U₁ ^ (1 / s)) (U₁ ^ (1 / t)) ≤ ε⁻¹ ∨
        max (U₁ ^ (1 / s)) (U₁ ^ (1 / t)) ≤ (d : ℝ) := by
      by_contra hboth
      push Not at hboth
      linarith [Nat.cast_nonneg (α := ℝ) D₀]
    rcases hmax with h1 | h2
    · have h1' : U₁ ^ (1 / s) ≤ ε⁻¹ := (le_max_left _ _).trans h1
      have hpow := Real.rpow_le_rpow (by positivity) h1' hs.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs.ne', Real.rpow_one,
        Real.inv_rpow hε0.le, ← Real.rpow_neg hε0.le] at hpow
      exact hpow.trans (le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) t))
    · have h2' : U₁ ^ (1 / t) ≤ (d : ℝ) := (le_max_right _ _).trans h2
      have hpow := Real.rpow_le_rpow (by positivity) h2' ht.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel ht.ne', Real.rpow_one] at hpow
      exact hpow.trans (le_add_of_nonneg_left (Real.rpow_nonneg hε0.le (-s)))
  have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) ((le_max_left 2 _).trans hu_ge)
  have hlogε : Real.log ε⁻¹ ≤ Real.log u / s := by
    rw [le_div_iff₀ hs, mul_comm, ← Real.log_rpow (inv_pos.mpr hε0), Real.inv_rpow hε0.le,
      ← Real.rpow_neg hε0.le]
    exact Real.log_le_log (Real.rpow_pos_of_pos hε0 (-s))
      (le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) t))
  have hpart1 : (Real.log 2 + γ * |Real.log γ| + 2 * γ / s * Real.log u) / u < δ / 2 := by
    have hU := hU₀ u ((le_max_left U₀ _).trans ((le_max_right 2 _).trans hu_ge))
    rw [Real.dist_eq, sub_zero] at hU
    exact (le_abs_self _).trans_lt hU
  have hpart2 : γ * a d / u < δ / 2 := by
    by_cases hdD : D₀ ≤ d
    · have haD := hD₀ d hdD
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (div_nonneg (le_max_left 0 _) (by positivity))] at haD
      have hdt_le : (d : ℝ) ^ t ≤ u := le_add_of_nonneg_left (Real.rpow_nonneg hε0.le (-s))
      calc γ * a d / u ≤ γ * a d / (d : ℝ) ^ t :=
            div_le_div_of_nonneg_left (mul_nonneg hγ.le (le_max_left 0 _))
              (Real.rpow_pos_of_pos (by positivity) t) hdt_le
        _ = γ * (a d / (d : ℝ) ^ t) := by ring
        _ < γ * (δ / (2 * γ)) := mul_lt_mul_of_pos_left haD hγ
        _ = δ / 2 := by field_simp [hγ.ne']
    · push Not at hdD
      have ha_le : a d ≤ A_max := hA_ge d hdD.le
      have hu_big : 2 * γ * A_max / δ < u := by
        have h1 : 2 * γ * A_max / δ + 1 ≤ U₁ :=
          (le_max_right _ _).trans (le_max_right 2 _)
        linarith
      rw [div_lt_iff₀ hu_pos]
      have h2 := (div_lt_iff₀ hδ).mp hu_big
      nlinarith [mul_le_mul_of_nonneg_left ha_le hγ.le]
  have hb := hn_bound d hd ε hε0 hε1
  calc Real.log (max 1 (infoComplexity err cri ε d : ℝ)) / u
      ≤ (Real.log 2 + γ * (|Real.log γ| + a d + 2 * Real.log ε⁻¹)) / u :=
        div_le_div_of_nonneg_right hb hu_pos.le
    _ ≤ (Real.log 2 + γ * |Real.log γ| + 2 * γ / s * Real.log u) / u + γ * a d / u := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hu_pos.le
        have hmul : 2 * γ * Real.log ε⁻¹ ≤ 2 * γ / s * Real.log u := by
          have := mul_le_mul_of_nonneg_left hlogε (by positivity : 0 ≤ 2 * γ)
          linarith [show 2 * γ * (Real.log u / s) = 2 * γ / s * Real.log u by ring]
        linarith
    _ < δ / 2 + δ / 2 := add_lt_add hpart1 hpart2
    _ = δ := add_halves δ

/-- Abstract Lemma 3.3 (eq. (3.1)): for a nonincreasing summable sequence `lam` with
`lam 0 = 1` and `ε > 0`, `n^{NOR}(ε, d) ≥ (1 - ε^2) * ∑_j lam j`. -/
theorem infoComplexity_nor_ge_of_antitone_tail
    {lam : ℕ → ℕ → ℝ} {d : ℕ}
    (hnonneg : ∀ j, 0 ≤ lam d j) (hanti : Antitone (lam d))
    (h0 : lam d 0 = 1) (hsum : Summable (lam d))
    {ε : ℝ} (hε0 : 0 < ε) :
    (1 - ε ^ 2) * (∑' j : ℕ, lam d j) ≤
      (infoComplexity (fun n k ↦ Real.sqrt (∑' j : ℕ, lam k (n + j))) .nor ε d : ℝ) := by
  set err : ℕ → ℕ → ℝ := fun n k ↦ Real.sqrt (∑' j : ℕ, lam k (n + j))
  set Λ : ℝ := ∑' j : ℕ, lam d j
  have hΛ : 0 ≤ Λ := tsum_nonneg hnonneg
  have hne : {n : ℕ | err n d ≤ ε * criValue (err 0 d) .nor}.Nonempty := by
    have htend : Tendsto (fun n : ℕ ↦ ∑' j : ℕ, lam d (n + j)) atTop (𝓝 0) := by
      have hsplit : ∀ n : ℕ, (∑' j : ℕ, lam d (n + j)) = Λ - ∑ j ∈ Finset.range n, lam d j := by
        intro n
        have h1 := hsum.sum_add_tsum_nat_add n
        have hcomm : (∑' j : ℕ, lam d (n + j)) = ∑' j : ℕ, lam d (j + n) :=
          tsum_congr fun j ↦ by rw [add_comm]
        linarith
      simp_rw [hsplit]
      have hsub := tendsto_const_nhds (x := Λ) |>.sub hsum.hasSum.tendsto_sum_nat
      simpa [Λ] using hsub
    have hpos : 0 < ε ^ 2 * Λ := by
      have h1 : 1 ≤ Λ := by
        calc (1 : ℝ) = lam d 0 := h0.symm
          _ ≤ ∑' j, lam d j := hsum.le_tsum 0 fun j _ ↦ hnonneg j
      positivity
    obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp htend (ε ^ 2 * Λ) hpos) |> Filter.eventually_atTop.mp
    refine ⟨N, ?_⟩
    have hle := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun j ↦ hnonneg _)] at hle
    simp only [Set.mem_ofPred_eq, criValue, err, zero_add]
    rw [Real.sqrt_le_left (mul_nonneg hε0.le (Real.sqrt_nonneg _)), mul_pow, Real.sq_sqrt hΛ]
    exact hle.le
  set n₀ : ℕ := infoComplexity err .nor ε d
  have hmem : err n₀ d ≤ ε * criValue (err 0 d) .nor := Nat.sInf_mem hne
  simp only [criValue, err, zero_add] at hmem
  have hsq : (∑' j : ℕ, lam d (n₀ + j)) ≤ ε ^ 2 * Λ := by
    have h1 := (Real.sqrt_le_left (mul_nonneg hε0.le (Real.sqrt_nonneg _))).mp hmem
    rwa [mul_pow, Real.sq_sqrt hΛ] at h1
  have hsplit : (∑ j ∈ Finset.range n₀, lam d j) + (∑' j : ℕ, lam d (n₀ + j)) = Λ := by
    have h1 := hsum.sum_add_tsum_nat_add n₀
    have hcomm : (∑' j : ℕ, lam d (n₀ + j)) = ∑' j : ℕ, lam d (j + n₀) :=
      tsum_congr fun j ↦ by rw [add_comm]
    linarith
  have hfin_le : (∑ j ∈ Finset.range n₀, lam d j) ≤ (n₀ : ℝ) := by
    calc (∑ j ∈ Finset.range n₀, lam d j)
        ≤ ∑ _ ∈ Finset.range n₀, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ by rw [← h0]; exact hanti (Nat.zero_le j)
      _ = (n₀ : ℝ) := by simp
  linarith

end Papers.arxiv_2412_14791
