module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. D. Sinclair, "Electrostatics on
   branching processes", arXiv:2407.06433, https://arxiv.org/abs/2407.06433, DOI:
   https://doi.org/10.1063/5.0315074. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06433.GrandCanonical
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Formal Power-Series Operators and Fixed-Point Uniqueness

Formalizes the formal power-series reformulation at the end of Section 6.1
(`randomtree.tex:499–515`) of C. D. Sinclair, "Electrostatics on
branching processes" (`arXiv:2407.06433`):
1. Formal power-series operators `xiOp` ($\Xi$) and `seriesRescale`, together with the generating
   series `meanZSeries` ($\overline Z(\beta, t)$) and `meanFqSeries` ($\overline F_q(\beta, t)$),
   and the identity $\overline F_q(\beta, t) = \Xi(q^{-\beta}, \overline Z(\beta, t))$.
2. The unconditional and conditioned grand canonical operators `grandCanonicalOp` ($T_1$) and
   `grandCanonicalCondOp` ($T_2$) on $\mathbb{C}[[t]]$, with uniform coefficient bounds and
   unconditional coefficientwise convergence whenever $\|a_0\| \le 1$ and $\beta \ge 0$.
3. Fixed-point equivalence between $T_1$ and $T_2$, and verification that `meanZSeries` is a fixed
   point of both operators.
4. Fixed-point uniqueness Corollary (`randomtree.tex:508–514`): $\overline Z(\beta, t)$ is the
   unique fixed point of $T_1$ and of $T_2$ satisfying $\alpha(0) = \alpha'(0) = 1$.
5. Off-fixed-point discrepancy witness (`randomtree.tex:511`).

## Main declarations

- `Papers.arxiv_2407_06433.xiOp`: formal power-series operator
  $\Xi(z, \sum_N a_N t^N) = \sum_N a_N z^{\binom{N}{2}} t^N$.
- `Papers.arxiv_2407_06433.seriesRescale`: formal rescaling $\alpha(t) \mapsto \alpha(c t)$.
- `Papers.arxiv_2407_06433.meanZSeries`: formal generating series $\overline Z(\beta, t)$.
- `Papers.arxiv_2407_06433.meanFqSeries`: formal generating series $\overline F_q(\beta, t)$.
- `Papers.arxiv_2407_06433.grandCanonicalOp`: expectation operator $T_1$ on $\mathbb{C}[[t]]$.
- `Papers.arxiv_2407_06433.grandCanonicalCondOp`: conditioned operator $T_2$ on $\mathbb{C}[[t]]$.
- `Papers.arxiv_2407_06433.isFixedPoint_grandCanonicalOp_meanZSeries`:
  `meanZSeries μ β` is a fixed point of `grandCanonicalOp μ β`.
- `Papers.arxiv_2407_06433.unique_fixedPoint_grandCanonicalOp`: fixed-point uniqueness for
  `grandCanonicalOp` under $\alpha(0) = \alpha'(0) = 1$.
- `Papers.arxiv_2407_06433.unique_fixedPoint_grandCanonicalCondOp`: fixed-point uniqueness for
  `grandCanonicalCondOp` under $\alpha(0) = \alpha'(0) = 1$.
- `Papers.arxiv_2407_06433.erratum_grandCanonicalOp_ne_condOp`: off-fixed-point discrepancy
  between `grandCanonicalOp` and `grandCanonicalCondOp` at $\alpha(t) = 1 + t$ when $p_1 \ne 0$.

## Source correspondence

Corresponds to `randomtree.tex`, Section 6.1 (lines 499–515).

## Formalization Notes

At `randomtree.tex:511`, the unconditioned operator
$T_1(\alpha) = \mathbb{E}[\Xi(Q^{-\beta}, \alpha(t/Q))^Q]$ and conditioned operator
$T_2(\alpha) = \mathbb{E}[\Xi(Q^{-\beta}, \alpha(t/Q))^Q \mid Q > 1]$ agree on fixed points (when
$p_0 = 0$, $p_1 \ne 1$, $\beta \ge 0$, $\|a_0\| \le 1$) but are distinct operators whenever
$p_1 \ne 0$, as witnessed at $\alpha(t) = 1 + t$ in `erratum_grandCanonicalOp_ne_condOp`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Nat PowerSeries

namespace Papers.arxiv_2407_06433

/-! ### 1. Formal power-series operators `xiOp`, `seriesRescale`, and generating series -/

section SeriesOperators

/-- Formal power-series operator $\Xi(z, \sum_N a_N t^N) = \sum_N a_N z^{\binom{N}{2}} t^N$
(`randomtree.tex:499–502`). -/
def xiOp {R : Type*} [CommRing R] (z : R) (α : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff n α * z ^ (n.choose 2)

theorem xiOp_def {R : Type*} [CommRing R] (z : R) (α : PowerSeries R) :
    xiOp z α = PowerSeries.mk fun n ↦ PowerSeries.coeff n α * z ^ (n.choose 2) := by
  rw [xiOp]

@[simp]
theorem coeff_xiOp {R : Type*} [CommRing R] (z : R) (α : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (xiOp z α) = PowerSeries.coeff n α * z ^ (n.choose 2) := by
  rw [xiOp_def, PowerSeries.coeff_mk]

@[simp]
theorem xiOp_one {R : Type*} [CommRing R] (α : PowerSeries R) : xiOp (1 : R) α = α := by
  ext n; simp

/-- Rescaling operator $\alpha(t) \mapsto \alpha(c t)$ on formal power series, sending
$\sum_n a_n t^n$ to $\sum_n a_n c^n t^n$. -/
def seriesRescale {R : Type*} [CommRing R] (c : R) (α : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff n α * c ^ n

theorem seriesRescale_def {R : Type*} [CommRing R] (c : R) (α : PowerSeries R) :
    seriesRescale c α = PowerSeries.mk fun n ↦ PowerSeries.coeff n α * c ^ n := by
  rw [seriesRescale]

@[simp]
theorem coeff_seriesRescale {R : Type*} [CommRing R] (c : R) (α : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (seriesRescale c α) = PowerSeries.coeff n α * c ^ n := by
  rw [seriesRescale_def, PowerSeries.coeff_mk]

@[simp]
theorem seriesRescale_one {R : Type*} [CommRing R] (α : PowerSeries R) :
    seriesRescale (1 : R) α = α := by
  ext n; simp

/-- Formal generating series $\overline Z(\beta, t) = \sum_{n=0}^\infty \overline Z_n(\beta) t^n$
in $\mathbb{C}[[t]]$ (`randomtree.tex:449, 505`). -/
def meanZSeries (μ : Measure ℕ) (β : ℝ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ ((meanCanonicalPartition μ n β : ℝ) : ℂ)

theorem meanZSeries_def (μ : Measure ℕ) (β : ℝ) :
    meanZSeries μ β = PowerSeries.mk fun n ↦ ((meanCanonicalPartition μ n β : ℝ) : ℂ) := by
  rw [meanZSeries]

@[simp]
theorem coeff_meanZSeries (μ : Measure ℕ) (β : ℝ) (n : ℕ) :
    PowerSeries.coeff n (meanZSeries μ β) = ((meanCanonicalPartition μ n β : ℝ) : ℂ) := by
  rw [meanZSeries_def, PowerSeries.coeff_mk]

/-- Formal generating series
$\overline F_q(\beta, t) = \sum_{n=0}^\infty \overline Z_n(\beta) q^{-\beta \binom{n}{2}} t^n$
in $\mathbb{C}[[t]]$ (`randomtree.tex:447, 505`). -/
def meanFqSeries (μ : Measure ℕ) (q : ℕ) (β : ℝ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦
    ((meanCanonicalPartition μ n β * (q : ℝ) ^ (-β * (n.choose 2 : ℝ)) : ℝ) : ℂ)

theorem meanFqSeries_def (μ : Measure ℕ) (q : ℕ) (β : ℝ) :
    meanFqSeries μ q β = PowerSeries.mk fun n ↦
      ((meanCanonicalPartition μ n β * (q : ℝ) ^ (-β * (n.choose 2 : ℝ)) : ℝ) : ℂ) := by
  rw [meanFqSeries]

@[simp]
theorem coeff_meanFqSeries (μ : Measure ℕ) (q : ℕ) (β : ℝ) (n : ℕ) :
    PowerSeries.coeff n (meanFqSeries μ q β) =
      ((meanCanonicalPartition μ n β * (q : ℝ) ^ (-β * (n.choose 2 : ℝ)) : ℝ) : ℂ) := by
  rw [meanFqSeries_def, PowerSeries.coeff_mk]

@[simp]
theorem meanFqSeries_one (μ : Measure ℕ) (β : ℝ) : meanFqSeries μ 1 β = meanZSeries μ β := by
  ext n; simp

/-- Connection between $\overline F_q$ and $\Xi$ (`randomtree.tex:505`): for $q \ge 1$,
$\Xi(q^{-\beta}, \overline Z(\beta, t)) = \overline F_q(\beta, t)$. -/
theorem xiOp_meanZSeries_eq_meanFqSeries (μ : Measure ℕ) {q : ℕ} (hq : 1 ≤ q) (β : ℝ) :
    xiOp (((q : ℝ) ^ (-β) : ℝ) : ℂ) (meanZSeries μ β) = meanFqSeries μ q β := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  ext n
  rw [coeff_xiOp, coeff_meanZSeries, coeff_meanFqSeries, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]

/-- Constant coefficient $\overline Z(\beta, 0) = 1$ when $\mu\{0\} = 0$. -/
theorem coeff_zero_meanZSeries (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ {0} = 0)
    (β : ℝ) : PowerSeries.coeff 0 (meanZSeries μ β) = 1 := by
  rw [coeff_meanZSeries, meanCanonicalPartition_zero μ h0 β, Complex.ofReal_one]

/-- Linear coefficient $[t^1] \overline Z(\beta, t) = 1$ when $\mu\{0\} = 0$. -/
theorem coeff_one_meanZSeries (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ {0} = 0)
    (β : ℝ) : PowerSeries.coeff 1 (meanZSeries μ β) = 1 := by
  rw [coeff_meanZSeries, meanCanonicalPartition_one μ h0 β, Complex.ofReal_one]

/-- Derivative constant term $\overline Z'(\beta, 0) = 1$ when $\mu\{0\} = 0$. -/
theorem coeff_zero_derivative_meanZSeries (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (β : ℝ) :
    PowerSeries.coeff 0 (PowerSeries.derivative (meanZSeries μ β)) = 1 := by
  rw [PowerSeries.coeff_derivative, zero_add, coeff_one_meanZSeries μ h0 β]
  norm_num

end SeriesOperators

/-! ### 2. Grand canonical operators `grandCanonicalOp` and `grandCanonicalCondOp` -/

section GrandCanonicalOperators

private lemma coeff_pow_eq_sum_compositions {R : Type*} [CommSemiring R]
    (f : PowerSeries R) (q N : ℕ) :
    PowerSeries.coeff N (f ^ q) =
      ∑ ν ∈ compositions (Fin q) N, ∏ k : Fin q, PowerSeries.coeff (ν k) f := by
  have hprod : f ^ q = ∏ _l : Fin q, f := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod, PowerSeries.coeff_prod]
  symm
  refine Finset.sum_bij (fun ν _ ↦ Finsupp.equivFunOnFinite.symm ν)
    (fun ν hν ↦ Finset.mem_finsuppAntidiag.mpr
      ⟨by simpa using mem_compositions.mp hν, Finset.subset_univ _⟩)
    (fun _ _ _ _ h ↦ Finsupp.equivFunOnFinite.symm.injective h)
    (fun l hl ↦ ⟨l, mem_compositions.mpr (by simpa using (Finset.mem_finsuppAntidiag.mp hl).1),
      by ext i; rfl⟩)
    fun ν _ ↦ Finset.prod_congr rfl fun k _ ↦ rfl

/-- Single-$q$ summand $\Xi(q^{-\beta}, \alpha(t / q))^q$ in the grand canonical operator. -/
def grandCanonicalTerm (q : ℕ) (β : ℝ) (α : PowerSeries ℂ) : PowerSeries ℂ :=
  (xiOp (((q : ℝ) ^ (-β) : ℝ) : ℂ) (seriesRescale ((q : ℝ)⁻¹ : ℂ) α)) ^ q

theorem grandCanonicalTerm_def (q : ℕ) (β : ℝ) (α : PowerSeries ℂ) :
    grandCanonicalTerm q β α =
      (xiOp (((q : ℝ) ^ (-β) : ℝ) : ℂ) (seriesRescale ((q : ℝ)⁻¹ : ℂ) α)) ^ q := by
  rw [grandCanonicalTerm]

@[simp]
theorem grandCanonicalTerm_zero (β : ℝ) (α : PowerSeries ℂ) :
    grandCanonicalTerm 0 β α = 1 := by
  rw [grandCanonicalTerm_def, pow_zero]

@[simp]
theorem grandCanonicalTerm_one (β : ℝ) (α : PowerSeries ℂ) :
    grandCanonicalTerm 1 β α = α := by
  rw [grandCanonicalTerm_def, Nat.cast_one, Real.one_rpow, Complex.ofReal_one, inv_one,
    seriesRescale_one, xiOp_one, pow_one]

theorem coeff_grandCanonicalTerm (q : ℕ) (β : ℝ) (α : PowerSeries ℂ) (N : ℕ) :
    PowerSeries.coeff N (grandCanonicalTerm q β α) =
      ∑ ν ∈ compositions (Fin q) N, ∏ k : Fin q,
        PowerSeries.coeff (ν k) α * ((q : ℝ)⁻¹ : ℂ) ^ (ν k) *
          (((q : ℝ) ^ (-β) : ℝ) : ℂ) ^ ((ν k).choose 2) := by
  rw [grandCanonicalTerm_def, coeff_pow_eq_sum_compositions]
  refine Finset.sum_congr rfl fun ν _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
  rw [coeff_xiOp, coeff_seriesRescale]

/-- Composition expansion of `[t^N] grandCanonicalTerm q β α` for `1 ≤ q` matching the
kernel scaling exponents `-(ν k) - β * choose (ν k) 2`. -/
theorem coeff_grandCanonicalTerm_of_pos {q : ℕ} (hq : 1 ≤ q) (β : ℝ) (α : PowerSeries ℂ)
    (N : ℕ) :
    PowerSeries.coeff N (grandCanonicalTerm q β α) =
      ∑ ν ∈ compositions (Fin q) N, ∏ k : Fin q,
        (((q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) : ℝ) : ℂ) *
          PowerSeries.coeff (ν k) α := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [coeff_grandCanonicalTerm]
  refine Finset.sum_congr rfl fun ν _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
  have hexp :
      ((q : ℝ)⁻¹ : ℂ) ^ (ν k) * (((q : ℝ) ^ (-β) : ℝ) : ℂ) ^ ((ν k).choose 2) =
        (((q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    rw [inv_pow, ← Real.rpow_natCast (q : ℝ), ← Real.rpow_neg hq_pos.le,
      ← Real.rpow_natCast ((q : ℝ) ^ (-β)), ← Real.rpow_mul hq_pos.le, ← Real.rpow_add hq_pos]
    congr 1; ring
  rw [mul_assoc, hexp, mul_comm]

/-- Unconditioned grand canonical operator
$T_1(\alpha)(t) = \sum_{q=0}^\infty p_q \Xi(q^{-\beta}, \alpha(t / q))^q$ (`randomtree.tex:511`). -/
def grandCanonicalOp (μ : Measure ℕ) (β : ℝ) (α : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun N ↦ ∑' q : ℕ, (μ.real {q} : ℂ) * PowerSeries.coeff N (grandCanonicalTerm q β α)

theorem grandCanonicalOp_def (μ : Measure ℕ) (β : ℝ) (α : PowerSeries ℂ) :
    grandCanonicalOp μ β α =
      PowerSeries.mk fun N ↦
        ∑' q : ℕ, (μ.real {q} : ℂ) * PowerSeries.coeff N (grandCanonicalTerm q β α) := by
  rw [grandCanonicalOp]

@[simp]
theorem coeff_grandCanonicalOp (μ : Measure ℕ) (β : ℝ) (α : PowerSeries ℂ) (N : ℕ) :
    PowerSeries.coeff N (grandCanonicalOp μ β α) =
      ∑' q : ℕ, (μ.real {q} : ℂ) * PowerSeries.coeff N (grandCanonicalTerm q β α) := by
  rw [grandCanonicalOp_def, PowerSeries.coeff_mk]

/-- Conditioned grand canonical operator
$T_2(\alpha)(t) = (1 - p_1)^{-1} \sum_{q > 1} p_q \Xi(q^{-\beta}, \alpha(t / q))^q$
(`randomtree.tex:511`). -/
def grandCanonicalCondOp (μ : Measure ℕ) (β : ℝ) (α : PowerSeries ℂ) : PowerSeries ℂ :=
  (((1 - μ.real {1})⁻¹ : ℝ) : ℂ) • PowerSeries.mk fun N ↦
    ∑' q : ℕ, if 1 < q then (μ.real {q} : ℂ) * PowerSeries.coeff N (grandCanonicalTerm q β α)
      else 0

theorem grandCanonicalCondOp_def (μ : Measure ℕ) (β : ℝ) (α : PowerSeries ℂ) :
    grandCanonicalCondOp μ β α =
      (((1 - μ.real {1})⁻¹ : ℝ) : ℂ) • PowerSeries.mk fun N ↦
        ∑' q : ℕ, if 1 < q then (μ.real {q} : ℂ) * PowerSeries.coeff N (grandCanonicalTerm q β α)
          else 0 := by
  rw [grandCanonicalCondOp]

@[simp]
theorem coeff_grandCanonicalCondOp (μ : Measure ℕ) (β : ℝ) (α : PowerSeries ℂ) (N : ℕ) :
    PowerSeries.coeff N (grandCanonicalCondOp μ β α) =
      (((1 - μ.real {1})⁻¹ : ℝ) : ℂ) * ∑' q : ℕ,
        if 1 < q then (μ.real {q} : ℂ) * PowerSeries.coeff N (grandCanonicalTerm q β α) else 0 := by
  rw [grandCanonicalCondOp_def, map_smul, PowerSeries.coeff_mk, smul_eq_mul]

/-- Cardinality bound `(compositions (Fin q) N).card ≤ q ^ N`. -/
theorem card_compositions_le (q N : ℕ) : (compositions (Fin q) N).card ≤ q ^ N := by
  classical
  induction N with
  | zero =>
    rw [pow_zero]
    exact Finset.card_le_one.mpr fun ν₁ h₁ ν₂ h₂ ↦ by
      ext k
      have hk₁ := Finset.sum_eq_zero_iff.mp (mem_compositions.mp h₁) k (Finset.mem_univ k)
      have hk₂ := Finset.sum_eq_zero_iff.mp (mem_compositions.mp h₂) k (Finset.mem_univ k)
      exact hk₁.trans hk₂.symm
  | succ N ih =>
    rcases eq_or_ne q 0 with rfl | hq0
    · have hemp : compositions (Fin 0) (N + 1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ν hν
        have hs := mem_compositions.mp hν
        simp at hs
      simp [hemp]
    let dflt : Fin q := ⟨0, Nat.pos_of_ne_zero hq0⟩
    have hex_pos : ∀ ν ∈ compositions (Fin q) (N + 1), ∃ k : Fin q, 0 < ν k := by
      intro ν hν
      have hs := mem_compositions.mp hν
      by_contra hno
      push Not at hno
      have hz : ∑ k : Fin q, ν k = 0 :=
        Finset.sum_eq_zero fun k _ ↦ Nat.eq_zero_of_le_zero (hno k)
      omega
    let step : (Fin q → ℕ) → Fin q × (Fin q → ℕ) := fun ν ↦
      if h : ∃ k : Fin q, 0 < ν k then
        (h.choose, fun k ↦ if k = h.choose then ν h.choose - 1 else ν k)
      else (dflt, ν)
    have hinj : Set.InjOn step ↑(compositions (Fin q) (N + 1)) := by
      intro ν₁ h₁ ν₂ h₂ heq
      have hex₁ := hex_pos ν₁ h₁
      have hex₂ := hex_pos ν₂ h₂
      dsimp only [step] at heq
      rw [dite_eq_left hex₁, dite_eq_left hex₂] at heq
      obtain ⟨hk_eq, hf_eq⟩ := Prod.mk.inj heq
      ext k
      by_cases hk : k = hex₁.choose
      · have h1val := congrFun hf_eq hex₁.choose
        rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hk_eq).elim] at h1val
        have hp₁ := hex₁.choose_spec
        have hp₂ := hex₂.choose_spec
        have hv1 : ν₁ k = ν₁ hex₁.choose := congrArg ν₁ hk
        have hv2 : ν₂ k = ν₂ hex₂.choose := congrArg ν₂ (hk.trans hk_eq)
        omega
      · have hk2 : k ≠ hex₂.choose := hk_eq ▸ hk
        have h1val := congrFun hf_eq k
        simp only [hk, hk2, ↓reduceIte] at h1val
        exact h1val
    have hmap : ∀ ν ∈ compositions (Fin q) (N + 1),
        step ν ∈ (Finset.univ : Finset (Fin q)) ×ˢ compositions (Fin q) N := by
      intro ν hν
      have hex := hex_pos ν hν
      dsimp only [step]
      rw [dite_eq_left hex, Finset.mem_product, mem_compositions]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hp : 0 < ν hex.choose := hex.choose_spec
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ hex.choose)]
      have hsum_erase :
          ∑ x ∈ Finset.univ.erase hex.choose,
              (if x = hex.choose then ν hex.choose - 1 else ν x) =
            ∑ x ∈ Finset.univ.erase hex.choose, ν x :=
        Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_erase.mp hx).1]
      have htot := Finset.add_sum_erase Finset.univ ν (Finset.mem_univ hex.choose)
      rw [mem_compositions.mp hν] at htot
      rw [hsum_erase]
      simp only [↓reduceIte]
      omega
    have hcard := Finset.card_le_card_of_injOn step hmap hinj
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hcard
    calc
      (compositions (Fin q) (N + 1)).card ≤ q * (compositions (Fin q) N).card := hcard
      _ ≤ q * q ^ N := Nat.mul_le_mul_left q ih
      _ = q ^ (N + 1) := (pow_succ' q N).symm

/-- Uniform-in-$q$ norm bound for `[t^N] grandCanonicalTerm q β α` when `1 ≤ q`, `0 ≤ β`, and
`‖PowerSeries.coeff 0 α‖ ≤ 1`. -/
theorem norm_coeff_grandCanonicalTerm_le {q : ℕ} (hq : 1 ≤ q) {β : ℝ} (hβ : 0 ≤ β)
    {α : PowerSeries ℂ} (hα0 : ‖PowerSeries.coeff 0 α‖ ≤ 1) (N : ℕ) :
    ‖PowerSeries.coeff N (grandCanonicalTerm q β α)‖ ≤
      (1 + ∑ k ∈ Finset.Icc 1 N, ‖PowerSeries.coeff k α‖) ^ N := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let C : ℝ := 1 + ∑ k ∈ Finset.Icc 1 N, ‖PowerSeries.coeff k α‖
  have hC1 : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  rw [coeff_grandCanonicalTerm_of_pos hq]
  have hterm : ∀ ν ∈ compositions (Fin q) N,
      ‖∏ k : Fin q, (((q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) : ℝ) : ℂ) *
          PowerSeries.coeff (ν k) α‖ ≤
        C ^ N * ((q : ℝ)⁻¹) ^ N := by
    intro ν hν
    have hsum : ∑ k : Fin q, ν k = N := mem_compositions.mp hν
    rw [norm_prod]
    have hfac : ∀ k : Fin q,
        ‖(((q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) : ℝ) : ℂ) *
            PowerSeries.coeff (ν k) α‖ ≤
          C ^ (ν k) * ((q : ℝ)⁻¹) ^ (ν k) := fun k ↦ by
      have hrpow_eq :
          (q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) =
            (q : ℝ)⁻¹ ^ (ν k) * (q : ℝ) ^ (-β * ((ν k).choose 2 : ℝ)) := by
        rw [sub_eq_add_neg, Real.rpow_add hq_pos, Real.rpow_neg hq_pos.le,
          Real.rpow_natCast, inv_pow, neg_mul]
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hbeta_le : (q : ℝ) ^ (-β * ((ν k).choose 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hq1
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (Nat.cast_nonneg _))
      have hr_nn : 0 ≤ (q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) :=
        Real.rpow_nonneg hq_pos.le _
      have ha_le : ‖PowerSeries.coeff (ν k) α‖ ≤ C ^ (ν k) := by
        rcases eq_or_ne (ν k) 0 with hk0 | hk0
        · simpa [hk0] using hα0
        · have hkN : ν k ≤ N := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ k)
          have hmem : ν k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0, hkN⟩
          have hle_sum : ‖PowerSeries.coeff (ν k) α‖ ≤ C := by
            have h1 := Finset.single_le_sum (f := fun m ↦ ‖PowerSeries.coeff m α‖)
              (fun _ _ ↦ norm_nonneg _) hmem
            dsimp only [C]; linarith
          exact hle_sum.trans (le_self_pow₀ hC1 hk0)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_nn, hrpow_eq]
      calc
        ((q : ℝ)⁻¹ ^ (ν k) * (q : ℝ) ^ (-β * ((ν k).choose 2 : ℝ))) *
            ‖PowerSeries.coeff (ν k) α‖
            ≤ ((q : ℝ)⁻¹ ^ (ν k) * 1) * C ^ (ν k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hbeta_le (by positivity)) ha_le
            (norm_nonneg _) (by positivity)
        _ = C ^ (ν k) * (q : ℝ)⁻¹ ^ (ν k) := by ring
    calc
      ∏ k : Fin q, ‖(((q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) : ℝ) : ℂ) *
          PowerSeries.coeff (ν k) α‖
          ≤ ∏ k : Fin q, C ^ (ν k) * ((q : ℝ)⁻¹) ^ (ν k) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ hfac k
      _ = (∏ k : Fin q, C ^ (ν k)) * ∏ k : Fin q, ((q : ℝ)⁻¹) ^ (ν k) :=
        Finset.prod_mul_distrib
      _ = C ^ (∑ k : Fin q, ν k) * ((q : ℝ)⁻¹) ^ (∑ k : Fin q, ν k) := by
        rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
      _ = C ^ N * ((q : ℝ)⁻¹) ^ N := by rw [hsum]
  calc
    ‖∑ ν ∈ compositions (Fin q) N, ∏ k : Fin q,
        (((q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) : ℝ) : ℂ) *
          PowerSeries.coeff (ν k) α‖
        ≤ ∑ ν ∈ compositions (Fin q) N,
          ‖∏ k : Fin q, (((q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) : ℝ) : ℂ) *
            PowerSeries.coeff (ν k) α‖ := norm_sum_le _ _
    _ ≤ ∑ _ν ∈ compositions (Fin q) N, C ^ N * ((q : ℝ)⁻¹) ^ N :=
      Finset.sum_le_sum hterm
    _ = ((compositions (Fin q) N).card : ℝ) * (C ^ N * ((q : ℝ)⁻¹) ^ N) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q : ℝ) ^ N * (C ^ N * ((q : ℝ)⁻¹) ^ N) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast card_compositions_le q N
    _ = C ^ N := by
      rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ hq_pos.ne', one_pow, mul_one]

private lemma summable_measureReal_singleton (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    Summable fun q : ℕ ↦ μ.real {q} := by
  have hU : ∑' q : ℕ, μ {q} = μ Set.univ := by
    rw [← measure_iUnion (fun a b hab ↦ by simp [Function.onFun, hab])
      (fun _ ↦ measurableSet_singleton _)]
    congr 1; ext x; simp
  exact ENNReal.summable_toReal (by rw [hU]; exact measure_ne_top μ _)

private lemma tsum_measureReal_singleton (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    ∑' q : ℕ, μ.real {q} = 1 := by
  have hU : ∑' q : ℕ, μ {q} = μ Set.univ := by
    rw [← measure_iUnion (fun a b hab ↦ by simp [Function.onFun, hab])
      (fun _ ↦ measurableSet_singleton _)]
    congr 1; ext x; simp
  simp only [Measure.real]
  rw [← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top μ _), hU, measure_univ, ENNReal.toReal_one]

/-- Coefficientwise unconditional convergence of `grandCanonicalOp` whenever
`‖PowerSeries.coeff 0 α‖ ≤ 1` and `0 ≤ β`. -/
theorem summable_grandCanonicalOp_coeff (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : 0 ≤ β) {α : PowerSeries ℂ} (hα0 : ‖PowerSeries.coeff 0 α‖ ≤ 1) (N : ℕ) :
    Summable fun q : ℕ ↦ (μ.real {q} : ℂ) * PowerSeries.coeff N (grandCanonicalTerm q β α) := by
  let C : ℝ := (1 + ∑ k ∈ Finset.Icc 1 N, ‖PowerSeries.coeff k α‖) ^ N
  have hC1 : 1 ≤ C := one_le_pow₀ (le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  refine ((summable_measureReal_singleton μ).mul_right C).of_norm_bounded fun q ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [grandCanonicalTerm_zero, PowerSeries.coeff_one]
    split_ifs
    · simpa using hC1
    · simpa using zero_le_one.trans hC1
  · exact norm_coeff_grandCanonicalTerm_le (Nat.pos_of_ne_zero hq0) hβ hα0 N

/-- Coefficientwise unconditional convergence of `grandCanonicalCondOp` whenever
`‖PowerSeries.coeff 0 α‖ ≤ 1` and `0 ≤ β`. -/
theorem summable_grandCanonicalCondOp_coeff (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : 0 ≤ β) {α : PowerSeries ℂ} (hα0 : ‖PowerSeries.coeff 0 α‖ ≤ 1) (N : ℕ) :
    Summable fun q : ℕ ↦
      if 1 < q then (μ.real {q} : ℂ) * PowerSeries.coeff N (grandCanonicalTerm q β α) else 0 := by
  refine (summable_grandCanonicalOp_coeff μ hβ hα0 N).norm.of_norm_bounded fun q ↦ ?_
  split_ifs
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

end GrandCanonicalOperators

/-! ### 3. Fixed-point equivalence and fixed-point verification for `meanZSeries` -/

section FixedPoints

private lemma sum_compositions_diag_eq {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N) (β : ℝ)
    {f : ℕ → ℂ} (hf0 : f 0 = 1) :
    ∑ ν ∈ (compositions (Fin q) N).filter (fun ν ↦ ∃ k : Fin q, ν k = N), ∏ k : Fin q,
        (((q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) : ℝ) : ℂ) * f (ν k) =
      (((q : ℝ) ^ (1 - (N : ℝ) - β * (N.choose 2 : ℝ)) : ℝ) : ℂ) * f N := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let sC : Fin q → (Fin q → ℕ) := fun k₀ k ↦ if k = k₀ then N else 0
  have hbij :
      (∑ ν ∈ (compositions (Fin q) N).filter (fun ν ↦ ∃ k : Fin q, ν k = N), ∏ k : Fin q,
          (((q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) : ℝ) : ℂ) * f (ν k)) =
        ∑ _k₀ : Fin q,
          (((q : ℝ) ^ (-(N : ℝ) - β * (N.choose 2 : ℝ)) : ℝ) : ℂ) * f N := by
    symm
    refine Finset.sum_bij (fun k₀ _ ↦ sC k₀)
      (fun k₀ _ ↦ by
        rw [Finset.mem_filter, mem_compositions]
        exact ⟨by simp [sC], ⟨k₀, by simp [sC]⟩⟩)
      (fun k₁ _ k₂ _ h ↦ by
        have hev := congrFun h k₁
        simp only [sC, ↓reduceIte] at hev
        by_contra hne
        simp [hne] at hev; omega)
      (fun ν hν ↦ ?_) (fun k₀ _ ↦ ?_)
    · obtain ⟨hsum, k₀, hk₀⟩ := by simpa [mem_compositions] using hν
      refine ⟨k₀, Finset.mem_univ k₀, funext fun k ↦ ?_⟩
      dsimp only [sC]; split_ifs with hkk₀
      · exact (hkk₀ ▸ hk₀).symm
      · have hle := Finset.add_sum_erase Finset.univ ν (Finset.mem_univ k₀)
        have hz : ∑ j ∈ Finset.univ.erase k₀, ν j = 0 := by omega
        exact (Finset.sum_eq_zero_iff.mp hz k
          (Finset.mem_erase.mpr ⟨hkk₀, Finset.mem_univ _⟩)).symm
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
        Finset.prod_eq_one fun k hk ↦ by simp [sC, (Finset.mem_erase.mp hk).1, hf0],
        mul_one]
      simp [sC]
  rw [hbij, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  congr 1
  conv_lhs => lhs; rw [← Real.rpow_one (q : ℝ)]
  rw [← Real.rpow_add hq_pos]
  congr 1; ring

/-- Constant term of `grandCanonicalOp μ β α` equals `1` whenever `coeff 0 α = 1`. -/
theorem grandCanonicalOp_coeff_zero (μ : Measure ℕ) [IsProbabilityMeasure μ] (β : ℝ)
    {α : PowerSeries ℂ} (hα0 : PowerSeries.coeff 0 α = 1) :
    PowerSeries.coeff 0 (grandCanonicalOp μ β α) = 1 := by
  have hterm : ∀ q : ℕ, PowerSeries.coeff 0 (grandCanonicalTerm q β α) = 1 := fun q ↦ by
    rw [grandCanonicalTerm_def, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_xiOp, coeff_seriesRescale, hα0]
    simp
  rw [coeff_grandCanonicalOp]
  simp_rw [hterm, mul_one]
  rw [← Complex.ofReal_tsum, tsum_measureReal_singleton, Complex.ofReal_one]

/-- Degree-`1` coefficient of `grandCanonicalOp μ β α` equals `coeff 1 α` whenever `μ {0} = 0`
and `coeff 0 α = 1`. -/
theorem grandCanonicalOp_coeff_one (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ {0} = 0)
    (β : ℝ) {α : PowerSeries ℂ} (hα0 : PowerSeries.coeff 0 α = 1) :
    PowerSeries.coeff 1 (grandCanonicalOp μ β α) = PowerSeries.coeff 1 α := by
  have hterm : ∀ q : ℕ,
      (μ.real {q} : ℂ) * PowerSeries.coeff 1 (grandCanonicalTerm q β α) =
        (μ.real {q} : ℂ) * PowerSeries.coeff 1 α := fun q ↦ by
    rcases eq_or_ne q 0 with rfl | hq0
    · simp [Measure.real, h0]
    · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
      rw [coeff_grandCanonicalTerm_of_pos hq1]
      have hfilt : compositions (Fin q) 1 =
          (compositions (Fin q) 1).filter (fun ν ↦ ∃ k : Fin q, ν k = 1) := by
        ext ν
        simp only [Finset.mem_filter, mem_compositions, iff_self_and]
        intro hsum
        by_contra hno
        push Not at hno
        have hz : ∀ k : Fin q, ν k = 0 := fun k ↦ by
          have hk_le : ν k ≤ 1 :=
            hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
          have hne := hno k
          omega
        have hsum0 : ∑ k : Fin q, ν k = 0 := Finset.sum_eq_zero fun k _ ↦ hz k
        omega
      rw [hfilt, sum_compositions_diag_eq hq1 le_rfl β (f := fun k ↦ PowerSeries.coeff k α) hα0]
      simp
  rw [coeff_grandCanonicalOp]
  simp_rw [hterm]
  rw [tsum_mul_right, ← Complex.ofReal_tsum, tsum_measureReal_singleton, Complex.ofReal_one,
    one_mul]

/-- Exact coefficient relation between `grandCanonicalOp` ($T_1$) and `grandCanonicalCondOp`
($T_2$): $[t^N] T_1(\alpha) = p_1 [t^N] \alpha + (1 - p_1) [t^N] T_2(\alpha)$. -/
theorem coeff_grandCanonicalOp_eq_add_cond (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) {β : ℝ} (hβ : 0 ≤ β)
    {α : PowerSeries ℂ} (hα0 : ‖PowerSeries.coeff 0 α‖ ≤ 1) (N : ℕ) :
    PowerSeries.coeff N (grandCanonicalOp μ β α) =
      (μ.real {1} : ℂ) * PowerSeries.coeff N α +
        ((1 - μ.real {1} : ℝ) : ℂ) * PowerSeries.coeff N (grandCanonicalCondOp μ β α) := by
  have hs := summable_grandCanonicalOp_coeff μ hβ hα0 N
  have hs_if := summable_grandCanonicalCondOp_coeff μ hβ hα0 N
  have h1_lt : μ.real {1} < 1 := by
    simpa [Measure.real] using ENNReal.toReal_strict_mono ENNReal.one_ne_top
      (lt_of_le_of_ne prob_le_one hp1)
  have h1_ne : (1 - μ.real {1} : ℝ) ≠ 0 := by linarith
  have hsplit :
      (∑' q : ℕ, (μ.real {q} : ℂ) * PowerSeries.coeff N (grandCanonicalTerm q β α)) =
        (μ.real {0} : ℂ) * PowerSeries.coeff N (grandCanonicalTerm 0 β α) +
          (μ.real {1} : ℂ) * PowerSeries.coeff N (grandCanonicalTerm 1 β α) +
          ∑' k : ℕ,
            (μ.real {k + 2} : ℂ) * PowerSeries.coeff N (grandCanonicalTerm (k + 2) β α) := by
    rw [hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add]
    simp [add_assoc, Nat.add_comm 1]
  have htail :
      (∑' q : ℕ, if 1 < q then (μ.real {q} : ℂ) * PowerSeries.coeff N (grandCanonicalTerm q β α)
        else 0) =
      ∑' k : ℕ,
        (μ.real {k + 2} : ℂ) * PowerSeries.coeff N (grandCanonicalTerm (k + 2) β α) := by
    rw [hs_if.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs_if).tsum_eq_zero_add]
    simp [add_assoc, Nat.add_comm 1]
  have h0r : (μ.real {0} : ℂ) = 0 := by simp [Measure.real, h0]
  rw [coeff_grandCanonicalOp, coeff_grandCanonicalCondOp, hsplit, h0r, zero_mul, zero_add,
    grandCanonicalTerm_one, ← htail, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ h1_ne,
    Complex.ofReal_one, one_mul]

/-- Fixed-point equivalence between $T_1$ and $T_2$ (`randomtree.tex:511`): under $p_0 = 0$,
$p_1 \ne 1$, $\beta \ge 0$, and $\|a_0\| \le 1$, `grandCanonicalOp μ β α = α` holds if and only
if `grandCanonicalCondOp μ β α = α`. -/
theorem fixedPoint_grandCanonicalOp_iff_condOp (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) {β : ℝ} (hβ : 0 ≤ β)
    {α : PowerSeries ℂ} (hα0 : ‖PowerSeries.coeff 0 α‖ ≤ 1) :
    grandCanonicalOp μ β α = α ↔ grandCanonicalCondOp μ β α = α := by
  have h1_lt : μ.real {1} < 1 := by
    simpa [Measure.real] using ENNReal.toReal_strict_mono ENNReal.one_ne_top
      (lt_of_le_of_ne prob_le_one hp1)
  have h1_ne : (1 - (μ.real {1} : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
    linarith
  rw [PowerSeries.ext_iff, PowerSeries.ext_iff]
  refine forall_congr' fun N ↦ ?_
  rw [coeff_grandCanonicalOp_eq_add_cond μ h0 hp1 hβ hα0 N, Complex.ofReal_sub, Complex.ofReal_one]
  constructor
  · intro h
    apply mul_left_cancel₀ h1_ne
    linear_combination h
  · intro h
    rw [h]; ring

/-- Fixed-point verification for `grandCanonicalOp` at `meanZSeries μ β` (`randomtree.tex:509`). -/
theorem isFixedPoint_grandCanonicalOp_meanZSeries (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) {β : ℝ} (hβ : 0 ≤ β) :
    grandCanonicalOp μ β (meanZSeries μ β) = meanZSeries μ β := by
  ext N
  rw [coeff_grandCanonicalOp, coeff_meanZSeries,
    meanCanonicalPartition_eq_tsum_compositions μ h0 hp1 N hβ]
  let g : ℕ → ℝ := fun q ↦
    μ.real {q} * ∑ ν ∈ compositions (Fin q) N, ∏ k : Fin q,
      (q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) * meanCanonicalPartition μ (ν k) β
  have hterm : ∀ q : ℕ,
      (μ.real {q} : ℂ) * PowerSeries.coeff N (grandCanonicalTerm q β (meanZSeries μ β)) =
        (g q : ℂ) := fun q ↦ by
    rcases eq_or_ne q 0 with rfl | hq0
    · simp [g, Measure.real, h0]
    · rw [coeff_grandCanonicalTerm_of_pos (Nat.pos_of_ne_zero hq0)]
      simp only [coeff_meanZSeries, g]
      push_cast
      rfl
  simp_rw [hterm]
  exact (Complex.ofReal_tsum g).symm

/-- Fixed-point verification for `grandCanonicalCondOp` at `meanZSeries μ β`
(`randomtree.tex:509`). -/
theorem isFixedPoint_grandCanonicalCondOp_meanZSeries (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) {β : ℝ} (hβ : 0 ≤ β) :
    grandCanonicalCondOp μ β (meanZSeries μ β) = meanZSeries μ β := by
  have hα0 : ‖PowerSeries.coeff 0 (meanZSeries μ β)‖ ≤ 1 := by
    rw [coeff_zero_meanZSeries μ h0 β, norm_one]
  exact (fixedPoint_grandCanonicalOp_iff_condOp μ h0 hp1 hβ hα0).mp
    (isFixedPoint_grandCanonicalOp_meanZSeries μ h0 hp1 hβ)

end FixedPoints

/-! ### 4. Fixed-point uniqueness Corollary (`randomtree.tex:508–514`) -/

section Uniqueness

/-- Uniqueness of the fixed point of `grandCanonicalOp` satisfying `coeff 0 α = 1` and
`coeff 1 α = 1`. -/
theorem unique_fixedPoint_grandCanonicalOp_of_coeff_one (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) {β : ℝ} (hβ : 0 ≤ β) {α : PowerSeries ℂ}
    (hα0 : PowerSeries.coeff 0 α = 1) (hα1 : PowerSeries.coeff 1 α = 1)
    (hfix : grandCanonicalOp μ β α = α) :
    α = meanZSeries μ β := by
  let Z := meanZSeries μ β
  have hZ0 : PowerSeries.coeff 0 Z = 1 := coeff_zero_meanZSeries μ h0 β
  have hZ_fix : grandCanonicalOp μ β Z = Z := isFixedPoint_grandCanonicalOp_meanZSeries μ h0 hp1 hβ
  have hα0_norm : ‖PowerSeries.coeff 0 α‖ ≤ 1 := by rw [hα0, norm_one]
  have hZ0_norm : ‖PowerSeries.coeff 0 Z‖ ≤ 1 := by rw [hZ0, norm_one]
  ext N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases N with _ | _ | N
    · rw [hα0, hZ0]
    · rw [hα1, coeff_one_meanZSeries μ h0 β]
    · have hN2 : 2 ≤ N + 2 := by omega
      have hsub_lhs : PowerSeries.coeff (N + 2) α - PowerSeries.coeff (N + 2) Z =
          ∑' q : ℕ, ((μ.real {q} : ℂ) * PowerSeries.coeff (N + 2) (grandCanonicalTerm q β α) -
            (μ.real {q} : ℂ) * PowerSeries.coeff (N + 2) (grandCanonicalTerm q β Z)) := by
        conv_lhs => rw [← hfix, ← hZ_fix, coeff_grandCanonicalOp, coeff_grandCanonicalOp]
        exact ((summable_grandCanonicalOp_coeff μ hβ hα0_norm (N + 2)).tsum_sub
          (summable_grandCanonicalOp_coeff μ hβ hZ0_norm (N + 2))).symm
      let e : ℝ := 1 - ((N + 2 : ℕ) : ℝ) - β * ((N + 2).choose 2 : ℝ)
      have hterm_diff : ∀ q : ℕ,
          (μ.real {q} : ℂ) * PowerSeries.coeff (N + 2) (grandCanonicalTerm q β α) -
            (μ.real {q} : ℂ) * PowerSeries.coeff (N + 2) (grandCanonicalTerm q β Z) =
          (μ.real {q} : ℂ) * ((q : ℝ) ^ e : ℝ) *
            (PowerSeries.coeff (N + 2) α - PowerSeries.coeff (N + 2) Z) := fun q ↦ by
        rcases eq_or_ne q 0 with rfl | hq0
        · simp [Measure.real, h0]
        · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
          rw [coeff_grandCanonicalTerm_of_pos hq1, coeff_grandCanonicalTerm_of_pos hq1]
          let p : (Fin q → ℕ) → Prop := fun ν ↦ ∃ k : Fin q, ν k = N + 2
          have hnotp : (compositions (Fin q) (N + 2)).filter (fun ν ↦ ¬ p ν) =
              (compositions (Fin q) (N + 2)).filter (fun ν ↦ ∀ k : Fin q, ν k ≠ N + 2) := by
            ext ν; simp [p]
          have hsplit_eq : ∀ γ : PowerSeries ℂ, PowerSeries.coeff 0 γ = 1 →
              (∑ ν ∈ compositions (Fin q) (N + 2), ∏ k : Fin q,
                (((q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) : ℝ) : ℂ) *
                  PowerSeries.coeff (ν k) γ) =
              (((q : ℝ) ^ e : ℝ) : ℂ) * PowerSeries.coeff (N + 2) γ +
                ∑ ν ∈ (compositions (Fin q) (N + 2)).filter (fun ν ↦ ∀ k : Fin q, ν k ≠ N + 2),
                  ∏ k : Fin q,
                    (((q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) : ℝ) : ℂ) *
                      PowerSeries.coeff (ν k) γ := fun γ hγ0 ↦ by
            rw [← Finset.sum_filter_add_sum_filter_not (compositions (Fin q) (N + 2)) p, hnotp,
              sum_compositions_diag_eq hq1 (by omega : 1 ≤ N + 2) β
                (f := fun k ↦ PowerSeries.coeff k γ) hγ0]
          have hrest_eq :
              (∑ ν ∈ (compositions (Fin q) (N + 2)).filter (fun ν ↦ ∀ k : Fin q, ν k ≠ N + 2),
                ∏ k : Fin q,
                  (((q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) : ℝ) : ℂ) *
                    PowerSeries.coeff (ν k) α) =
              ∑ ν ∈ (compositions (Fin q) (N + 2)).filter (fun ν ↦ ∀ k : Fin q, ν k ≠ N + 2),
                ∏ k : Fin q,
                  (((q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) : ℝ) : ℂ) *
                    PowerSeries.coeff (ν k) Z := by
            refine Finset.sum_congr rfl fun ν hν ↦ Finset.prod_congr rfl fun k _ ↦ ?_
            have hm := Finset.mem_filter.mp hν
            have hlt : ν k < N + 2 := lt_of_le_of_ne ((mem_compositions.mp hm.1) ▸
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)) (hm.2 k)
            rw [ih (ν k) hlt]
          rw [hsplit_eq α hα0, hsplit_eq Z hZ0, hrest_eq]
          ring
      simp_rw [hterm_diff, tsum_mul_right] at hsub_lhs
      have htsum_eq :
          (∑' q : ℕ, (μ.real {q} : ℂ) * ((q : ℝ) ^ e : ℝ)) =
            ((∑' q : ℕ, μ.real {q} * (q : ℝ) ^ e : ℝ) : ℂ) := by
        simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_tsum]
      rw [htsum_eq] at hsub_lhs
      have hfactor :
          (1 - ((∑' q : ℕ, μ.real {q} * (q : ℝ) ^ e : ℝ) : ℂ)) *
            (PowerSeries.coeff (N + 2) α - PowerSeries.coeff (N + 2) Z) = 0 := by
        calc
          (1 - ((∑' q : ℕ, μ.real {q} * (q : ℝ) ^ e : ℝ) : ℂ)) *
              (PowerSeries.coeff (N + 2) α - PowerSeries.coeff (N + 2) Z)
              = (PowerSeries.coeff (N + 2) α - PowerSeries.coeff (N + 2) Z) -
                ((∑' q : ℕ, μ.real {q} * (q : ℝ) ^ e : ℝ) : ℂ) *
                  (PowerSeries.coeff (N + 2) α - PowerSeries.coeff (N + 2) Z) := by ring
          _ = 0 := sub_eq_zero.mpr hsub_lhs
      have hden_ne : (1 - ((∑' q : ℕ, μ.real {q} * (q : ℝ) ^ e : ℝ) : ℂ)) ≠ 0 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
        exact one_sub_expected_pow_ne_zero μ h0 hp1 hN2 hβ
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left hden_ne)

/-- **Fixed-point uniqueness Corollary (`randomtree.tex:508–514`, $T_1$ form)**:
$\overline Z(\beta, t)$ is the unique fixed point of `grandCanonicalOp μ β` in $\mathbb{C}[[t]]$
satisfying $\alpha(0) = \alpha'(0) = 1$. -/
theorem unique_fixedPoint_grandCanonicalOp (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) {β : ℝ} (hβ : 0 ≤ β) {α : PowerSeries ℂ}
    (hα0 : PowerSeries.coeff 0 α = 1)
    (hα1 : PowerSeries.coeff 0 (PowerSeries.derivative α) = 1)
    (hfix : grandCanonicalOp μ β α = α) :
    α = meanZSeries μ β := by
  have hc1 : PowerSeries.coeff 1 α = 1 := by
    simpa [PowerSeries.coeff_derivative] using hα1
  exact unique_fixedPoint_grandCanonicalOp_of_coeff_one μ h0 hp1 hβ hα0 hc1 hfix

/-- Uniqueness of the fixed point of `grandCanonicalCondOp` satisfying `coeff 0 α = 1` and
`coeff 1 α = 1`. -/
theorem unique_fixedPoint_grandCanonicalCondOp_of_coeff_one (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) {β : ℝ} (hβ : 0 ≤ β) {α : PowerSeries ℂ}
    (hα0 : PowerSeries.coeff 0 α = 1) (hα1 : PowerSeries.coeff 1 α = 1)
    (hfix : grandCanonicalCondOp μ β α = α) :
    α = meanZSeries μ β := by
  have hα0_norm : ‖PowerSeries.coeff 0 α‖ ≤ 1 := by rw [hα0, norm_one]
  exact unique_fixedPoint_grandCanonicalOp_of_coeff_one μ h0 hp1 hβ hα0 hα1
    ((fixedPoint_grandCanonicalOp_iff_condOp μ h0 hp1 hβ hα0_norm).mpr hfix)

/-- **Fixed-point uniqueness Corollary (`randomtree.tex:508–514`, $T_2$ form)**:
$\overline Z(\beta, t)$ is the unique fixed point of `grandCanonicalCondOp μ β` in $\mathbb{C}[[t]]$
satisfying $\alpha(0) = \alpha'(0) = 1$. -/
theorem unique_fixedPoint_grandCanonicalCondOp (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) {β : ℝ} (hβ : 0 ≤ β) {α : PowerSeries ℂ}
    (hα0 : PowerSeries.coeff 0 α = 1)
    (hα1 : PowerSeries.coeff 0 (PowerSeries.derivative α) = 1)
    (hfix : grandCanonicalCondOp μ β α = α) :
    α = meanZSeries μ β := by
  have hc1 : PowerSeries.coeff 1 α = 1 := by
    simpa [PowerSeries.coeff_derivative] using hα1
  exact unique_fixedPoint_grandCanonicalCondOp_of_coeff_one μ h0 hp1 hβ hα0 hc1 hfix

end Uniqueness

/-! ### 5. Off-fixed-point discrepancy witness (`randomtree.tex:511`) -/

section ErratumWitness

private lemma coeff_two_grandCanonicalTerm_one_add_X (q : ℕ) (β : ℝ) :
    PowerSeries.coeff 2 (grandCanonicalTerm q β (1 + PowerSeries.X)) =
      (((q : ℝ)⁻¹ ^ 2 * (q.choose 2 : ℝ) : ℝ) : ℂ) := by
  let c : ℂ := ((q : ℝ)⁻¹ : ℂ)
  have hbase : xiOp (((q : ℝ) ^ (-β) : ℝ) : ℂ)
      (seriesRescale c (1 + PowerSeries.X)) = 1 + PowerSeries.C c * PowerSeries.X := by
    ext n
    rcases n with _ | _ | n <;> simp [c, PowerSeries.coeff_X]
  rw [grandCanonicalTerm_def]
  change PowerSeries.coeff 2 ((xiOp (((q : ℝ) ^ (-β) : ℝ) : ℂ)
    (seriesRescale c (1 + PowerSeries.X))) ^ q) = _
  rw [hbase, add_comm 1, add_pow]
  simp only [one_pow, mul_one, map_sum]
  have hterm : ∀ m ∈ Finset.range (q + 1),
      PowerSeries.coeff 2
          ((PowerSeries.C c * PowerSeries.X) ^ m * (q.choose m : PowerSeries ℂ)) =
        if m = 2 then c ^ 2 * (q.choose 2 : ℂ) else 0 := fun m _ ↦ by
    rw [mul_pow, ← map_pow,
      show (q.choose m : PowerSeries ℂ) = PowerSeries.C (q.choose m : ℂ) from rfl,
      mul_right_comm, ← map_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    rcases eq_or_ne m 2 with rfl | hm2
    · simp
    · simp [hm2, hm2.symm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with h2
  · simp [c]
  · have hq_le : q ≤ 1 := by simp only [Finset.mem_range, not_lt] at h2; omega
    have hc0 : q.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hc0]

/-- **Erratum (`randomtree.tex:511`)**: whenever $p_0 = 0$, $p_1 \ne 1$, $p_1 \ne 0$, and
$\beta \ge 0$, evaluating $T_1$ (`grandCanonicalOp`) and $T_2$ (`grandCanonicalCondOp`) at
$\alpha(t) = 1 + t$ (which satisfies $\alpha(0) = \alpha'(0) = 1$) gives distinct degree-$2$
coefficients and hence `grandCanonicalOp μ β (1 + X) ≠ grandCanonicalCondOp μ β (1 + X)`. -/
theorem erratum_grandCanonicalOp_ne_condOp (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) (hp1_ne0 : μ {1} ≠ 0) {β : ℝ} (hβ : 0 ≤ β) :
    let α : PowerSeries ℂ := 1 + PowerSeries.X
    PowerSeries.coeff 0 α = 1 ∧
      PowerSeries.coeff 0 (PowerSeries.derivative α) = 1 ∧
      PowerSeries.coeff 2 (grandCanonicalOp μ β α) ≠
        PowerSeries.coeff 2 (grandCanonicalCondOp μ β α) ∧
      grandCanonicalOp μ β α ≠ grandCanonicalCondOp μ β α := by
  intro α
  have hα0 : PowerSeries.coeff 0 α = 1 := by simp [α]
  have hα0' : PowerSeries.coeff 0 (PowerSeries.derivative α) = 1 := by simp [α]
  have hα0_norm : ‖PowerSeries.coeff 0 α‖ ≤ 1 := by rw [hα0, norm_one]
  have hα2 : PowerSeries.coeff 2 α = 0 := by simp [α, PowerSeries.coeff_X]
  refine ⟨hα0, hα0', ?_⟩
  have h1_lt : μ.real {1} < 1 := by
    simpa [Measure.real] using ENNReal.toReal_strict_mono ENNReal.one_ne_top
      (lt_of_le_of_ne prob_le_one hp1)
  have hp1_pos : 0 < μ.real {1} :=
    ENNReal.toReal_pos hp1_ne0 (measure_ne_top μ {1})
  have hgt_sum_pos : 0 < ∑' q : ℕ, if 1 < q then μ.real {q} else 0 := by
    let a : ℕ → ℝ := fun q ↦ μ.real {q}
    have hs := summable_measureReal_singleton μ
    have hs_if : Summable fun q : ℕ ↦ if 1 < q then a q else 0 :=
      hs.of_nonneg_of_le (fun q ↦ by split_ifs <;> positivity) fun q ↦ by
        split_ifs
        · exact le_rfl
        · exact measureReal_nonneg
    have hsp : ∑' q : ℕ, a q = a 0 + a 1 + ∑' k : ℕ, a (k + 2) := by
      dsimp only [a]
      rw [hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add]
      simp [add_assoc, Nat.add_comm 1]
    have hgt : (∑' q : ℕ, if 1 < q then a q else 0) = ∑' k : ℕ, a (k + 2) := by
      rw [hs_if.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs_if).tsum_eq_zero_add]
      simp [add_assoc, Nat.add_comm 1]
    have ha0 : a 0 = 0 := by simp [a, Measure.real, h0]
    have ht1 : ∑' q : ℕ, a q = 1 := tsum_measureReal_singleton μ
    rw [hgt]; linarith
  have hex_q : ∃ q₀ : ℕ, 1 < q₀ ∧ 0 < μ.real {q₀} := by
    by_contra hno
    push Not at hno
    have hzero : (fun q : ℕ ↦ if 1 < q then μ.real {q} else 0) = fun _ ↦ 0 := by
      ext q
      split_ifs with hq
      · exact le_antisymm (hno q hq) measureReal_nonneg
      · rfl
    rw [hzero, tsum_zero] at hgt_sum_pos
    exact lt_irrefl 0 hgt_sum_pos
  obtain ⟨q₀, hq₀_gt1, hq₀_pos⟩ := hex_q
  let f : ℕ → ℝ := fun q ↦ if 1 < q then μ.real {q} * ((q : ℝ)⁻¹ ^ 2 * (q.choose 2 : ℝ)) else 0
  have hf_nn : ∀ q : ℕ, 0 ≤ f q := fun q ↦ by
    dsimp only [f]
    split_ifs
    · exact mul_nonneg measureReal_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
    · exact le_rfl
  have hs_C := summable_grandCanonicalCondOp_coeff μ hβ hα0_norm 2
  have hf_C : ∀ q : ℕ,
      (if 1 < q then (μ.real {q} : ℂ) * PowerSeries.coeff 2 (grandCanonicalTerm q β α) else 0) =
        (f q : ℂ) := fun q ↦ by
    dsimp only [f, α]
    split_ifs <;> simp [coeff_two_grandCanonicalTerm_one_add_X]
  have hs_f : Summable f := by
    simp_rw [hf_C] at hs_C
    simpa [Function.comp_def] using Complex.reCLM.summable hs_C
  have hfq₀_pos : 0 < f q₀ := by
    have hq₀_pos_R : (0 : ℝ) < (q₀ : ℝ) := by positivity
    have hchoose : (0 : ℝ) < (q₀.choose 2 : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : 2 ≤ q₀)
    simp only [f, hq₀_gt1, ↓reduceIte]
    exact mul_pos hq₀_pos (mul_pos (pow_pos (inv_pos.mpr hq₀_pos_R) 2) hchoose)
  have hf_tsum_pos : 0 < ∑' q : ℕ, f q :=
    hfq₀_pos.trans_le (hs_f.le_tsum q₀ fun q _ ↦ hf_nn q)
  have hcond_ne : PowerSeries.coeff 2 (grandCanonicalCondOp μ β α) ≠ 0 := by
    rw [coeff_grandCanonicalCondOp]
    simp_rw [hf_C, ← Complex.ofReal_tsum, ← Complex.ofReal_mul, Complex.ofReal_ne_zero]
    exact mul_ne_zero (inv_ne_zero (by linarith)) hf_tsum_pos.ne'
  have hcoeff_ne :
      PowerSeries.coeff 2 (grandCanonicalOp μ β α) ≠
        PowerSeries.coeff 2 (grandCanonicalCondOp μ β α) := by
    rw [coeff_grandCanonicalOp_eq_add_cond μ h0 hp1 hβ hα0_norm 2, hα2, mul_zero, zero_add]
    intro heq
    have h1eq : ((1 - μ.real {1} : ℝ) : ℂ) = 1 :=
      mul_right_cancel₀ hcond_ne (heq.trans (one_mul _).symm)
    have h1eq_R : 1 - μ.real {1} = 1 := Complex.ofReal_injective h1eq
    linarith
  exact ⟨hcoeff_ne, fun h ↦ hcoeff_ne (congrArg (PowerSeries.coeff 2) h)⟩

end ErratumWitness

end Papers.arxiv_2407_06433
