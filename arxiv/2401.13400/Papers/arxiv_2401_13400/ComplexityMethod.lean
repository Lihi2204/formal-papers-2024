module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asier Estevan, Juan-José Minãna, Oscar
   Valero, "On fixed point theory in partially ordered sets and an application to asymptotic
   complexity of algorithms", arXiv:2401.13400 (v1), https://arxiv.org/abs/2401.13400, DOI:
   https://doi.org/10.1007/s13398-019-00691-8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13400.QuasiMetricFixedPoint
public import PaperLib.Topology.MetricSpace.QuasiMetric.ComplexitySpace

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Complexity-Space Fixed-Point Method and Continuity Bridges (Section 3)

Formalization of the complexity-space preliminaries, topological-to-order continuity bridges,
left Smyth completeness sequence convergence result, and general orbital fixed-point method for
asymptotic complexity analysis (Proposition 3.3, Theorem 3.5, Corollary 3.6, Lemma 3.7,
Proposition 3.8, Corollary 3.9, and Proposition 3.10) from Section 3 of Estevan,
Miñana, and Valero, *"On fixed point theory in partially ordered sets and an application to
asymptotic complexity of algorithms"*, `arXiv:2401.13400v1`, under standard Lean axioms.

## Main declarations

- **Specialization order and asymptotic complexity classes**:
  `Papers.arxiv_2401_13400.mem_isBigO_of_le`,
  `Papers.arxiv_2401_13400.mem_isBigO_of_dist_eq_zero`,
  `Papers.arxiv_2401_13400.mem_isBigOmega_of_le`,
  `Papers.arxiv_2401_13400.mem_isBigOmega_of_dist_eq_zero`.
- **Complexity-space summability definition analysis**:
  `Papers.arxiv_2401_13400.erratum_literalComplexity_two_pow_not_summable`,
  `Papers.arxiv_2401_13400.erratum_literalComplexity_dcSubspace_empty`,
  `Papers.arxiv_2401_13400.erratum_literalComplexity_dist_unbounded`.
- **Left Smyth completeness sequence convergence**:
  `Papers.arxiv_2401_13400.prop_useful`.
- **General orbital fixed-point method for asymptotic complexity**:
  `Papers.arxiv_2401_13400.compTech`,
  `Papers.arxiv_2401_13400.compTech2`.
- **Continuity and quasi-contraction bridges**:
  `Papers.arxiv_2401_13400.lemma_upper`,
  `Papers.arxiv_2401_13400.prop_cont`,
  `Papers.arxiv_2401_13400.cor_cont3`,
  `Papers.arxiv_2401_13400.prop_cont2_mono_cont`,
  `Papers.arxiv_2401_13400.prop_cont2_prefixed_le`,
  `Papers.arxiv_2401_13400.prop_cont2`.

## Source correspondence

- `main.tex` (Section 3, lines 682–923):
  - Complexity space $(\mathcal{C}, d_{\mathcal{C}})$ and $\mathcal{O}(g), \Omega(g)$
    (lines 684–700): `mem_isBigO_of_le`, `mem_isBigO_of_dist_eq_zero`, `mem_isBigOmega_of_le`,
    `mem_isBigOmega_of_dist_eq_zero`, `erratum_literalComplexity_two_pow_not_summable`,
    `erratum_literalComplexity_dcSubspace_empty`, `erratum_literalComplexity_dist_unbounded`.
  - Proposition 3.3 (line 841): `prop_useful`.
  - Theorem 3.5 (lines 866–871): `compTech`.
  - Corollary 3.6 (lines 878–883): `compTech2`.
  - Lemma 3.7 (line 891): `lemma_upper`.
  - Proposition 3.8 (line 896): `prop_cont`.
  - Corollary 3.9 (line 905): `cor_cont3`.
  - Proposition 3.10 (lines 911–917): `prop_cont2_mono_cont`, `prop_cont2_prefixed_le`,
    `prop_cont2`.

## Implementation notes

`Metric.ComplexitySpace` is defined via Schellekens' reciprocal summability condition
$\sum_{n=1}^\infty 2^{-n} f(n)^{-1} < \infty$, which ensures membership of $f_B(n) = 2^n$,
nonemptiness of the divide-and-conquer subspaces $\mathcal{C}_{b, c}$, and finiteness of
$d_{\mathcal{C}}$. See `README.md` (`## Formalization Notes`) for details on the literal
summability condition printed in `arXiv:2401.13400v1`.
-/

@[expose] public section

open Filter Function Set PaperLib
open scoped ENNReal Topology

namespace Papers.arxiv_2401_13400

/-! ### Specialization Order, Asymptotic Bounds, and Summability Discrepancy -/

section ComplexityPreliminaries

/-- Pointwise dominance $f \le g$ in `Metric.ComplexitySpace` implies $f \in \mathcal{O}(g)$. -/
theorem mem_isBigO_of_le {f g : Metric.ComplexitySpace} (h : f ≤ g) :
    Metric.ComplexitySpace.IsBigO f g :=
  Metric.ComplexitySpace.IsBigO.of_le h

/-- Vanishing complexity distance $d_{\mathcal{C}}(f, g) = 0$ implies $f \in \mathcal{O}(g)$. -/
theorem mem_isBigO_of_dist_eq_zero {f g : Metric.ComplexitySpace}
    (h : Metric.ComplexitySpace.dist f g = 0) :
    Metric.ComplexitySpace.IsBigO f g :=
  Metric.ComplexitySpace.IsBigO.of_le (Metric.ComplexitySpace.le_iff_dist_eq_zero.mpr h)

/-- Reverse pointwise dominance $g \le f$ in `Metric.ComplexitySpace` implies
$f \in \Omega(g)$. -/
theorem mem_isBigOmega_of_le {f g : Metric.ComplexitySpace} (h : g ≤ f) :
    Metric.ComplexitySpace.IsBigOmega f g :=
  Metric.ComplexitySpace.IsBigOmega.of_le h

/-- Vanishing complexity distance $d_{\mathcal{C}}(g, f) = 0$ implies $f \in \Omega(g)$. -/
theorem mem_isBigOmega_of_dist_eq_zero {f g : Metric.ComplexitySpace}
    (h : Metric.ComplexitySpace.dist g f = 0) :
    Metric.ComplexitySpace.IsBigOmega f g :=
  Metric.ComplexitySpace.IsBigOmega.of_le (Metric.ComplexitySpace.le_iff_dist_eq_zero.mpr h)

/-- Erratum counterexample (line 692): for $f_B(n) = 2^n$, the literal series
$\sum_{n=1}^\infty 2^{-n} f_B(n)$ has constant term $1$ and therefore diverges. -/
theorem erratum_literalComplexity_two_pow_not_summable :
    ¬ Summable (fun n : ℕ+ ↦ (2 : ℝ)⁻¹ ^ (n : ℕ) * (2 : ℝ) ^ (n : ℕ)) := by
  have hconst :
      (fun n : ℕ+ ↦ (2 : ℝ)⁻¹ ^ (n : ℕ) * (2 : ℝ) ^ (n : ℕ)) = fun _ ↦ (1 : ℝ) := by
    ext n
    rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
  rw [hconst]
  intro h
  have hone : (1 : ℝ) = 0 := tendsto_const_nhds_iff.mp h.tendsto_cofinite_zero
  norm_num at hone

private lemma succ_ne_pow_of_one_lt {b : ℕ+} (hb : 1 < b) (k : ℕ+) :
    (b : ℕ) + 1 ≠ (b : ℕ) ^ (k : ℕ) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt k.pos) with hk1 | hk2
  · rw [← hk1, pow_one]
    omega
  · have hk_ge : 2 ≤ (k : ℕ) := hk2
    have hb_ge : 2 ≤ (b : ℕ) := hb
    have hpow : (b : ℕ) ^ 2 ≤ (b : ℕ) ^ (k : ℕ) :=
      Nat.pow_le_pow_right b.pos hk_ge
    nlinarith

/-- Erratum counterexample (line 712): under the literal summability condition
$\sum_{n=1}^\infty 2^{-n} f(n) < \infty$ without reciprocal, any function assigning $\infty$
outside $\{b^k \mid k \ge 1\}$ ($b > 1$) fails summability, making the literal divide-and-conquer
subspace empty. -/
theorem erratum_literalComplexity_dcSubspace_empty {b : ℕ+} (hb : 1 < b)
    (f : ℕ+ → ℝ≥0∞)
    (hoff : ∀ n : ℕ+, 1 < n → (¬ ∃ k : ℕ+, n = b ^ (k : ℕ)) → f n = ⊤) :
    (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * f n) = ⊤ := by
  let n₀ : ℕ+ := ⟨(b : ℕ) + 1, Nat.succ_pos _⟩
  have hn₀_gt : 1 < n₀ := Nat.lt_succ_of_lt hb
  have hn₀_not_pow : ¬ ∃ k : ℕ+, n₀ = b ^ (k : ℕ) := by
    rintro ⟨k, hk⟩
    exact succ_ne_pow_of_one_lt hb k (congrArg PNat.val hk)
  have hfn₀ : f n₀ = ⊤ := hoff n₀ hn₀_gt hn₀_not_pow
  have hpow : (2 : ℝ≥0∞)⁻¹ ^ (n₀ : ℕ) ≠ 0 :=
    pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by simp))
  have hterm : (2 : ℝ≥0∞)⁻¹ ^ (n₀ : ℕ) * f n₀ = ⊤ := by
    rw [hfn₀, ENNReal.mul_top hpow]
  exact top_le_iff.mp (hterm ▸ le_tsum (fun n : ℕ+ ↦ (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * f n) n₀)

/-- Erratum counterexample (lines 686–687): under the literal condition
$\sum_{n=1}^\infty 2^{-n} f(n) < \infty$, the functions $f(n) = 1$ and $g(n) = 2^{-n}$ both
converge, yet the complexity quasi-metric series $\sum_{n=1}^\infty 2^{-n} \max(g(n)^{-1} -
f(n)^{-1}, 0)$ diverges. -/
theorem erratum_literalComplexity_dist_unbounded :
    Summable (fun n : ℕ+ ↦ (2 : ℝ)⁻¹ ^ (n : ℕ) * (1 : ℝ)) ∧
      Summable (fun n : ℕ+ ↦ (2 : ℝ)⁻¹ ^ (n : ℕ) * (2 : ℝ)⁻¹ ^ (n : ℕ)) ∧
      ¬ Summable (fun n : ℕ+ ↦
        (2 : ℝ)⁻¹ ^ (n : ℕ) * max (((2 : ℝ)⁻¹ ^ (n : ℕ))⁻¹ - (1 : ℝ)⁻¹) 0) := by
  have hgeom2 : Summable (fun n : ℕ+ ↦ (2 : ℝ)⁻¹ ^ (n : ℕ)) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective PNat.coe_injective
  refine ⟨?_, ?_, ?_⟩
  · simpa only [mul_one] using hgeom2
  · have heq : (fun n : ℕ+ ↦ (2 : ℝ)⁻¹ ^ (n : ℕ) * (2 : ℝ)⁻¹ ^ (n : ℕ)) =
        fun n : ℕ+ ↦ ((4 : ℝ)⁻¹) ^ (n : ℕ) := by
      ext n
      rw [← mul_pow]
      norm_num
    rw [heq]
    exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective
      PNat.coe_injective
  · intro hsum
    have hadd := hsum.add hgeom2
    have hconst :
        (fun n : ℕ+ ↦
          (2 : ℝ)⁻¹ ^ (n : ℕ) * max (((2 : ℝ)⁻¹ ^ (n : ℕ))⁻¹ - (1 : ℝ)⁻¹) 0 +
            (2 : ℝ)⁻¹ ^ (n : ℕ)) = fun _ ↦ (1 : ℝ) := by
      ext n
      have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (n : ℕ) := by
        have h : 1 ≤ 2 ^ (n : ℕ) := Nat.one_le_two_pow
        exact_mod_cast h
      have hsub : 0 ≤ ((2 : ℝ)⁻¹ ^ (n : ℕ))⁻¹ - (1 : ℝ)⁻¹ := by
        rw [inv_pow, inv_inv, inv_one]
        linarith
      rw [max_eq_left hsub, inv_pow, inv_inv, inv_one]
      have h2ne : (2 : ℝ) ^ (n : ℕ) ≠ 0 := by positivity
      field_simp [h2ne]
      ring
    rw [hconst] at hadd
    have hone : (1 : ℝ) = 0 := tendsto_const_nhds_iff.mp hadd.tendsto_cofinite_zero
    norm_num at hone

end ComplexityPreliminaries

/-! ### Smyth Completeness Sequence Convergence and Fixed-Point Complexity Method -/

section ComplexityMethod

/-- In a left Smyth complete subset `R ⊆ Metric.ComplexitySpace`, if `Φ : R → R` is monotone and
`g ≤ Φ g`, then `(Φ^[n] g)` converges in `τ(d_C^s)` to an element `f ∈ R` that is an upper bound
of `{Φ^[n] g | n : ℕ}` in `(R, ≤)`. -/
theorem prop_useful {R : Set Metric.ComplexitySpace}
    (hR : Metric.IsLeftSmythComplete (Metric.restrictQuasiMetric Metric.ComplexitySpace.dist R))
    {Φ : R → R} (hΦ : Monotone Φ) {g : R} (hg : g ≤ Φ g) :
    ∃ f : R,
      Filter.Tendsto (fun n : ℕ ↦ Φ^[n] g) Filter.atTop
        (@nhds R (Metric.weakMetricTopology
          (Metric.symmetrizeDist (Metric.restrictQuasiMetric Metric.ComplexitySpace.dist R))) f) ∧
      f ∈ upperBounds (Set.range fun n : ℕ ↦ Φ^[n] g) := by
  let dR := Metric.restrictQuasiMetric Metric.ComplexitySpace.dist R
  have hmono : Monotone fun n : ℕ ↦ Φ^[n] g := hΦ.monotone_iterate_of_le_map hg
  have hmono_fwd : Monotone fun n : ℕ ↦ Metric.toForwardZeroDist dR (Φ^[n] g) := by
    intro m n hmn
    exact (Metric.ComplexitySpace.forwardZeroDistRestrictOrderIso R).symm.monotone (hmono hmn)
  have hcauchy : Metric.IsLeftKCauchy dR (fun n : ℕ ↦ Φ^[n] g) :=
    Metric.isLeftKCauchy_of_monotone_forwardZeroDist hmono_fwd
  obtain ⟨f, hf⟩ := hR.exists_tendsto_of_isLeftKCauchy (fun n : ℕ ↦ Φ^[n] g) hcauchy
  have hlub_fwd :
      IsLUB (Set.range fun n : ℕ ↦ Metric.toForwardZeroDist dR (Φ^[n] g))
        (Metric.toForwardZeroDist dR f) :=
    Metric.isLUB_of_tendsto_symmetrizeDist_of_monotone hmono_fwd hf
  refine ⟨f, hf, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (Metric.ComplexitySpace.forwardZeroDistRestrictOrderIso R).symm.le_iff_le.mp
    (hlub_fwd.1 ⟨n, rfl⟩)

/-- General fixed-point method for asymptotic complexity analysis on a sequentially chain-complete
subset `R ⊆ Metric.ComplexitySpace`: if `Φ : R → R` is monotone, `g ≤ Φ g` with `Φ` orbitally
order continuous at `g`, and `g ≤ f` with `Φ f ≤ f`, then `Φ` has a fixed point `fStar ∈ R`
satisfying `fStar ∈ Ω(g) ∩ O(f)`. -/
theorem compTech {R : Set Metric.ComplexitySpace} (hR : Order.IsSeqChainComplete R)
    {Φ : R → R} (hΦ : Monotone Φ) {f g : R}
    (hgΦ : g ≤ Φ g) (horb : IsOrbitallyOrderContinuousAt Φ g)
    (hgf : g ≤ f) (hΦf : Φ f ≤ f) :
    ∃ fStar ∈ Function.fixedPoints Φ,
      Metric.ComplexitySpace.IsBigOmega
          (fStar : Metric.ComplexitySpace) (g : Metric.ComplexitySpace) ∧
        Metric.ComplexitySpace.IsBigO
          (fStar : Metric.ComplexitySpace) (f : Metric.ComplexitySpace) := by
  let _ : Order.IsSeqChainComplete R := hR
  obtain ⟨fStar, hfStar, _, hici, hpref, _⟩ := monotdcpo_witness hΦ hgΦ horb
  have hgfStar : (g : Metric.ComplexitySpace) ≤ (fStar : Metric.ComplexitySpace) :=
    Subtype.coe_le_coe.mpr (Set.mem_Ici.mp hici)
  have hfStarf : (fStar : Metric.ComplexitySpace) ≤ (f : Metric.ComplexitySpace) :=
    Subtype.coe_le_coe.mpr (Set.mem_Iic.mp (hpref f hgf hΦf))
  exact ⟨fStar, hfStar,
    Metric.ComplexitySpace.IsBigOmega.of_le hgfStar,
    Metric.ComplexitySpace.IsBigO.of_le hfStarf⟩

/-- Closed-subspace specialization of `compTech`: when `R ⊆ Metric.ComplexitySpace` is closed in
the symmetrized topology `τ(d_C^s)`, `(R, ≤)` is sequentially chain-complete, so any monotone
`Φ : R → R` with `g ≤ Φ g` (orbitally order continuous at `g`) and `g ≤ f`, `Φ f ≤ f` admits a
fixed point `fStar ∈ R` with `fStar ∈ Ω(g) ∩ O(f)`. -/
theorem compTech2 {R : Set Metric.ComplexitySpace}
    (hR : @IsClosed Metric.ComplexitySpace
      (Metric.weakMetricTopology (Metric.symmetrizeDist Metric.ComplexitySpace.dist)) R)
    {Φ : R → R} (hΦ : Monotone Φ) {f g : R}
    (hgΦ : g ≤ Φ g) (horb : IsOrbitallyOrderContinuousAt Φ g)
    (hgf : g ≤ f) (hΦf : Φ f ≤ f) :
    ∃ fStar ∈ Function.fixedPoints Φ,
      Metric.ComplexitySpace.IsBigOmega
          (fStar : Metric.ComplexitySpace) (g : Metric.ComplexitySpace) ∧
        Metric.ComplexitySpace.IsBigO
          (fStar : Metric.ComplexitySpace) (f : Metric.ComplexitySpace) :=
  compTech (Metric.ComplexitySpace.isSeqChainComplete_of_isClosed hR) hΦ hgΦ horb hgf hΦf

end ComplexityMethod

/-! ### Topological Continuity and Quasi-Contraction Bridges -/

section ContinuityAndContractionBridges

/-- In a $T_0$-quasi-metric space, if `x` is an upper bound of `u : ℕ → X` in
`Metric.ForwardZeroDist d` and `u` converges to `x` in `Metric.weakMetricTopology d`, then
`toForwardZeroDist d x` is the least upper bound of `toForwardZeroDist d ∘ u`. -/
theorem lemma_upper {X : Type*} {d : X → X → ℝ} [Metric.IsT0QuasiMetric d]
    {u : ℕ → X} {x : X}
    (hub : Metric.toForwardZeroDist d x ∈
      upperBounds (Set.range fun n : ℕ ↦ Metric.toForwardZeroDist d (u n)))
    (htend : Filter.Tendsto u Filter.atTop (@nhds X (Metric.weakMetricTopology d) x)) :
    IsLUB (Set.range fun n : ℕ ↦ Metric.toForwardZeroDist d (u n))
      (Metric.toForwardZeroDist d x) :=
  Metric.isLUB_of_tendsto_weakMetricTopology_of_upperBounds hub htend

/-- On a specialization chain-complete $T_0$-quasi-metric space, every $\tau_d$-continuous
self-map with a specialization-monotone orbit from `x₀` is orbitally order continuous at `x₀`. -/
theorem prop_cont {X : Type*} {d : X → X → ℝ} [Metric.IsT0QuasiMetric d]
    [Metric.IsSpecChainComplete d] {f : X → X}
    (hf : @Continuous X X (Metric.weakMetricTopology d) (Metric.weakMetricTopology d) f)
    {x₀ : X} (hmono : Monotone fun n : ℕ ↦ Metric.toForwardZeroDist d (f^[n] x₀)) :
    IsOrbitallyOrderContinuousAt
      (fun p : Metric.ForwardZeroDist d ↦
        Metric.toForwardZeroDist d (f (Metric.ofForwardZeroDist d p)))
      (Metric.toForwardZeroDist d x₀) := by
  let g := fun p : Metric.ForwardZeroDist d ↦
    Metric.toForwardZeroDist d (f (Metric.ofForwardZeroDist d p))
  have hiter : ∀ n : ℕ,
      g^[n] (Metric.toForwardZeroDist d x₀) = Metric.toForwardZeroDist d (f^[n] x₀) := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp only [g, Metric.ofForwardZeroDist_toForwardZeroDist]
  obtain ⟨x, hx_symm⟩ :=
    Metric.IsSpecChainComplete.exists_tendsto_of_monotone (fun n ↦ f^[n] x₀) hmono
  have hlub_x : IsLUB (Set.range fun n : ℕ ↦ g^[n] (Metric.toForwardZeroDist d x₀))
      (Metric.toForwardZeroDist d x) := by
    simpa only [hiter] using lemma_least hmono hx_symm
  have hx_weak : Filter.Tendsto (fun n : ℕ ↦ f^[n] x₀) Filter.atTop
      (@nhds X (Metric.weakMetricTopology d) x) :=
    hx_symm.mono_right (nhds_mono (Metric.weakMetricTopology_symmetrizeDist_le d))
  have hsucc_weak : Filter.Tendsto (fun n : ℕ ↦ f^[n + 1] x₀) Filter.atTop
      (@nhds X (Metric.weakMetricTopology d) (f x)) :=
    Metric.tendsto_iterate_succ_of_continuous_weakMetricTopology hf hx_weak
  have hf_mono : Monotone g := Metric.continuous_weakMetricTopology_monotone_forwardZeroDist hf
  have hub_fx : Metric.toForwardZeroDist d (f x) ∈
      upperBounds (Set.range fun n : ℕ ↦ Metric.toForwardZeroDist d (f^[n + 1] x₀)) := by
    rintro _ ⟨n, rfl⟩
    have hle : g^[n] (Metric.toForwardZeroDist d x₀) ≤ Metric.toForwardZeroDist d x :=
      hlub_x.1 ⟨n, rfl⟩
    rw [hiter n] at hle
    simpa only [Function.iterate_succ_apply', g, Metric.ofForwardZeroDist_toForwardZeroDist] using
      hf_mono hle
  have hlub_fx : IsLUB (Set.range fun n : ℕ ↦ Metric.toForwardZeroDist d (f^[n + 1] x₀))
      (Metric.toForwardZeroDist d (f x)) :=
    lemma_upper hub_fx hsucc_weak
  intro u hu
  have hu_eq : u = Metric.toForwardZeroDist d x := hu.unique hlub_x
  have hfun : (fun n : ℕ ↦ g^[n + 1] (Metric.toForwardZeroDist d x₀)) =
      fun n : ℕ ↦ Metric.toForwardZeroDist d (f^[n + 1] x₀) := funext fun n ↦ hiter (n + 1)
  change IsLUB (Set.range fun n : ℕ ↦ g^[n + 1] (Metric.toForwardZeroDist d x₀)) (g u)
  rw [hu_eq, hfun]
  simpa only [g, Metric.ofForwardZeroDist_toForwardZeroDist] using hlub_fx

/-- On a specialization chain-complete $T_0$-quasi-metric space, every $\tau_d$-continuous
self-map is sequentially order continuous on `Metric.ForwardZeroDist d`. -/
theorem cor_cont3 {X : Type*} {d : X → X → ℝ} [Metric.IsT0QuasiMetric d]
    [Metric.IsSpecChainComplete d] {f : X → X}
    (hf : @Continuous X X (Metric.weakMetricTopology d) (Metric.weakMetricTopology d) f) :
    Order.IsSeqOrderContinuous
      (fun p : Metric.ForwardZeroDist d ↦
        Metric.toForwardZeroDist d (f (Metric.ofForwardZeroDist d p))) :=
  Metric.isSeqOrderContinuous_of_continuous_weakMetricTopology hf

/-- Every $c$-quasi-contraction with $0 \le c$ on a $T_0$-quasi-metric space is monotone on
`Metric.ForwardZeroDist d` and continuous with respect to `Metric.weakMetricTopology d`. -/
theorem prop_cont2_mono_cont {X : Type*} {d : X → X → ℝ} [hd : Metric.IsT0QuasiMetric d]
    {c : ℝ} (hc₀ : 0 ≤ c) {f : X → X}
    (hf : Metric.IsQuasiContractionWith d c f) :
    Monotone (fun p : Metric.ForwardZeroDist d ↦
        Metric.toForwardZeroDist d (f (Metric.ofForwardZeroDist d p))) ∧
      @Continuous X X (Metric.weakMetricTopology d) (Metric.weakMetricTopology d) f := by
  constructor
  · intro p q hpq
    rw [Metric.toForwardZeroDist_le_iff]
    have hpq' : d (Metric.ofForwardZeroDist d p) (Metric.ofForwardZeroDist d q) ≤ 0 :=
      le_of_eq hpq
    have hmul : c * d (Metric.ofForwardZeroDist d p) (Metric.ofForwardZeroDist d q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc₀ hpq'
    exact le_antisymm
      ((hf (Metric.ofForwardZeroDist d p) (Metric.ofForwardZeroDist d q)).trans hmul)
      (Metric.IsT0QuasiMetric.nonneg d
        (f (Metric.ofForwardZeroDist d p)) (f (Metric.ofForwardZeroDist d q)))
  · let _ : TopologicalSpace X := Metric.weakMetricTopology d
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt, Metric.tendsto_nhds_weakMetricTopology_iff_forall_lt hd.isQuasiPseudometric]
    intro ε hε
    have hc1 : 0 < c + 1 := by linarith
    have hr : 0 < ε / (c + 1) := div_pos hε hc1
    have hmem : QuasiUniformity.forwardOpenBall d x (ε / (c + 1)) ∈ nhds x :=
      (Metric.mem_nhds_weakMetricTopology_iff hd.isQuasiPseudometric).mpr
        ⟨ε / (c + 1), hr, Set.Subset.rfl⟩
    refine Filter.mem_of_superset hmem fun y hy ↦ ?_
    rw [QuasiUniformity.mem_forwardOpenBall] at hy
    calc d (f x) (f y)
        ≤ c * d x y := hf x y
      _ ≤ c * (ε / (c + 1)) := mul_le_mul_of_nonneg_left hy.le hc₀
      _ < (c + 1) * (ε / (c + 1)) := mul_lt_mul_of_pos_right (lt_add_one c) hr
      _ = ε := mul_div_cancel₀ ε hc1.ne'

/-- For a $c$-quasi-contraction with $c < 1$ on a $T_0$-quasi-metric space, any pre-fixed point
$v \le_d f(v)$ and post-fixed point $f(w) \le_d w$ satisfy $v \le_d w$. -/
theorem prop_cont2_prefixed_le {X : Type*} {d : X → X → ℝ} [Metric.IsT0QuasiMetric d]
    {c : ℝ} (hc₁ : c < 1) {f : X → X}
    (hf : Metric.IsQuasiContractionWith d c f) {v w : X}
    (hv : Metric.toForwardZeroDist d v ≤ Metric.toForwardZeroDist d (f v))
    (hw : Metric.toForwardZeroDist d (f w) ≤ Metric.toForwardZeroDist d w) :
    Metric.toForwardZeroDist d v ≤ Metric.toForwardZeroDist d w := by
  rw [Metric.toForwardZeroDist_le_iff] at hv hw ⊢
  have htri : d v w ≤ d v (f v) + (d (f v) (f w) + d (f w) w) :=
    (Metric.IsT0QuasiMetric.triangle d v (f v) w).trans
      (add_le_add le_rfl (Metric.IsT0QuasiMetric.triangle d (f v) (f w) w))
  have hcon : d (f v) (f w) ≤ c * d v w := hf v w
  have hnn : 0 ≤ d v w := Metric.IsT0QuasiMetric.nonneg d v w
  have hmul : (1 - c) * d v w ≤ 0 := by linarith
  have hle : d v w ≤ 0 := le_of_not_gt fun hpos ↦ by linarith [mul_pos (sub_pos.mpr hc₁) hpos]
  exact le_antisymm hle hnn

/-- Combined statement of Proposition `Cont2`: for $0 \le c < 1$, every $c$-quasi-contraction
$f : X \to X$ on a $T_0$-quasi-metric space is $\le_d$-monotone, $\tau_d$-continuous, and satisfies
$v \le_d w$ whenever $v \le_d f(v)$ and $f(w) \le_d w$. -/
theorem prop_cont2 {X : Type*} {d : X → X → ℝ} [Metric.IsT0QuasiMetric d]
    {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c < 1) {f : X → X}
    (hf : Metric.IsQuasiContractionWith d c f) :
    Monotone (fun p : Metric.ForwardZeroDist d ↦
        Metric.toForwardZeroDist d (f (Metric.ofForwardZeroDist d p))) ∧
      @Continuous X X (Metric.weakMetricTopology d) (Metric.weakMetricTopology d) f ∧
      (∀ v w : X,
        Metric.toForwardZeroDist d v ≤ Metric.toForwardZeroDist d (f v) →
        Metric.toForwardZeroDist d (f w) ≤ Metric.toForwardZeroDist d w →
        Metric.toForwardZeroDist d v ≤ Metric.toForwardZeroDist d w) :=
  let ⟨hmono, hcont⟩ := prop_cont2_mono_cont hc₀ hf
  ⟨hmono, hcont, fun _ _ hv hw ↦ prop_cont2_prefixed_le hc₁ hf hv hw⟩

end ContinuityAndContractionBridges

end Papers.arxiv_2401_13400
