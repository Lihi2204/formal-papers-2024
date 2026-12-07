module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Om Kalthoum Wanassi, Delfim F. M. Torres,
   "Modeling Blood Alcohol Concentration Using Fractional Differential Equations Based on the
   $\psi$-Caputo Derivative", arXiv:2402.10319 (v1), https://arxiv.org/abs/2402.10319, DOI:
   https://doi.org/10.1002/mma.10002. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.PsiCaputo
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Covering.OneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Absolute Continuity and $\psi$-Absolutely Continuous Spaces $AC_\psi^n[a, b]$

Develops the classical absolutely continuous space $AC[a, b]$ (`IsAbsContOn`) and the
$\psi$-absolutely continuous space $AC_\psi^n[a, b]$ (`IsPsiAbsContOn`) used in Lemma 7 and
Theorem 11 of Wanassi and Torres (`arXiv:2402.10319v1`):

- Textbook $\varepsilon$-$\delta$ definition of `IsAbsContOn g a b` ($g \in AC[a, b]$), closure
  under linear combinations, subinterval restriction, continuity, and bounded variation.
- Lebesgue's Fundamental Theorem of Calculus for `IsAbsContOn`: `IsAbsContOn g a b` holds if and
  only if $g$ is the indefinite Lebesgue integral of an integrable function on $[a, b]$ (and in
  fact $g(t) = g(a) + \int_a^t g'(\tau)\,d\tau$ with $g' \in L^1(a, b)$).
- $\psi$-absolutely continuous functions `IsPsiAbsContOn n ψ f a b` ($f \in AC_\psi^n[a, b]$) and
  closure/characterization lemmas for Lemma 7 and Theorem 11.

## Main declarations

- `Papers.arxiv_2402_10319.IsAbsContOn`
- `Papers.arxiv_2402_10319.IsPsiAbsContOn`
- `Papers.arxiv_2402_10319.IsAbsContOn.integral_deriv_eq_sub`
- `Papers.arxiv_2402_10319.isAbsContOn_iff_exists_intervalIntegrable`
- `Papers.arxiv_2402_10319.isAbsContOn_of_continuousOn_hasDerivAt_intervalIntegrable`
- `Papers.arxiv_2402_10319.isAbsContOn_of_continuousOn_contDiffOn`
- `Papers.arxiv_2402_10319.isPsiAbsContOn_of_isAbsContOn_top`
-/

public section

open Filter MeasureTheory PaperLib.MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace Papers.arxiv_2402_10319

/-! ### Absolute Continuity `IsAbsContOn` on Compact Intervals -/

section AbsContDef

/-- A function $g : \mathbb{R} \to \mathbb{R}$ is absolutely continuous on $[a, b]$
($g \in AC[a, b]$) if for every $\varepsilon > 0$ there exists $\delta > 0$ such that for every
finite family of pairwise disjoint open subintervals $(u_i, v_i) \subseteq [a, b]$ with
$\sum_i (v_i - u_i) < \delta$, we have $\sum_i |g(v_i) - g(u_i)| < \varepsilon$. -/
def IsAbsContOn (g : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (m : ℕ) (u v : Fin m → ℝ),
    (∀ i, a ≤ u i ∧ u i ≤ v i ∧ v i ≤ b) →
    (∀ i j, i ≠ j → Disjoint (Ioo (u i) (v i)) (Ioo (u j) (v j))) →
    (∑ i, (v i - u i) < δ) →
    ∑ i, |g (v i) - g (u i)| < ε

lemma isAbsContOn_def (g : ℝ → ℝ) (a b : ℝ) :
    IsAbsContOn g a b =
      (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (m : ℕ) (u v : Fin m → ℝ),
        (∀ i, a ≤ u i ∧ u i ≤ v i ∧ v i ≤ b) →
        (∀ i j, i ≠ j → Disjoint (Ioo (u i) (v i)) (Ioo (u j) (v j))) →
        (∑ i, (v i - u i) < δ) →
        ∑ i, |g (v i) - g (u i)| < ε) := by
  rw [IsAbsContOn]

/-- Restriction of `IsAbsContOn` to a compact subinterval $[a', b'] \subseteq [a, b]$. -/
theorem IsAbsContOn.mono {g : ℝ → ℝ} {a b a' b' : ℝ} (hg : IsAbsContOn g a b)
    (ha : a ≤ a') (hb : b' ≤ b) : IsAbsContOn g a' b' := by
  rw [IsAbsContOn] at hg ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hg ε hε
  refine ⟨δ, hδ, fun m u v huv hdisj hlen ↦ h m u v (fun i ↦ ?_) hdisj hlen⟩
  exact ⟨ha.trans (huv i).1, (huv i).2.1, (huv i).2.2.trans hb⟩

/-- Every constant function is `IsAbsContOn` on every interval. -/
theorem isAbsContOn_const (c a b : ℝ) : IsAbsContOn (fun _ ↦ c) a b := by
  rw [IsAbsContOn]
  intro ε hε
  exact ⟨1, zero_lt_one, fun _ _ _ _ _ _ ↦ by simpa using hε⟩

/-- Every `IsAbsContOn g a b` function is continuous on $[a, b]$. -/
theorem IsAbsContOn.continuousOn {g : ℝ → ℝ} {a b : ℝ} (hg : IsAbsContOn g a b) :
    ContinuousOn g (Icc a b) := by
  rw [IsAbsContOn] at hg
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hg ε hε
  refine ⟨δ, hδ, fun y hy hxy ↦ ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  let u : Fin 1 → ℝ := fun _ ↦ min x y
  let v : Fin 1 → ℝ := fun _ ↦ max x y
  have huv : ∀ i : Fin 1, a ≤ u i ∧ u i ≤ v i ∧ v i ≤ b := fun _ ↦
    ⟨le_min hx.1 hy.1, min_le_max, max_le hx.2 hy.2⟩
  have hdisj : ∀ i j : Fin 1, i ≠ j → Disjoint (Ioo (u i) (v i)) (Ioo (u j) (v j)) :=
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  have hlen : ∑ i : Fin 1, (v i - u i) < δ := by
    simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, v, u,
      max_sub_min_eq_abs, abs_sub_comm] using hxy
  have hsum := h 1 u v huv hdisj hlen
  rcases le_total x y with hle | hle
  · simpa [u, v, min_eq_left hle, max_eq_right hle] using hsum
  · simpa [u, v, min_eq_right hle, max_eq_left hle, abs_sub_comm] using hsum

/-- Addition preserves `IsAbsContOn`. -/
theorem IsAbsContOn.add {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IsAbsContOn f a b) (hg : IsAbsContOn g a b) : IsAbsContOn (f + g) a b := by
  rw [IsAbsContOn] at hf hg ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun m u v huv hdisj hlen ↦ ?_⟩
  have s1 := h₁ m u v huv hdisj (lt_of_lt_of_le hlen (min_le_left _ _))
  have s2 := h₂ m u v huv hdisj (lt_of_lt_of_le hlen (min_le_right _ _))
  calc ∑ i, |(f + g) (v i) - (f + g) (u i)|
      ≤ ∑ i, (|f (v i) - f (u i)| + |g (v i) - g (u i)|) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simpa only [Pi.add_apply, add_sub_add_comm] using abs_add_le (f (v i) - f (u i)) _
    _ = (∑ i, |f (v i) - f (u i)|) + ∑ i, |g (v i) - g (u i)| := Finset.sum_add_distrib
    _ < ε / 2 + ε / 2 := add_lt_add s1 s2
    _ = ε := add_halves ε

/-- Scalar multiplication preserves `IsAbsContOn`. -/
theorem IsAbsContOn.const_mul {f : ℝ → ℝ} {a b : ℝ} (c : ℝ) (hf : IsAbsContOn f a b) :
    IsAbsContOn (fun x ↦ c * f x) a b := by
  rw [IsAbsContOn] at hf ⊢
  intro ε hε
  by_cases hc : c = 0
  · refine ⟨1, zero_lt_one, fun _ _ _ _ _ _ ↦ by simpa [hc] using hε⟩
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    obtain ⟨δ, hδ, h⟩ := hf (ε / |c|) (div_pos hε hc_pos)
    refine ⟨δ, hδ, fun m u v huv hdisj hlen ↦ ?_⟩
    have hs := h m u v huv hdisj hlen
    calc ∑ i, |c * f (v i) - c * f (u i)|
        = |c| * ∑ i, |f (v i) - f (u i)| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← mul_sub, abs_mul]
      _ < |c| * (ε / |c|) := mul_lt_mul_of_pos_left hs hc_pos
      _ = ε := mul_div_cancel₀ ε hc_pos.ne'

/-- Subtraction preserves `IsAbsContOn`. -/
theorem IsAbsContOn.sub {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IsAbsContOn f a b) (hg : IsAbsContOn g a b) : IsAbsContOn (f - g) a b := by
  have hg' : IsAbsContOn (fun x ↦ (-1 : ℝ) * g x) a b := hg.const_mul (-1)
  have hsub : f - g = f + fun x ↦ (-1 : ℝ) * g x := by ext x; simp [sub_eq_add_neg]
  rw [hsub]
  exact hf.add hg'

/-- Congruence of `IsAbsContOn` for functions agreeing on $[a, b]$. -/
theorem IsAbsContOn.congr {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IsAbsContOn f a b) (h : EqOn f g (Icc a b)) : IsAbsContOn g a b := by
  rw [IsAbsContOn] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hfn⟩ := hf ε hε
  refine ⟨δ, hδ, fun m u v huv hdisj hlen ↦ ?_⟩
  have heq : ∑ i, |g (v i) - g (u i)| = ∑ i, |f (v i) - f (u i)| := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hui : u i ∈ Icc a b := ⟨(huv i).1, (huv i).2.1.trans (huv i).2.2⟩
    have hvi : v i ∈ Icc a b := ⟨(huv i).1.trans (huv i).2.1, (huv i).2.2⟩
    rw [← h hvi, ← h hui]
  rw [heq]
  exact hfn m u v huv hdisj hlen

end AbsContDef

/-! ### Bounded Variation and Lebesgue FTC for `IsAbsContOn` -/

section AbsContFTC

private lemma sum_fin_sub {α : Type*} [AddCommGroup α] (f : ℕ → α) (m : ℕ) :
    ∑ i : Fin m, (f (i.1 + 1) - f i.1) = f m - f 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ f (i + 1) - f i)]
  exact Finset.sum_range_sub f m

/-- Every `IsAbsContOn g a b` function has bounded variation on $[a, b]$. -/
theorem IsAbsContOn.boundedVariationOn {g : ℝ → ℝ} {a b : ℝ} (hg : IsAbsContOn g a b)
    (hab : a ≤ b) : BoundedVariationOn g (Icc a b) := by
  rw [IsAbsContOn] at hg
  obtain ⟨δ, hδ, h⟩ := hg 1 zero_lt_one
  have eVar_sub_le : ∀ {c d : ℝ}, a ≤ c → c ≤ d → d ≤ b → d - c < δ →
      eVariationOn g (Icc c d) ≤ 1 := by
    intro c d hac hcd hdb hdc
    refine iSup_le fun p ↦ ?_
    let n := p.1
    let u : ℕ → ℝ := p.2.1
    have hu_mono : Monotone u := p.2.2.1
    have hu_mem : ∀ i, u i ∈ Icc c d := p.2.2.2
    have hsum_real : (∑ i ∈ Finset.range n, |g (u (i + 1)) - g (u i)|) < 1 := by
      let u' : Fin n → ℝ := fun i ↦ u i.1
      let v' : Fin n → ℝ := fun i ↦ u (i.1 + 1)
      have huv : ∀ i : Fin n, a ≤ u' i ∧ u' i ≤ v' i ∧ v' i ≤ b := fun i ↦
        ⟨hac.trans (hu_mem i.1).1, hu_mono (Nat.le_succ _), (hu_mem (i.1 + 1)).2.trans hdb⟩
      have hdisj : ∀ i j : Fin n, i ≠ j →
          Disjoint (Ioo (u' i) (v' i)) (Ioo (u' j) (v' j)) := by
        intro i j hij
        rw [Set.disjoint_left]
        intro x hx1 hx2
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
        · have hle : v' i ≤ u' j := hu_mono (Nat.succ_le_of_lt hlt)
          linarith [hx1.2, hx2.1]
        · have hle : v' j ≤ u' i := hu_mono (Nat.succ_le_of_lt hlt)
          linarith [hx1.1, hx2.2]
      have hlen : ∑ i : Fin n, (v' i - u' i) < δ := by
        have htelesc : ∑ i ∈ Finset.range n, (u (i + 1) - u i) = u n - u 0 :=
          Finset.sum_range_sub u n
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ u (i + 1) - u i), htelesc]
        exact lt_of_le_of_lt (sub_le_sub (hu_mem n).2 (hu_mem 0).1) hdc
      have hsum := h n u' v' huv hdisj hlen
      dsimp only [u', v'] at hsum
      rwa [Fin.sum_univ_eq_sum_range (fun i ↦ |g (u (i + 1)) - g (u i)|)] at hsum
    have hsum_edist : (∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i))) =
        ENNReal.ofReal (∑ i ∈ Finset.range n, |g (u (i + 1)) - g (u i)|) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [edist_dist, Real.dist_eq, abs_sub_comm]
    rw [hsum_edist]
    exact ENNReal.ofReal_le_one.mpr hsum_real.le
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero] at hN
    exact not_lt_of_ge (div_nonneg (sub_nonneg.mpr hab) hδ.le) hN
  let step : ℝ := (b - a) / (N : ℝ)
  have hstep_nn : 0 ≤ step := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)
  have hstep_lt : step < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
    have h1 := (div_lt_iff₀ hδ).mp hN
    linarith
  let I : ℕ → ℝ := fun i ↦ a + (i : ℝ) * step
  have hI_mono : Monotone I := fun i j hij ↦ by
    dsimp only [I]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hstep_nn) a
  have hI_zero : I 0 = a := by simp [I]
  have hI_N : I N = b := by
    dsimp only [I, step]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    field_simp [hN_ne]
    ring
  have heVar_eq := eVariationOn.sum' g hI_mono (n := N)
  rw [hI_zero, hI_N] at heVar_eq
  have heVar_le : eVariationOn g (Icc a b) ≤ N := by
    rw [← heVar_eq]
    calc ∑ i ∈ Finset.range N, eVariationOn g (Icc (I i) (I (i + 1)))
        ≤ ∑ _ ∈ Finset.range N, (1 : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hiN : i + 1 ≤ N := Finset.mem_range.mp hi
          refine eVar_sub_le (hI_mono (Nat.zero_le i) |> fun h ↦ by rwa [hI_zero] at h)
            (hI_mono (Nat.le_succ i))
            ((hI_mono hiN).trans hI_N.le) ?_
          dsimp only [I]
          rw [Nat.cast_add, Nat.cast_one]
          linarith
      _ = N := by simp
  exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) heVar_le

/-- Every `IsAbsContOn g a b` function is differentiable a.e. on $(a, b)$ with integrable derivative
on $(a, b)$. -/
theorem IsAbsContOn.ae_differentiableAt_and_integrableOn_deriv {g : ℝ → ℝ} {a b : ℝ}
    (hg : IsAbsContOn g a b) (hab : a ≤ b) :
    (∀ᵐ x ∂(volume.restrict (Ioo a b)), DifferentiableAt ℝ g x) ∧
      IntegrableOn (deriv g) (Ioo a b) := by
  have hbv : BoundedVariationOn g (Icc a b) := hg.boundedVariationOn hab
  have hbv' : BoundedVariationOn g (uIcc a b) := by rwa [uIcc_of_le hab]
  have hdiff_uIcc : ∀ᵐ x, x ∈ uIcc a b → DifferentiableAt ℝ g x :=
    hbv'.ae_differentiableAt_of_mem_uIcc
  have hdiff : ∀ᵐ x ∂(volume.restrict (Ioo a b)), DifferentiableAt ℝ g x := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hdiff_uIcc] with x hx hmem
    exact hx (by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hmem)
  have hcont : ContinuousOn g (Icc a b) := hg.continuousOn
  let g₁ : ℝ → ℝ := fun x ↦ g (projIcc a b hab x : ℝ)
  have hg₁_cont : Continuous g₁ :=
    hcont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun x ↦ (projIcc a b hab x).2
  let dq : ℕ → ℝ → ℝ := fun n x ↦
    if x + 1 / ((n : ℝ) + 1) ≤ b then
      ((n : ℝ) + 1) * (g₁ (x + 1 / ((n : ℝ) + 1)) - g₁ x)
    else 0
  have hdq_meas : ∀ n : ℕ, Measurable (dq n) := fun n ↦ by
    refine Measurable.ite (measurableSet_le (measurable_id.add measurable_const) measurable_const)
      ?_ measurable_const
    exact measurable_const.mul
      ((hg₁_cont.comp (continuous_id.add continuous_const)).measurable.sub hg₁_cont.measurable)
  have hdq_lim : ∀ᵐ x ∂(volume.restrict (Ioo a b)),
      Tendsto (fun n ↦ dq n x) atTop (𝓝 (deriv g x)) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [ae_restrict_iff' measurableSet_Ioo |>.mp hdiff] with x hx hx_mem
    have hd := (hx hx_mem).hasDerivAt
    have hlim : Tendsto (fun n : ℕ ↦ (g (x + 1 / ((n : ℝ) + 1)) - g x) / (1 / ((n : ℝ) + 1)))
        atTop (𝓝 (deriv g x)) := by
      have h1 : Tendsto (fun n : ℕ ↦ x + 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] x) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
        · simpa only [add_zero] using
            (tendsto_const_nhds (x := x)).add tendsto_one_div_add_atTop_nhds_zero_nat
        · exact ne_of_gt (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      have h2 := (hasDerivAt_iff_tendsto_slope.mp hd).comp h1
      refine h2.congr fun n ↦ ?_
      rw [Function.comp_apply, slope_def_field, add_sub_cancel_left]
    have hev : (fun n ↦ dq n x) =ᶠ[atTop]
        fun n : ℕ ↦ (g (x + 1 / ((n : ℝ) + 1)) - g x) / (1 / ((n : ℝ) + 1)) := by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (b - x))
      have hbx : 0 < b - x := sub_pos.mpr hx_mem.2
      filter_upwards [eventually_ge_atTop N] with n hn
      have hle : x + 1 / ((n : ℝ) + 1) ≤ b := by
        have hlt : 1 / (b - x) < (n : ℝ) + 1 :=
          lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
        have hdiv : 1 / ((n : ℝ) + 1) < b - x := (div_lt_comm₀ hbx (by positivity)).mp hlt
        linarith
      have hx_Icc : x ∈ Icc a b := Ioo_subset_Icc_self hx_mem
      have hxd_Icc : x + 1 / ((n : ℝ) + 1) ∈ Icc a b :=
        ⟨by linarith [hx_mem.1, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity], hle⟩
      dsimp only [dq, g₁]
      simp only [hle, ↓reduceIte, projIcc_of_mem hab hx_Icc, projIcc_of_mem hab hxd_Icc]
      field_simp
    exact hlim.congr' hev.symm
  have hmeas_deriv : AEStronglyMeasurable (deriv g) (volume.restrict (Ioo a b)) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hdq_meas n).aestronglyMeasurable) hdq_lim
  have hfatou : ∫⁻ x in Ioo a b, ‖deriv g x‖ₑ ≤ eVariationOn g (Icc a b) := by
    have hle_liminf : ∀ᵐ x ∂(volume.restrict (Ioo a b)),
        ‖deriv g x‖ₑ ≤ liminf (fun n ↦ ‖dq n x‖ₑ) atTop := by
      filter_upwards [hdq_lim] with x hx
      have hnorm : Tendsto (fun n ↦ ‖dq n x‖ₑ) atTop (𝓝 ‖deriv g x‖ₑ) :=
        (continuous_eNorm.tendsto _).comp hx
      exact le_of_eq hnorm.liminf_eq.symm
    have hstep : ∀ n : ℕ, ∫⁻ x in Ioo a b, ‖dq n x‖ₑ ≤ eVariationOn g (Icc a b) := by
      intro n
      let δ : ℝ := 1 / ((n : ℝ) + 1)
      have hδ : 0 < δ := by positivity
      by_cases hlen : b - a ≤ δ
      · have h0 : ∀ x ∈ Ioo a b, dq n x = 0 := fun x hx ↦ by
          dsimp only [dq]
          have hnot : ¬ (x + 1 / ((n : ℝ) + 1) ≤ b) := by linarith [hx.1]
          simp only [hnot, ↓reduceIte]
        have hint0 : ∫⁻ x in Ioo a b, ‖dq n x‖ₑ = 0 := by
          rw [lintegral_eq_zero_iff' (hdq_meas n).eNorm.aemeasurable]
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          simp [h0 x hx]
        rw [hint0]
        exact bot_le
      · push Not at hlen
        let M : ℕ := Nat.floor ((b - a) / δ) + 1
        have hcov : Ioo a b ⊆
            ⋃ j ∈ Finset.range M, Ico (a + (j : ℝ) * δ) (a + ((j : ℝ) + 1) * δ) := by
          intro x hx
          have hx_ge : 0 ≤ (x - a) / δ := div_nonneg (sub_nonneg.mpr hx.1.le) hδ.le
          let j : ℕ := Nat.floor ((x - a) / δ)
          have hj_lt : j < M := by
            have h1 : (x - a) / δ < (b - a) / δ := div_lt_div_of_pos_right (by linarith [hx.2]) hδ
            have hj1 : (j : ℝ) ≤ (x - a) / δ := Nat.floor_le hx_ge
            have h2 : (j : ℝ) < (b - a) / δ := lt_of_le_of_lt hj1 h1
            have h3 : j ≤ Nat.floor ((b - a) / δ) := Nat.le_floor h2.le
            omega
          refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
          refine ⟨?_, ?_⟩
          · have hj1 : (j : ℝ) ≤ (x - a) / δ := Nat.floor_le hx_ge
            have := (le_div_iff₀ hδ).mp hj1
            linarith
          · have hj2 : (x - a) / δ < (j : ℝ) + 1 := Nat.lt_floor_add_one _
            have := (div_lt_iff₀ hδ).mp hj2
            linarith
        have hdisj_Ico : Set.PairwiseDisjoint (↑(Finset.range M))
            (fun j : ℕ ↦ Ico (a + (j : ℝ) * δ) (a + ((j : ℝ) + 1) * δ)) := by
          intro j₁ _ j₂ _ hij
          rw [Function.onFun, Set.disjoint_left]
          intro x hx1 hx2
          rcases lt_or_gt_of_ne hij with hlt | hlt
          · have hle : (j₁ : ℝ) + 1 ≤ j₂ := by exact_mod_cast Nat.succ_le_of_lt hlt
            have := mul_le_mul_of_nonneg_right hle hδ.le
            linarith [hx1.2, hx2.1]
          · have hle : (j₂ : ℝ) + 1 ≤ j₁ := by exact_mod_cast Nat.succ_le_of_lt hlt
            have := mul_le_mul_of_nonneg_right hle hδ.le
            linarith [hx1.1, hx2.2]
        have hl1 : ∫⁻ x in Ioo a b, ‖dq n x‖ₑ ≤
            ∑ j ∈ Finset.range M,
              ∫⁻ x in Ico (a + (j : ℝ) * δ) (a + ((j : ℝ) + 1) * δ), ‖dq n x‖ₑ := by
          calc ∫⁻ x in Ioo a b, ‖dq n x‖ₑ
              ≤ ∫⁻ x in ⋃ j ∈ Finset.range M,
                    Ico (a + (j : ℝ) * δ) (a + ((j : ℝ) + 1) * δ), ‖dq n x‖ₑ :=
                lintegral_mono_set hcov
            _ = ∑ j ∈ Finset.range M,
                  ∫⁻ x in Ico (a + (j : ℝ) * δ) (a + ((j : ℝ) + 1) * δ), ‖dq n x‖ₑ :=
                lintegral_biUnion_finset hdisj_Ico (fun _ _ ↦ measurableSet_Ico) _
        let φ : ℕ → ℝ → ℝ≥0∞ := fun j t ↦
          ENNReal.ofReal ((n : ℝ) + 1) *
            edist (g₁ (a + ((j : ℝ) + 1) * δ + t)) (g₁ (a + (j : ℝ) * δ + t))
        have hφ_meas : ∀ j : ℕ, Measurable (φ j) := fun j ↦
          measurable_const.mul (Measurable.edist
            (hg₁_cont.comp (continuous_const.add continuous_id)).measurable
            (hg₁_cont.comp (continuous_const.add continuous_id)).measurable)
        have hl2 : ∀ j ∈ Finset.range M,
            ∫⁻ x in Ico (a + (j : ℝ) * δ) (a + ((j : ℝ) + 1) * δ), ‖dq n x‖ₑ ≤
              ∫⁻ t in Ico (0 : ℝ) δ, φ j t := fun j _ ↦ by
          calc ∫⁻ x in Ico (a + (j : ℝ) * δ) (a + ((j : ℝ) + 1) * δ), ‖dq n x‖ₑ
              = ∫⁻ x, (Ico (a + (j : ℝ) * δ) (a + ((j : ℝ) + 1) * δ)).indicator
                  (fun x ↦ ‖dq n x‖ₑ) x := (lintegral_indicator measurableSet_Ico _).symm
            _ = ∫⁻ t, (Ico (a + (j : ℝ) * δ) (a + ((j : ℝ) + 1) * δ)).indicator
                  (fun x ↦ ‖dq n x‖ₑ) (t + (a + (j : ℝ) * δ)) :=
                (lintegral_add_right_eq_self _ _).symm
            _ = ∫⁻ t in Ico (0 : ℝ) δ, ‖dq n (t + (a + (j : ℝ) * δ))‖ₑ := by
                rw [← lintegral_indicator measurableSet_Ico]
                refine lintegral_congr fun t ↦ ?_
                by_cases ht : t ∈ Ico 0 δ
                · have ht' : t + (a + (j : ℝ) * δ) ∈
                      Ico (a + (j : ℝ) * δ) (a + ((j : ℝ) + 1) * δ) :=
                    ⟨by linarith [ht.1], by linarith [ht.2]⟩
                  simp [ht, ht']
                · have ht' : ¬ (t + (a + (j : ℝ) * δ) ∈
                      Ico (a + (j : ℝ) * δ) (a + ((j : ℝ) + 1) * δ)) := by
                    intro h; exact ht ⟨by linarith [h.1], by linarith [h.2]⟩
                  simp [ht, ht']
            _ ≤ ∫⁻ t in Ico (0 : ℝ) δ, φ j t := by
                refine setLIntegral_mono (hφ_meas j) fun t _ ↦ ?_
                have hadd : t + (a + (j : ℝ) * δ) + 1 / ((n : ℝ) + 1) =
                    a + ((j : ℝ) + 1) * δ + t := by dsimp only [δ]; ring
                have hadd' : t + (a + (j : ℝ) * δ) = a + (j : ℝ) * δ + t := by ring
                dsimp only [dq, φ]
                rw [hadd, hadd']
                split_ifs
                · rw [Real.eNorm_eq_ofReal_abs, abs_mul,
                    abs_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity),
                    ENNReal.ofReal_mul (by positivity), edist_dist, Real.dist_eq, abs_sub_comm]
                · simp
        have hsum_le : ∫⁻ x in Ioo a b, ‖dq n x‖ₑ ≤
            ∫⁻ t in Ico (0 : ℝ) δ, ∑ j ∈ Finset.range M, φ j t := by
          calc ∫⁻ x in Ioo a b, ‖dq n x‖ₑ
              ≤ ∑ j ∈ Finset.range M, ∫⁻ t in Ico (0 : ℝ) δ, φ j t :=
                hl1.trans (Finset.sum_le_sum hl2)
            _ = ∫⁻ t in Ico (0 : ℝ) δ, ∑ j ∈ Finset.range M, φ j t :=
                (lintegral_finsetSum _ fun j _ ↦ hφ_meas j).symm
        have hpt : ∀ t ∈ Ico (0 : ℝ) δ,
            ∑ j ∈ Finset.range M, φ j t ≤
              ENNReal.ofReal ((n : ℝ) + 1) * eVariationOn g (Icc a b) := fun t _ ↦ by
          let u : ℕ → ℝ := fun i ↦ (projIcc a b hab (a + (i : ℝ) * δ + t) : ℝ)
          have hu_mono : Monotone u := fun i₁ i₂ hi ↦ by
            apply monotone_projIcc
            linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hδ.le]
          have hu_mem : ∀ i, u i ∈ Icc a b := fun _ ↦ (projIcc a b hab _).2
          calc ∑ j ∈ Finset.range M, φ j t
              = ENNReal.ofReal ((n : ℝ) + 1) *
                  ∑ j ∈ Finset.range M, edist (g (u (j + 1))) (g (u j)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                dsimp only [φ, g₁, u]
                rw [Nat.cast_add, Nat.cast_one]
            _ ≤ ENNReal.ofReal ((n : ℝ) + 1) * eVariationOn g (Icc a b) :=
                mul_le_mul_of_nonneg_left (eVariationOn.sum_le hu_mono hu_mem) bot_le
        calc ∫⁻ x in Ioo a b, ‖dq n x‖ₑ
            ≤ ∫⁻ t in Ico (0 : ℝ) δ, ∑ j ∈ Finset.range M, φ j t := hsum_le
          _ ≤ ∫⁻ _ in Ico (0 : ℝ) δ,
                ENNReal.ofReal ((n : ℝ) + 1) * eVariationOn g (Icc a b) :=
              setLIntegral_mono measurable_const hpt
          _ = (ENNReal.ofReal ((n : ℝ) + 1) * eVariationOn g (Icc a b)) *
                volume (Ico (0 : ℝ) δ) := by
              rw [setLIntegral_const]
          _ = eVariationOn g (Icc a b) := by
              rw [Real.volume_Ico, sub_zero,
                show ENNReal.ofReal δ = (ENNReal.ofReal ((n : ℝ) + 1))⁻¹ by
                  dsimp only [δ]
                  rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)],
                mul_assoc, mul_comm (eVariationOn g (Icc a b)), ← mul_assoc,
                ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
                  ENNReal.ofReal_ne_top, one_mul]
    calc ∫⁻ x in Ioo a b, ‖deriv g x‖ₑ
        ≤ ∫⁻ x in Ioo a b, liminf (fun n ↦ ‖dq n x‖ₑ) atTop :=
          lintegral_mono_ae hle_liminf
      _ ≤ liminf (fun n ↦ ∫⁻ x in Ioo a b, ‖dq n x‖ₑ) atTop :=
          lintegral_liminf_le fun n ↦ (hdq_meas n).eNorm
      _ ≤ eVariationOn g (Icc a b) :=
          liminf_le_of_frequently_le ((Eventually.of_forall hstep).frequently)
  exact ⟨hdiff, ⟨hmeas_deriv, hfatou.trans_lt (lt_top_iff_ne_top.mpr hbv)⟩⟩

/-- Indefinite Lebesgue integrals of integrable functions are `IsAbsContOn`. -/
theorem isAbsContOn_intervalIntegral {h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hh : IntervalIntegrable h volume a b) :
    IsAbsContOn (fun t ↦ ∫ τ in a..t, h τ) a b := by
  have hh_Ioo : IntegrableOn h (Ioo a b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hh
  have hh_abs : IntegrableOn (fun x ↦ |h x|) (Ioo a b) := hh_Ioo.abs
  rw [IsAbsContOn]
  intro ε hε
  let rem : ℕ → ℝ → ℝ := fun n x ↦ max (0 : ℝ) (|h x| - (n : ℝ))
  have hrem_meas : ∀ n : ℕ, AEStronglyMeasurable (rem n) (volume.restrict (Ioo a b)) := fun n ↦
    (continuous_const.max continuous_id).comp_aestronglyMeasurable
      (hh_abs.aestronglyMeasurable.sub aestronglyMeasurable_const)
  have hrem_bound : ∀ n : ℕ, ∀ᵐ x ∂(volume.restrict (Ioo a b)), ‖rem n x‖ ≤ |h x| := fun n ↦
    Eventually.of_forall fun x ↦ by
      dsimp only [rem]
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le (abs_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hrem_lim : ∀ᵐ x ∂(volume.restrict (Ioo a b)), Tendsto (fun n ↦ rem n x) atTop (𝓝 0) :=
    Eventually.of_forall fun x ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt |h x|
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hle : |h x| - (n : ℝ) ≤ 0 := by
        linarith [show (N : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
      exact max_eq_left hle
  have htend := tendsto_integral_of_dominated_convergence (fun x ↦ |h x|) hrem_meas hh_abs
    hrem_bound hrem_lim
  rw [integral_zero] at htend
  have hlt := (htend.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨N, hN_int⟩ := hlt
  let δ : ℝ := ε / (2 * ((N : ℝ) + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  refine ⟨δ, hδ, fun m u v huv hdisj hlen ↦ ?_⟩
  let S : Set ℝ := ⋃ i : Fin m, Ioo (u i) (v i)
  have hS_meas : MeasurableSet S := MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo
  have hS_sub : S ⊆ Ioo a b := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨(huv i).1.trans_lt hi.1, hi.2.trans_le (huv i).2.2⟩
  have hS_int : IntegrableOn (fun x ↦ |h x|) S := hh_abs.mono_set hS_sub
  have hS_vol : volume.real S < δ := by
    have hvol : volume S = ∑ i : Fin m, ENNReal.ofReal (v i - u i) := by
      rw [measure_iUnion (fun i j hij ↦ hdisj i j hij) (fun _ ↦ measurableSet_Ioo)]
      rw [tsum_fintype]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.volume_Ioo]
    rw [Measure.real, hvol, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ sub_nonneg.mpr (huv i).2.1),
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (huv i).2.1)]
    exact hlen
  have hsum_bd : ∑ i : Fin m, |(∫ τ in a..v i, h τ) - ∫ τ in a..u i, h τ| ≤
      ∫ x in S, |h x| := by
    calc ∑ i : Fin m, |(∫ τ in a..v i, h τ) - ∫ τ in a..u i, h τ|
        = ∑ i : Fin m, |∫ τ in u i..v i, h τ| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h1 : IntervalIntegrable h volume a (u i) := by
            refine hh.mono_set ?_
            rw [uIcc_of_le hab, uIcc_of_le (huv i).1]
            exact Icc_subset_Icc le_rfl ((huv i).2.1.trans (huv i).2.2)
          have h2 : IntervalIntegrable h volume (u i) (v i) := by
            refine hh.mono_set ?_
            rw [uIcc_of_le hab, uIcc_of_le (huv i).2.1]
            exact Icc_subset_Icc (huv i).1 (huv i).2.2
          rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_sub_cancel_left]
      _ ≤ ∑ i : Fin m, ∫ τ in Ioo (u i) (v i), |h τ| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [intervalIntegral.integral_of_le (huv i).2.1, integral_Ioc_eq_integral_Ioo]
          have hn := norm_integral_le_integral_norm
            (f := h) (μ := volume.restrict (Ioo (u i) (v i)))
          simpa only [Real.norm_eq_abs] using hn
      _ = ∫ x in S, |h x| := by
          let fI : Fin m → Set ℝ := fun i ↦ Ioo (u i) (v i)
          have hi : ∀ i : Fin m, IntegrableOn (fun x ↦ |h x|) (fI i) := fun i ↦
            hS_int.mono_set (Set.subset_iUnion fI i)
          exact (integral_iUnion_fintype (fun _ ↦ measurableSet_Ioo)
            (fun i j hij ↦ hdisj i j hij) hi).symm
  have hint_S_le : ∫ x in S, |h x| ≤ (∫ x in S, rem N x) + (N : ℝ) * volume.real S := by
    have hrem_Ioo : IntegrableOn (rem N) (Ioo a b) :=
      hh_abs.mono' (hrem_meas N) (by filter_upwards [hrem_bound N] with x hx; simpa using hx)
    have hrem_S : IntegrableOn (rem N) S := hrem_Ioo.mono_set hS_sub
    have hconst_S : IntegrableOn (fun _ : ℝ ↦ (N : ℝ)) S := by
      refine integrableOn_const (hs := ?_)
      exact (measure_mono hS_sub |>.trans_lt measure_Ioo_lt_top).ne
    calc ∫ x in S, |h x|
        ≤ ∫ x in S, (rem N x + (N : ℝ)) := by
          refine setIntegral_mono_on hS_int (hrem_S.add hconst_S) hS_meas fun x _ ↦ ?_
          dsimp only [rem]
          linarith [le_max_right (0 : ℝ) (|h x| - (N : ℝ))]
      _ = (∫ x in S, rem N x) + (N : ℝ) * volume.real S := by
          rw [integral_add hrem_S hconst_S, setIntegral_const, smul_eq_mul, mul_comm]
  have hrem_S_le : ∫ x in S, rem N x ≤ ∫ x in Ioo a b, rem N x := by
    have hrem_Ioo : IntegrableOn (rem N) (Ioo a b) :=
      hh_abs.mono' (hrem_meas N) (by filter_upwards [hrem_bound N] with x hx; simpa using hx)
    exact setIntegral_mono_set hrem_Ioo (Eventually.of_forall fun x ↦ le_max_left (0 : ℝ) _)
      (Eventually.of_forall hS_sub)
  have hN_mul : (N : ℝ) * volume.real S < ε / 2 := by
    calc (N : ℝ) * volume.real S ≤ (N : ℝ) * δ :=
          mul_le_mul_of_nonneg_left hS_vol.le (Nat.cast_nonneg N)
      _ < ((N : ℝ) + 1) * δ := by
          have : (N : ℝ) < (N : ℝ) + 1 := lt_add_one _
          exact mul_lt_mul_of_pos_right this hδ
      _ = ε / 2 := by
          dsimp only [δ]
          have hne : ((N : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hne]
  linarith

/-- If $F \in AC[a, b]$, $F(a) = 0$, and $F'(x) = 0$ a.e. on $(a, b)$, then $F = 0$ on $[a, b]$. -/
private lemma eq_zero_of_isAbsContOn_of_ae_hasDerivAt_zero {F : ℝ → ℝ} {a b : ℝ}
    (hF : IsAbsContOn F a b) (_hab : a ≤ b) (hFa : F a = 0)
    (hae : ∀ᵐ x ∂(volume.restrict (Ioo a b)), HasDerivAt F 0 x) :
    ∀ t ∈ Icc a b, F t = 0 := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · exact hFa
  have hF_cont : ContinuousOn F (Icc a b) := hF.continuousOn
  rw [IsAbsContOn] at hF
  have h_eps : ∀ ε > (0 : ℝ), |F t| ≤ ε / 2 + ε * (t - a) := by
    intro ε hε
    obtain ⟨δ, hδ, hAC⟩ := hF (ε / 2) (half_pos hε)
    let Z : Set ℝ := {x ∈ Ioo a b | ¬ HasDerivAt F 0 x}
    have hZ_zero : volume Z = 0 := by
      have hae' : ∀ᵐ x ∂(volume.restrict (Ioo a b)), x ∉ Z := by
        filter_upwards [hae] with x hx hmem
        exact hmem.2 hx
      rw [ae_iff] at hae'
      rw [Measure.restrict_apply'] at hae'
      · have heq : {x | ¬ x ∉ Z} ∩ Ioo a b = Z := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, not_not, Z]
          exact ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, hx.1⟩⟩
        rwa [heq] at hae'
      · exact measurableSet_Ioo
    obtain ⟨U₀, hZU₀, hU₀_open, hU₀_vol⟩ := Set.exists_isOpen_lt_of_lt Z (ENNReal.ofReal (δ / 2))
      (by rw [hZ_zero]; exact ENNReal.ofReal_pos.mpr (half_pos hδ))
    let U : Set ℝ := U₀ ∪ Ioo (a - δ / 4) (a + δ / 4)
    have hU_open : IsOpen U := hU₀_open.union isOpen_Ioo
    have ha_U : a ∈ U := Or.inr ⟨by linarith, by linarith⟩
    have hZU : Z ⊆ U := hZU₀.trans subset_union_left
    have hU_vol : volume U < ENNReal.ofReal δ := by
      have h1 : volume (Ioo (a - δ / 4) (a + δ / 4)) = ENNReal.ofReal (δ / 2) := by
        rw [Real.volume_Ioo]
        congr 1; ring
      calc volume U ≤ volume U₀ + volume (Ioo (a - δ / 4) (a + δ / 4)) := measure_union_le _ _
        _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := by
            rw [h1]
            exact ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hU₀_vol
        _ = ENNReal.ofReal δ := by
            rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]
    let S : Set ℝ := {x ∈ Icc a t |
      ∃ (m : ℕ) (p : Fin (m + 1) → ℝ) (inU : Fin m → Bool),
        p 0 = a ∧ p ⟨m, Nat.lt_succ_self m⟩ = x ∧ Monotone p ∧
        ∀ i : Fin m,
          (inU i = true → Ioo (p i.castSucc) (p i.succ) ⊆ U) ∧
          (inU i = false → |F (p i.succ) - F (p i.castSucc)| ≤ ε * (p i.succ - p i.castSucc))}
    have ha_S : a ∈ S := ⟨⟨le_rfl, hat.le⟩, 0, fun _ ↦ a, fun i ↦ Fin.elim0 i, rfl, rfl,
      fun _ _ _ ↦ le_rfl, fun i ↦ Fin.elim0 i⟩
    have hS_bd : ∀ x ∈ S, |F x| ≤ ε / 2 + ε * (t - a) := by
      rintro x ⟨hx_Icc, m, p, inU, hp0, hpm, hp_mono, hp_step⟩
      let T₁ : Finset (Fin m) := Finset.univ.filter fun i ↦ inU i = true
      let k := T₁.card
      let e : Fin k ≃ T₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe T₁)).symm
      let u : Fin k → ℝ := fun j ↦ p (e j).1.castSucc
      let v : Fin k → ℝ := fun j ↦ p (e j).1.succ
      have huv : ∀ j : Fin k, a ≤ u j ∧ u j ≤ v j ∧ v j ≤ b := fun j ↦ by
        refine ⟨?_, hp_mono (Fin.castSucc_le_succ _), ?_⟩
        · rw [← hp0]; exact hp_mono (Fin.zero_le _)
        · have hle : p (e j).1.succ ≤ p ⟨m, Nat.lt_succ_self m⟩ := hp_mono (Fin.le_last _)
          rw [hpm] at hle
          exact hle.trans (hx_Icc.2.trans ht.2)
      have hdisj : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
          Disjoint (Ioo (u j₁) (v j₁)) (Ioo (u j₂) (v j₂)) := by
        intro j₁ j₂ hij
        have hne : (e j₁).1 ≠ (e j₂).1 := fun heq ↦ hij (e.injective (Subtype.ext heq))
        rw [Set.disjoint_left]
        intro y hy1 hy2
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · have hle : v j₁ ≤ u j₂ := hp_mono (Nat.succ_le_of_lt hlt)
          linarith [hy1.2, hy2.1]
        · have hle : v j₂ ≤ u j₁ := hp_mono (Nat.succ_le_of_lt hlt)
          linarith [hy1.1, hy2.2]
      have hsub_U : ∀ j : Fin k, Ioo (u j) (v j) ⊆ U := fun j ↦
        (hp_step (e j).1).1 (Finset.mem_filter.mp (e j).2).2
      have hlen : ∑ j : Fin k, (v j - u j) < δ := by
        have hvol_eq : ENNReal.ofReal (∑ j : Fin k, (v j - u j)) =
            volume (⋃ j : Fin k, Ioo (u j) (v j)) := by
          rw [measure_iUnion hdisj (fun _ ↦ measurableSet_Ioo), tsum_fintype,
            ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ sub_nonneg.mpr (huv j).2.1)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Real.volume_Ioo]
        have hlt_enn : ENNReal.ofReal (∑ j : Fin k, (v j - u j)) < ENNReal.ofReal δ :=
          hvol_eq ▸ (measure_mono (Set.iUnion_subset hsub_U)).trans_lt hU_vol
        exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp hlt_enn
      have hsum₁ : ∑ i ∈ T₁, |F (p i.succ) - F (p i.castSucc)| < ε / 2 := by
        have hsum_eq : ∑ i ∈ T₁, |F (p i.succ) - F (p i.castSucc)| =
            ∑ j : Fin k, |F (v j) - F (u j)| := by
          rw [← Finset.sum_coe_sort T₁]
          exact (Equiv.sum_comp e (fun i : T₁ ↦ |F (p i.1.succ) - F (p i.1.castSucc)|)).symm
        rw [hsum_eq]
        exact hAC k u v huv hdisj hlen
      let pExt : ℕ → ℝ := fun i ↦ if hi : i < m + 1 then p ⟨i, hi⟩ else 0
      have hpExt_m : pExt m = x := by simp [pExt, hpm]
      have hpExt_0 : pExt 0 = a := by simp [pExt, hp0]
      have hsum₂ : ∑ i ∈ Finset.univ \ T₁, |F (p i.succ) - F (p i.castSucc)| ≤ ε * (t - a) := by
        calc ∑ i ∈ Finset.univ \ T₁, |F (p i.succ) - F (p i.castSucc)|
            ≤ ∑ i ∈ Finset.univ \ T₁, ε * (p i.succ - p i.castSucc) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hnot : inU i ≠ true := fun h ↦
                (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              exact (hp_step i).2 (Bool.eq_false_iff.mpr hnot)
          _ ≤ ∑ i : Fin m, ε * (p i.succ - p i.castSucc) :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun i _ _ ↦
                mul_nonneg hε.le (sub_nonneg.mpr (hp_mono (Fin.castSucc_le_succ i)))
          _ = ε * (x - a) := by
              rw [← Finset.mul_sum]
              have hcongr : ∑ i : Fin m, (p i.succ - p i.castSucc) =
                  ∑ i : Fin m, (pExt (i.1 + 1) - pExt i.1) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                have h1 : i.1 + 1 < m + 1 := by omega
                have h0 : i.1 < m + 1 := by omega
                simp only [pExt, h1, h0, ↓reduceDIte]
                rfl
              rw [hcongr, sum_fin_sub pExt m, hpExt_m, hpExt_0]
          _ ≤ ε * (t - a) := mul_le_mul_of_nonneg_left (sub_le_sub_right hx_Icc.2 a) hε.le
      have htri : |F x| ≤ ∑ i : Fin m, |F (p i.succ) - F (p i.castSucc)| := by
        have htelesc : F x - F a = ∑ i : Fin m, (F (p i.succ) - F (p i.castSucc)) := by
          have hcongr : ∑ i : Fin m, (F (p i.succ) - F (p i.castSucc)) =
              ∑ i : Fin m, (F (pExt (i.1 + 1)) - F (pExt i.1)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have h1 : i.1 + 1 < m + 1 := by omega
            have h0 : i.1 < m + 1 := by omega
            simp only [pExt, h1, h0, ↓reduceDIte]
            rfl
          rw [hcongr, sum_fin_sub (fun i ↦ F (pExt i)) m, hpExt_m, hpExt_0]
        rw [← sub_zero (F x), ← hFa, htelesc]
        exact Finset.abs_sum_le_sum_abs _ _
      have hsplit : ∑ i : Fin m, |F (p i.succ) - F (p i.castSucc)| =
          (∑ i ∈ T₁, |F (p i.succ) - F (p i.castSucc)|) +
            ∑ i ∈ Finset.univ \ T₁, |F (p i.succ) - F (p i.castSucc)| :=
        (Finset.sum_sdiff (Finset.subset_univ T₁)).symm.trans (add_comm _ _)
      linarith
    let s : ℝ := sSup S
    have hS_bdd : BddAbove S := ⟨t, fun _ hx ↦ hx.1.2⟩
    have hs_Icc : s ∈ Icc a t := ⟨le_csSup hS_bdd ha_S, csSup_le ⟨a, ha_S⟩ fun _ hx ↦ hx.1.2⟩
    have extend_S : ∀ (x₀ s' : ℝ), x₀ ∈ S → x₀ ≤ s' → s' ≤ t →
        ((Ioo x₀ s' ⊆ U) ∨ |F s' - F x₀| ≤ ε * (s' - x₀)) → s' ∈ S := by
      rintro x₀ s' ⟨hx₀_Icc, m, p, inU, hp0, hpm, hp_mono, hp_step⟩ hx₀s hs't hchoice
      let p' : Fin (m + 2) → ℝ := fun j ↦ if hj : j.1 < m + 1 then p ⟨j.1, hj⟩ else s'
      let dec := Classical.propDecidable (Ioo x₀ s' ⊆ U)
      let inU' : Fin (m + 1) → Bool := fun i ↦
        if hi : i.1 < m then inU ⟨i.1, hi⟩ else @decide (Ioo x₀ s' ⊆ U) dec
      refine ⟨⟨hx₀_Icc.1.trans hx₀s, hs't⟩, m + 1, p', inU', ?_, ?_, ?_, ?_⟩
      · simp [p', hp0]
      · simp [p']
      · intro j₁ j₂ hj
        by_cases hj₂ : j₂.1 < m + 1
        · have hj₁ : j₁.1 < m + 1 := lt_of_le_of_lt hj hj₂
          simp only [p', hj₁, hj₂, ↓reduceDIte]
          exact hp_mono (Fin.mk_le_mk.mpr hj)
        · by_cases hj₁ : j₁.1 < m + 1
          · simp only [p', hj₁, hj₂, ↓reduceDIte]
            have hle : p ⟨j₁.1, hj₁⟩ ≤ p ⟨m, Nat.lt_succ_self m⟩ :=
              hp_mono (Fin.mk_le_mk.mpr (by omega))
            rw [hpm] at hle
            exact hle.trans hx₀s
          · simp only [p', hj₁, hj₂, ↓reduceDIte, le_rfl]
      · intro i
        by_cases hi : i.1 < m
        · have hi0 : i.castSucc.1 < m + 1 := by simp only [Fin.val_castSucc]; omega
          have hi1 : i.succ.1 < m + 1 := by simp only [Fin.val_succ]; omega
          have hp0_eq : p' i.castSucc = p (Fin.castSucc ⟨i.1, hi⟩) := by
            simp only [p', hi0, ↓reduceDIte]; rfl
          have hp1_eq : p' i.succ = p (Fin.succ ⟨i.1, hi⟩) := by
            simp only [p', hi1, ↓reduceDIte]; rfl
          have hinU : inU' i = inU ⟨i.1, hi⟩ := by simp only [inU', hi, ↓reduceDIte]
          rw [hp0_eq, hp1_eq, hinU]
          exact hp_step ⟨i.1, hi⟩
        · have hi_eq : i.1 = m := by omega
          have hi0 : i.castSucc.1 < m + 1 := by simp only [Fin.val_castSucc]; omega
          have hi1 : ¬ (i.succ.1 < m + 1) := by simp only [Fin.val_succ]; omega
          have hp0_eq : p' i.castSucc = x₀ := by
            dsimp only [p']
            simp [hi_eq, hpm]
          have hp1_eq : p' i.succ = s' := by simp only [p', hi1, ↓reduceDIte]
          have hinU : inU' i = @decide (Ioo x₀ s' ⊆ U) dec := by
            simp only [inU', hi, ↓reduceDIte]
          rw [hp0_eq, hp1_eq, hinU]
          refine ⟨fun ht_sub ↦ of_decide_eq_true ht_sub, fun hf_sub ↦ ?_⟩
          have hnot : ¬ (Ioo x₀ s' ⊆ U) := of_decide_eq_false hf_sub
          exact hchoice.resolve_left hnot
    have hs_eq_t : s = t := by
      by_contra hne
      have hst : s < t := lt_of_le_of_ne hs_Icc.2 hne
      have hex_close : ∀ r > (0 : ℝ), ∃ x₀ ∈ S, s - r < x₀ ∧ x₀ ≤ s := by
        intro r hr
        obtain ⟨x₀, hx₀, hx₀_gt⟩ := exists_lt_of_lt_csSup ⟨a, ha_S⟩ (sub_lt_self s hr)
        exact ⟨x₀, hx₀, hx₀_gt, le_csSup hS_bdd hx₀⟩
      by_cases hsU : s ∈ U
      · obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hU_open s hsU
        obtain ⟨x₀, hx₀_S, hx₀_gt, hx₀_le⟩ := hex_close r hr
        let s' := min t (s + r / 2)
        have hs'_gt : s < s' := lt_min hst (by linarith)
        have hs'_le : s' ≤ t := min_le_left _ _
        have hIoo_sub : Ioo x₀ s' ⊆ U := fun y hy ↦ hr_sub <| Metric.mem_ball.mpr <| by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [hy.1], by linarith [hy.2, min_le_right t (s + r / 2)]⟩
        have hs'_S : s' ∈ S :=
          extend_S x₀ s' hx₀_S (hx₀_le.trans hs'_gt.le) hs'_le (Or.inl hIoo_sub)
        have : s' ≤ s := le_csSup hS_bdd hs'_S
        linarith
      · have has : a < s := lt_of_le_of_ne hs_Icc.1 fun h ↦ hsU (h ▸ ha_U)
        have hs_Ioo : s ∈ Ioo a b := ⟨has, hst.trans_le ht.2⟩
        have hs_nZ : s ∉ Z := fun hz ↦ hsU (hZU hz)
        have hs_deriv : HasDerivAt F 0 s := by
          by_contra hnd
          exact hs_nZ ⟨hs_Ioo, hnd⟩
        have hslope := hasDerivAt_iff_tendsto_slope.mp hs_deriv
        obtain ⟨r, hr, hr_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope ε hε
        obtain ⟨x₀, hx₀_S, hx₀_gt, hx₀_le⟩ := hex_close r hr
        let s' := min t (s + r / 2)
        have hs'_gt : s < s' := lt_min hst (by linarith)
        have hs'_le : s' ≤ t := min_le_left _ _
        have hbd1 : |F s - F x₀| ≤ ε * (s - x₀) := by
          rcases eq_or_lt_of_le hx₀_le with rfl | hx₀_lt
          · simp
          · have hdist : dist x₀ s < r := by
              rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx₀_lt)]; linarith
            have hsl := hr_bd hx₀_lt.ne hdist
            rw [slope_def_field, Real.dist_eq, sub_zero, abs_div,
              abs_of_neg (sub_neg.mpr hx₀_lt), neg_sub] at hsl
            have := (div_lt_iff₀ (sub_pos.mpr hx₀_lt)).mp hsl
            rw [abs_sub_comm] at this
            exact this.le
        have hbd2 : |F s' - F s| ≤ ε * (s' - s) := by
          have hdist : dist s' s < r := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs'_gt)]
            linarith [min_le_right t (s + r / 2)]
          have hsl := hr_bd hs'_gt.ne' hdist
          rw [slope_def_field, Real.dist_eq, sub_zero, abs_div,
            abs_of_pos (sub_pos.mpr hs'_gt)] at hsl
          exact ((div_lt_iff₀ (sub_pos.mpr hs'_gt)).mp hsl).le
        have hbd_tot : |F s' - F x₀| ≤ ε * (s' - x₀) := by
          calc |F s' - F x₀| = |(F s' - F s) + (F s - F x₀)| := by ring_nf
            _ ≤ |F s' - F s| + |F s - F x₀| := abs_add_le _ _
            _ ≤ ε * (s' - s) + ε * (s - x₀) := add_le_add hbd2 hbd1
            _ = ε * (s' - x₀) := by ring
        have hs'_S : s' ∈ S := extend_S x₀ s' hx₀_S (hx₀_le.trans hs'_gt.le) hs'_le (Or.inr hbd_tot)
        have : s' ≤ s := le_csSup hS_bdd hs'_S
        linarith
    refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    have hct := Metric.continuousWithinAt_iff.mp (hF_cont t ht) η hη
    obtain ⟨r, hr, hr_bd⟩ := hct
    have hlt_sup : t - r < sSup S := by rw [show sSup S = t from hs_eq_t]; exact sub_lt_self t hr
    obtain ⟨x₀, hx₀_S, hx₀_gt⟩ := exists_lt_of_lt_csSup ⟨a, ha_S⟩ hlt_sup
    have hx₀_le : x₀ ≤ t := hx₀_S.1.2
    have hx₀_Icc : x₀ ∈ Icc a b := ⟨hx₀_S.1.1, hx₀_le.trans ht.2⟩
    have hdist : dist x₀ t < r := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx₀_le)]
      linarith
    have hFt_x₀ : |F x₀ - F t| < η := by simpa only [Real.dist_eq] using hr_bd hx₀_Icc hdist
    have hFx₀_bd : |F x₀| ≤ ε / 2 + ε * (t - a) := hS_bd x₀ hx₀_S
    calc |F t| = |F x₀ - (F x₀ - F t)| := by ring_nf
      _ ≤ |F x₀| + |F x₀ - F t| := abs_sub _ _
      _ < ε / 2 + ε * (t - a) + η := add_lt_add_of_le_of_lt hFx₀_bd hFt_x₀
  have h0 : |F t| ≤ 0 := by
    by_contra hgt
    push Not at hgt
    let ε := |F t| / (2 * (1 + (t - a)))
    have hε : 0 < ε := div_pos hgt (by linarith [hat])
    have hbd := h_eps ε hε
    have hlt : ε / 2 + ε * (t - a) < |F t| := by
      have : ε * (1 / 2 + (t - a)) < ε * (1 + (t - a)) :=
        mul_lt_mul_of_pos_left (by linarith) hε
      have heq : ε * (1 + (t - a)) = |F t| / 2 := by
        dsimp only [ε]
        have hne : 1 + (t - a) ≠ 0 := by linarith [hat]
        field_simp [hne]
      linarith
    linarith
  exact abs_nonpos_iff.mp h0

/-- Lebesgue's Fundamental Theorem of Calculus for `IsAbsContOn`:
if `IsAbsContOn g a b` and $a \le b$, then $g' \in L^1(a, b)$ and
$g(t) = g(a) + \int_a^t g'(\tau)\,d\tau$ for all $t \in [a, b]$. -/
theorem IsAbsContOn.integral_deriv_eq_sub {g : ℝ → ℝ} {a b : ℝ}
    (hg : IsAbsContOn g a b) (hab : a ≤ b) :
    IntervalIntegrable (deriv g) volume a b ∧
      ∀ t ∈ Icc a b, g t - g a = ∫ τ in a..t, deriv g τ := by
  obtain ⟨_, hg'_int⟩ := hg.ae_differentiableAt_and_integrableOn_deriv hab
  have hh : IntervalIntegrable (deriv g) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr hg'_int
  refine ⟨hh, fun t ht ↦ ?_⟩
  let G : ℝ → ℝ := fun s ↦ ∫ τ in a..s, deriv g τ
  let F : ℝ → ℝ := fun s ↦ g s - g a - G s
  have hF_ac : IsAbsContOn F a b :=
    (hg.sub (isAbsContOn_const (g a) a b)).sub (isAbsContOn_intervalIntegral hab hh)
  have hFa : F a = 0 := by simp [F, G]
  let h₁ : ℝ → ℝ := (Ioo a b).indicator (deriv g)
  have hh₁_int : Integrable h₁ volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hg'_int
  have havg := (IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_average
    hh₁_int.locallyIntegrable
  have hG_deriv : ∀ᵐ x ∂(volume.restrict (Ioo a b)), HasDerivAt G (deriv g x) x := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [havg] with x hx_avg hx_mem
    have hx_eq : h₁ x = deriv g x := indicator_of_mem hx_mem _
    rw [hx_eq] at hx_avg
    have h_right : Tendsto (slope G x) (𝓝[>] x) (𝓝 (deriv g x)) := by
      have hcomp := hx_avg.comp (Real.tendsto_Icc_vitaliFamily_right x)
      refine hcomp.congr' ?_
      have hev : Ioo x b ∈ 𝓝[>] x := Ioo_mem_nhdsGT hx_mem.2
      filter_upwards [hev] with y hy
      have hxy : x < y := hy.1
      have hsub : Icc x y ⊆ Ioo a b := fun z hz ↦
        ⟨hx_mem.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
      have hvol : volume.real (Icc x y) = y - x := by
        rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy.le)]
      have hint_eq : ∫ τ in Icc x y, h₁ τ = ∫ τ in x..y, deriv g τ := by
        rw [setIntegral_congr_fun measurableSet_Icc (fun τ hτ ↦ indicator_of_mem (hsub hτ) _)]
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hxy.le]
      have hax : IntervalIntegrable (deriv g) volume a x := by
        refine hh.mono_set ?_
        rw [uIcc_of_le hab, uIcc_of_le hx_mem.1.le]
        exact Icc_subset_Icc le_rfl hx_mem.2.le
      have hxy_int : IntervalIntegrable (deriv g) volume x y := by
        refine hh.mono_set ?_
        rw [uIcc_of_le hab, uIcc_of_le hxy.le]
        exact Icc_subset_Icc hx_mem.1.le hy.2.le
      have hG_diff : G y - G x = ∫ τ in x..y, deriv g τ := by
        dsimp only [G]
        rw [← intervalIntegral.integral_add_adjacent_intervals hax hxy_int, add_sub_cancel_left]
      rw [Function.comp_apply, setAverage_eq, hvol, hint_eq, ← hG_diff, smul_eq_mul,
        slope_def_field, div_eq_inv_mul]
    have h_left : Tendsto (slope G x) (𝓝[<] x) (𝓝 (deriv g x)) := by
      have hcomp := hx_avg.comp (Real.tendsto_Icc_vitaliFamily_left x)
      refine hcomp.congr' ?_
      have hev : Ioo a x ∈ 𝓝[<] x := Ioo_mem_nhdsLT hx_mem.1
      filter_upwards [hev] with y hy
      have hyx : y < x := hy.2
      have hsub : Icc y x ⊆ Ioo a b := fun z hz ↦
        ⟨lt_of_lt_of_le hy.1 hz.1, lt_of_le_of_lt hz.2 hx_mem.2⟩
      have hvol : volume.real (Icc y x) = x - y := by
        rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hyx.le)]
      have hint_eq : ∫ τ in Icc y x, h₁ τ = ∫ τ in y..x, deriv g τ := by
        rw [setIntegral_congr_fun measurableSet_Icc (fun τ hτ ↦ indicator_of_mem (hsub hτ) _)]
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hyx.le]
      have hay : IntervalIntegrable (deriv g) volume a y := by
        refine hh.mono_set ?_
        rw [uIcc_of_le hab, uIcc_of_le hy.1.le]
        exact Icc_subset_Icc le_rfl (hyx.le.trans hx_mem.2.le)
      have hyx_int : IntervalIntegrable (deriv g) volume y x := by
        refine hh.mono_set ?_
        rw [uIcc_of_le hab, uIcc_of_le hyx.le]
        exact Icc_subset_Icc hy.1.le hx_mem.2.le
      have hG_diff : G x - G y = ∫ τ in y..x, deriv g τ := by
        dsimp only [G]
        rw [← intervalIntegral.integral_add_adjacent_intervals hay hyx_int, add_sub_cancel_left]
      have hslope_eq : (x - y)⁻¹ * (G x - G y) = (G y - G x) / (y - x) := by
        rw [← neg_sub y x, inv_neg, neg_mul, ← mul_neg, neg_sub, div_eq_inv_mul]
      rw [Function.comp_apply, setAverage_eq, hvol, hint_eq, ← hG_diff, smul_eq_mul,
        slope_def_field, hslope_eq]
    exact hasDerivAt_iff_tendsto_slope_left_right.mpr ⟨h_left, h_right⟩
  have ⟨hg_diff, _⟩ := hg.ae_differentiableAt_and_integrableOn_deriv hab
  have hF_deriv : ∀ᵐ x ∂(volume.restrict (Ioo a b)), HasDerivAt F 0 x := by
    filter_upwards [hg_diff, hG_deriv] with x hdg hdG
    have h1 : HasDerivAt (fun s ↦ g s - g a) (deriv g x) x :=
      hdg.hasDerivAt.sub_const (g a)
    convert h1.sub hdG using 1
    exact (sub_self (deriv g x)).symm
  have hFt := eq_zero_of_isAbsContOn_of_ae_hasDerivAt_zero hF_ac hab hFa hF_deriv t ht
  dsimp only [F, G] at hFt
  linarith

/-- Characterization of `IsAbsContOn g a b` (Lebesgue FTC): for $a \le b$, $g \in AC[a, b]$ if
and only if there exists $h \in L^1(a, b)$ with $g(t) = g(a) + \int_a^t h(\tau)\,d\tau$ on
$[a, b]$. -/
theorem isAbsContOn_iff_exists_intervalIntegrable {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    IsAbsContOn g a b ↔
      ∃ h : ℝ → ℝ, IntervalIntegrable h volume a b ∧
        ∀ t ∈ Icc a b, g t = g a + ∫ τ in a..t, h τ := by
  constructor
  · intro hg
    obtain ⟨hh, heq⟩ := hg.integral_deriv_eq_sub hab
    exact ⟨deriv g, hh, fun t ht ↦ by linarith [heq t ht]⟩
  · rintro ⟨h, hh, heq⟩
    have hint : IsAbsContOn (fun t ↦ g a + ∫ τ in a..t, h τ) a b :=
      (isAbsContOn_const (g a) a b).add (isAbsContOn_intervalIntegral hab hh)
    exact hint.congr fun t ht ↦ (heq t ht).symm

/-- Sufficient criterion for `IsAbsContOn`: if $g$ is continuous on $[a, b]$, has derivative $g'$ on
$(a, b)$, and $g' \in L^1(a, b)$, then `IsAbsContOn g a b`. -/
theorem isAbsContOn_of_continuousOn_hasDerivAt_intervalIntegrable {g g' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn g (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hint : IntervalIntegrable g' volume a b) : IsAbsContOn g a b := by
  rw [isAbsContOn_iff_exists_intervalIntegrable hab]
  refine ⟨g', hint, fun t ht ↦ ?_⟩
  have ht_sub : IntervalIntegrable g' volume a t := by
    refine hint.mono_set ?_
    rw [uIcc_of_le hab, uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hcont.mono (Icc_subset_Icc le_rfl ht.2))
    (fun x hx ↦ hderiv x ⟨hx.1, hx.2.trans_le ht.2⟩) ht_sub
  linarith

/-- Sufficient criterion for `IsAbsContOn`: if $g$ is continuous on $[a, b]$ and $C^1$ on $(a, b)$
with `deriv g` integrable on $(a, b)$ (or in particular $C^1$ on $[a, b]$), then `IsAbsContOn`. -/
theorem isAbsContOn_of_continuousOn_contDiffOn {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn g (Icc a b)) (hc1 : ContDiffOn ℝ 1 g (Icc a b)) :
    IsAbsContOn g a b := by
  have hderiv : ∀ x ∈ Ioo a b, HasDerivAt g (deriv g x) x := fun x hx ↦
    ((hc1.differentiableOn one_ne_zero x (Ioo_subset_Icc_self hx)).differentiableAt
      (Icc_mem_nhds hx.1 hx.2)).hasDerivAt
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [IsAbsContOn]
    intro ε hε
    refine ⟨1, zero_lt_one, fun m u v huv _ _ ↦ ?_⟩
    have heq0 : ∀ i, u i = a ∧ v i = a := fun i ↦
      ⟨le_antisymm ((huv i).2.1.trans (huv i).2.2) (huv i).1,
       le_antisymm (huv i).2.2 ((huv i).1.trans (huv i).2.1)⟩
    have hsum0 : ∑ i, |g (v i) - g (u i)| = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [(heq0 i).1, (heq0 i).2, sub_self, abs_zero]
    rwa [hsum0]
  · have hc_deriv' : ContinuousOn (derivWithin g (Icc a b)) (Icc a b) :=
      hc1.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
    have hint_within : IntervalIntegrable (derivWithin g (Icc a b)) volume a b :=
      hc_deriv'.intervalIntegrable_of_Icc hab
    have hint : IntervalIntegrable (deriv g) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hint_within ⊢
      refine hint_within.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
      have hda := ((hc1.differentiableOn one_ne_zero x (Ioo_subset_Icc_self hx)).differentiableAt
        (Icc_mem_nhds hx.1 hx.2)).hasDerivAt
      exact hda.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hlt) x (Ioo_subset_Icc_self hx))
    exact isAbsContOn_of_continuousOn_hasDerivAt_intervalIntegrable hab hcont hderiv hint

end AbsContFTC

/-! ### $\psi$-Absolutely Continuous Spaces $AC_\psi^n[a, b]$ -/

section PsiAbsContDef

/-- A function $f : \mathbb{R} \to \mathbb{R}$ belongs to the $\psi$-absolutely continuous space
$AC_\psi^n[a, b]$ (`IsPsiAbsContOn n ψ f a b`) if $f$ is continuous on $[a, b]$ (when $n = 0$), or
for $n = m + 1$, every iterated $\psi$-derivative $f_\psi^{[k]}$ ($0 \le k \le m$) is
absolutely continuous on $[a, b]$ and differentiable on $(a, b)$ for $k < m$. -/
def IsPsiAbsContOn (n : ℕ) (ψ : ℝ → ℝ) (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  match n with
  | 0 => ContinuousOn f (Icc a b)
  | m + 1 =>
    (∀ k ≤ m, IsAbsContOn (iteratedPsiDeriv k ψ f) a b) ∧
      (∀ k < m, DifferentiableOn ℝ (iteratedPsiDeriv k ψ f) (Ioo a b))

lemma isPsiAbsContOn_def (n : ℕ) (ψ : ℝ → ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    IsPsiAbsContOn n ψ f a b =
      match n with
      | 0 => ContinuousOn f (Icc a b)
      | m + 1 =>
        (∀ k ≤ m, IsAbsContOn (iteratedPsiDeriv k ψ f) a b) ∧
          (∀ k < m, DifferentiableOn ℝ (iteratedPsiDeriv k ψ f) (Ioo a b)) := by
  rfl

theorem isPsiAbsContOn_one_iff (ψ f : ℝ → ℝ) (a b : ℝ) :
    IsPsiAbsContOn 1 ψ f a b ↔ IsAbsContOn f a b := by
  rw [IsPsiAbsContOn]
  constructor
  · intro ⟨h, _⟩; simpa using h 0 le_rfl
  · intro h; refine ⟨fun k hk ↦ ?_, fun k hk ↦ by omega⟩
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    simpa using h

/-- For $n = m + 1$, `IsPsiAbsContOn (m + 1) ψ f a b` yields `IsAbsContOn` on `iteratedPsiDeriv k`
for all $k \le m$. -/
theorem IsPsiAbsContOn.isAbsContOn {m : ℕ} {ψ f : ℝ → ℝ} {a b : ℝ}
    (hf : IsPsiAbsContOn (m + 1) ψ f a b) {k : ℕ} (hk : k ≤ m) :
    IsAbsContOn (iteratedPsiDeriv k ψ f) a b := by
  rw [IsPsiAbsContOn] at hf
  exact hf.1 k hk

/-- For $n = m + 1$, `IsPsiAbsContOn (m + 1) ψ f a b` yields `ContinuousOn` on `iteratedPsiDeriv k`
for all $k \le m$. -/
theorem IsPsiAbsContOn.continuousOn {m : ℕ} {ψ f : ℝ → ℝ} {a b : ℝ}
    (hf : IsPsiAbsContOn (m + 1) ψ f a b) {k : ℕ} (hk : k ≤ m) :
    ContinuousOn (iteratedPsiDeriv k ψ f) (Icc a b) :=
  (hf.isAbsContOn hk).continuousOn

/-- For $n = m + 1$, `IsPsiAbsContOn (m + 1) ψ f a b` yields `DifferentiableOn` on $(a, b)$ for
`iteratedPsiDeriv k` with $k < m$. -/
theorem IsPsiAbsContOn.differentiableOn {m : ℕ} {ψ f : ℝ → ℝ} {a b : ℝ}
    (hf : IsPsiAbsContOn (m + 1) ψ f a b) {k : ℕ} (hk : k < m) :
    DifferentiableOn ℝ (iteratedPsiDeriv k ψ f) (Ioo a b) := by
  rw [IsPsiAbsContOn] at hf
  exact hf.2 k hk

/-- Restriction of `IsPsiAbsContOn` to a compact subinterval $[a', b'] \subseteq [a, b]$. -/
theorem IsPsiAbsContOn.mono {n : ℕ} {ψ f : ℝ → ℝ} {a b a' b' : ℝ}
    (hf : IsPsiAbsContOn n ψ f a b) (ha : a ≤ a') (hb : b' ≤ b) :
    IsPsiAbsContOn n ψ f a' b' := by
  cases n with
  | zero =>
    rw [IsPsiAbsContOn] at hf ⊢
    exact hf.mono (Icc_subset_Icc ha hb)
  | succ m =>
    rw [IsPsiAbsContOn] at hf ⊢
    exact ⟨fun k hk ↦ (hf.1 k hk).mono ha hb,
      fun k hk ↦ (hf.2 k hk).mono (Ioo_subset_Ioo ha hb)⟩

/-- Every `IsPsiAbsContOn (m + 1) ψ f a b` with `IsIncreasingC1On a b ψ` ($a < b$) satisfies
`HasDerivAt (iteratedPsiDeriv k ψ f) (deriv ψ t * iteratedPsiDeriv (k + 1) ψ f t) t` on $(a, b)$
for all $k < m$. -/
theorem IsPsiAbsContOn.hasDerivAt_iteratedPsiDeriv {m : ℕ} {ψ f : ℝ → ℝ} {a b : ℝ}
    (hψ : IsIncreasingC1On a b ψ) (hf : IsPsiAbsContOn (m + 1) ψ f a b)
    (k : ℕ) (hk : k < m) :
    ∀ t ∈ Ioo a b,
      HasDerivAt (iteratedPsiDeriv k ψ f) (deriv ψ t * iteratedPsiDeriv (k + 1) ψ f t) t := by
  intro t ht
  have hd : HasDerivAt (iteratedPsiDeriv k ψ f) (deriv (iteratedPsiDeriv k ψ f) t) t :=
    ((hf.differentiableOn hk t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
  have hmul : deriv ψ t * iteratedPsiDeriv (k + 1) ψ f t = deriv (iteratedPsiDeriv k ψ f) t := by
    rw [iteratedPsiDeriv_succ, psiDeriv_def, smul_eq_mul]
    have hpos : deriv ψ t ≠ 0 := (hψ.deriv_pos ht).ne'
    field_simp [hpos]
  rwa [hmul]

/-- Textbook constructor for `IsPsiAbsContOn (m + 1) ψ f a b`: it suffices that `ψ` is
increasing $C^1$ on $[a, b]$ ($a < b$), `iteratedPsiDeriv k ψ f` is continuous on $[a, b]$ and
differentiable on $(a, b)$ for all $k < m$, and `iteratedPsiDeriv m ψ f` is `IsAbsContOn` on
$[a, b]$. -/
theorem isPsiAbsContOn_of_isAbsContOn_top {m : ℕ} {ψ f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hψ : IsIncreasingC1On a b ψ)
    (hcont : ∀ k < m, ContinuousOn (iteratedPsiDeriv k ψ f) (Icc a b))
    (hdiff : ∀ k < m, DifferentiableOn ℝ (iteratedPsiDeriv k ψ f) (Ioo a b))
    (htop : IsAbsContOn (iteratedPsiDeriv m ψ f) a b) :
    IsPsiAbsContOn (m + 1) ψ f a b := by
  rw [IsPsiAbsContOn]
  refine ⟨fun k hk ↦ ?_, hdiff⟩
  have hcont_le : ∀ j ≤ m, ContinuousOn (iteratedPsiDeriv j ψ f) (Icc a b) := fun j hj ↦ by
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact htop.continuousOn
    · exact hcont j hlt
  rcases eq_or_lt_of_le hk with rfl | hlt
  · exact htop
  · have hderiv_cont : ContinuousOn (fun t ↦ derivWithin ψ (Icc a b) t *
        iteratedPsiDeriv (k + 1) ψ f t) (Icc a b) :=
      (hψ.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).mul
        (hcont_le (k + 1) hlt)
    have hint_within : IntervalIntegrable (fun t ↦ derivWithin ψ (Icc a b) t *
        iteratedPsiDeriv (k + 1) ψ f t) volume a b :=
      hderiv_cont.intervalIntegrable_of_Icc hab.le
    have hint : IntervalIntegrable (fun t ↦ deriv ψ t *
        iteratedPsiDeriv (k + 1) ψ f t) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le] at hint_within ⊢
      exact hint_within.congr_fun (fun t ht ↦ by rw [hψ.deriv_eq_derivWithin ht]) measurableSet_Ioo
    refine isAbsContOn_of_continuousOn_hasDerivAt_intervalIntegrable hab.le (hcont k hlt)
      (fun t ht ↦ ?_) hint
    have hd := ((hdiff k hlt t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
    have hmul : deriv ψ t * iteratedPsiDeriv (k + 1) ψ f t = deriv (iteratedPsiDeriv k ψ f) t := by
      rw [iteratedPsiDeriv_succ, psiDeriv_def, smul_eq_mul]
      have hpos : deriv ψ t ≠ 0 := (hψ.deriv_pos ht).ne'
      field_simp [hpos]
    rwa [hmul]

end PsiAbsContDef

end Papers.arxiv_2402_10319
