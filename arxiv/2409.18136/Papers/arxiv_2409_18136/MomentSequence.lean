module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ognyan Kounchev, Hermann Render, and Tsvetomir Tsachev, "Inequalities for exponential polynomials
with applications to moment sequences", arXiv:2409.18136 (arXiv:2409.18136v1),
https://arxiv.org/abs/2409.18136v1 (DOI: https://doi.org/10.4310/arkiv.2026.v64.n2.a5).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2409_18136.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.ContinuousMap.Polynomial
import Papers.arxiv_2409_18136.ConvolutionAndMain

/-!
# Moment Sequences Associated to Fundamental Exponential Polynomials

Formalization of `ThmMain3`: if $\Phi_{\Lambda_n}$ is real-valued with
$\Phi_{\Lambda_n}^{(n+1)}(x) \ge 0$ on $[0, B]$, then for any finite Borel measure $\mu$ on
$[a, b]$ with $b - a \le B$, the shifted $\Phi$-moments
$s_k = \int_a^b k!\, \Phi_{\Lambda_n}^{(n-k)}(x - a)\, d\mu(x)$ ($k = 0, \dots, n$)
form a truncated Hausdorff-type moment sequence on $[a, b]$: there exists a finite Borel measure
$\nu$ supported on $[a, b]$ with $s_k = \int_a^b (t - a)^k\, d\nu(t)$ for all $k = 0, \dots, n$.

## Main declarations

- `Papers.arxiv_2409_18136.exists_measure_momentSeq_eq`:
  repaired `ThmMain3` (`\int_a^b (t - a)^k d\nu(t)` for $b - a \le B$).
- `Papers.arxiv_2409_18136.exists_measure_momentSeq_eq_zero_left`:
  unshifted $a = 0$ specialization on $[0, b]$.

## Source correspondence

- `main.tex` (`arXiv:2409.18136v1`):
  - Abstract (lines 97–106) and Section 1–2, `ThmMain3` (lines 271–283, 468–509).

## Formalization Notes

- `ThmMain3` (`main.tex` lines 271–283): the body statement prints $\int_a^b t^k\, d\nu(t)$
  instead of $\int_a^b (t - a)^k\, d\nu(t)$ (as in the Abstract and via the translation $t = x - a$
  used in the proof).
-/

public section

namespace Papers.arxiv_2409_18136

open scoped BigOperators CompactlySupported
open MeasureTheory

private theorem contDiff_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ ⊤ f) (k : ℕ) :
    ContDiff ℝ ⊤ (iteratedDeriv k f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv'

private theorem integrableOn_iteratedDeriv_fundamentalFun {n : ℕ} (Λ : Fin (n + 1) → ℂ)
    (k : ℕ) (a b : ℝ) (μ : Measure ℝ) (hμ : μ (Set.Icc a b) ≠ ⊤) :
    IntegrableOn
      (fun x : ℝ ↦ (Nat.factorial k : ℝ) *
        (iteratedDeriv (n - k) (fundamentalFun Λ) (x - a)).re)
      (Set.Icc a b) μ := by
  have hcont : Continuous
      (fun x : ℝ ↦ (Nat.factorial k : ℝ) *
        (iteratedDeriv (n - k) (fundamentalFun Λ) (x - a)).re) :=
    continuous_const.mul (Complex.continuous_re.comp
      ((contDiff_iteratedDeriv (contDiff_fundamentalFun Λ) (n - k)).continuous.comp
        (continuous_id.sub continuous_const)))
  have hfin : IsFiniteMeasure (μ.restrict (Set.Icc a b)) :=
    ⟨by simpa [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hμ⟩
  have hmem : IntegrableOn
      (fun x : ℝ ↦ (Nat.factorial k : ℝ) *
        (iteratedDeriv (n - k) (fundamentalFun Λ) (x - a)).re)
      (Set.Icc a b) (μ.restrict (Set.Icc a b)) :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  simpa [IntegrableOn, Measure.restrict_restrict measurableSet_Icc] using hmem

private noncomputable def momentFunctional {n : ℕ} (Λ : Fin (n + 1) → ℂ) (a b : ℝ)
    (μ : Measure ℝ) (R : Polynomial ℝ) : ℝ :=
  ∑ k : Fin (n + 1), R.coeff k.val *
    ∫ x in Set.Icc a b,
      (Nat.factorial k.val : ℝ) * (iteratedDeriv (n - k.val) (fundamentalFun Λ) (x - a)).re ∂μ

private theorem momentFunctional_add {n : ℕ} (Λ : Fin (n + 1) → ℂ) (a b : ℝ)
    (μ : Measure ℝ) (R₁ R₂ : Polynomial ℝ) :
    momentFunctional Λ a b μ (R₁ + R₂) =
      momentFunctional Λ a b μ R₁ + momentFunctional Λ a b μ R₂ := by
  simp only [momentFunctional, Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]

private theorem momentFunctional_smul {n : ℕ} (Λ : Fin (n + 1) → ℂ) (a b : ℝ)
    (μ : Measure ℝ) (r : ℝ) (R : Polynomial ℝ) :
    momentFunctional Λ a b μ (r • R) = r * momentFunctional Λ a b μ R := by
  simp only [momentFunctional, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_assoc,
    Finset.mul_sum]

private theorem integral_finset_sum_fun {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (μ : Measure ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfi : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    have hrec := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hadd_int : Integrable (fun x ↦ f i x + ∑ j ∈ s, f j x) μ := hfi.add hrec.1
    have hadd_eq : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; simp [Finset.sum_insert hi]
    refine ⟨hadd_eq ▸ hadd_int, ?_⟩
    simp_rw [Finset.sum_insert hi]
    rw [integral_add hfi hrec.1, hrec.2]

private theorem momentFunctional_eq_integral {n : ℕ} (Λ : Fin (n + 1) → ℂ) (a b : ℝ)
    (μ : Measure ℝ) (hμ : μ (Set.Icc a b) ≠ ⊤) (R : Polynomial ℝ) :
    momentFunctional Λ a b μ R =
      ∫ x in Set.Icc a b,
        ∑ k : Fin (n + 1), R.coeff k.val *
          ((Nat.factorial k.val : ℝ) *
            (iteratedDeriv (n - k.val) (fundamentalFun Λ) (x - a)).re) ∂μ := by
  simp only [momentFunctional]
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))), Integrable (fun x : ℝ ↦ R.coeff k.val *
      ((Nat.factorial k.val : ℝ) * (iteratedDeriv (n - k.val) (fundamentalFun Λ) (x - a)).re))
      (μ.restrict (Set.Icc a b)) :=
    fun k _ ↦ (integrableOn_iteratedDeriv_fundamentalFun Λ k.val a b μ hμ).const_mul (R.coeff k.val)
  rw [(integral_finset_sum_fun _ _ (μ.restrict (Set.Icc a b)) hint).2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← integral_const_mul]

private theorem poly_eq_of_eqOn_Icc {c : ℝ} (hc : 0 < c) {R₁ R₂ : Polynomial ℝ}
    (heq : ∀ y ∈ Set.Icc (0 : ℝ) c, R₁.eval y = R₂.eval y) : R₁ = R₂ := by
  classical
  by_contra hne
  have hdiff : R₁ - R₂ ≠ 0 := sub_ne_zero.mpr hne
  have hsub : Set.Icc (0 : ℝ) c ⊆ ((R₁ - R₂).roots.toFinset : Set ℝ) := by
    intro y hy
    refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdiff).mpr ?_)
    simp [Polynomial.eval_sub, heq y hy]
  exact (Set.Icc_infinite hc) ((R₁ - R₂).roots.toFinset.finite_toSet.subset hsub)

/-- Truncated moment sequence representation (`ThmMain3`, repaired): if $\Phi_{\Lambda_n}$
is real-valued and $\Phi_{\Lambda_n}^{(n+1)}(x) \ge 0$ on $[0, B]$, then for any $a, b \in
\mathbb{R}$ with $b - a \le B$ and any Borel measure $\mu$ finite on $[a, b]$, there exists a
finite Borel measure $\nu$ with support in $[a, b]$ such that
$\int_a^b k!\, \Phi_{\Lambda_n}^{(n-k)}(x - a)\, d\mu(x) = \int_a^b (t - a)^k\, d\nu(t)$
for all $k \in \{0, \dots, n\}$. -/
theorem exists_measure_momentSeq_eq {n : ℕ} (Λ : Fin (n + 1) → ℂ) {B : ℝ}
    (hreal : ∀ t : ℝ, (fundamentalFun Λ t).im = 0)
    (hderiv : ∀ t ∈ Set.Icc 0 B, 0 ≤ (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re)
    {a b : ℝ} (hba : b - a ≤ B)
    (μ : Measure ℝ) (hμ : μ (Set.Icc a b) ≠ ⊤) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν.support ⊆ Set.Icc a b ∧
      ∀ k : Fin (n + 1),
        ∫ x in Set.Icc a b,
            (Nat.factorial k.val : ℝ) *
              (iteratedDeriv (n - k.val) (fundamentalFun Λ) (x - a)).re ∂μ =
          ∫ t in Set.Icc a b, (t - a) ^ k.val ∂ν := by
  classical
  by_cases hab : a ≤ b
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · refine ⟨μ.restrict (Set.Icc a a), ?_, ?_, ?_⟩
      · exact ⟨by simpa [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hμ⟩
      · exact Measure.support_subset_of_isClosed isClosed_Icc (ae_iff.mpr (by simp))
      · intro k
        rw [Measure.restrict_restrict measurableSet_Icc, Set.inter_self]
        refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
        have hxa : x = a := by simp only [Set.Icc_self, Set.mem_singleton_iff] at hx; exact hx
        subst hxa
        rw [sub_self]
        rcases eq_or_ne k.val 0 with hk0 | hkne
        · simp [hk0, iteratedDeriv_fundamentalFun_zero_self]
        · have hlt_n : n - k.val < n := by omega
          simp [hkne, iteratedDeriv_fundamentalFun_zero_lt Λ hlt_n]
    · let c : ℝ := b - a
      have hc : 0 < c := sub_pos.mpr hlt
      let X := Set.Icc (0 : ℝ) c
      have : Nonempty X := ⟨⟨0, le_rfl, hc.le⟩⟩
      let S : PointedCone ℝ C(X, ℝ) :=
        { carrier := { f : C(X, ℝ) | ∀ y : X, 0 ≤ f y }
          zero_mem' := fun _ ↦ le_rfl
          add_mem' := fun hf hg y ↦ add_nonneg (hf y) (hg y)
          smul_mem' := fun ⟨_, hr⟩ _ hf y ↦ mul_nonneg hr (hf y) }
      let toCont : Polynomial ℝ →ₗ[ℝ] C(X, ℝ) :=
        { toFun := fun R ↦ R.toContinuousMapOn X
          map_add' := fun R₁ R₂ ↦ by ext y; simp [Polynomial.toContinuousMapOn_apply]
          map_smul' := fun r R ↦ by ext y; simp [Polynomial.toContinuousMapOn_apply] }
      let polySub : Submodule ℝ (Polynomial ℝ) :=
        { carrier := { R : Polynomial ℝ | R.natDegree ≤ n }
          zero_mem' := by simp
          add_mem' := fun h₁ h₂ ↦ (Polynomial.natDegree_add_le _ _).trans (max_le h₁ h₂)
          smul_mem' := fun r R hR ↦ (Polynomial.natDegree_smul_le r R).trans hR }
      let P : Submodule ℝ C(X, ℝ) := polySub.map toCont
      have hP_uniq : ∀ {R₁ R₂ : Polynomial ℝ}, toCont R₁ = toCont R₂ → R₁ = R₂ := by
        intro R₁ R₂ h
        refine poly_eq_of_eqOn_Icc hc fun y hy ↦ ?_
        have hy' := congrArg (fun f : C(X, ℝ) ↦ f ⟨y, hy⟩) h
        simpa [toCont, Polynomial.toContinuousMapOn_apply] using hy'
      let choosePoly : P → Polynomial ℝ := fun p ↦ Classical.choose (Submodule.mem_map.mp p.2)
      have hchoose_spec : ∀ p : P,
          choosePoly p ∈ polySub ∧ toCont (choosePoly p) = (p : C(X, ℝ)) :=
        fun p ↦ Classical.choose_spec (Submodule.mem_map.mp p.2)
      have hchoose_add : ∀ p₁ p₂ : P,
          choosePoly (p₁ + p₂) = choosePoly p₁ + choosePoly p₂ := fun p₁ p₂ ↦ by
        apply hP_uniq
        rw [map_add, (hchoose_spec (p₁ + p₂)).2, (hchoose_spec p₁).2, (hchoose_spec p₂).2]
        rfl
      have hchoose_smul : ∀ (r : ℝ) (p : P), choosePoly (r • p) = r • choosePoly p := fun r p ↦ by
        apply hP_uniq
        rw [map_smul, (hchoose_spec (r • p)).2, (hchoose_spec p).2]
        rfl
      let Lmap : P →ₗ[ℝ] ℝ :=
        { toFun := fun p ↦ momentFunctional Λ a b μ (choosePoly p)
          map_add' := fun p₁ p₂ ↦ by rw [hchoose_add, momentFunctional_add]
          map_smul' := fun r p ↦ by rw [hchoose_smul, momentFunctional_smul]; rfl }
      let fP : C(X, ℝ) →ₗ.[ℝ] ℝ := ⟨P, Lmap⟩
      have hfP_apply : ∀ {R : Polynomial ℝ} (hR : R.natDegree ≤ n),
          fP ⟨toCont R, Submodule.mem_map.mpr ⟨R, hR, rfl⟩⟩ = momentFunctional Λ a b μ R := by
        intro R hR
        let p : P := ⟨toCont R, Submodule.mem_map.mpr ⟨R, hR, rfl⟩⟩
        have heq : choosePoly p = R := hP_uniq (hchoose_spec p).2
        change Lmap p = _
        simp [Lmap, heq]
      have hnonneg : ∀ p : fP.domain, (p : C(X, ℝ)) ∈ S → 0 ≤ fP p := by
        intro p hpS
        let R := choosePoly p
        have hRdeg : R.natDegree ≤ n := (hchoose_spec p).1
        have hRnonneg : ∀ y ∈ Set.Icc 0 c, 0 ≤ R.eval y := fun y hy ↦ by
          have hp_y := hpS ⟨y, hy⟩
          have hpeq := congrArg (fun f : C(X, ℝ) ↦ f ⟨y, hy⟩) (hchoose_spec p).2
          have hpeq' : R.eval y = (p : C(X, ℝ)) ⟨y, hy⟩ := by
            simpa [toCont, Polynomial.toContinuousMapOn_apply, R] using hpeq
          rw [hpeq']
          exact hp_y
        have hderiv_c : ∀ t ∈ Set.Icc 0 c,
            0 ≤ (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re :=
          fun t ht ↦ hderiv t ⟨ht.1, ht.2.trans hba⟩
        have hineq : ∀ x ∈ Set.Icc a b,
            0 ≤ ∑ k : Fin (n + 1), R.coeff k.val *
              ((Nat.factorial k.val : ℝ) *
                (iteratedDeriv (n - k.val) (fundamentalFun Λ) (x - a)).re) := by
          intro x hx
          have hxa : x - a ∈ Set.Icc 0 c := ⟨by linarith [hx.1], by linarith [hx.2]⟩
          exact (hRnonneg (x - a) hxa).trans
            (polynomial_ineq_of_nonneg Λ hreal hderiv_c hRdeg hRnonneg hxa)
        have hval : fP p = momentFunctional Λ a b μ R := rfl
        rw [hval, momentFunctional_eq_integral Λ a b μ hμ R]
        exact setIntegral_nonneg measurableSet_Icc hineq
      have hdense : ∀ f : C(X, ℝ), ∃ p : fP.domain, (p : C(X, ℝ)) + f ∈ S := by
        intro f
        obtain ⟨m, hm⟩ := isCompact_univ.bddBelow_image f.continuous.continuousOn
        let M := max (-m) 0
        let R := Polynomial.C M
        have hRdeg : R.natDegree ≤ n := by simp [R]
        refine ⟨⟨toCont R, Submodule.mem_map.mpr ⟨R, hRdeg, rfl⟩⟩, fun y ↦ ?_⟩
        have hmy : m ≤ f y := hm ⟨y, Set.mem_univ y, rfl⟩
        have hM : -m ≤ M := le_max_left _ _
        have hReval : (toCont R) y = M := by
          simp [toCont, Polynomial.toContinuousMapOn_apply, R]
        change (toCont R) y + f y ≥ 0
        rw [hReval]
        linarith
      obtain ⟨g, hg_ext, hg_nonneg⟩ := riesz_extension S fP hnonneg hdense
      let Λpos : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
        { toFun := fun f ↦ g f.toContinuousMap
          map_add' := fun f₁ f₂ ↦ g.map_add f₁.toContinuousMap f₂.toContinuousMap
          map_smul' := fun r f ↦ g.map_smul r f.toContinuousMap
          monotone' := fun f₁ f₂ h ↦ by
            rw [← sub_nonneg, ← map_sub]
            exact hg_nonneg _ (fun y ↦ sub_nonneg.mpr (h y)) }
      let σ : Measure X := RealRMK.rieszMeasure Λpos
      let φ : X → ℝ := fun y ↦ (y : ℝ) + a
      have hφ_cont : Continuous φ := continuous_subtype_val.add continuous_const
      let ν : Measure ℝ := σ.map φ
      have hν_compl : ν (Set.Icc a b)ᶜ = 0 := by
        rw [Measure.map_apply hφ_cont.measurable measurableSet_Icc.compl]
        have hempty : φ ⁻¹' (Set.Icc a b)ᶜ = ∅ := by
          ext y
          simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false,
            iff_false, not_not, φ]
          have hy := y.2
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        rw [hempty, measure_empty]
      refine ⟨ν, by infer_instance,
        Measure.support_subset_of_isClosed isClosed_Icc (ae_iff.mpr hν_compl), ?_⟩
      intro k
      have hres : ν.restrict (Set.Icc a b) = ν :=
        Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν_compl)
      have hint_eq : ∫ t in Set.Icc a b, (t - a) ^ k.val ∂ν = ∫ t : ℝ, (t - a) ^ k.val ∂ν := by
        rw [hres]
      rw [hint_eq]
      have hmap : ∫ t : ℝ, (t - a) ^ k.val ∂ν = ∫ y : X, (φ y - a) ^ k.val ∂σ :=
        integral_map hφ_cont.measurable.aemeasurable
          ((continuous_id.sub continuous_const).pow k.val).aestronglyMeasurable
      rw [hmap]
      have hpow : (fun y : X ↦ (φ y - a) ^ k.val) = fun y : X ↦ (y : ℝ) ^ k.val := by
        ext y; simp [φ]
      rw [hpow]
      let f_k : C_c(X, ℝ) :=
        ⟨toCont (Polynomial.X ^ k.val), HasCompactSupport.of_compactSpace _⟩
      have hrmk := RealRMK.integral_rieszMeasure Λpos f_k
      have hfk_eq : ∀ y : X, f_k y = (y : ℝ) ^ k.val := fun y ↦ by
        simp [f_k, toCont, Polynomial.toContinuousMapOn_apply]
      simp_rw [hfk_eq] at hrmk
      rw [hrmk]
      have hk_deg : (Polynomial.X ^ k.val : Polynomial ℝ).natDegree ≤ n :=
        (Polynomial.natDegree_X_pow_le k.val).trans (Nat.lt_succ_iff.mp k.isLt)
      have hg_k : Λpos f_k = momentFunctional Λ a b μ (Polynomial.X ^ k.val) := by
        change g (toCont (Polynomial.X ^ k.val)) = _
        rw [hg_ext ⟨toCont (Polynomial.X ^ k.val), Submodule.mem_map.mpr ⟨_, hk_deg, rfl⟩⟩,
          hfP_apply hk_deg]
      rw [hg_k]
      simp only [momentFunctional, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj
        have hne : j.val ≠ k.val := fun h ↦ hj (Fin.ext h)
        simp [hne]
      · simp
  · have hempty : Set.Icc a b = ∅ := Set.Icc_eq_empty hab
    refine ⟨0, inferInstance, ?_, fun k ↦ ?_⟩
    · simp
    · simp [hempty]

/-- Specialization of `exists_measure_momentSeq_eq` to $[0, b]$ (`a = 0`, matching the unshifted
display of `ThmMain3` when the left endpoint is $0$). -/
theorem exists_measure_momentSeq_eq_zero_left {n : ℕ} (Λ : Fin (n + 1) → ℂ) {B : ℝ}
    (hreal : ∀ t : ℝ, (fundamentalFun Λ t).im = 0)
    (hderiv : ∀ t ∈ Set.Icc 0 B, 0 ≤ (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re)
    {b : ℝ} (hb : b ≤ B) (μ : Measure ℝ) (hμ : μ (Set.Icc 0 b) ≠ ⊤) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν.support ⊆ Set.Icc 0 b ∧
      ∀ k : Fin (n + 1),
        ∫ x in Set.Icc 0 b,
            (Nat.factorial k.val : ℝ) *
              (iteratedDeriv (n - k.val) (fundamentalFun Λ) x).re ∂μ =
          ∫ t in Set.Icc 0 b, t ^ k.val ∂ν := by
  obtain ⟨ν, hfin, hsupp, hmom⟩ :=
    exists_measure_momentSeq_eq Λ hreal hderiv (a := 0) (b := b) (by simpa using hb) μ hμ
  exact ⟨ν, hfin, hsupp, fun k ↦ by simpa using hmom k⟩

end Papers.arxiv_2409_18136
