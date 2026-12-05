module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Metin Gürses, Asli Pekcan, "Moving null
   curves and integrability", arXiv:2401.12841 (v1), https://arxiv.org/abs/2401.12841v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12841.AknsHierarchy
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Cosh
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# AKNS Conservation Laws and Decaying Soliton Witness

This module formalizes the conservation laws $\frac{d H_m}{d t} = 0$ ($m = 1, 2, 3$) of the
AKNS hierarchy (Section 3, eq. (232) of *Moving null curves and integrability* by Metin Gürses
and Aslı Pekcan, `arXiv:2401.12841v1`), using only standard Lean axioms.

## Main declarations

* `integral_pairing_eq_zero_of_isAknsJ2Action`, `integral_pairing_j1_eq_zero`: skew-symmetry
  integral identities for the bi-Hamiltonian operators $J_1, J_2$.
* `integral_pairing_deltaH1_mkdv_eq_zero`, `integral_pairing_deltaH1_higherNls_eq_zero`,
  `integral_pairing_deltaH2_higherNls_eq_zero`, `integral_pairing_deltaH3_nls_eq_zero`: exact
  spatial-antiderivative orthogonality identities for $\langle \delta H_m, u_{t,n} \rangle$.
* `aknsHams_conserved_nls`, `aknsHams_conserved_mkdv`, `aknsHams_conserved_higherNls`:
  time-invariance $\frac{d H_m}{d t} = 0$ ($m = 1, 2, 3$) along decaying solutions of the
  $n = 1$ (NLS), $n = 2$ (MKdV), and $n = 3$ (higher-order NLS) flows.
* `exists_akns_soliton_hams_conserved`: non-vacuity witness on the decaying $\mathrm{sech}$-type
  MKdV one-soliton ($\kappa(s, t) = \frac{1}{2}\mathrm{sech}(s + t)$, $\tau = -8\kappa$),
  verifying all hypotheses of `aknsHams_conserved_mkdv` jointly with $H_2 = 4/3 \neq 0$.

## Source correspondence

* Equations (224), (228)–(232): pairing orthogonalities and conservation of $H_1, H_2, H_3$.
* Section 6.2 (one-soliton solution with $k_0 = -8, k_1 = 1, \delta_1 = 0$):
  `exists_akns_soliton_hams_conserved`.
-/

public section

namespace Papers.arxiv_2401_12841

open Filter MeasureTheory Set
open scoped Topology

private lemma hasDerivAt_it {f : ℝ → ℝ} {m n : ℕ} (hf : ContDiff ℝ n f) (hmn : m < n) (s : ℝ) :
    HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f s) s := by
  rw [iteratedDeriv_succ]
  exact ((hf.differentiable_iteratedDeriv m (by exact_mod_cast hmn)) s).hasDerivAt

private lemma hasDerivAt_d1 {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ n f) (hn : 2 ≤ n) (s : ℝ) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f s) s := by
  simpa [iteratedDeriv_one] using hasDerivAt_it hf (m := 1) hn s

private lemma deriv_it_eq {f : ℝ → ℝ} (m : ℕ) (s : ℝ) :
    deriv (iteratedDeriv m f) s = iteratedDeriv (m + 1) f s :=
  congrFun iteratedDeriv_succ.symm s

private lemma contDiff_it {f : ℝ → ℝ} {n k : ℕ} (hf : ContDiff ℝ (n + k : ℕ) f) :
    ContDiff ℝ n (iteratedDeriv k f) := by
  rw [iteratedDeriv_eq_iterate]; exact hf.iterate_deriv' n k

private lemma diff_it {f : ℝ → ℝ} {k n : ℕ} (hf : ContDiff ℝ n f) (hkn : k < n) :
    Differentiable ℝ (iteratedDeriv k f) :=
  hf.differentiable_iteratedDeriv k (by exact_mod_cast hkn)

private lemma diff_d1 {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ n f) (hn : 2 ≤ n) :
    Differentiable ℝ (deriv f) := by
  rw [← iteratedDeriv_one]; exact diff_it hf hn

private lemma deriv_deriv_eq {f : ℝ → ℝ} (s : ℝ) :
    deriv (deriv f) s = iteratedDeriv 2 f s := by
  rw [← iteratedDeriv_one, ← iteratedDeriv_succ']

private lemma iter2_deriv_eq {f : ℝ → ℝ} (s : ℝ) :
    iteratedDeriv 2 (deriv f) s = iteratedDeriv 3 f s := by
  rw [← iteratedDeriv_succ']

private def Dec1 (F : Filter ℝ) (f : ℝ → ℝ) : Prop :=
  Differentiable ℝ f ∧ Tendsto f F (𝓝 0) ∧ Tendsto (deriv f) F (𝓝 0)

private lemma dec1_of_it {f : ℝ → ℝ} {k N : ℕ} {F : Filter ℝ} (hf : ContDiff ℝ (N + 1 : ℕ) f)
    (hd : ∀ j ≤ N, Tendsto (iteratedDeriv j f) F (𝓝 0)) (hk : k + 1 ≤ N) :
    Dec1 F (iteratedDeriv k f) :=
  ⟨diff_it hf (by omega), hd k (by omega), by
    rw [show deriv (iteratedDeriv k f) = iteratedDeriv (k + 1) f from funext (deriv_it_eq k)]
    exact hd (k + 1) hk⟩

private lemma dec1_add {F : Filter ℝ} {f g : ℝ → ℝ} (hf : Dec1 F f) (hg : Dec1 F g) :
    Dec1 F (fun s ↦ f s + g s) :=
  ⟨hf.1.add hg.1, by simpa using hf.2.1.add hg.2.1, by
    rw [show deriv (fun s ↦ f s + g s) = fun s ↦ deriv f s + deriv g s from
      funext fun s ↦ deriv_add (hf.1 s) (hg.1 s)]
    simpa using hf.2.2.add hg.2.2⟩

private lemma dec1_sub {F : Filter ℝ} {f g : ℝ → ℝ} (hf : Dec1 F f) (hg : Dec1 F g) :
    Dec1 F (fun s ↦ f s - g s) :=
  ⟨hf.1.sub hg.1, by simpa using hf.2.1.sub hg.2.1, by
    rw [show deriv (fun s ↦ f s - g s) = fun s ↦ deriv f s - deriv g s from
      funext fun s ↦ deriv_sub (hf.1 s) (hg.1 s)]
    simpa using hf.2.2.sub hg.2.2⟩

private lemma dec1_neg {F : Filter ℝ} {f : ℝ → ℝ} (hf : Dec1 F f) : Dec1 F (fun s ↦ -f s) :=
  ⟨hf.1.neg, by simpa using hf.2.1.neg, by
    rw [show deriv (fun s ↦ -f s) = fun s ↦ -deriv f s from deriv.neg']
    simpa using hf.2.2.neg⟩

private lemma dec1_cmul {F : Filter ℝ} {f : ℝ → ℝ} (c : ℝ) (hf : Dec1 F f) :
    Dec1 F (fun s ↦ c * f s) :=
  ⟨hf.1.const_mul c, by simpa using hf.2.1.const_mul c, by
    rw [show deriv (fun s ↦ c * f s) = fun s ↦ c * deriv f s from
      funext fun s ↦ deriv_const_mul c (hf.1 s)]
    simpa using hf.2.2.const_mul c⟩

private lemma dec1_mul {F : Filter ℝ} {f g : ℝ → ℝ} (hf : Dec1 F f) (hg : Dec1 F g) :
    Dec1 F (fun s ↦ f s * g s) :=
  ⟨hf.1.mul hg.1, by simpa using hf.2.1.mul hg.2.1, by
    rw [show deriv (fun s ↦ f s * g s) = fun s ↦ deriv f s * g s + f s * deriv g s from
      funext fun s ↦ deriv_mul (hf.1 s) (hg.1 s)]
    simpa using (hf.2.2.mul hg.2.1).add (hf.2.1.mul hg.2.2)⟩

private lemma dec1_pow_succ {F : Filter ℝ} {f : ℝ → ℝ} (hf : Dec1 F f) :
    ∀ n : ℕ, Dec1 F (fun s ↦ f s ^ (n + 1))
  | 0 => by simpa using hf
  | n + 1 => by simpa [pow_succ'] using dec1_mul hf (dec1_pow_succ hf n)

private def IbpDecay (F : Filter ℝ) (κ τ κt τt : ℝ → ℝ) : Prop :=
  Tendsto (aknsHam1IbpBdry κ τ κt τt) F (𝓝 0) ∧
    Tendsto (aknsHam2IbpBdry κ τ κt τt) F (𝓝 0) ∧
    Tendsto (aknsHam3IbpBdry κ τ κt τt) F (𝓝 0)

private lemma ibpBdry123_tendsto_zero {κ τ κt τt : ℝ → ℝ} {F : Filter ℝ}
    (hk0 : Tendsto κ F (𝓝 0)) (ht0 : Tendsto τ F (𝓝 0))
    (hk1 : Tendsto (deriv κ) F (𝓝 0)) (ht1 : Tendsto (deriv τ) F (𝓝 0))
    (hk2 : Tendsto (iteratedDeriv 2 κ) F (𝓝 0)) (ht2 : Tendsto (iteratedDeriv 2 τ) F (𝓝 0))
    (hkt : Dec1 F κt) (htt : Dec1 F τt) : IbpDecay F κ τ κt τt := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [aknsHam1IbpBdry_def] using (hk0.mul htt.2.1).sub (ht0.mul hkt.2.1)
  · simpa [aknsHam2IbpBdry_def] using ((ht1.mul hkt.2.1).add (hk1.mul htt.2.1)).const_mul 2
  · simpa [aknsHam3IbpBdry_def] using
      (((((ht1.mul hkt.2.2).sub ((ht2.const_mul 2).mul hkt.2.1)).sub (hk1.mul htt.2.2)).add
        ((hk2.const_mul 2).mul htt.2.1)).add
      ((((hk0.mul (ht0.pow 2)).mul hkt.2.1).sub
        ((ht0.mul (hk0.pow 2)).mul htt.2.1)).const_mul (3 / 2 : ℝ)))

private lemma nlsFlow_dec1 {κ τ : ℝ → ℝ} {F : Filter ℝ}
    (hκ : ContDiff ℝ 4 κ) (hτ : ContDiff ℝ 4 τ)
    (hk : ∀ j ≤ 3, Tendsto (iteratedDeriv j κ) F (𝓝 0))
    (ht : ∀ j ≤ 3, Tendsto (iteratedDeriv j τ) F (𝓝 0)) :
    Dec1 F (aknsNlsFlow κ τ).1 ∧ Dec1 F (aknsNlsFlow κ τ).2 := by
  have dk0 := dec1_of_it hκ hk (k := 0) (by omega)
  have dt0 := dec1_of_it hτ ht (k := 0) (by omega)
  have dk2 := dec1_of_it hκ hk (k := 2) (by omega)
  have dt2 := dec1_of_it hτ ht (k := 2) (by omega)
  simp only [iteratedDeriv_zero] at dk0 dt0
  refine ⟨?_, ?_⟩
  · simpa [aknsNlsFlow_apply] using dec1_sub dk2 (dec1_mul (dec1_pow_succ dk0 1) dt0)
  · simpa [aknsNlsFlow_apply] using
      dec1_add (dec1_neg dt2) (dec1_mul (dec1_pow_succ dt0 1) dk0)

private lemma mkdvFlow_dec1 {κ τ : ℝ → ℝ} {F : Filter ℝ}
    (hκ : ContDiff ℝ 5 κ) (hτ : ContDiff ℝ 5 τ)
    (hk : ∀ j ≤ 4, Tendsto (iteratedDeriv j κ) F (𝓝 0))
    (ht : ∀ j ≤ 4, Tendsto (iteratedDeriv j τ) F (𝓝 0)) :
    Dec1 F (aknsMkdvFlow κ τ).1 ∧ Dec1 F (aknsMkdvFlow κ τ).2 := by
  have dk0 := dec1_of_it hκ hk (k := 0) (by omega)
  have dt0 := dec1_of_it hτ ht (k := 0) (by omega)
  have dk1 := dec1_of_it hκ hk (k := 1) (by omega)
  have dt1 := dec1_of_it hτ ht (k := 1) (by omega)
  have dk3 := dec1_of_it hκ hk (k := 3) (by omega)
  have dt3 := dec1_of_it hτ ht (k := 3) (by omega)
  simp only [iteratedDeriv_zero, iteratedDeriv_one] at dk0 dt0 dk1 dt1
  refine ⟨?_, ?_⟩
  · simpa [aknsMkdvFlow_apply] using dec1_sub dk3 (dec1_mul (dec1_mul (dec1_cmul 3 dk0) dt0) dk1)
  · simpa [aknsMkdvFlow_apply] using dec1_sub dt3 (dec1_mul (dec1_mul (dec1_cmul 3 dk0) dt0) dt1)

private lemma higherNlsFlow_dec1 {κ τ : ℝ → ℝ} {F : Filter ℝ}
    (hκ : ContDiff ℝ 6 κ) (hτ : ContDiff ℝ 6 τ)
    (hk : ∀ j ≤ 5, Tendsto (iteratedDeriv j κ) F (𝓝 0))
    (ht : ∀ j ≤ 5, Tendsto (iteratedDeriv j τ) F (𝓝 0)) :
    Dec1 F (aknsHigherNlsFlow κ τ).1 ∧ Dec1 F (aknsHigherNlsFlow κ τ).2 := by
  have dk0 := dec1_of_it hκ hk (k := 0) (by omega)
  have dt0 := dec1_of_it hτ ht (k := 0) (by omega)
  have dk1 := dec1_of_it hκ hk (k := 1) (by omega)
  have dt1 := dec1_of_it hτ ht (k := 1) (by omega)
  have dk2 := dec1_of_it hκ hk (k := 2) (by omega)
  have dt2 := dec1_of_it hτ ht (k := 2) (by omega)
  have dk4 := dec1_of_it hκ hk (k := 4) (by omega)
  have dt4 := dec1_of_it hτ ht (k := 4) (by omega)
  simp only [iteratedDeriv_zero, iteratedDeriv_one] at dk0 dt0 dk1 dt1
  refine ⟨?_, ?_⟩
  · simpa [aknsHigherNlsFlow_apply] using dec1_add (dec1_sub (dec1_sub (dec1_sub (dec1_sub dk4
      (dec1_mul (dec1_cmul 3 dt0) (dec1_pow_succ dk1 1)))
      (dec1_mul (dec1_mul (dec1_cmul 2 dk0) dk1) dt1))
      (dec1_mul (dec1_mul (dec1_cmul 4 dk0) dt0) dk2))
      (dec1_mul (dec1_pow_succ dk0 1) dt2))
      (dec1_mul (dec1_cmul (3 / 2 : ℝ) (dec1_pow_succ dk0 2)) (dec1_pow_succ dt0 1))
  · simpa [aknsHigherNlsFlow_apply] using dec1_sub (dec1_add (dec1_add (dec1_add (dec1_add
      (dec1_neg dt4) (dec1_mul (dec1_cmul 3 dk0) (dec1_pow_succ dt1 1)))
      (dec1_mul (dec1_mul (dec1_cmul 2 dt0) dk1) dt1))
      (dec1_mul (dec1_mul (dec1_cmul 4 dk0) dt0) dt2))
      (dec1_mul (dec1_pow_succ dt0 1) dk2))
      (dec1_mul (dec1_cmul (3 / 2 : ℝ) (dec1_pow_succ dk0 1)) (dec1_pow_succ dt0 2))

private lemma nlsFlow_contDiff2 {κ τ : ℝ → ℝ} (hκ : ContDiff ℝ 4 κ) (hτ : ContDiff ℝ 4 τ) :
    ContDiff ℝ 2 (aknsNlsFlow κ τ).1 ∧ ContDiff ℝ 2 (aknsNlsFlow κ τ).2 := by
  have hk2 := contDiff_it (n := 2) (k := 2) hκ
  have ht2 := contDiff_it (n := 2) (k := 2) hτ
  have hk0 : ContDiff ℝ 2 κ := hκ.of_le (by norm_num)
  have ht0 : ContDiff ℝ 2 τ := hτ.of_le (by norm_num)
  simp only [aknsNlsFlow_apply]
  exact ⟨hk2.sub ((hk0.pow 2).mul ht0), ht2.neg.add ((ht0.pow 2).mul hk0)⟩

private lemma mkdvFlow_contDiff2 {κ τ : ℝ → ℝ} (hκ : ContDiff ℝ 5 κ) (hτ : ContDiff ℝ 5 τ) :
    ContDiff ℝ 2 (aknsMkdvFlow κ τ).1 ∧ ContDiff ℝ 2 (aknsMkdvFlow κ τ).2 := by
  have hk3 := contDiff_it (n := 2) (k := 3) hκ
  have ht3 := contDiff_it (n := 2) (k := 3) hτ
  have hk1 : ContDiff ℝ 2 (deriv κ) := by
    rw [← iteratedDeriv_one]
    exact contDiff_it (n := 2) (k := 1) (hκ.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 5))
  have ht1 : ContDiff ℝ 2 (deriv τ) := by
    rw [← iteratedDeriv_one]
    exact contDiff_it (n := 2) (k := 1) (hτ.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 5))
  have hk0 : ContDiff ℝ 2 κ := hκ.of_le (by norm_num)
  have ht0 : ContDiff ℝ 2 τ := hτ.of_le (by norm_num)
  simp only [aknsMkdvFlow_apply]
  exact ⟨hk3.sub (((contDiff_const.mul hk0).mul ht0).mul hk1),
    ht3.sub (((contDiff_const.mul hk0).mul ht0).mul ht1)⟩

private lemma higherNlsFlow_contDiff2 {κ τ : ℝ → ℝ}
    (hκ : ContDiff ℝ 6 κ) (hτ : ContDiff ℝ 6 τ) :
    ContDiff ℝ 2 (aknsHigherNlsFlow κ τ).1 ∧ ContDiff ℝ 2 (aknsHigherNlsFlow κ τ).2 := by
  have hk4 := contDiff_it (n := 2) (k := 4) hκ
  have ht4 := contDiff_it (n := 2) (k := 4) hτ
  have hk2 := contDiff_it (n := 2) (k := 2) (hκ.of_le (by norm_num : (4 : WithTop ℕ∞) ≤ 6))
  have ht2 := contDiff_it (n := 2) (k := 2) (hτ.of_le (by norm_num : (4 : WithTop ℕ∞) ≤ 6))
  have hk1 : ContDiff ℝ 2 (deriv κ) := by
    rw [← iteratedDeriv_one]
    exact contDiff_it (n := 2) (k := 1) (hκ.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 6))
  have ht1 : ContDiff ℝ 2 (deriv τ) := by
    rw [← iteratedDeriv_one]
    exact contDiff_it (n := 2) (k := 1) (hτ.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 6))
  have hk0 : ContDiff ℝ 2 κ := hκ.of_le (by norm_num)
  have ht0 : ContDiff ℝ 2 τ := hτ.of_le (by norm_num)
  simp only [aknsHigherNlsFlow_apply]
  refine ⟨((((hk4.sub ((contDiff_const.mul ht0).mul (hk1.pow 2))).sub
      (((contDiff_const.mul hk0).mul hk1).mul ht1)).sub
      (((contDiff_const.mul hk0).mul ht0).mul hk2)).sub
      ((hk0.pow 2).mul ht2)).add ((contDiff_const.mul (hk0.pow 3)).mul (ht0.pow 2)),
    ((((ht4.neg.add ((contDiff_const.mul hk0).mul (ht1.pow 2))).add
      (((contDiff_const.mul ht0).mul hk1).mul ht1)).add
      (((contDiff_const.mul hk0).mul ht0).mul ht2)).add
      ((ht0.pow 2).mul hk2)).sub ((contDiff_const.mul (hk0.pow 2)).mul (ht0.pow 3))⟩

private lemma hasDerivAt_c0 {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ n f) (hn : 1 ≤ n) (s : ℝ) :
    HasDerivAt f (deriv f s) s :=
  (hf.differentiable (by exact_mod_cast (by omega : n ≠ 0)) s).hasDerivAt

private lemma derivs4 {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (s : ℝ) :
    HasDerivAt f (deriv f s) s ∧ HasDerivAt (deriv f) (iteratedDeriv 2 f s) s ∧
      HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f s) s ∧
      HasDerivAt (iteratedDeriv 3 f) (iteratedDeriv 4 f s) s :=
  ⟨hasDerivAt_c0 hf (by norm_num) s, hasDerivAt_d1 hf (by norm_num) s,
    hasDerivAt_it hf (m := 2) (n := 4) (by norm_num) s,
    hasDerivAt_it hf (m := 3) (n := 4) (by norm_num) s⟩

private lemma integral_eq_zero_of_hasDerivAt_prim {P V : ℝ → ℝ}
    (hP : ∀ s, HasDerivAt P (V s) s) (hV : Integrable V)
    (hbot : Tendsto P atBot (𝓝 0)) (htop : Tendsto P atTop (𝓝 0)) :
    ∫ s, V s = 0 :=
  (MeasureTheory.integral_of_hasDerivAt_of_tendsto hP hV hbot htop).trans (sub_zero 0)

section FlowOrthogonality

/-- Skew-symmetry of `J₂`: if `(r₁, r₂) = J₂ (w₁, w₂)` with primitive `G` and boundary decay,
then `∫ (w₁ r₁ + w₂ r₂) = 0`. -/
theorem integral_pairing_eq_zero_of_isAknsJ2Action {κ τ w₁ w₂ r₁ r₂ G : ℝ → ℝ}
    (hG : ∀ s, HasDerivAt G (κ s * w₁ s - τ s * w₂ s) s)
    (hr₁ : ∀ s, r₁ s = -deriv w₂ s - κ s * G s) (hr₂ : ∀ s, r₂ s = -deriv w₁ s + τ s * G s)
    (hw₁ : Differentiable ℝ w₁) (hw₂ : Differentiable ℝ w₂)
    (hV : Integrable fun s ↦ w₁ s * r₁ s + w₂ s * r₂ s)
    (hbot : Tendsto (fun s ↦ -(w₁ s * w₂ s + (1 / 2 : ℝ) * G s ^ 2)) atBot (𝓝 0))
    (htop : Tendsto (fun s ↦ -(w₁ s * w₂ s + (1 / 2 : ℝ) * G s ^ 2)) atTop (𝓝 0)) :
    ∫ s, w₁ s * r₁ s + w₂ s * r₂ s = 0 :=
  integral_eq_zero_of_hasDerivAt_prim (fun s ↦ by
    have hd := (((hw₁ s).hasDerivAt.fun_mul (hw₂ s).hasDerivAt).fun_add
      (((hG s).fun_pow 2).const_mul (1 / 2 : ℝ))).fun_neg
    convert hd using 1; rw [hr₁ s, hr₂ s]; ring) hV hbot htop

/-- Skew-symmetry of `J₁`: `∫ (w₁ (J₁ w)₁ + w₂ (J₁ w)₂) = 0`. -/
theorem integral_pairing_j1_eq_zero (w₁ w₂ : ℝ → ℝ) :
    ∫ s, w₁ s * (aknsJ1 w₁ w₂).1 s + w₂ s * (aknsJ1 w₁ w₂).2 s = 0 := by
  rw [show (fun s ↦ w₁ s * (aknsJ1 w₁ w₂).1 s + w₂ s * (aknsJ1 w₁ w₂).2 s) = fun _ ↦ 0 from
    funext fun s ↦ by simp only [aknsJ1_apply]; ring, integral_zero]

/-- Orthogonality of `δ H₁` against the MKdV flow (`n = 2`). -/
theorem integral_pairing_deltaH1_mkdv_eq_zero {κ τ : ℝ → ℝ}
    (hκ : ContDiff ℝ 3 κ) (hτ : ContDiff ℝ 3 τ)
    (hV : Integrable fun s ↦ (aknsDeltaH1 κ τ).1 s * (aknsMkdvFlow κ τ).1 s +
      (aknsDeltaH1 κ τ).2 s * (aknsMkdvFlow κ τ).2 s)
    (hbot : Tendsto (fun s ↦
      deriv τ s * iteratedDeriv 2 κ s - deriv κ s * iteratedDeriv 2 τ s) atBot (𝓝 0))
    (htop : Tendsto (fun s ↦
      deriv τ s * iteratedDeriv 2 κ s - deriv κ s * iteratedDeriv 2 τ s) atTop (𝓝 0)) :
    ∫ s, (aknsDeltaH1 κ τ).1 s * (aknsMkdvFlow κ τ).1 s +
      (aknsDeltaH1 κ τ).2 s * (aknsMkdvFlow κ τ).2 s = 0 :=
  integral_eq_zero_of_hasDerivAt_prim (fun s ↦ by
    have hd := ((hasDerivAt_d1 hτ (by norm_num) s).fun_mul
      (hasDerivAt_it hκ (m := 2) (n := 3) (by norm_num) s)).fun_sub
      ((hasDerivAt_d1 hκ (by norm_num) s).fun_mul
        (hasDerivAt_it hτ (m := 2) (n := 3) (by norm_num) s))
    convert hd using 1; simp only [aknsDeltaH1_apply, aknsMkdvFlow_apply]; ring) hV hbot htop

/-- Orthogonality of `δ H₁` against the higher-order NLS flow (`n = 3`). -/
theorem integral_pairing_deltaH1_higherNls_eq_zero {κ τ : ℝ → ℝ}
    (hκ : ContDiff ℝ 4 κ) (hτ : ContDiff ℝ 4 τ)
    (hV : Integrable fun s ↦ (aknsDeltaH1 κ τ).1 s * (aknsHigherNlsFlow κ τ).1 s +
      (aknsDeltaH1 κ τ).2 s * (aknsHigherNlsFlow κ τ).2 s)
    (hbot : Tendsto (fun s ↦ deriv τ s * iteratedDeriv 3 κ s + deriv κ s * iteratedDeriv 3 τ s -
      iteratedDeriv 2 κ s * iteratedDeriv 2 τ s - 4 * κ s * τ s * deriv κ s * deriv τ s -
      (1 / 2 : ℝ) * κ s ^ 2 * deriv τ s ^ 2 - (1 / 2 : ℝ) * τ s ^ 2 * deriv κ s ^ 2 +
      (1 / 2 : ℝ) * κ s ^ 3 * τ s ^ 3) atBot (𝓝 0))
    (htop : Tendsto (fun s ↦ deriv τ s * iteratedDeriv 3 κ s + deriv κ s * iteratedDeriv 3 τ s -
      iteratedDeriv 2 κ s * iteratedDeriv 2 τ s - 4 * κ s * τ s * deriv κ s * deriv τ s -
      (1 / 2 : ℝ) * κ s ^ 2 * deriv τ s ^ 2 - (1 / 2 : ℝ) * τ s ^ 2 * deriv κ s ^ 2 +
      (1 / 2 : ℝ) * κ s ^ 3 * τ s ^ 3) atTop (𝓝 0)) :
    ∫ s, (aknsDeltaH1 κ τ).1 s * (aknsHigherNlsFlow κ τ).1 s +
      (aknsDeltaH1 κ τ).2 s * (aknsHigherNlsFlow κ τ).2 s = 0 :=
  integral_eq_zero_of_hasDerivAt_prim (fun s ↦ by
    obtain ⟨hk0, hk1, hk2, hk3⟩ := derivs4 hκ s
    obtain ⟨ht0, ht1, ht2, ht3⟩ := derivs4 hτ s
    have hd := ((((((ht1.fun_mul hk3).fun_add (hk1.fun_mul ht3)).fun_sub
      (hk2.fun_mul ht2)).fun_sub
      ((((hk0.const_mul 4).fun_mul ht0).fun_mul hk1).fun_mul ht1)).fun_sub
      (((hk0.fun_pow 2).const_mul (1 / 2 : ℝ)).fun_mul (ht1.fun_pow 2))).fun_sub
      (((ht0.fun_pow 2).const_mul (1 / 2 : ℝ)).fun_mul (hk1.fun_pow 2))).fun_add
      (((hk0.fun_pow 3).const_mul (1 / 2 : ℝ)).fun_mul (ht0.fun_pow 3))
    convert hd using 1; simp only [aknsDeltaH1_apply, aknsHigherNlsFlow_apply]; ring) hV hbot htop

/-- Orthogonality of `δ H₂` against the higher-order NLS flow (`n = 3`). -/
theorem integral_pairing_deltaH2_higherNls_eq_zero {κ τ : ℝ → ℝ}
    (hκ : ContDiff ℝ 4 κ) (hτ : ContDiff ℝ 4 τ)
    (hV : Integrable fun s ↦ (aknsDeltaH2 κ τ).1 s * (aknsHigherNlsFlow κ τ).1 s +
      (aknsDeltaH2 κ τ).2 s * (aknsHigherNlsFlow κ τ).2 s)
    (hbot : Tendsto (fun s ↦ iteratedDeriv 2 κ s * iteratedDeriv 3 τ s -
      iteratedDeriv 2 τ s * iteratedDeriv 3 κ s + κ s * τ s ^ 2 * iteratedDeriv 3 κ s -
      κ s ^ 2 * τ s * iteratedDeriv 3 τ s - (deriv κ s * τ s ^ 2 +
        2 * κ s * τ s * deriv τ s) * iteratedDeriv 2 κ s + (2 * κ s * deriv κ s * τ s +
        κ s ^ 2 * deriv τ s) * iteratedDeriv 2 τ s - κ s * deriv κ s * deriv τ s ^ 2 +
      τ s * deriv κ s ^ 2 * deriv τ s - (3 / 2 : ℝ) * κ s ^ 2 * τ s ^ 3 * deriv κ s +
      (3 / 2 : ℝ) * κ s ^ 3 * τ s ^ 2 * deriv τ s) atBot (𝓝 0))
    (htop : Tendsto (fun s ↦ iteratedDeriv 2 κ s * iteratedDeriv 3 τ s -
      iteratedDeriv 2 τ s * iteratedDeriv 3 κ s + κ s * τ s ^ 2 * iteratedDeriv 3 κ s -
      κ s ^ 2 * τ s * iteratedDeriv 3 τ s - (deriv κ s * τ s ^ 2 +
        2 * κ s * τ s * deriv τ s) * iteratedDeriv 2 κ s + (2 * κ s * deriv κ s * τ s +
        κ s ^ 2 * deriv τ s) * iteratedDeriv 2 τ s - κ s * deriv κ s * deriv τ s ^ 2 +
      τ s * deriv κ s ^ 2 * deriv τ s - (3 / 2 : ℝ) * κ s ^ 2 * τ s ^ 3 * deriv κ s +
      (3 / 2 : ℝ) * κ s ^ 3 * τ s ^ 2 * deriv τ s) atTop (𝓝 0)) :
    ∫ s, (aknsDeltaH2 κ τ).1 s * (aknsHigherNlsFlow κ τ).1 s +
      (aknsDeltaH2 κ τ).2 s * (aknsHigherNlsFlow κ τ).2 s = 0 :=
  integral_eq_zero_of_hasDerivAt_prim (fun s ↦ by
    obtain ⟨hk0, hk1, hk2, hk3⟩ := derivs4 hκ s
    obtain ⟨ht0, ht1, ht2, ht3⟩ := derivs4 hτ s
    have hd := (((((((((hk2.fun_mul ht3).fun_sub (ht2.fun_mul hk3)).fun_add
      ((hk0.fun_mul (ht0.fun_pow 2)).fun_mul hk3)).fun_sub
      (((hk0.fun_pow 2).fun_mul ht0).fun_mul ht3)).fun_sub
      (((hk1.fun_mul (ht0.fun_pow 2)).fun_add
        (((hk0.const_mul 2).fun_mul ht0).fun_mul ht1)).fun_mul hk2)).fun_add
      (((((hk0.const_mul 2).fun_mul hk1).fun_mul ht0).fun_add
        ((hk0.fun_pow 2).fun_mul ht1)).fun_mul ht2)).fun_sub
      ((hk0.fun_mul hk1).fun_mul (ht1.fun_pow 2))).fun_add
      ((ht0.fun_mul (hk1.fun_pow 2)).fun_mul ht1)).fun_sub
      ((((hk0.fun_pow 2).const_mul (3 / 2 : ℝ)).fun_mul (ht0.fun_pow 3)).fun_mul hk1)).fun_add
      ((((hk0.fun_pow 3).const_mul (3 / 2 : ℝ)).fun_mul (ht0.fun_pow 2)).fun_mul ht1)
    convert hd using 1; simp only [aknsDeltaH2_apply, aknsHigherNlsFlow_apply]; ring) hV hbot htop

/-- Orthogonality of `δ H₃` against the NLS flow (`n = 1`), proved via the exact spatial
antiderivative `P₃(s) = (κ_{ss} - κ² τ)(τ_{ss} - τ² κ) + (1/2)(τ κ_s - κ τ_s)²`. -/
theorem integral_pairing_deltaH3_nls_eq_zero {κ τ : ℝ → ℝ}
    (hκ : ContDiff ℝ 3 κ) (hτ : ContDiff ℝ 3 τ)
    (hV : Integrable fun s ↦ (aknsDeltaH3 κ τ).1 s * (aknsNlsFlow κ τ).1 s +
      (aknsDeltaH3 κ τ).2 s * (aknsNlsFlow κ τ).2 s)
    (hbot : Tendsto (fun s ↦
      (iteratedDeriv 2 κ s - κ s ^ 2 * τ s) * (iteratedDeriv 2 τ s - τ s ^ 2 * κ s) +
        (1 / 2 : ℝ) * (τ s * deriv κ s - κ s * deriv τ s) ^ 2) atBot (𝓝 0))
    (htop : Tendsto (fun s ↦
      (iteratedDeriv 2 κ s - κ s ^ 2 * τ s) * (iteratedDeriv 2 τ s - τ s ^ 2 * κ s) +
        (1 / 2 : ℝ) * (τ s * deriv κ s - κ s * deriv τ s) ^ 2) atTop (𝓝 0)) :
    ∫ s, (aknsDeltaH3 κ τ).1 s * (aknsNlsFlow κ τ).1 s +
      (aknsDeltaH3 κ τ).2 s * (aknsNlsFlow κ τ).2 s = 0 :=
  integral_eq_zero_of_hasDerivAt_prim (fun s ↦ by
    have hd := (((hasDerivAt_it hκ (m := 2) (n := 3) (by norm_num) s).fun_sub
        (((hasDerivAt_c0 hκ (by norm_num) s).fun_pow 2).fun_mul
          (hasDerivAt_c0 hτ (by norm_num) s))).fun_mul
      ((hasDerivAt_it hτ (m := 2) (n := 3) (by norm_num) s).fun_sub
        (((hasDerivAt_c0 hτ (by norm_num) s).fun_pow 2).fun_mul
          (hasDerivAt_c0 hκ (by norm_num) s)))).fun_add
      ((((hasDerivAt_c0 hτ (by norm_num) s).fun_mul (hasDerivAt_d1 hκ (by norm_num) s)).fun_sub
        ((hasDerivAt_c0 hκ (by norm_num) s).fun_mul
          (hasDerivAt_d1 hτ (by norm_num) s))).fun_pow 2 |>.const_mul (1 / 2 : ℝ))
    convert hd using 1; simp only [aknsDeltaH3_apply, aknsNlsFlow_apply]; ring) hV hbot htop

end FlowOrthogonality

section ConservationTheorems

private lemma dec012_of_dec {f : ℝ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hf : ∀ k ≤ N, Tendsto (iteratedDeriv k f) atBot (𝓝 0) ∧
      Tendsto (iteratedDeriv k f) atTop (𝓝 0)) :
    (Tendsto f atBot (𝓝 0) ∧ Tendsto f atTop (𝓝 0)) ∧
      (Tendsto (deriv f) atBot (𝓝 0) ∧ Tendsto (deriv f) atTop (𝓝 0)) ∧
      (Tendsto (iteratedDeriv 2 f) atBot (𝓝 0) ∧
        Tendsto (iteratedDeriv 2 f) atTop (𝓝 0)) :=
  ⟨by simpa using hf 0 (by omega), by simpa [iteratedDeriv_one] using hf 1 (by omega), hf 2 hN⟩

private lemma hasDerivAt_aknsHams {κ τ κt τt : ℝ → ℝ → ℝ} {t₀ : ℝ} {sSet : Set ℝ}
    (hs : sSet ∈ 𝓝 t₀)
    (hκt : ∀ s, ∀ t ∈ sSet, HasDerivAt (κ s) (κt s t) t)
    (hτt : ∀ s, ∀ t ∈ sSet, HasDerivAt (τ s) (τt s t) t)
    (hκst : ∀ s, ∀ t ∈ sSet,
      HasDerivAt (fun r ↦ deriv (fun u ↦ κ u r) s) (deriv (fun u ↦ κt u t) s) t)
    (hτst : ∀ s, ∀ t ∈ sSet,
      HasDerivAt (fun r ↦ deriv (fun u ↦ τ u r) s) (deriv (fun u ↦ τt u t) s) t)
    (hκsst : ∀ s, ∀ t ∈ sSet, HasDerivAt (fun r ↦ iteratedDeriv 2 (fun u ↦ κ u r) s)
      (iteratedDeriv 2 (fun u ↦ κt u t) s) t)
    (hτsst : ∀ s, ∀ t ∈ sSet, HasDerivAt (fun r ↦ iteratedDeriv 2 (fun u ↦ τ u r) s)
      (iteratedDeriv 2 (fun u ↦ τt u t) s) t)
    (hκs : ContDiff ℝ 3 (fun s ↦ κ s t₀)) (hτs : ContDiff ℝ 3 (fun s ↦ τ s t₀))
    (hk1 : ContDiff ℝ 2 (fun s ↦ κt s t₀)) (hk2 : ContDiff ℝ 2 (fun s ↦ τt s t₀))
    (hF1m : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (aknsHam1Density (fun u ↦ κ u t) (fun u ↦ τ u t)) volume)
    (hF1i : Integrable (aknsHam1Density (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)))
    {b₁ : ℝ → ℝ} (hb1i : Integrable b₁)
    (hb1 : ∀ s, ∀ t ∈ sSet, ‖aknsHam1VarDensity (fun u ↦ κ u t) (fun u ↦ τ u t)
      (fun u ↦ κt u t) (fun u ↦ τt u t) s‖ ≤ b₁ s)
    (hV1 : Integrable fun s ↦ (aknsDeltaH1 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).1 s * κt s t₀ +
      (aknsDeltaH1 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).2 s * τt s t₀)
    (hF2m : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (aknsHam2Density (fun u ↦ κ u t) (fun u ↦ τ u t)) volume)
    (hF2i : Integrable (aknsHam2Density (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)))
    {b₂ : ℝ → ℝ} (hb2i : Integrable b₂)
    (hb2 : ∀ s, ∀ t ∈ sSet, ‖aknsHam2VarDensity (fun u ↦ κ u t) (fun u ↦ τ u t)
      (fun u ↦ κt u t) (fun u ↦ τt u t) s‖ ≤ b₂ s)
    (hV2 : Integrable fun s ↦ (aknsDeltaH2 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).1 s * κt s t₀ +
      (aknsDeltaH2 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).2 s * τt s t₀)
    (hF3m : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (aknsHam3Density (fun u ↦ κ u t) (fun u ↦ τ u t)) volume)
    (hF3i : Integrable (aknsHam3Density (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)))
    {b₃ : ℝ → ℝ} (hb3i : Integrable b₃)
    (hb3 : ∀ s, ∀ t ∈ sSet, ‖aknsHam3VarDensity (fun u ↦ κ u t) (fun u ↦ τ u t)
      (fun u ↦ κt u t) (fun u ↦ τt u t) s‖ ≤ b₃ s)
    (hV3 : Integrable fun s ↦ (aknsDeltaH3 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).1 s * κt s t₀ +
      (aknsDeltaH3 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).2 s * τt s t₀)
    (hb_bot : IbpDecay atBot (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)
      (fun u ↦ κt u t₀) (fun u ↦ τt u t₀))
    (hb_top : IbpDecay atTop (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)
      (fun u ↦ κt u t₀) (fun u ↦ τt u t₀)) :
    HasDerivAt (fun t ↦ aknsHam1 (fun s ↦ κ s t) (fun s ↦ τ s t))
        (∫ s, (aknsDeltaH1 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).1 s * κt s t₀ +
          (aknsDeltaH1 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).2 s * τt s t₀) t₀ ∧
      HasDerivAt (fun t ↦ aknsHam2 (fun s ↦ κ s t) (fun s ↦ τ s t))
        (∫ s, (aknsDeltaH2 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).1 s * κt s t₀ +
          (aknsDeltaH2 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).2 s * τt s t₀) t₀ ∧
      HasDerivAt (fun t ↦ aknsHam3 (fun s ↦ κ s t) (fun s ↦ τ s t))
        (∫ s, (aknsDeltaH3 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).1 s * κt s t₀ +
          (aknsDeltaH3 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).2 s * τt s t₀) t₀ :=
  ⟨hasDerivAt_aknsHam1 hs hκt hτt hκst hτst
      (hκs.of_le (by norm_num)) (hτs.of_le (by norm_num))
      (hk1.of_le (by norm_num)) (hk2.of_le (by norm_num))
      hF1m hF1i hb1i hb1 hV1 hb_bot.1 hb_top.1,
    hasDerivAt_aknsHam2 hs hκt hτt hκst hτst
      (hκs.of_le (by norm_num)) (hτs.of_le (by norm_num))
      (hk1.of_le (by norm_num)) (hk2.of_le (by norm_num))
      hF2m hF2i hb2i hb2 hV2 hb_bot.2.1 hb_top.2.1,
    hasDerivAt_aknsHam3 hs hκt hτt hκst hτst hκsst hτsst
      hκs hτs hk1 hk2 hF3m hF3i hb3i hb3 hV3 hb_bot.2.2 hb_top.2.2⟩

/-- Conservation of `H₁, H₂, H₃` along decaying solutions of the NLS flow (`n = 1`). -/
theorem aknsHams_conserved_nls {κ τ : ℝ → ℝ → ℝ} {t₀ : ℝ} {sSet : Set ℝ} (hs : sSet ∈ 𝓝 t₀)
    (hκ_pde : ∀ s, ∀ t ∈ sSet,
      HasDerivAt (κ s) ((aknsNlsFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).1 s) t)
    (hτ_pde : ∀ s, ∀ t ∈ sSet,
      HasDerivAt (τ s) ((aknsNlsFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).2 s) t)
    (hκst : ∀ s, ∀ t ∈ sSet, HasDerivAt (fun r ↦ deriv (fun u ↦ κ u r) s)
      (deriv (aknsNlsFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).1 s) t)
    (hτst : ∀ s, ∀ t ∈ sSet, HasDerivAt (fun r ↦ deriv (fun u ↦ τ u r) s)
      (deriv (aknsNlsFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).2 s) t)
    (hκsst : ∀ s, ∀ t ∈ sSet, HasDerivAt (fun r ↦ iteratedDeriv 2 (fun u ↦ κ u r) s)
      (iteratedDeriv 2 (aknsNlsFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).1 s) t)
    (hτsst : ∀ s, ∀ t ∈ sSet, HasDerivAt (fun r ↦ iteratedDeriv 2 (fun u ↦ τ u r) s)
      (iteratedDeriv 2 (aknsNlsFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).2 s) t)
    (hκs : ContDiff ℝ 4 (fun s ↦ κ s t₀)) (hτs : ContDiff ℝ 4 (fun s ↦ τ s t₀))
    (hκ_dec : ∀ k ≤ 3, Tendsto (iteratedDeriv k (fun u ↦ κ u t₀)) atBot (𝓝 0) ∧
      Tendsto (iteratedDeriv k (fun u ↦ κ u t₀)) atTop (𝓝 0))
    (hτ_dec : ∀ k ≤ 3, Tendsto (iteratedDeriv k (fun u ↦ τ u t₀)) atBot (𝓝 0) ∧
      Tendsto (iteratedDeriv k (fun u ↦ τ u t₀)) atTop (𝓝 0))
    (hF1_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (aknsHam1Density (fun u ↦ κ u t) (fun u ↦ τ u t)) volume)
    (hF1_int : Integrable (aknsHam1Density (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)))
    {b₁ : ℝ → ℝ} (hb1_int : Integrable b₁)
    (hb1 : ∀ s, ∀ t ∈ sSet, ‖aknsHam1VarDensity (fun u ↦ κ u t) (fun u ↦ τ u t)
      (aknsNlsFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).1
      (aknsNlsFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).2 s‖ ≤ b₁ s)
    (hV1 : Integrable fun s ↦ (aknsDeltaH1 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).1 s *
        (aknsNlsFlow (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).1 s +
      (aknsDeltaH1 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).2 s *
        (aknsNlsFlow (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).2 s)
    (hF2_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (aknsHam2Density (fun u ↦ κ u t) (fun u ↦ τ u t)) volume)
    (hF2_int : Integrable (aknsHam2Density (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)))
    {b₂ : ℝ → ℝ} (hb2_int : Integrable b₂)
    (hb2 : ∀ s, ∀ t ∈ sSet, ‖aknsHam2VarDensity (fun u ↦ κ u t) (fun u ↦ τ u t)
      (aknsNlsFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).1
      (aknsNlsFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).2 s‖ ≤ b₂ s)
    (hF3_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (aknsHam3Density (fun u ↦ κ u t) (fun u ↦ τ u t)) volume)
    (hF3_int : Integrable (aknsHam3Density (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)))
    {b₃ : ℝ → ℝ} (hb3_int : Integrable b₃)
    (hb3 : ∀ s, ∀ t ∈ sSet, ‖aknsHam3VarDensity (fun u ↦ κ u t) (fun u ↦ τ u t)
      (aknsNlsFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).1
      (aknsNlsFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).2 s‖ ≤ b₃ s)
    (hV3 : Integrable fun s ↦ (aknsDeltaH3 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).1 s *
        (aknsNlsFlow (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).1 s +
      (aknsDeltaH3 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).2 s *
        (aknsNlsFlow (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).2 s) :
    deriv (fun t ↦ aknsHam1 (fun s ↦ κ s t) (fun s ↦ τ s t)) t₀ = 0 ∧
      deriv (fun t ↦ aknsHam2 (fun s ↦ κ s t) (fun s ↦ τ s t)) t₀ = 0 ∧
      deriv (fun t ↦ aknsHam3 (fun s ↦ κ s t) (fun s ↦ τ s t)) t₀ = 0 := by
  let k₀ : ℝ → ℝ := fun u ↦ κ u t₀; let τ₀ : ℝ → ℝ := fun u ↦ τ u t₀
  have hk_cd := nlsFlow_contDiff2 hκs hτs
  obtain ⟨⟨hk0b, hk0t⟩, ⟨hk1b, hk1t⟩, hk2b, hk2t⟩ := dec012_of_dec (by omega) hκ_dec
  obtain ⟨⟨ht0b, ht0t⟩, ⟨ht1b, ht1t⟩, ht2b, ht2t⟩ := dec012_of_dec (by omega) hτ_dec
  have hdec_bot := nlsFlow_dec1 hκs hτs (fun j hj ↦ (hκ_dec j hj).1) (fun j hj ↦ (hτ_dec j hj).1)
  have hdec_top := nlsFlow_dec1 hκs hτs (fun j hj ↦ (hκ_dec j hj).2) (fun j hj ↦ (hτ_dec j hj).2)
  have hb_bot := ibpBdry123_tendsto_zero hk0b ht0b hk1b ht1b hk2b ht2b hdec_bot.1 hdec_bot.2
  have hb_top := ibpBdry123_tendsto_zero hk0t ht0t hk1t ht1t hk2t ht2t hdec_top.1 hdec_top.2
  have hV2 : Integrable fun s ↦ (aknsDeltaH2 k₀ τ₀).1 s * (aknsNlsFlow k₀ τ₀).1 s +
      (aknsDeltaH2 k₀ τ₀).2 s * (aknsNlsFlow k₀ τ₀).2 s := by
    rw [show (fun s ↦ (aknsDeltaH2 k₀ τ₀).1 s * (aknsNlsFlow k₀ τ₀).1 s +
        (aknsDeltaH2 k₀ τ₀).2 s * (aknsNlsFlow k₀ τ₀).2 s) = fun _ ↦ 0 from
      funext fun s ↦ by simp only [aknsDeltaH2_apply, aknsNlsFlow_apply]; ring]
    exact integrable_zero ℝ ℝ volume
  obtain ⟨hd1, hd2, hd3⟩ := hasDerivAt_aknsHams
    (κt := fun s t ↦ (aknsNlsFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).1 s)
    (τt := fun s t ↦ (aknsNlsFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).2 s)
    hs hκ_pde hτ_pde hκst hτst hκsst hτsst (hκs.of_le (by norm_num)) (hτs.of_le (by norm_num))
    hk_cd.1 hk_cd.2 hF1_meas hF1_int hb1_int hb1 hV1 hF2_meas hF2_int hb2_int hb2 hV2
    hF3_meas hF3_int hb3_int hb3 hV3 hb_bot hb_top
  have hz1 : ∫ s, (aknsDeltaH1 k₀ τ₀).1 s * (aknsNlsFlow k₀ τ₀).1 s +
      (aknsDeltaH1 k₀ τ₀).2 s * (aknsNlsFlow k₀ τ₀).2 s = 0 := by
    have hw1 : Differentiable ℝ (aknsDeltaH1 k₀ τ₀).1 := by
      rw [show (aknsDeltaH1 k₀ τ₀).1 = deriv τ₀ from by ext s; simp]
      exact diff_d1 hτs (by norm_num)
    have hw2 : Differentiable ℝ (aknsDeltaH1 k₀ τ₀).2 := by
      rw [show (aknsDeltaH1 k₀ τ₀).2 = fun s ↦ -deriv k₀ s from by ext s; simp]
      exact (diff_d1 hκs (by norm_num)).neg
    refine integral_pairing_eq_zero_of_isAknsJ2Action (κ := k₀) (τ := τ₀)
      (w₁ := (aknsDeltaH1 k₀ τ₀).1) (w₂ := (aknsDeltaH1 k₀ τ₀).2)
      (r₁ := (aknsNlsFlow k₀ τ₀).1) (r₂ := (aknsNlsFlow k₀ τ₀).2)
      (G := fun s ↦ k₀ s * τ₀ s) (fun s ↦ by
        convert ((hκs.differentiable (by norm_num) s).hasDerivAt.fun_mul
          (hτs.differentiable (by norm_num) s).hasDerivAt) using 1
        simp only [aknsDeltaH1_apply]; ring)
      (fun s ↦ by simp only [aknsDeltaH1_apply, aknsNlsFlow_apply, deriv.fun_neg,
        ← iteratedDeriv_one, deriv_it_eq 1]; ring)
      (fun s ↦ by simp only [aknsDeltaH1_apply, aknsNlsFlow_apply, ← iteratedDeriv_one,
        deriv_it_eq 1]; ring)
      hw1 hw2 hV1 ?_ ?_
    · simpa [aknsDeltaH1_apply] using
        ((ht1b.mul hk1b.neg).add (((hk0b.mul ht0b).pow 2).const_mul (1 / 2 : ℝ))).neg
    · simpa [aknsDeltaH1_apply] using
        ((ht1t.mul hk1t.neg).add (((hk0t.mul ht0t).pow 2).const_mul (1 / 2 : ℝ))).neg
  have hz2 : ∫ s, (aknsDeltaH2 k₀ τ₀).1 s * (aknsNlsFlow k₀ τ₀).1 s +
      (aknsDeltaH2 k₀ τ₀).2 s * (aknsNlsFlow k₀ τ₀).2 s = 0 := by
    rw [show (fun s ↦ (aknsDeltaH2 k₀ τ₀).1 s * (aknsNlsFlow k₀ τ₀).1 s +
        (aknsDeltaH2 k₀ τ₀).2 s * (aknsNlsFlow k₀ τ₀).2 s) = fun _ ↦ 0 from
      funext fun s ↦ by simp only [aknsDeltaH2_apply, aknsNlsFlow_apply]; ring, integral_zero]
  have hz3 : ∫ s, (aknsDeltaH3 k₀ τ₀).1 s * (aknsNlsFlow k₀ τ₀).1 s +
      (aknsDeltaH3 k₀ τ₀).2 s * (aknsNlsFlow k₀ τ₀).2 s = 0 := by
    refine integral_pairing_deltaH3_nls_eq_zero (hκs.of_le (by norm_num))
      (hτs.of_le (by norm_num)) hV3 ?_ ?_
    · simpa using ((hk2b.sub ((hk0b.pow 2).mul ht0b)).mul (ht2b.sub ((ht0b.pow 2).mul hk0b))).add
        ((((ht0b.mul hk1b).sub (hk0b.mul ht1b)).pow 2).const_mul (1 / 2 : ℝ))
    · simpa using ((hk2t.sub ((hk0t.pow 2).mul ht0t)).mul (ht2t.sub ((ht0t.pow 2).mul hk0t))).add
        ((((ht0t.mul hk1t).sub (hk0t.mul ht1t)).pow 2).const_mul (1 / 2 : ℝ))
  exact ⟨(hz1 ▸ hd1).deriv, (hz2 ▸ hd2).deriv, (hz3 ▸ hd3).deriv⟩

/-- Conservation of `H₁, H₂, H₃` along decaying solutions of the MKdV flow (`n = 2`). -/
theorem aknsHams_conserved_mkdv {κ τ : ℝ → ℝ → ℝ} {t₀ : ℝ} {sSet : Set ℝ} (hs : sSet ∈ 𝓝 t₀)
    (hκ_pde : ∀ s, ∀ t ∈ sSet,
      HasDerivAt (κ s) ((aknsMkdvFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).1 s) t)
    (hτ_pde : ∀ s, ∀ t ∈ sSet,
      HasDerivAt (τ s) ((aknsMkdvFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).2 s) t)
    (hκst : ∀ s, ∀ t ∈ sSet, HasDerivAt (fun r ↦ deriv (fun u ↦ κ u r) s)
      (deriv (aknsMkdvFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).1 s) t)
    (hτst : ∀ s, ∀ t ∈ sSet, HasDerivAt (fun r ↦ deriv (fun u ↦ τ u r) s)
      (deriv (aknsMkdvFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).2 s) t)
    (hκsst : ∀ s, ∀ t ∈ sSet, HasDerivAt (fun r ↦ iteratedDeriv 2 (fun u ↦ κ u r) s)
      (iteratedDeriv 2 (aknsMkdvFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).1 s) t)
    (hτsst : ∀ s, ∀ t ∈ sSet, HasDerivAt (fun r ↦ iteratedDeriv 2 (fun u ↦ τ u r) s)
      (iteratedDeriv 2 (aknsMkdvFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).2 s) t)
    (hκs : ContDiff ℝ 5 (fun s ↦ κ s t₀)) (hτs : ContDiff ℝ 5 (fun s ↦ τ s t₀))
    (hκ_dec : ∀ k ≤ 4, Tendsto (iteratedDeriv k (fun u ↦ κ u t₀)) atBot (𝓝 0) ∧
      Tendsto (iteratedDeriv k (fun u ↦ κ u t₀)) atTop (𝓝 0))
    (hτ_dec : ∀ k ≤ 4, Tendsto (iteratedDeriv k (fun u ↦ τ u t₀)) atBot (𝓝 0) ∧
      Tendsto (iteratedDeriv k (fun u ↦ τ u t₀)) atTop (𝓝 0))
    (hF1_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (aknsHam1Density (fun u ↦ κ u t) (fun u ↦ τ u t)) volume)
    (hF1_int : Integrable (aknsHam1Density (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)))
    {b₁ : ℝ → ℝ} (hb1_int : Integrable b₁)
    (hb1 : ∀ s, ∀ t ∈ sSet, ‖aknsHam1VarDensity (fun u ↦ κ u t) (fun u ↦ τ u t)
      (aknsMkdvFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).1
      (aknsMkdvFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).2 s‖ ≤ b₁ s)
    (hV1 : Integrable fun s ↦ (aknsDeltaH1 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).1 s *
        (aknsMkdvFlow (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).1 s +
      (aknsDeltaH1 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).2 s *
        (aknsMkdvFlow (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).2 s)
    (hF2_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (aknsHam2Density (fun u ↦ κ u t) (fun u ↦ τ u t)) volume)
    (hF2_int : Integrable (aknsHam2Density (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)))
    {b₂ : ℝ → ℝ} (hb2_int : Integrable b₂)
    (hb2 : ∀ s, ∀ t ∈ sSet, ‖aknsHam2VarDensity (fun u ↦ κ u t) (fun u ↦ τ u t)
      (aknsMkdvFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).1
      (aknsMkdvFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).2 s‖ ≤ b₂ s)
    (hV2 : Integrable fun s ↦ (aknsDeltaH2 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).1 s *
        (aknsMkdvFlow (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).1 s +
      (aknsDeltaH2 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).2 s *
        (aknsMkdvFlow (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).2 s)
    (hF3_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (aknsHam3Density (fun u ↦ κ u t) (fun u ↦ τ u t)) volume)
    (hF3_int : Integrable (aknsHam3Density (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)))
    {b₃ : ℝ → ℝ} (hb3_int : Integrable b₃)
    (hb3 : ∀ s, ∀ t ∈ sSet, ‖aknsHam3VarDensity (fun u ↦ κ u t) (fun u ↦ τ u t)
      (aknsMkdvFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).1
      (aknsMkdvFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).2 s‖ ≤ b₃ s) :
    deriv (fun t ↦ aknsHam1 (fun s ↦ κ s t) (fun s ↦ τ s t)) t₀ = 0 ∧
      deriv (fun t ↦ aknsHam2 (fun s ↦ κ s t) (fun s ↦ τ s t)) t₀ = 0 ∧
      deriv (fun t ↦ aknsHam3 (fun s ↦ κ s t) (fun s ↦ τ s t)) t₀ = 0 := by
  let k₀ : ℝ → ℝ := fun u ↦ κ u t₀; let τ₀ : ℝ → ℝ := fun u ↦ τ u t₀
  have hk_cd := mkdvFlow_contDiff2 hκs hτs
  obtain ⟨⟨hk0b, hk0t⟩, ⟨hk1b, hk1t⟩, hk2b, hk2t⟩ := dec012_of_dec (by omega) hκ_dec
  obtain ⟨⟨ht0b, ht0t⟩, ⟨ht1b, ht1t⟩, ht2b, ht2t⟩ := dec012_of_dec (by omega) hτ_dec
  have hdec_bot := mkdvFlow_dec1 hκs hτs (fun j hj ↦ (hκ_dec j hj).1) (fun j hj ↦ (hτ_dec j hj).1)
  have hdec_top := mkdvFlow_dec1 hκs hτs (fun j hj ↦ (hκ_dec j hj).2) (fun j hj ↦ (hτ_dec j hj).2)
  have hb_bot := ibpBdry123_tendsto_zero hk0b ht0b hk1b ht1b hk2b ht2b hdec_bot.1 hdec_bot.2
  have hb_top := ibpBdry123_tendsto_zero hk0t ht0t hk1t ht1t hk2t ht2t hdec_top.1 hdec_top.2
  have hV3 : Integrable fun s ↦ (aknsDeltaH3 k₀ τ₀).1 s * (aknsMkdvFlow k₀ τ₀).1 s +
      (aknsDeltaH3 k₀ τ₀).2 s * (aknsMkdvFlow k₀ τ₀).2 s := by
    rw [show (fun s ↦ (aknsDeltaH3 k₀ τ₀).1 s * (aknsMkdvFlow k₀ τ₀).1 s +
        (aknsDeltaH3 k₀ τ₀).2 s * (aknsMkdvFlow k₀ τ₀).2 s) = fun _ ↦ 0 from
      funext fun s ↦ by simp only [aknsDeltaH3_apply, aknsMkdvFlow_apply]; ring]
    exact integrable_zero ℝ ℝ volume
  obtain ⟨hd1, hd2, hd3⟩ := hasDerivAt_aknsHams
    (κt := fun s t ↦ (aknsMkdvFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).1 s)
    (τt := fun s t ↦ (aknsMkdvFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).2 s)
    hs hκ_pde hτ_pde hκst hτst hκsst hτsst (hκs.of_le (by norm_num)) (hτs.of_le (by norm_num))
    hk_cd.1 hk_cd.2 hF1_meas hF1_int hb1_int hb1 hV1 hF2_meas hF2_int hb2_int hb2 hV2
    hF3_meas hF3_int hb3_int hb3 hV3 hb_bot hb_top
  have hz1 : ∫ s, (aknsDeltaH1 k₀ τ₀).1 s * (aknsMkdvFlow k₀ τ₀).1 s +
      (aknsDeltaH1 k₀ τ₀).2 s * (aknsMkdvFlow k₀ τ₀).2 s = 0 :=
    integral_pairing_deltaH1_mkdv_eq_zero (hκs.of_le (by norm_num)) (hτs.of_le (by norm_num))
      hV1 (by simpa using (ht1b.mul hk2b).sub (hk1b.mul ht2b))
      (by simpa using (ht1t.mul hk2t).sub (hk1t.mul ht2t))
  have hz2 : ∫ s, (aknsDeltaH2 k₀ τ₀).1 s * (aknsMkdvFlow k₀ τ₀).1 s +
      (aknsDeltaH2 k₀ τ₀).2 s * (aknsMkdvFlow k₀ τ₀).2 s = 0 := by
    have hk0d := fun s ↦ (hκs.differentiable (by norm_num) s).hasDerivAt
    have ht0d := fun s ↦ (hτs.differentiable (by norm_num) s).hasDerivAt
    have hk1d := hasDerivAt_d1 hκs (by norm_num)
    have ht1d := hasDerivAt_d1 hτs (by norm_num)
    have hk2d := hasDerivAt_it hκs (m := 2) (n := 5) (by norm_num)
    have ht2d := hasDerivAt_it hτs (m := 2) (n := 5) (by norm_num)
    have hw1 : Differentiable ℝ (aknsDeltaH2 k₀ τ₀).1 := by
      simp only [aknsDeltaH2_apply]
      exact (diff_it (n := 5) hτs (by norm_num)).neg.add
        ((hκs.differentiable (by norm_num)).mul ((hτs.differentiable (by norm_num)).pow 2))
    have hw2 : Differentiable ℝ (aknsDeltaH2 k₀ τ₀).2 := by
      simp only [aknsDeltaH2_apply]
      exact (diff_it (n := 5) hκs (by norm_num)).neg.add
        (((hκs.differentiable (by norm_num)).pow 2).mul (hτs.differentiable (by norm_num)))
    refine integral_pairing_eq_zero_of_isAknsJ2Action (κ := k₀) (τ := τ₀)
      (w₁ := (aknsDeltaH2 k₀ τ₀).1) (w₂ := (aknsDeltaH2 k₀ τ₀).2)
      (r₁ := (aknsMkdvFlow k₀ τ₀).1) (r₂ := (aknsMkdvFlow k₀ τ₀).2)
      (G := fun s ↦ τ₀ s * deriv k₀ s - k₀ s * deriv τ₀ s)
      (fun s ↦ by
        convert ((ht0d s).fun_mul (hk1d s)).fun_sub ((hk0d s).fun_mul (ht1d s)) using 1
        simp only [aknsDeltaH2_apply]; ring)
      (fun s ↦ by
        have hd : deriv (fun u ↦ -iteratedDeriv 2 k₀ u + k₀ u ^ 2 * τ₀ u) s =
            -iteratedDeriv 3 k₀ s + (2 * k₀ s * deriv k₀ s * τ₀ s + k₀ s ^ 2 * deriv τ₀ s) :=
          (((hk2d s).fun_neg).fun_add
            (((hk0d s).fun_pow 2).fun_mul (ht0d s))).deriv.trans (by ring)
        simp only [aknsDeltaH2_apply, aknsMkdvFlow_apply]; rw [hd]; ring)
      (fun s ↦ by
        have hd : deriv (fun u ↦ -iteratedDeriv 2 τ₀ u + k₀ u * τ₀ u ^ 2) s =
            -iteratedDeriv 3 τ₀ s + (deriv k₀ s * τ₀ s ^ 2 + 2 * k₀ s * τ₀ s * deriv τ₀ s) :=
          (((ht2d s).fun_neg).fun_add
            ((hk0d s).fun_mul ((ht0d s).fun_pow 2))).deriv.trans (by ring)
        simp only [aknsDeltaH2_apply, aknsMkdvFlow_apply]; rw [hd]; ring)
      hw1 hw2 hV2 ?_ ?_
    · simpa [aknsDeltaH2_apply] using
        ((((ht2b.neg.add (hk0b.mul (ht0b.pow 2))).mul (hk2b.neg.add ((hk0b.pow 2).mul ht0b))).add
          (((ht0b.mul hk1b).sub (hk0b.mul ht1b)).pow 2 |>.const_mul (1 / 2 : ℝ)))).neg
    · simpa [aknsDeltaH2_apply] using
        ((((ht2t.neg.add (hk0t.mul (ht0t.pow 2))).mul (hk2t.neg.add ((hk0t.pow 2).mul ht0t))).add
          (((ht0t.mul hk1t).sub (hk0t.mul ht1t)).pow 2 |>.const_mul (1 / 2 : ℝ)))).neg
  have hz3 : ∫ s, (aknsDeltaH3 k₀ τ₀).1 s * (aknsMkdvFlow k₀ τ₀).1 s +
      (aknsDeltaH3 k₀ τ₀).2 s * (aknsMkdvFlow k₀ τ₀).2 s = 0 := by
    rw [show (fun s ↦ (aknsDeltaH3 k₀ τ₀).1 s * (aknsMkdvFlow k₀ τ₀).1 s +
        (aknsDeltaH3 k₀ τ₀).2 s * (aknsMkdvFlow k₀ τ₀).2 s) = fun _ ↦ 0 from
      funext fun s ↦ by simp only [aknsDeltaH3_apply, aknsMkdvFlow_apply]; ring, integral_zero]
  exact ⟨(hz1 ▸ hd1).deriv, (hz2 ▸ hd2).deriv, (hz3 ▸ hd3).deriv⟩

/-- Conservation of `H₁, H₂, H₃` along decaying solutions of the higher-order NLS flow
(`n = 3`). -/
theorem aknsHams_conserved_higherNls {κ τ : ℝ → ℝ → ℝ} {t₀ : ℝ} {sSet : Set ℝ}
    (hs : sSet ∈ 𝓝 t₀)
    (hκ_pde : ∀ s, ∀ t ∈ sSet,
      HasDerivAt (κ s) ((aknsHigherNlsFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).1 s) t)
    (hτ_pde : ∀ s, ∀ t ∈ sSet,
      HasDerivAt (τ s) ((aknsHigherNlsFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).2 s) t)
    (hκst : ∀ s, ∀ t ∈ sSet, HasDerivAt (fun r ↦ deriv (fun u ↦ κ u r) s)
      (deriv (aknsHigherNlsFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).1 s) t)
    (hτst : ∀ s, ∀ t ∈ sSet, HasDerivAt (fun r ↦ deriv (fun u ↦ τ u r) s)
      (deriv (aknsHigherNlsFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).2 s) t)
    (hκsst : ∀ s, ∀ t ∈ sSet, HasDerivAt (fun r ↦ iteratedDeriv 2 (fun u ↦ κ u r) s)
      (iteratedDeriv 2 (aknsHigherNlsFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).1 s) t)
    (hτsst : ∀ s, ∀ t ∈ sSet, HasDerivAt (fun r ↦ iteratedDeriv 2 (fun u ↦ τ u r) s)
      (iteratedDeriv 2 (aknsHigherNlsFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).2 s) t)
    (hκs : ContDiff ℝ 6 (fun s ↦ κ s t₀)) (hτs : ContDiff ℝ 6 (fun s ↦ τ s t₀))
    (hκ_dec : ∀ k ≤ 5, Tendsto (iteratedDeriv k (fun u ↦ κ u t₀)) atBot (𝓝 0) ∧
      Tendsto (iteratedDeriv k (fun u ↦ κ u t₀)) atTop (𝓝 0))
    (hτ_dec : ∀ k ≤ 5, Tendsto (iteratedDeriv k (fun u ↦ τ u t₀)) atBot (𝓝 0) ∧
      Tendsto (iteratedDeriv k (fun u ↦ τ u t₀)) atTop (𝓝 0))
    (hF1_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (aknsHam1Density (fun u ↦ κ u t) (fun u ↦ τ u t)) volume)
    (hF1_int : Integrable (aknsHam1Density (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)))
    {b₁ : ℝ → ℝ} (hb1_int : Integrable b₁)
    (hb1 : ∀ s, ∀ t ∈ sSet, ‖aknsHam1VarDensity (fun u ↦ κ u t) (fun u ↦ τ u t)
      (aknsHigherNlsFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).1
      (aknsHigherNlsFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).2 s‖ ≤ b₁ s)
    (hV1 : Integrable fun s ↦ (aknsDeltaH1 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).1 s *
        (aknsHigherNlsFlow (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).1 s +
      (aknsDeltaH1 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).2 s *
        (aknsHigherNlsFlow (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).2 s)
    (hF2_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (aknsHam2Density (fun u ↦ κ u t) (fun u ↦ τ u t)) volume)
    (hF2_int : Integrable (aknsHam2Density (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)))
    {b₂ : ℝ → ℝ} (hb2_int : Integrable b₂)
    (hb2 : ∀ s, ∀ t ∈ sSet, ‖aknsHam2VarDensity (fun u ↦ κ u t) (fun u ↦ τ u t)
      (aknsHigherNlsFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).1
      (aknsHigherNlsFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).2 s‖ ≤ b₂ s)
    (hV2 : Integrable fun s ↦ (aknsDeltaH2 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).1 s *
        (aknsHigherNlsFlow (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).1 s +
      (aknsDeltaH2 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).2 s *
        (aknsHigherNlsFlow (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).2 s)
    (hF3_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (aknsHam3Density (fun u ↦ κ u t) (fun u ↦ τ u t)) volume)
    (hF3_int : Integrable (aknsHam3Density (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)))
    {b₃ : ℝ → ℝ} (hb3_int : Integrable b₃)
    (hb3 : ∀ s, ∀ t ∈ sSet, ‖aknsHam3VarDensity (fun u ↦ κ u t) (fun u ↦ τ u t)
      (aknsHigherNlsFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).1
      (aknsHigherNlsFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).2 s‖ ≤ b₃ s)
    (hV3 : Integrable fun s ↦ (aknsDeltaH3 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).1 s *
        (aknsHigherNlsFlow (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).1 s +
      (aknsDeltaH3 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).2 s *
        (aknsHigherNlsFlow (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).2 s) :
    deriv (fun t ↦ aknsHam1 (fun s ↦ κ s t) (fun s ↦ τ s t)) t₀ = 0 ∧
      deriv (fun t ↦ aknsHam2 (fun s ↦ κ s t) (fun s ↦ τ s t)) t₀ = 0 ∧
      deriv (fun t ↦ aknsHam3 (fun s ↦ κ s t) (fun s ↦ τ s t)) t₀ = 0 := by
  let k₀ : ℝ → ℝ := fun u ↦ κ u t₀; let τ₀ : ℝ → ℝ := fun u ↦ τ u t₀
  have hk_cd := higherNlsFlow_contDiff2 hκs hτs
  obtain ⟨⟨hk0b, hk0t⟩, ⟨hk1b, hk1t⟩, hk2b, hk2t⟩ := dec012_of_dec (by omega) hκ_dec
  obtain ⟨⟨ht0b, ht0t⟩, ⟨ht1b, ht1t⟩, ht2b, ht2t⟩ := dec012_of_dec (by omega) hτ_dec
  have hk3b := (hκ_dec 3 (by omega)).1; have hk3t := (hκ_dec 3 (by omega)).2
  have ht3b := (hτ_dec 3 (by omega)).1; have ht3t := (hτ_dec 3 (by omega)).2
  have hdec_bot := higherNlsFlow_dec1 hκs hτs
    (fun j hj ↦ (hκ_dec j hj).1) (fun j hj ↦ (hτ_dec j hj).1)
  have hdec_top := higherNlsFlow_dec1 hκs hτs
    (fun j hj ↦ (hκ_dec j hj).2) (fun j hj ↦ (hτ_dec j hj).2)
  have hb_bot := ibpBdry123_tendsto_zero hk0b ht0b hk1b ht1b hk2b ht2b hdec_bot.1 hdec_bot.2
  have hb_top := ibpBdry123_tendsto_zero hk0t ht0t hk1t ht1t hk2t ht2t hdec_top.1 hdec_top.2
  obtain ⟨hd1, hd2, hd3⟩ := hasDerivAt_aknsHams
    (κt := fun s t ↦ (aknsHigherNlsFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).1 s)
    (τt := fun s t ↦ (aknsHigherNlsFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).2 s)
    hs hκ_pde hτ_pde hκst hτst hκsst hτsst (hκs.of_le (by norm_num)) (hτs.of_le (by norm_num))
    hk_cd.1 hk_cd.2 hF1_meas hF1_int hb1_int hb1 hV1 hF2_meas hF2_int hb2_int hb2 hV2
    hF3_meas hF3_int hb3_int hb3 hV3 hb_bot hb_top
  have hz1 : ∫ s, (aknsDeltaH1 k₀ τ₀).1 s * (aknsHigherNlsFlow k₀ τ₀).1 s +
      (aknsDeltaH1 k₀ τ₀).2 s * (aknsHigherNlsFlow k₀ τ₀).2 s = 0 := by
    refine integral_pairing_deltaH1_higherNls_eq_zero
      (hκs.of_le (by norm_num)) (hτs.of_le (by norm_num)) hV1 ?_ ?_
    · simpa using (((((((ht1b.mul hk3b).add (hk1b.mul ht3b)).sub (hk2b.mul ht2b)).sub
        ((((hk0b.const_mul 4).mul ht0b).mul hk1b).mul ht1b)).sub
        (((hk0b.pow 2).const_mul (1 / 2 : ℝ)).mul (ht1b.pow 2))).sub
        (((ht0b.pow 2).const_mul (1 / 2 : ℝ)).mul (hk1b.pow 2))).add
        (((hk0b.pow 3).const_mul (1 / 2 : ℝ)).mul (ht0b.pow 3)))
    · simpa using (((((((ht1t.mul hk3t).add (hk1t.mul ht3t)).sub (hk2t.mul ht2t)).sub
        ((((hk0t.const_mul 4).mul ht0t).mul hk1t).mul ht1t)).sub
        (((hk0t.pow 2).const_mul (1 / 2 : ℝ)).mul (ht1t.pow 2))).sub
        (((ht0t.pow 2).const_mul (1 / 2 : ℝ)).mul (hk1t.pow 2))).add
        (((hk0t.pow 3).const_mul (1 / 2 : ℝ)).mul (ht0t.pow 3)))
  have hz2 : ∫ s, (aknsDeltaH2 k₀ τ₀).1 s * (aknsHigherNlsFlow k₀ τ₀).1 s +
      (aknsDeltaH2 k₀ τ₀).2 s * (aknsHigherNlsFlow k₀ τ₀).2 s = 0 := by
    refine integral_pairing_deltaH2_higherNls_eq_zero
      (hκs.of_le (by norm_num)) (hτs.of_le (by norm_num)) hV2 ?_ ?_
    · simpa using ((((((((((hk2b.mul ht3b).sub (ht2b.mul hk3b)).add
        ((hk0b.mul (ht0b.pow 2)).mul hk3b)).sub (((hk0b.pow 2).mul ht0b).mul ht3b)).sub
        (((hk1b.mul (ht0b.pow 2)).add
          (((hk0b.const_mul 2).mul ht0b).mul ht1b)).mul hk2b)).add
        (((((hk0b.const_mul 2).mul hk1b).mul ht0b).add
          ((hk0b.pow 2).mul ht1b)).mul ht2b)).sub
        ((hk0b.mul hk1b).mul (ht1b.pow 2))).add ((ht0b.mul (hk1b.pow 2)).mul ht1b)).sub
        ((((hk0b.pow 2).const_mul (3 / 2 : ℝ)).mul (ht0b.pow 3)).mul hk1b)).add
        ((((hk0b.pow 3).const_mul (3 / 2 : ℝ)).mul (ht0b.pow 2)).mul ht1b))
    · simpa using ((((((((((hk2t.mul ht3t).sub (ht2t.mul hk3t)).add
        ((hk0t.mul (ht0t.pow 2)).mul hk3t)).sub (((hk0t.pow 2).mul ht0t).mul ht3t)).sub
        (((hk1t.mul (ht0t.pow 2)).add
          (((hk0t.const_mul 2).mul ht0t).mul ht1t)).mul hk2t)).add
        (((((hk0t.const_mul 2).mul hk1t).mul ht0t).add
          ((hk0t.pow 2).mul ht1t)).mul ht2t)).sub
        ((hk0t.mul hk1t).mul (ht1t.pow 2))).add ((ht0t.mul (hk1t.pow 2)).mul ht1t)).sub
        ((((hk0t.pow 2).const_mul (3 / 2 : ℝ)).mul (ht0t.pow 3)).mul hk1t)).add
        ((((hk0t.pow 3).const_mul (3 / 2 : ℝ)).mul (ht0t.pow 2)).mul ht1t))
  have hz3 : ∫ s, (aknsDeltaH3 k₀ τ₀).1 s * (aknsHigherNlsFlow k₀ τ₀).1 s +
      (aknsDeltaH3 k₀ τ₀).2 s * (aknsHigherNlsFlow k₀ τ₀).2 s = 0 := by
    have hk0d := fun s ↦ (hκs.differentiable (by norm_num) s).hasDerivAt
    have ht0d := fun s ↦ (hτs.differentiable (by norm_num) s).hasDerivAt
    have hk1d := hasDerivAt_d1 hκs (by norm_num)
    have ht1d := hasDerivAt_d1 hτs (by norm_num)
    have hk2d := hasDerivAt_it hκs (m := 2) (n := 6) (by norm_num)
    have ht2d := hasDerivAt_it hτs (m := 2) (n := 6) (by norm_num)
    have hk3d := hasDerivAt_it hκs (m := 3) (n := 6) (by norm_num)
    have ht3d := hasDerivAt_it hτs (m := 3) (n := 6) (by norm_num)
    have hw1 : Differentiable ℝ (aknsDeltaH3 k₀ τ₀).1 := by
      simp only [aknsDeltaH3_apply]
      exact (diff_it (n := 6) hτs (by norm_num)).sub
        ((((hκs.differentiable (by norm_num)).const_mul 3).mul
          (hτs.differentiable (by norm_num))).mul (diff_d1 hτs (by norm_num)))
    have hw2 : Differentiable ℝ (aknsDeltaH3 k₀ τ₀).2 := by
      simp only [aknsDeltaH3_apply]
      exact (diff_it (n := 6) hκs (by norm_num)).neg.add
        ((((hκs.differentiable (by norm_num)).const_mul 3).mul
          (hτs.differentiable (by norm_num))).mul (diff_d1 hκs (by norm_num)))
    refine integral_pairing_eq_zero_of_isAknsJ2Action (κ := k₀) (τ := τ₀)
      (w₁ := (aknsDeltaH3 k₀ τ₀).1) (w₂ := (aknsDeltaH3 k₀ τ₀).2)
      (r₁ := (aknsHigherNlsFlow k₀ τ₀).1) (r₂ := (aknsHigherNlsFlow k₀ τ₀).2)
      (G := fun s ↦ k₀ s * iteratedDeriv 2 τ₀ s - deriv k₀ s * deriv τ₀ s +
        τ₀ s * iteratedDeriv 2 k₀ s - (3 / 2 : ℝ) * k₀ s ^ 2 * τ₀ s ^ 2)
      (fun s ↦ by
        convert ((((hk0d s).fun_mul (ht2d s)).fun_sub ((hk1d s).fun_mul (ht1d s))).fun_add
          ((ht0d s).fun_mul (hk2d s))).fun_sub
          ((((hk0d s).fun_pow 2).const_mul (3 / 2 : ℝ)).fun_mul ((ht0d s).fun_pow 2)) using 1
        simp only [aknsDeltaH3_apply]; ring)
      (fun s ↦ by
        have hd : deriv (fun u ↦ -iteratedDeriv 3 k₀ u + 3 * k₀ u * τ₀ u * deriv k₀ u) s =
            -iteratedDeriv 4 k₀ s +
              ((3 * deriv k₀ s * τ₀ s + 3 * k₀ s * deriv τ₀ s) * deriv k₀ s +
                3 * k₀ s * τ₀ s * iteratedDeriv 2 k₀ s) :=
          ((hk3d s).fun_neg.fun_add
            ((((hk0d s).const_mul 3).fun_mul (ht0d s)).fun_mul (hk1d s))).deriv.trans (by ring)
        simp only [aknsDeltaH3_apply, aknsHigherNlsFlow_apply]; rw [hd]; ring)
      (fun s ↦ by
        have hd : deriv (fun u ↦ iteratedDeriv 3 τ₀ u - 3 * k₀ u * τ₀ u * deriv τ₀ u) s =
            iteratedDeriv 4 τ₀ s -
              ((3 * deriv k₀ s * τ₀ s + 3 * k₀ s * deriv τ₀ s) * deriv τ₀ s +
                3 * k₀ s * τ₀ s * iteratedDeriv 2 τ₀ s) :=
          ((ht3d s).fun_sub
            ((((hk0d s).const_mul 3).fun_mul (ht0d s)).fun_mul (ht1d s))).deriv.trans (by ring)
        simp only [aknsDeltaH3_apply, aknsHigherNlsFlow_apply]; rw [hd]; ring)
      hw1 hw2 hV3 ?_ ?_
    · simpa [aknsDeltaH3_apply] using
        (((ht3b.sub (((hk0b.const_mul 3).mul ht0b).mul ht1b)).mul
          (hk3b.neg.add (((hk0b.const_mul 3).mul ht0b).mul hk1b))).add
          (((((hk0b.mul ht2b).sub (hk1b.mul ht1b)).add (ht0b.mul hk2b)).sub
            (((hk0b.pow 2).const_mul (3 / 2 : ℝ)).mul (ht0b.pow 2))).pow 2 |>.const_mul
            (1 / 2 : ℝ))).neg
    · simpa [aknsDeltaH3_apply] using
        (((ht3t.sub (((hk0t.const_mul 3).mul ht0t).mul ht1t)).mul
          (hk3t.neg.add (((hk0t.const_mul 3).mul ht0t).mul hk1t))).add
          (((((hk0t.mul ht2t).sub (hk1t.mul ht1t)).add (ht0t.mul hk2t)).sub
            (((hk0t.pow 2).const_mul (3 / 2 : ℝ)).mul (ht0t.pow 2))).pow 2 |>.const_mul
            (1 / 2 : ℝ))).neg
  exact ⟨(hz1 ▸ hd1).deriv, (hz2 ▸ hd2).deriv, (hz3 ▸ hd3).deriv⟩

end ConservationTheorems

section SolitonWitness

private noncomputable def sechFun (x : ℝ) : ℝ := (Real.cosh x)⁻¹

private lemma contDiff_sechFun : ContDiff ℝ ⊤ sechFun :=
  Real.contDiff_cosh.inv fun x ↦ (Real.cosh_pos x).ne'

private lemma sechFun_pos (x : ℝ) : 0 < sechFun x := inv_pos.mpr (Real.cosh_pos x)

private lemma sechFun_le_one (x : ℝ) : sechFun x ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_cosh x)

private lemma sechFun_le_exp (x : ℝ) : sechFun x ≤ 2 * Real.exp (-|x|) := by
  have hc : Real.exp |x| / 2 ≤ Real.cosh x := by
    rw [Real.cosh_eq]
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
    · rw [abs_of_neg (not_le.mp hx)]; linarith [Real.exp_pos x]
  calc sechFun x = (Real.cosh x)⁻¹ := rfl
    _ ≤ (Real.exp |x| / 2)⁻¹ := inv_anti₀ (by positivity) hc
    _ = 2 * Real.exp (-|x|) := by rw [Real.exp_neg]; field_simp

private lemma sechFun_shift_le_exp {s t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    sechFun (s + t) ≤ 2 * Real.exp 1 * Real.exp (-|s|) := by
  have htri : |s| ≤ |s + t| + 1 := by
    have ht1 : |t| ≤ 1 := abs_le.mpr ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    calc |s| = |s + t + (-t)| := by ring_nf
      _ ≤ |s + t| + |-t| := abs_add_le _ _
      _ ≤ |s + t| + 1 := by rw [abs_neg]; linarith
  have hexp : Real.exp (-|s + t|) ≤ Real.exp 1 * Real.exp (-|s|) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  calc sechFun (s + t) ≤ 2 * Real.exp (-|s + t|) := sechFun_le_exp _
    _ ≤ 2 * (Real.exp 1 * Real.exp (-|s|)) := mul_le_mul_of_nonneg_left hexp (by norm_num)
    _ = 2 * Real.exp 1 * Real.exp (-|s|) := by ring

private lemma abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  have h := Real.one_sub_tanh_sq x
  have hp : 0 ≤ 1 / Real.cosh x ^ 2 := by positivity
  linarith

private lemma hasDerivAt_sechFun (x : ℝ) : HasDerivAt sechFun (-Real.tanh x * sechFun x) x :=
  Real.hasDerivAt_inv_cosh x

private lemma deriv_sechFun_eq : deriv sechFun = fun x ↦ -Real.tanh x * sechFun x :=
  funext fun x ↦ (hasDerivAt_sechFun x).deriv

private lemma hasDerivAt_deriv_sechFun (x : ℝ) :
    HasDerivAt (deriv sechFun) (sechFun x - 2 * sechFun x ^ 3) x := by
  rw [deriv_sechFun_eq]
  have hd := (Real.hasDerivAt_tanh x).fun_neg.fun_mul (hasDerivAt_sechFun x)
  convert hd using 1
  have h1 := Real.one_sub_tanh_sq x
  have ht2 : Real.tanh x ^ 2 = 1 - sechFun x ^ 2 := by
    simp only [sechFun, one_div, inv_pow] at h1 ⊢; linarith
  have hsq : 1 / Real.cosh x ^ 2 = sechFun x ^ 2 := by simp only [sechFun, one_div, inv_pow]
  rw [hsq]; ring_nf; rw [ht2]; ring

private lemma iter2_sechFun_eq :
    iteratedDeriv 2 sechFun = fun x ↦ sechFun x - 2 * sechFun x ^ 3 := by
  ext x; rw [← deriv_it_eq 1, iteratedDeriv_one]; exact (hasDerivAt_deriv_sechFun x).deriv

private lemma hasDerivAt_iter2_sechFun (x : ℝ) :
    HasDerivAt (iteratedDeriv 2 sechFun) ((1 - 6 * sechFun x ^ 2) * deriv sechFun x) x := by
  rw [iter2_sechFun_eq]
  have hd := (hasDerivAt_sechFun x).fun_sub (((hasDerivAt_sechFun x).fun_pow 3).const_mul 2)
  convert hd using 1; rw [deriv_sechFun_eq]; ring

private lemma iter3_sechFun_eq :
    iteratedDeriv 3 sechFun = fun x ↦ (1 - 6 * sechFun x ^ 2) * deriv sechFun x := by
  ext x; rw [← deriv_it_eq 2]; exact (hasDerivAt_iter2_sechFun x).deriv

private lemma iter4_sechFun_eq :
    iteratedDeriv 4 sechFun = fun x ↦
      (1 - 6 * sechFun x ^ 2) * iteratedDeriv 2 sechFun x -
        12 * sechFun x * deriv sechFun x ^ 2 := by
  ext x; rw [← deriv_it_eq 3, iter3_sechFun_eq]
  have hd := ((hasDerivAt_const x (1 : ℝ)).fun_sub
    (((hasDerivAt_sechFun x).fun_pow 2).const_mul 6)).fun_mul (hasDerivAt_deriv_sechFun x)
  rw [hd.deriv, iter2_sechFun_eq, deriv_sechFun_eq]; ring

private lemma abs_deriv_sechFun_le (x : ℝ) : |deriv sechFun x| ≤ sechFun x := by
  rw [deriv_sechFun_eq, abs_mul, abs_neg, abs_of_pos (sechFun_pos x)]
  exact mul_le_of_le_one_left (sechFun_pos x).le (abs_tanh_le_one x)

private lemma abs_iter2_sechFun_le (x : ℝ) : |iteratedDeriv 2 sechFun x| ≤ 3 * sechFun x := by
  rw [iter2_sechFun_eq]
  have hs0 := sechFun_pos x; have hs1 := sechFun_le_one x
  have hsq : sechFun x ^ 2 ≤ sechFun x := by nlinarith
  have hcube : sechFun x ^ 3 ≤ sechFun x := by nlinarith [sq_nonneg (sechFun x)]
  calc |sechFun x - 2 * sechFun x ^ 3|
      ≤ |sechFun x| + |2 * sechFun x ^ 3| := abs_sub _ _
    _ = sechFun x + 2 * sechFun x ^ 3 := by
        rw [abs_of_pos hs0, abs_of_nonneg (by positivity)]
    _ ≤ 3 * sechFun x := by linarith

private lemma norm_iteratedDeriv_sechFun_le (k : ℕ) (hk : k ≤ 4) (x : ℝ) :
    ‖iteratedDeriv k sechFun x‖ ≤ 33 * sechFun x := by
  have hs0 := sechFun_pos x; have hs1 := sechFun_le_one x
  have h1 := abs_deriv_sechFun_le x; have h2 := abs_iter2_sechFun_le x
  have h6 : |1 - 6 * sechFun x ^ 2| ≤ 7 := by
    have hsq : sechFun x ^ 2 ≤ 1 := by nlinarith
    rw [abs_le]; constructor <;> linarith [sq_nonneg (sechFun x)]
  rw [Real.norm_eq_abs]
  interval_cases k
  · simp only [iteratedDeriv_zero, abs_of_pos hs0]; linarith
  · rw [iteratedDeriv_one]; linarith
  · linarith
  · rw [iter3_sechFun_eq, abs_mul]
    calc |1 - 6 * sechFun x ^ 2| * |deriv sechFun x| ≤ 7 * sechFun x := by gcongr
      _ ≤ 33 * sechFun x := by linarith
  · rw [iter4_sechFun_eq]
    calc |(1 - 6 * sechFun x ^ 2) * iteratedDeriv 2 sechFun x -
          12 * sechFun x * deriv sechFun x ^ 2|
        ≤ |(1 - 6 * sechFun x ^ 2) * iteratedDeriv 2 sechFun x| +
            |12 * sechFun x * deriv sechFun x ^ 2| := abs_sub _ _
      _ = |1 - 6 * sechFun x ^ 2| * |iteratedDeriv 2 sechFun x| +
            12 * sechFun x * |deriv sechFun x| ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 12 * sechFun x),
            abs_pow]
      _ ≤ 7 * (3 * sechFun x) + 12 * sechFun x * 1 := by
          have : |deriv sechFun x| ^ 2 ≤ 1 := by
            have : |deriv sechFun x| ≤ 1 := by linarith
            nlinarith [abs_nonneg (deriv sechFun x)]
          gcongr
      _ = 33 * sechFun x := by ring

private noncomputable def scaledSech (c s t : ℝ) : ℝ := c * sechFun (s + t)

private lemma scaledSech_contDiff (c t : ℝ) : ContDiff ℝ ⊤ (fun u ↦ scaledSech c u t) :=
  (contDiff_sechFun.comp (contDiff_id.add contDiff_const)).const_smul c

private lemma scaledSech_cont_it (c t : ℝ) (k : ℕ) :
    Continuous (iteratedDeriv k (fun u ↦ scaledSech c u t)) :=
  ((scaledSech_contDiff c t).of_le le_top).continuous_iteratedDeriv k le_rfl

private lemma scaledSech_it (c : ℝ) (k : ℕ) (s t : ℝ) :
    iteratedDeriv k (fun u ↦ scaledSech c u t) s = c * iteratedDeriv k sechFun (s + t) := by
  have hcd : ContDiffAt ℝ k (fun y ↦ sechFun (y + t)) s :=
    ((contDiff_sechFun.comp (contDiff_id.add contDiff_const)).of_le le_top).contDiffAt
  change iteratedDeriv k (fun u ↦ c * (fun y ↦ sechFun (y + t)) u) s = _
  rw [iteratedDeriv_const_mul c hcd, iteratedDeriv_comp_add_const]

private lemma sechFun_tendsto_zero :
    Tendsto sechFun atBot (𝓝 0) ∧ Tendsto sechFun atTop (𝓝 0) :=
  ⟨tendsto_inv_atTop_zero.comp Real.tendsto_cosh_atBot,
    tendsto_inv_atTop_zero.comp Real.tendsto_cosh_atTop⟩

private lemma scaledSech_dec (c : ℝ) (k : ℕ) (hk : k ≤ 4) :
    Tendsto (iteratedDeriv k (fun u ↦ scaledSech c u 0)) atBot (𝓝 0) ∧
      Tendsto (iteratedDeriv k (fun u ↦ scaledSech c u 0)) atTop (𝓝 0) := by
  refine ⟨squeeze_zero_norm (fun s ↦ ?_)
      (by simpa using sechFun_tendsto_zero.1.const_mul (‖c‖ * 33)),
    squeeze_zero_norm (fun s ↦ ?_)
      (by simpa using sechFun_tendsto_zero.2.const_mul (‖c‖ * 33))⟩
  all_goals
  · rw [scaledSech_it, add_zero, norm_mul]
    have := norm_iteratedDeriv_sechFun_le k hk s
    calc ‖c‖ * ‖iteratedDeriv k sechFun s‖ ≤ ‖c‖ * (33 * sechFun s) := by gcongr
      _ = ‖c‖ * 33 * sechFun s := by ring

private lemma scaledSech_hasDerivAt_t (c s t : ℝ) :
    HasDerivAt (scaledSech c s) (deriv (fun u ↦ scaledSech c u t) s) t := by
  rw [← iteratedDeriv_one, scaledSech_it]
  have hd := ((hasDerivAt_sechFun (t + s)).comp t ((hasDerivAt_id t).add_const s)).const_mul c
  convert hd using 1
  · ext r; simp only [scaledSech, Function.comp_apply, id_eq, add_comm s r]
  · simp only [iteratedDeriv_one, deriv_sechFun_eq, add_comm s t]; ring

private lemma scaledSech_deriv_hasDerivAt_t (c s t : ℝ) :
    HasDerivAt (fun r ↦ deriv (fun u ↦ scaledSech c u r) s)
      (iteratedDeriv 2 (fun u ↦ scaledSech c u t) s) t := by
  rw [scaledSech_it]
  have hds := (hasDerivAt_deriv_sechFun (t + s)).comp t ((hasDerivAt_id t).add_const s)
  convert hds.const_mul c using 1
  · ext r
    simp only [← iteratedDeriv_one, scaledSech_it, Function.comp_apply, id_eq, add_comm s r]
  · rw [iter2_sechFun_eq]; simp only [add_comm s t, mul_one]

private lemma scaledSech_iter2_hasDerivAt_t (c s t : ℝ) :
    HasDerivAt (fun r ↦ iteratedDeriv 2 (fun u ↦ scaledSech c u r) s)
      (iteratedDeriv 3 (fun u ↦ scaledSech c u t) s) t := by
  rw [scaledSech_it]
  have hds := (hasDerivAt_iter2_sechFun (t + s)).comp t ((hasDerivAt_id t).add_const s)
  convert hds.const_mul c using 1
  · ext r; simp only [scaledSech_it, Function.comp_apply, id_eq, add_comm s r]
  · rw [iter3_sechFun_eq]; simp only [add_comm s t, mul_one]

private lemma sol_mkdvFlow_eq (t : ℝ) :
    aknsMkdvFlow (fun u ↦ scaledSech (1 / 2) u t) (fun u ↦ scaledSech (-4) u t) =
      (deriv (fun u ↦ scaledSech (1 / 2) u t), deriv (fun u ↦ scaledSech (-4) u t)) := by
  ext s
  · simp only [aknsMkdvFlow_apply, ← iteratedDeriv_one]
    simp only [scaledSech_it]
    rw [iter3_sechFun_eq]; simp only [iteratedDeriv_one, scaledSech]; ring
  · simp only [aknsMkdvFlow_apply, ← iteratedDeriv_one]
    simp only [scaledSech_it]
    rw [iter3_sechFun_eq]; simp only [iteratedDeriv_one, scaledSech]; ring

private lemma sol_ham2Density_cont (t : ℝ) :
    Continuous
      (aknsHam2Density (fun u ↦ scaledSech (1 / 2) u t) (fun u ↦ scaledSech (-4) u t)) := by
  have hk := (scaledSech_contDiff (1 / 2) t).continuous
  have ht := (scaledSech_contDiff (-4) t).continuous
  have hk1 := scaledSech_cont_it (1 / 2) t 1; have ht1 := scaledSech_cont_it (-4) t 1
  simp only [aknsHam2Density_def, ← iteratedDeriv_one]; fun_prop

private lemma sol_ham2_zero_eq :
    aknsHam2 (fun s ↦ scaledSech (1 / 2) s 0) (fun s ↦ scaledSech (-4) s 0) = 4 / 3 := by
  have hd_eq : ∀ s : ℝ, aknsHam2Density (fun u ↦ scaledSech (1 / 2) u 0)
      (fun u ↦ scaledSech (-4) u 0) s = -4 * sechFun s ^ 2 + 8 * sechFun s ^ 4 := by
    intro s
    simp only [aknsHam2Density_apply, ← iteratedDeriv_one]
    simp only [scaledSech_it]
    simp only [iteratedDeriv_one, deriv_sechFun_eq, scaledSech, add_zero]
    have h1 := Real.one_sub_tanh_sq s
    have ht2 : Real.tanh s ^ 2 = 1 - sechFun s ^ 2 := by
      simp only [sechFun, one_div, inv_pow] at h1 ⊢; linarith
    calc 2 * ((1 / 2) * (-Real.tanh s * sechFun s)) * (-4 * (-Real.tanh s * sechFun s)) +
          ((1 / 2) * sechFun s) ^ 2 * (-4 * sechFun s) ^ 2
        = -4 * Real.tanh s ^ 2 * sechFun s ^ 2 + 4 * sechFun s ^ 4 := by ring
      _ = -4 * (1 - sechFun s ^ 2) * sechFun s ^ 2 + 4 * sechFun s ^ 4 := by rw [ht2]
      _ = -4 * sechFun s ^ 2 + 8 * sechFun s ^ 4 := by ring
  have hQ_int : Integrable fun s : ℝ ↦ aknsHam2Density (fun u ↦ scaledSech (1 / 2) u 0)
      (fun u ↦ scaledSech (-4) u 0) s - (4 / 3 : ℝ) * sechFun s ^ 2 := by
    have hcont : Continuous fun s : ℝ ↦ -4 * sechFun s ^ 2 + 8 * sechFun s ^ 4 -
        (4 / 3 : ℝ) * sechFun s ^ 2 := by have := contDiff_sechFun.continuous; fun_prop
    refine ((TauCeti.integrable_exp_neg_mul_abs zero_lt_one).const_mul 40).mono'
      (by simp_rw [hd_eq]; exact hcont.aestronglyMeasurable) (Eventually.of_forall fun s ↦ ?_)
    rw [hd_eq, Real.norm_eq_abs]
    have hs1 := sechFun_le_one s; have hs0 := sechFun_pos s; have hse := sechFun_le_exp s
    have hsq : sechFun s ^ 2 ≤ sechFun s := by nlinarith
    have h4 : sechFun s ^ 4 ≤ sechFun s := by nlinarith [sq_nonneg (sechFun s)]
    calc |-4 * sechFun s ^ 2 + 8 * sechFun s ^ 4 - (4 / 3 : ℝ) * sechFun s ^ 2|
        = |(16 / 3 : ℝ) * sechFun s ^ 2 - 8 * sechFun s ^ 4| := by rw [← abs_neg]; ring_nf
      _ ≤ (16 / 3 : ℝ) * sechFun s ^ 2 + 8 * sechFun s ^ 4 := by
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      _ ≤ 20 * sechFun s := by linarith
      _ ≤ 20 * (2 * Real.exp (-|s|)) := by linarith
      _ = 40 * Real.exp (-(1 * |s|)) := by ring
  have hQ_deriv : ∀ s : ℝ, HasDerivAt (fun x ↦ (8 / 3 : ℝ) * sechFun x ^ 2 * Real.tanh x)
      (aknsHam2Density (fun u ↦ scaledSech (1 / 2) u 0) (fun u ↦ scaledSech (-4) u 0) s -
        (4 / 3 : ℝ) * sechFun s ^ 2) s := by
    intro s
    have hd := ((((hasDerivAt_sechFun s).fun_pow 2).const_mul (8 / 3 : ℝ)).fun_mul
      (Real.hasDerivAt_tanh s))
    convert hd using 1; rw [hd_eq]
    have h1 := Real.one_sub_tanh_sq s
    have ht2 : Real.tanh s ^ 2 = 1 - sechFun s ^ 2 := by
      simp only [sechFun, one_div, inv_pow] at h1 ⊢; linarith
    have hsq : 1 / Real.cosh s ^ 2 = sechFun s ^ 2 := by simp only [sechFun, one_div, inv_pow]
    rw [hsq]; ring_nf; rw [ht2]; ring
  have hQ_bot : Tendsto (fun x ↦ (8 / 3 : ℝ) * sechFun x ^ 2 * Real.tanh x) atBot (𝓝 0) := by
    simpa using
      (((sechFun_tendsto_zero.1.pow 2).const_mul (8 / 3 : ℝ)).mul Real.tendsto_tanh_atBot)
  have hQ_top : Tendsto (fun x ↦ (8 / 3 : ℝ) * sechFun x ^ 2 * Real.tanh x) atTop (𝓝 0) := by
    simpa using
      (((sechFun_tendsto_zero.2.pow 2).const_mul (8 / 3 : ℝ)).mul Real.tendsto_tanh_atTop)
  have hzero :=
    (MeasureTheory.integral_of_hasDerivAt_of_tendsto hQ_deriv hQ_int hQ_bot hQ_top).trans
      (sub_zero 0)
  have hsech2_int : Integrable fun s : ℝ ↦ (4 / 3 : ℝ) * sechFun s ^ 2 := by
    simpa [sechFun, one_div, inv_pow] using
      TauCeti.integrable_one_div_cosh_sq.const_mul (4 / 3 : ℝ)
  have hdens_int : Integrable (aknsHam2Density (fun u ↦ scaledSech (1 / 2) u 0)
      (fun u ↦ scaledSech (-4) u 0)) := by
    convert hQ_int.add hsech2_int using 1; ext s; simp
  rw [integral_sub hdens_int hsech2_int, sub_eq_zero, integral_const_mul] at hzero
  have h2 : ∫ s : ℝ, sechFun s ^ 2 = 2 := by
    simpa [sechFun, one_div, inv_pow] using TauCeti.integral_one_div_cosh_sq
  rw [aknsHam2_apply, hzero, h2]; norm_num

/-- Non-trivial decaying soliton conservation witness: the `k₀ = -8, k₁ = 1, δ₁ = 0` MKdV
one-soliton `(κ(s, t), τ(s, t)) = ((2 cosh(s + t))⁻¹, -8 κ(s, t))` satisfies every hypothesis
of `aknsHams_conserved_mkdv` simultaneously (smoothness, PDE, spatial exponential decay for all
`k ≤ 4`, integrability, and uniform dominated bounds on `Ioo (-1) 1`), has non-constant
amplitude `κ(0, 0) ≠ 0`, preserves `H₂(t) = 4 / 3 ≠ 0` for all `t`, and satisfies
`dH_m/dt|_{t=0} = 0` for `m = 1, 2, 3`. -/
theorem exists_akns_soliton_hams_conserved :
    ∃ (κ τ : ℝ → ℝ → ℝ) (b₁ b₂ b₃ : ℝ → ℝ),
      κ 0 0 ≠ 0 ∧ κ 0 0 ≠ κ 1 0 ∧
      (∀ t, aknsHam2 (fun s ↦ κ s t) (fun s ↦ τ s t) = 4 / 3) ∧
      (∀ s, ∀ t ∈ Ioo (-1 : ℝ) 1,
        HasDerivAt (κ s) ((aknsMkdvFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).1 s) t) ∧
      (∀ s, ∀ t ∈ Ioo (-1 : ℝ) 1,
        HasDerivAt (τ s) ((aknsMkdvFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).2 s) t) ∧
      (∀ s, ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun r ↦ deriv (fun u ↦ κ u r) s)
        (deriv (aknsMkdvFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).1 s) t) ∧
      (∀ s, ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun r ↦ deriv (fun u ↦ τ u r) s)
        (deriv (aknsMkdvFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).2 s) t) ∧
      (∀ s, ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun r ↦ iteratedDeriv 2 (fun u ↦ κ u r) s)
        (iteratedDeriv 2 (aknsMkdvFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).1 s) t) ∧
      (∀ s, ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun r ↦ iteratedDeriv 2 (fun u ↦ τ u r) s)
        (iteratedDeriv 2 (aknsMkdvFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).2 s) t) ∧
      ContDiff ℝ 5 (fun s ↦ κ s 0) ∧ ContDiff ℝ 5 (fun s ↦ τ s 0) ∧
      (∀ k ≤ 4, Tendsto (iteratedDeriv k (fun u ↦ κ u 0)) atBot (𝓝 0) ∧
        Tendsto (iteratedDeriv k (fun u ↦ κ u 0)) atTop (𝓝 0)) ∧
      (∀ k ≤ 4, Tendsto (iteratedDeriv k (fun u ↦ τ u 0)) atBot (𝓝 0) ∧
        Tendsto (iteratedDeriv k (fun u ↦ τ u 0)) atTop (𝓝 0)) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ),
        AEStronglyMeasurable (aknsHam1Density (fun u ↦ κ u t) (fun u ↦ τ u t)) volume) ∧
      Integrable (aknsHam1Density (fun u ↦ κ u 0) (fun u ↦ τ u 0)) ∧
      Integrable b₁ ∧
      (∀ s, ∀ t ∈ Ioo (-1 : ℝ) 1, ‖aknsHam1VarDensity (fun u ↦ κ u t) (fun u ↦ τ u t)
        (aknsMkdvFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).1
        (aknsMkdvFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).2 s‖ ≤ b₁ s) ∧
      Integrable (fun s ↦
        (aknsDeltaH1 (fun u ↦ κ u 0) (fun u ↦ τ u 0)).1 s *
          (aknsMkdvFlow (fun u ↦ κ u 0) (fun u ↦ τ u 0)).1 s +
        (aknsDeltaH1 (fun u ↦ κ u 0) (fun u ↦ τ u 0)).2 s *
          (aknsMkdvFlow (fun u ↦ κ u 0) (fun u ↦ τ u 0)).2 s) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ),
        AEStronglyMeasurable (aknsHam2Density (fun u ↦ κ u t) (fun u ↦ τ u t)) volume) ∧
      Integrable (aknsHam2Density (fun u ↦ κ u 0) (fun u ↦ τ u 0)) ∧
      Integrable b₂ ∧
      (∀ s, ∀ t ∈ Ioo (-1 : ℝ) 1, ‖aknsHam2VarDensity (fun u ↦ κ u t) (fun u ↦ τ u t)
        (aknsMkdvFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).1
        (aknsMkdvFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).2 s‖ ≤ b₂ s) ∧
      Integrable (fun s ↦
        (aknsDeltaH2 (fun u ↦ κ u 0) (fun u ↦ τ u 0)).1 s *
          (aknsMkdvFlow (fun u ↦ κ u 0) (fun u ↦ τ u 0)).1 s +
        (aknsDeltaH2 (fun u ↦ κ u 0) (fun u ↦ τ u 0)).2 s *
          (aknsMkdvFlow (fun u ↦ κ u 0) (fun u ↦ τ u 0)).2 s) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ),
        AEStronglyMeasurable (aknsHam3Density (fun u ↦ κ u t) (fun u ↦ τ u t)) volume) ∧
      Integrable (aknsHam3Density (fun u ↦ κ u 0) (fun u ↦ τ u 0)) ∧
      Integrable b₃ ∧
      (∀ s, ∀ t ∈ Ioo (-1 : ℝ) 1, ‖aknsHam3VarDensity (fun u ↦ κ u t) (fun u ↦ τ u t)
        (aknsMkdvFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).1
        (aknsMkdvFlow (fun u ↦ κ u t) (fun u ↦ τ u t)).2 s‖ ≤ b₃ s) ∧
      (deriv (fun t ↦ aknsHam1 (fun s ↦ κ s t) (fun s ↦ τ s t)) 0 = 0 ∧
        deriv (fun t ↦ aknsHam2 (fun s ↦ κ s t) (fun s ↦ τ s t)) 0 = 0 ∧
        deriv (fun t ↦ aknsHam3 (fun s ↦ κ s t) (fun s ↦ τ s t)) 0 = 0) := by
  let solK := scaledSech (1 / 2)
  let solT := scaledSech (-4)
  let b₂ : ℝ → ℝ := fun s ↦ 80 * Real.exp 1 * Real.exp (-|s|)
  have hs_nhds : Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hne0 : solK 0 0 ≠ 0 := by
    simp only [solK, scaledSech, add_zero, mul_ne_zero_iff, ne_eq, one_div, inv_eq_zero,
      OfNat.ofNat_ne_zero, not_false_eq_true, true_and]
    exact (sechFun_pos 0).ne'
  have hnc : solK 0 0 ≠ solK 1 0 := by
    have hgt : (1 : ℝ) < Real.cosh 1 := by
      rw [Real.cosh_eq]
      nlinarith [Real.one_lt_exp_iff.mpr zero_lt_one, Real.exp_neg 1,
        mul_inv_cancel₀ (Real.exp_pos (1 : ℝ)).ne']
    simp only [solK, scaledSech, add_zero, sechFun, Real.cosh_zero]
    intro heq
    have : Real.cosh 1 = 1 := by simpa using congrArg Inv.inv (by linarith : (Real.cosh 1)⁻¹ = 1)
    linarith
  have hH2_all : ∀ t, aknsHam2 (fun s ↦ solK s t) (fun s ↦ solT s t) = 4 / 3 := fun t ↦ by
    have heq : aknsHam2Density (fun u ↦ solK u t) (fun u ↦ solT u t) =
        fun s ↦ aknsHam2Density (fun u ↦ solK u 0) (fun u ↦ solT u 0) (s + t) := by
      ext s
      simp only [aknsHam2Density_apply, ← iteratedDeriv_one, solK, solT]
      simp only [scaledSech_it]; simp only [add_zero, scaledSech]
    rw [aknsHam2_apply, heq, MeasureTheory.integral_add_right_eq_self, ← aknsHam2_apply]
    exact sol_ham2_zero_eq
  have hpde1 : ∀ s, ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (solK s) ((aknsMkdvFlow (fun u ↦ solK u t) (fun u ↦ solT u t)).1 s) t :=
    fun s t _ ↦ by
      rw [sol_mkdvFlow_eq]; dsimp only; exact scaledSech_hasDerivAt_t (1 / 2) s t
  have hpde2 : ∀ s, ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (solT s) ((aknsMkdvFlow (fun u ↦ solK u t) (fun u ↦ solT u t)).2 s) t :=
    fun s t _ ↦ by
      rw [sol_mkdvFlow_eq]; dsimp only; exact scaledSech_hasDerivAt_t (-4) s t
  have hst1 : ∀ s, ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun r ↦ deriv (fun u ↦ solK u r) s)
      (deriv (aknsMkdvFlow (fun u ↦ solK u t) (fun u ↦ solT u t)).1 s) t :=
    fun s t _ ↦ by
      rw [sol_mkdvFlow_eq]; dsimp only; rw [deriv_deriv_eq]
      exact scaledSech_deriv_hasDerivAt_t (1 / 2) s t
  have hst2 : ∀ s, ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun r ↦ deriv (fun u ↦ solT u r) s)
      (deriv (aknsMkdvFlow (fun u ↦ solK u t) (fun u ↦ solT u t)).2 s) t :=
    fun s t _ ↦ by
      rw [sol_mkdvFlow_eq]; dsimp only; rw [deriv_deriv_eq]
      exact scaledSech_deriv_hasDerivAt_t (-4) s t
  have hsst1 : ∀ s, ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun r ↦ iteratedDeriv 2 (fun u ↦ solK u r) s)
        (iteratedDeriv 2 (aknsMkdvFlow (fun u ↦ solK u t) (fun u ↦ solT u t)).1 s) t :=
    fun s t _ ↦ by
      rw [sol_mkdvFlow_eq]; dsimp only; rw [iter2_deriv_eq]
      exact scaledSech_iter2_hasDerivAt_t (1 / 2) s t
  have hsst2 : ∀ s, ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun r ↦ iteratedDeriv 2 (fun u ↦ solT u r) s)
        (iteratedDeriv 2 (aknsMkdvFlow (fun u ↦ solK u t) (fun u ↦ solT u t)).2 s) t :=
    fun s t _ ↦ by
      rw [sol_mkdvFlow_eq]; dsimp only; rw [iter2_deriv_eq]
      exact scaledSech_iter2_hasDerivAt_t (-4) s t
  have hκs : ContDiff ℝ 5 (fun s ↦ solK s 0) :=
    (scaledSech_contDiff (1 / 2) 0).of_le (by norm_num)
  have hτs : ContDiff ℝ 5 (fun s ↦ solT s 0) := (scaledSech_contDiff (-4) 0).of_le (by norm_num)
  have hκ_dec := scaledSech_dec (1 / 2)
  have hτ_dec := scaledSech_dec (-4)
  have hF1_zero : ∀ t, aknsHam1Density (fun u ↦ solK u t) (fun u ↦ solT u t) = fun _ ↦ 0 :=
    fun t ↦ funext fun s ↦ by
      simp only [aknsHam1Density_apply, ← iteratedDeriv_one, solK, solT]
      simp only [scaledSech_it]; simp only [scaledSech]; ring
  have hF3_zero : ∀ t, aknsHam3Density (fun u ↦ solK u t) (fun u ↦ solT u t) = fun _ ↦ 0 :=
    fun t ↦ funext fun s ↦ by
      simp only [aknsHam3Density_apply, ← iteratedDeriv_one, solK, solT]
      simp only [scaledSech_it]; simp only [scaledSech]; ring
  have hF1_meas : ∀ᶠ t in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (aknsHam1Density (fun u ↦ solK u t) (fun u ↦ solT u t)) volume :=
    Eventually.of_forall fun t ↦ by rw [hF1_zero t]; exact aestronglyMeasurable_zero
  have hF1_int : Integrable (aknsHam1Density (fun u ↦ solK u 0) (fun u ↦ solT u 0)) := by
    rw [hF1_zero 0]; exact integrable_zero ℝ ℝ volume
  have hF3_meas : ∀ᶠ t in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (aknsHam3Density (fun u ↦ solK u t) (fun u ↦ solT u t)) volume :=
    Eventually.of_forall fun t ↦ by rw [hF3_zero t]; exact aestronglyMeasurable_zero
  have hF3_int : Integrable (aknsHam3Density (fun u ↦ solK u 0) (fun u ↦ solT u 0)) := by
    rw [hF3_zero 0]; exact integrable_zero ℝ ℝ volume
  have hb1_zero : ∀ s, ∀ t ∈ Ioo (-1 : ℝ) 1,
      ‖aknsHam1VarDensity (fun u ↦ solK u t) (fun u ↦ solT u t)
        (aknsMkdvFlow (fun u ↦ solK u t) (fun u ↦ solT u t)).1
        (aknsMkdvFlow (fun u ↦ solK u t) (fun u ↦ solT u t)).2 s‖ ≤ (0 : ℝ) := by
    intro s t _; rw [sol_mkdvFlow_eq]
    have : aknsHam1VarDensity (fun u ↦ solK u t) (fun u ↦ solT u t)
        (deriv (fun u ↦ solK u t)) (deriv (fun u ↦ solT u t)) s = 0 := by
      simp only [aknsHam1VarDensity_apply, solK, solT]; simp only [deriv_deriv_eq]
      simp only [← iteratedDeriv_one]; simp only [scaledSech_it]; simp only [scaledSech]; ring
    rw [this, norm_zero]
  have hb3_zero : ∀ s, ∀ t ∈ Ioo (-1 : ℝ) 1,
      ‖aknsHam3VarDensity (fun u ↦ solK u t) (fun u ↦ solT u t)
        (aknsMkdvFlow (fun u ↦ solK u t) (fun u ↦ solT u t)).1
        (aknsMkdvFlow (fun u ↦ solK u t) (fun u ↦ solT u t)).2 s‖ ≤ (0 : ℝ) := by
    intro s t _; rw [sol_mkdvFlow_eq]
    have : aknsHam3VarDensity (fun u ↦ solK u t) (fun u ↦ solT u t)
        (deriv (fun u ↦ solK u t)) (deriv (fun u ↦ solT u t)) s = 0 := by
      simp only [aknsHam3VarDensity_apply, solK, solT]; simp only [iter2_deriv_eq, deriv_deriv_eq]
      simp only [← iteratedDeriv_one]; simp only [scaledSech_it]; simp only [scaledSech]; ring
    rw [this, norm_zero]
  have hV1 : Integrable fun s ↦
      (aknsDeltaH1 (fun u ↦ solK u 0) (fun u ↦ solT u 0)).1 s *
        (aknsMkdvFlow (fun u ↦ solK u 0) (fun u ↦ solT u 0)).1 s +
      (aknsDeltaH1 (fun u ↦ solK u 0) (fun u ↦ solT u 0)).2 s *
        (aknsMkdvFlow (fun u ↦ solK u 0) (fun u ↦ solT u 0)).2 s := by
    rw [show (fun s ↦ (aknsDeltaH1 (fun u ↦ solK u 0) (fun u ↦ solT u 0)).1 s *
        (aknsMkdvFlow (fun u ↦ solK u 0) (fun u ↦ solT u 0)).1 s +
      (aknsDeltaH1 (fun u ↦ solK u 0) (fun u ↦ solT u 0)).2 s *
        (aknsMkdvFlow (fun u ↦ solK u 0) (fun u ↦ solT u 0)).2 s) = fun _ ↦ 0 from
      funext fun s ↦ by
        rw [sol_mkdvFlow_eq]
        simp only [aknsDeltaH1_apply, ← iteratedDeriv_one, solK, solT]
        simp only [scaledSech_it]; ring]
    exact integrable_zero ℝ ℝ volume
  have hF2_meas : ∀ᶠ t in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (aknsHam2Density (fun u ↦ solK u t) (fun u ↦ solT u t)) volume :=
    Eventually.of_forall fun t ↦ (sol_ham2Density_cont t).aestronglyMeasurable
  have hF2_int : Integrable (aknsHam2Density (fun u ↦ solK u 0) (fun u ↦ solT u 0)) := by
    refine ((TauCeti.integrable_exp_neg_mul_abs zero_lt_one).const_mul 16).mono'
      (sol_ham2Density_cont 0).aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
    have h0 := sechFun_le_exp s; have hs1 := sechFun_le_one s; have hs0 := sechFun_pos s
    have h1 := abs_deriv_sechFun_le s; have h1le : |deriv sechFun s| ≤ 1 := by linarith
    simp only [aknsHam2Density_apply, ← iteratedDeriv_one, solK, solT]
    simp only [scaledSech_it]
    simp only [iteratedDeriv_one, scaledSech, add_zero, Real.norm_eq_abs]
    have ha : |2 * ((1 / 2) * deriv sechFun s) * (-4 * deriv sechFun s)| ≤ 4 * sechFun s := by
      rw [show 2 * ((1 / 2 : ℝ) * deriv sechFun s) * (-4 * deriv sechFun s) =
          -(4 * deriv sechFun s * deriv sechFun s) from by ring, abs_neg, abs_mul, abs_mul,
        abs_of_nonneg (by norm_num)]
      calc 4 * |deriv sechFun s| * |deriv sechFun s| ≤ 4 * sechFun s * 1 := by gcongr
        _ = 4 * sechFun s := by ring
    have hb : |((1 / 2 : ℝ) * sechFun s) ^ 2 * (-4 * sechFun s) ^ 2| ≤ 4 * sechFun s := by
      have hsq : sechFun s ^ 2 ≤ sechFun s := by nlinarith
      have h4 : sechFun s ^ 4 ≤ sechFun s := by nlinarith [sq_nonneg (sechFun s)]
      rw [show ((1 / 2 : ℝ) * sechFun s) ^ 2 * (-4 * sechFun s) ^ 2 = 4 * sechFun s ^ 4 from
        by ring, abs_of_nonneg (by positivity)]
      linarith
    calc |2 * ((1 / 2) * deriv sechFun s) * (-4 * deriv sechFun s) +
          ((1 / 2) * sechFun s) ^ 2 * (-4 * sechFun s) ^ 2|
        ≤ |2 * ((1 / 2) * deriv sechFun s) * (-4 * deriv sechFun s)| +
            |((1 / 2) * sechFun s) ^ 2 * (-4 * sechFun s) ^ 2| := abs_add_le _ _
      _ ≤ 8 * sechFun s := by linarith
      _ ≤ 8 * (2 * Real.exp (-|s|)) := by linarith
      _ = 16 * Real.exp (-(1 * |s|)) := by ring
  have hb2_int : Integrable b₂ := by
    simpa [b₂, mul_assoc] using (TauCeti.integrable_exp_neg_mul_abs zero_lt_one).const_mul
      (80 * Real.exp 1)
  have hb2 : ∀ s, ∀ t ∈ Ioo (-1 : ℝ) 1, ‖aknsHam2VarDensity (fun u ↦ solK u t) (fun u ↦ solT u t)
      (aknsMkdvFlow (fun u ↦ solK u t) (fun u ↦ solT u t)).1
      (aknsMkdvFlow (fun u ↦ solK u t) (fun u ↦ solT u t)).2 s‖ ≤ b₂ s := by
    intro s t ht; rw [sol_mkdvFlow_eq]
    set x := s + t
    have hs0 := sechFun_pos x; have hs1 := sechFun_le_one x
    have h1 := abs_deriv_sechFun_le x; have h2 := abs_iter2_sechFun_le x
    have h1le : |deriv sechFun x| ≤ 1 := by linarith
    have hse := sechFun_shift_le_exp (s := s) ht
    simp only [aknsHam2VarDensity_apply, solK, solT]
    simp only [deriv_deriv_eq]
    simp only [← iteratedDeriv_one]
    simp only [scaledSech_it]
    simp only [iteratedDeriv_one, scaledSech, Real.norm_eq_abs]
    have hsimp : 2 * ((1 / 2) * iteratedDeriv 2 sechFun x) * (-4 * deriv sechFun x) +
          2 * ((1 / 2) * deriv sechFun x) * (-4 * iteratedDeriv 2 sechFun x) +
          2 * ((1 / 2) * sechFun x) * ((1 / 2) * deriv sechFun x) * (-4 * sechFun x) ^ 2 +
          2 * ((1 / 2) * sechFun x) ^ 2 * (-4 * sechFun x) * (-4 * deriv sechFun x) =
        -8 * iteratedDeriv 2 sechFun x * deriv sechFun x +
          16 * sechFun x ^ 3 * deriv sechFun x := by ring
    rw [hsimp]
    have hcube : sechFun x ^ 3 ≤ sechFun x := by nlinarith [sq_nonneg (sechFun x)]
    calc |-8 * iteratedDeriv 2 sechFun x * deriv sechFun x +
          16 * sechFun x ^ 3 * deriv sechFun x|
        ≤ |-8 * iteratedDeriv 2 sechFun x * deriv sechFun x| +
            |16 * sechFun x ^ 3 * deriv sechFun x| := abs_add_le _ _
      _ = 8 * |iteratedDeriv 2 sechFun x| * |deriv sechFun x| +
            16 * sechFun x ^ 3 * |deriv sechFun x| := by
          simp only [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8),
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ sechFun x ^ 3)]
      _ ≤ 8 * (3 * sechFun x) * 1 + 16 * sechFun x * 1 := by gcongr
      _ = 40 * sechFun x := by ring
      _ ≤ 40 * (2 * Real.exp 1 * Real.exp (-|s|)) := by linarith
      _ = b₂ s := by dsimp [b₂]; ring
  have hV2 : Integrable fun s ↦
      (aknsDeltaH2 (fun u ↦ solK u 0) (fun u ↦ solT u 0)).1 s *
        (aknsMkdvFlow (fun u ↦ solK u 0) (fun u ↦ solT u 0)).1 s +
      (aknsDeltaH2 (fun u ↦ solK u 0) (fun u ↦ solT u 0)).2 s *
        (aknsMkdvFlow (fun u ↦ solK u 0) (fun u ↦ solT u 0)).2 s := by
    have hcont : Continuous fun s ↦
        (aknsDeltaH2 (fun u ↦ solK u 0) (fun u ↦ solT u 0)).1 s *
          (aknsMkdvFlow (fun u ↦ solK u 0) (fun u ↦ solT u 0)).1 s +
        (aknsDeltaH2 (fun u ↦ solK u 0) (fun u ↦ solT u 0)).2 s *
          (aknsMkdvFlow (fun u ↦ solK u 0) (fun u ↦ solT u 0)).2 s := by
      have hk := (scaledSech_contDiff (1 / 2) 0).continuous
      have ht := (scaledSech_contDiff (-4) 0).continuous
      have hk1 := scaledSech_cont_it (1 / 2) 0 1; have ht1 := scaledSech_cont_it (-4) 0 1
      have hk2 := scaledSech_cont_it (1 / 2) 0 2; have ht2 := scaledSech_cont_it (-4) 0 2
      have hk3 := scaledSech_cont_it (1 / 2) 0 3; have ht3 := scaledSech_cont_it (-4) 0 3
      simp only [aknsDeltaH2_apply, aknsMkdvFlow_apply, ← iteratedDeriv_one]; fun_prop
    refine ((TauCeti.integrable_exp_neg_mul_abs zero_lt_one).const_mul 40).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
    rw [sol_mkdvFlow_eq]
    have hs0 := sechFun_pos s; have hs1 := sechFun_le_one s; have hse := sechFun_le_exp s
    have h1 := abs_deriv_sechFun_le s; have h2 := abs_iter2_sechFun_le s
    have h2le : |iteratedDeriv 2 sechFun s| ≤ 3 := by linarith
    simp only [aknsDeltaH2_apply, ← iteratedDeriv_one, solK, solT]
    simp only [scaledSech_it]
    simp only [iteratedDeriv_one, scaledSech, add_zero, Real.norm_eq_abs]
    have hsimp : (-(-4 * iteratedDeriv 2 sechFun s) +
          (1 / 2) * sechFun s * (-4 * sechFun s) ^ 2) * ((1 / 2) * deriv sechFun s) +
        (-(1 / 2 * iteratedDeriv 2 sechFun s) +
          ((1 / 2) * sechFun s) ^ 2 * (-4 * sechFun s)) * (-4 * deriv sechFun s) =
        4 * iteratedDeriv 2 sechFun s * deriv sechFun s +
          8 * sechFun s ^ 3 * deriv sechFun s := by ring
    rw [hsimp]
    have hcube : sechFun s ^ 3 ≤ 1 := by nlinarith [sq_nonneg (sechFun s)]
    calc |4 * iteratedDeriv 2 sechFun s * deriv sechFun s +
          8 * sechFun s ^ 3 * deriv sechFun s|
        ≤ |4 * iteratedDeriv 2 sechFun s * deriv sechFun s| +
            |8 * sechFun s ^ 3 * deriv sechFun s| := abs_add_le _ _
      _ = 4 * |iteratedDeriv 2 sechFun s| * |deriv sechFun s| +
            8 * sechFun s ^ 3 * |deriv sechFun s| := by
          simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ sechFun s ^ 3)]
      _ ≤ 4 * 3 * sechFun s + 8 * 1 * sechFun s := by gcongr
      _ = 20 * sechFun s := by ring
      _ ≤ 20 * (2 * Real.exp (-|s|)) := by linarith
      _ = 40 * Real.exp (-(1 * |s|)) := by ring
  have hcons := aknsHams_conserved_mkdv hs_nhds hpde1 hpde2 hst1 hst2 hsst1 hsst2 hκs hτs
    hκ_dec hτ_dec hF1_meas hF1_int (integrable_zero ℝ ℝ volume) hb1_zero hV1
    hF2_meas hF2_int hb2_int hb2 hV2 hF3_meas hF3_int (integrable_zero ℝ ℝ volume) hb3_zero
  exact ⟨solK, solT, fun _ ↦ 0, b₂, fun _ ↦ 0, hne0, hnc, hH2_all, hpde1, hpde2, hst1, hst2,
    hsst1, hsst2, hκs, hτs, hκ_dec, hτ_dec, hF1_meas, hF1_int, integrable_zero ℝ ℝ volume,
    hb1_zero, hV1, hF2_meas, hF2_int, hb2_int, hb2, hV2, hF3_meas, hF3_int,
    integrable_zero ℝ ℝ volume, hb3_zero, hcons⟩

end SolitonWitness

end Papers.arxiv_2401_12841
