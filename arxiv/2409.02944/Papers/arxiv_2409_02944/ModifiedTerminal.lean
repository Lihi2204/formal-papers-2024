module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Kiskinov, Milena Petkova, Andrey
   Zahariev, "Why and How the Definition of the Conformable Derivative in the Lower Terminal
   Should be Changed", arXiv:2409.02944 (v1), https://arxiv.org/abs/2409.02944. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_02944.ClassicalCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Modified Lower-Terminal Conformable Calculus: Desiderata and Consequences

Formalizes Section 3 desiderata satisfaction under `Definition \ref{d4.1}` (line 478) and all
results of Section 5 (`Some Consequences`, lines 484–588) of Kiskinov, Petkova, and Zahariev
(`arXiv:2409.02944v1`):

* Satisfaction of the Section 3 lower-terminal requirements under `Definition \ref{d4.1}`:
  simultaneous existence across all orders $\alpha, \beta \in (0, 1]$, equivalence with right
  first differentiability $f'_+(a)$, and sensitivity to the terminal value $f(a)$.
* Continuity at $t_0 \in [a, \infty)$ from $\alpha$-differentiability (`Theorem \ref{t5.1}`).
* Linearity, Leibniz product rule, repaired quotient rule (plus counterexample to the paper's
  reversed sign in `(iii)`), constant rule, and right-derivative representation on $[a, \infty)$
  (`Theorem \ref{t5.2}`).
* Order-change relation between $T_a^\alpha f(t_0)$ and $T_a^\beta f(t_0)$ for $t_0 \in [a, \infty)$
  (`Theorem \ref{t5.3}`).
* Characterization of $\alpha$-conformable differentiability on $[a, \infty)$ for
  $\alpha \in (0, 1)$ via right first differentiability (`Corollary \ref{c5.4}`).
* Fundamental theorem of conformable calculus $I_a^\alpha T_a^\alpha f(t_0) = f(t_0) - f(a)$
  without a separate right-continuity hypothesis (`Theorem \ref{t5.5}`).
* Joint intended-domain witness on $f(t) = (t - a)^2 + 3(t - a) + 5$.

## Main declarations

* `new_terminal_simultaneous_orders`, `new_terminal_iff_differentiableWithinAt`,
  `new_terminal_depends_on_terminal_value`: Section 3 desiderata under `Definition \ref{d4.1}`.
* `new_continuousWithinAt_of_differentiableAt`, `new_continuousAt_of_differentiableAt_Ioi`:
  `Theorem \ref{t5.1}`.
* `new_linear_comb`, `new_mul`, `new_div`, `new_div_paper_sign_counterexample`, `new_const_one`,
  `new_eq_rpow_mul_derivWithin`: `Theorem \ref{t5.2}(i)–(v)`.
* `newConformableDifferentiableAt_of_order_change`, `new_order_change`,
  `new_order_change_terminal_lt`: `Theorem \ref{t5.3}`.
* `new_iff_hasDerivWithinAt`, `new_differentiableAt_iff`, `new_eq_rpow_mul_derivWithin_Ici`:
  `Corollary \ref{c5.4}`.
* `hasConformableIntegral_new_deriv`, `conformableIntegral_new_deriv`: `Theorem \ref{t5.5}`.
* `modified_calculus_domain_witness`: non-vacuity witness on $[a, \infty)$.

## Source correspondence

* `main.tex` (`arXiv:2409.02944v1`):
  * Section 3 & Section 4 (`Definition \ref{d4.1}`, line 478):
    `new_terminal_simultaneous_orders`, `new_terminal_iff_differentiableWithinAt`,
    `new_terminal_depends_on_terminal_value`.
  * `Theorem \ref{t5.1}`: `new_continuousWithinAt_of_differentiableAt`,
    `new_continuousAt_of_differentiableAt_Ioi`.
  * `Theorem \ref{t5.2}`: `new_linear_comb`, `new_mul`, `new_div`, `new_const_one`,
    `new_eq_rpow_mul_derivWithin`.
  * `Theorem \ref{t5.3}`: `newConformableDifferentiableAt_of_order_change`, `new_order_change`,
    `new_order_change_terminal_lt`.
  * `Corollary \ref{c5.4}`: `new_iff_hasDerivWithinAt`, `new_differentiableAt_iff`,
    `new_eq_rpow_mul_derivWithin_Ici`.
  * `Theorem \ref{t5.5}`: `hasConformableIntegral_new_deriv`, `conformableIntegral_new_deriv`.

## Formalization Notes

* `Theorem \ref{t5.2}(iii)` states
  $T_a^\alpha(f g^{-1}) = (f\,T_a^\alpha g - g\,T_a^\alpha f) g^{-2}$, which has the opposite
  numerator sign; `new_div` proves the corrected identity
  $(g\,T_a^\alpha f - f\,T_a^\alpha g) g^{-2}$ and `new_div_paper_sign_counterexample` exhibits a
  concrete failure of the printed sign at $a = 0$, $t = 1$, $f(s) = s$, $g(s) = 1$.
-/

public section

open Filter Set MeasureTheory intervalIntegral
open scoped Topology

namespace Papers.arxiv_2409_02944

/-! ### 1. Section 3 Desiderata under `Definition \ref{d4.1}` -/

section Desiderata

/-- Under `Definition \ref{d4.1}`, $\alpha$- and $\beta$-conformable differentiability at the
lower terminal $a$ hold or fail simultaneously for all $\alpha, \beta \in (0, 1]$ (Section 3,
item 3). -/
theorem new_terminal_simultaneous_orders {a α β : ℝ} {f : ℝ → ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) :
    NewConformableDifferentiableAt a α f a ↔ NewConformableDifferentiableAt a β f a := by
  rcases hα.2.eq_or_lt with rfl | _ <;> rcases hβ.2.eq_or_lt with rfl | _
  · exact Iff.rfl
  · simp [newConformableDifferentiableAt_at_terminal]
  · simp [newConformableDifferentiableAt_at_terminal]
  · simp [newConformableDifferentiableAt_at_terminal]

/-- Under `Definition \ref{d4.1}`, $\alpha$-conformable differentiability at $a$ is equivalent
to existence of the right first derivative $f'_+(a)$ for every $\alpha \in (0, 1]$ (Section 3,
item 4). -/
theorem new_terminal_iff_differentiableWithinAt {a α : ℝ} {f : ℝ → ℝ}
    (hα : α ∈ Set.Ioc 0 1) :
    NewConformableDifferentiableAt a α f a ↔ DifferentiableWithinAt ℝ f (Set.Ici a) a := by
  rcases hα.2.eq_or_lt with rfl | _
  · exact newConformableDifferentiableAt_at_terminal
  · exact newConformableDifferentiableAt_at_terminal

/-- Under `Definition \ref{d4.1}`, perturbing the terminal value $f(a)$ by any $c \ne 0$ destroys
$\alpha$-conformable differentiability at $a$ whenever $f$ was $\alpha$-differentiable at $a$
(Section 3, item 2). -/
theorem new_terminal_depends_on_terminal_value {a α c : ℝ} {f : ℝ → ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hc : c ≠ 0) (hf : NewConformableDifferentiableAt a α f a) :
    ¬ NewConformableDifferentiableAt a α (Function.update f a (f a + c)) a := by
  intro hg
  have hf_diff : DifferentiableWithinAt ℝ f (Set.Ici a) a :=
    (new_terminal_iff_differentiableWithinAt hα).mp hf
  have hg_diff : DifferentiableWithinAt ℝ (Function.update f a (f a + c)) (Set.Ici a) a :=
    (new_terminal_iff_differentiableWithinAt hα).mp hg
  have hf_lim : Filter.Tendsto f (𝓝[>] a) (𝓝 (f a)) :=
    hf_diff.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono a Set.Ioi_subset_Ici_self)
  have hg_lim : Filter.Tendsto (Function.update f a (f a + c)) (𝓝[>] a) (𝓝 (f a + c)) := by
    simpa using
      hg_diff.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono a Set.Ioi_subset_Ici_self)
  have heq : Function.update f a (f a + c) =ᶠ[𝓝[>] a] f := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : a < t)
    exact Function.update_of_ne ht.ne' _ f
  have hval : f a + c = f a := tendsto_nhds_unique (hg_lim.congr' heq) hf_lim
  exact hc (by linarith)

end Desiderata

/-! ### 2. Continuity from Conformable Differentiability (`Theorem \ref{t5.1}`) -/

section Continuity

/-- **`Theorem \ref{t5.1}` (within $[a, \infty)$)**: for $\alpha \in (0, 1]$ and
$t_0 \in [a, \infty)$, if $f$ is $\alpha$-conformably differentiable at $t_0$ under
`Definition \ref{d4.1}`, then $f$ is continuous within $[a, \infty)$ at $t_0$. -/
theorem new_continuousWithinAt_of_differentiableAt {a α t₀ : ℝ} {f : ℝ → ℝ}
    (hα : α ∈ Set.Ioc 0 1) (ht₀ : t₀ ∈ Set.Ici a)
    (hf : NewConformableDifferentiableAt a α f t₀) :
    ContinuousWithinAt f (Set.Ici a) t₀ := by
  rcases ht₀.eq_or_lt with rfl | ht
  · exact ((new_terminal_iff_differentiableWithinAt hα).mp hf).continuousWithinAt
  · have hdiff : DifferentiableAt ℝ f t₀ :=
      (interiorConformableDifferentiableAt_iff_differentiableAt ht).mp
        ((newConformableDifferentiableAt_of_ne ht.ne').mp hf)
    exact hdiff.continuousAt.continuousWithinAt

/-- **`Theorem \ref{t5.1}` (interior points)**: for $\alpha \in (0, 1]$ and $t_0 \in (a, \infty)$,
if $f$ is $\alpha$-conformably differentiable at $t_0$, then $f$ is continuous at $t_0$. -/
theorem new_continuousAt_of_differentiableAt_Ioi {a α t₀ : ℝ} {f : ℝ → ℝ}
    (hα : α ∈ Set.Ioc 0 1) (ht₀ : t₀ ∈ Set.Ioi a)
    (hf : NewConformableDifferentiableAt a α f t₀) :
    ContinuousAt f t₀ :=
  (new_continuousWithinAt_of_differentiableAt hα (Set.Ioi_subset_Ici_self ht₀) hf).continuousAt
    (Ici_mem_nhds ht₀)

end Continuity

/-! ### 3. Algebraic Calculus Rules on $[a, \infty)$ (`Theorem \ref{t5.2}`) -/

section AlgebraicRules

private lemma new_binary_op_rule {a α : ℝ} (hα : α ∈ Set.Ioc 0 1) {J : Set ℝ}
    (hJ : J ⊆ Set.Ici a) {f g : ℝ → ℝ} (h rhs : ℝ → ℝ)
    (hf : NewConformableDifferentiableOn a α f J)
    (hg : NewConformableDifferentiableOn a α g J) {t : ℝ} (ht : t ∈ J)
    (h_term_one : t = a → α = 1 → DifferentiableWithinAt ℝ f (Set.Ici a) a →
      DifferentiableWithinAt ℝ g (Set.Ici a) a →
      derivWithin h (Set.Ici a) a = rhs a)
    (h_term_lt : α ≠ 1 → rhs a = 0)
    (h_interior : a < t →
      ConformableDifferentiableAt α (fun s ↦ f (a + s)) (t - a) →
      ConformableDifferentiableAt α (fun s ↦ g (a + s)) (t - a) →
      conformableDeriv α (fun s ↦ h (a + s)) (t - a) = rhs t) :
    newConformableDeriv a α h t = rhs t := by
  rcases (hJ ht).eq_or_lt with rfl | ht_gt
  · rcases hα.2.eq_or_lt with rfl | hα1
    · rw [newConformableDeriv_one_at_terminal]
      exact h_term_one rfl rfl (newConformableDifferentiableAt_at_terminal.mp (hf a ht))
        (newConformableDifferentiableAt_at_terminal.mp (hg a ht))
    · rw [newConformableDeriv_at_terminal_of_ne_one _ hα1.ne, h_term_lt hα1.ne]
  · rw [newConformableDeriv_eq_interior ht_gt.ne', interiorConformableDeriv_eq_shift]
    have hf' : ConformableDifferentiableAt α (fun s ↦ f (a + s)) (t - a) :=
      interiorConformableDifferentiableAt_iff_shift.mp
        ((newConformableDifferentiableAt_of_ne ht_gt.ne').mp (hf t ht))
    have hg' : ConformableDifferentiableAt α (fun s ↦ g (a + s)) (t - a) :=
      interiorConformableDifferentiableAt_iff_shift.mp
        ((newConformableDifferentiableAt_of_ne ht_gt.ne').mp (hg t ht))
    exact h_interior ht_gt hf' hg'

/-- **`Theorem \ref{t5.2}(i)` (linearity)**: for $\alpha \in (0, 1]$, $c, d \in \mathbb{R}$,
$J \subseteq [a, \infty)$, and $f, g \in C_a^\alpha(J, \mathbb{R})$,
$T_a^\alpha(cf + dg)(t) = c\,T_a^\alpha f(t) + d\,T_a^\alpha g(t)$ for every $t \in J$. -/
theorem new_linear_comb {a α : ℝ} (hα : α ∈ Set.Ioc 0 1) (c d : ℝ) {J : Set ℝ}
    (hJ : J ⊆ Set.Ici a) {f g : ℝ → ℝ}
    (hf : NewConformableDifferentiableOn a α f J)
    (hg : NewConformableDifferentiableOn a α g J) {t : ℝ} (ht : t ∈ J) :
    newConformableDeriv a α (fun s ↦ c * f s + d * g s) t =
      c * newConformableDeriv a α f t + d * newConformableDeriv a α g t := by
  refine new_binary_op_rule hα hJ (fun s ↦ c * f s + d * g s)
    (fun s ↦ c * newConformableDeriv a α f s + d * newConformableDeriv a α g s)
    hf hg ht (fun _ hα1 hf_d hg_d ↦ ?_) (fun hα1 ↦ ?_) (fun ht_gt hf' hg' ↦ ?_)
  · subst hα1
    rw [newConformableDeriv_one_at_terminal, newConformableDeriv_one_at_terminal]
    exact ((hf_d.hasDerivWithinAt.const_mul c).add
      (hg_d.hasDerivWithinAt.const_mul d)).derivWithin (uniqueDiffWithinAt_Ici a)
  · simp [newConformableDeriv_at_terminal_of_ne_one _ hα1]
  · rw [newConformableDeriv_eq_interior ht_gt.ne', newConformableDeriv_eq_interior ht_gt.ne',
      interiorConformableDeriv_eq_shift, interiorConformableDeriv_eq_shift]
    exact conformableDeriv_linear_comb hf' hg'

/-- **`Theorem \ref{t5.2}(ii)` (product rule)**: for $\alpha \in (0, 1]$, $J \subseteq [a, \infty)$,
and $f, g \in C_a^\alpha(J, \mathbb{R})$,
$T_a^\alpha(fg)(t) = g(t)\,T_a^\alpha f(t) + f(t)\,T_a^\alpha g(t)$ for every $t \in J$. -/
theorem new_mul {a α : ℝ} (hα : α ∈ Set.Ioc 0 1) {J : Set ℝ} (hJ : J ⊆ Set.Ici a)
    {f g : ℝ → ℝ} (hf : NewConformableDifferentiableOn a α f J)
    (hg : NewConformableDifferentiableOn a α g J) {t : ℝ} (ht : t ∈ J) :
    newConformableDeriv a α (fun s ↦ f s * g s) t =
      g t * newConformableDeriv a α f t + f t * newConformableDeriv a α g t := by
  refine new_binary_op_rule hα hJ (fun s ↦ f s * g s)
    (fun s ↦ g s * newConformableDeriv a α f s + f s * newConformableDeriv a α g s)
    hf hg ht (fun _ hα1 hf_d hg_d ↦ ?_) (fun hα1 ↦ ?_) (fun ht_gt hf' hg' ↦ ?_)
  · subst hα1
    have hmul := (hf_d.hasDerivWithinAt.mul hg_d.hasDerivWithinAt).derivWithin
      (uniqueDiffWithinAt_Ici a)
    rw [newConformableDeriv_one_at_terminal, newConformableDeriv_one_at_terminal]
    change derivWithin (f * g) (Set.Ici a) a = _
    rw [hmul]
    ring
  · simp [newConformableDeriv_at_terminal_of_ne_one _ hα1]
  · rw [newConformableDeriv_eq_interior ht_gt.ne', newConformableDeriv_eq_interior ht_gt.ne',
      interiorConformableDeriv_eq_shift, interiorConformableDeriv_eq_shift,
      conformableDeriv_mul (sub_pos.mpr ht_gt) hf' hg']
    simp only [add_sub_cancel]
    ring

/-- **`Theorem \ref{t5.2}(iii)` (repaired quotient rule)**: for $\alpha \in (0, 1]$,
$J \subseteq [a, \infty)$, $f, g \in C_a^\alpha(J, \mathbb{R})$, and $t \in J$ with $g(t) \ne 0$,
$T_a^\alpha(f g^{-1})(t) = (g(t)\,T_a^\alpha f(t) - f(t)\,T_a^\alpha g(t)) g(t)^{-2}$. -/
theorem new_div {a α : ℝ} (hα : α ∈ Set.Ioc 0 1) {J : Set ℝ} (hJ : J ⊆ Set.Ici a)
    {f g : ℝ → ℝ} (hf : NewConformableDifferentiableOn a α f J)
    (hg : NewConformableDifferentiableOn a α g J) {t : ℝ} (ht : t ∈ J) (hg0 : g t ≠ 0) :
    newConformableDeriv a α (fun s ↦ f s * (g s)⁻¹) t =
      (g t * newConformableDeriv a α f t - f t * newConformableDeriv a α g t) * (g t)⁻¹ ^ 2 := by
  refine new_binary_op_rule hα hJ (fun s ↦ f s * (g s)⁻¹)
    (fun s ↦ (g s * newConformableDeriv a α f s - f s * newConformableDeriv a α g s) *
      (g s)⁻¹ ^ 2)
    hf hg ht (fun hta hα1 hf_d hg_d ↦ ?_) (fun hα1 ↦ ?_) (fun ht_gt hf' hg' ↦ ?_)
  · subst hta hα1
    have h_eq : (fun s ↦ f s * (g s)⁻¹) = (fun s ↦ f s / g s) := by
      ext s
      rw [div_eq_mul_inv]
    have hdiv := (hf_d.hasDerivWithinAt.div hg_d.hasDerivWithinAt hg0).derivWithin
      (uniqueDiffWithinAt_Ici t)
    rw [newConformableDeriv_one_at_terminal, newConformableDeriv_one_at_terminal, h_eq]
    change derivWithin (f / g) (Set.Ici t) t = _
    rw [hdiv, div_eq_mul_inv, inv_pow]
    ring
  · simp [newConformableDeriv_at_terminal_of_ne_one _ hα1]
  · have h_eq' : (fun s ↦ f (a + s) * (g (a + s))⁻¹) = (fun s ↦ f (a + s) / g (a + s)) := by
      ext s
      rw [div_eq_mul_inv]
    have hg0' : (fun s ↦ g (a + s)) (t - a) ≠ 0 := by simpa using hg0
    rw [h_eq', newConformableDeriv_eq_interior ht_gt.ne', newConformableDeriv_eq_interior ht_gt.ne',
      interiorConformableDeriv_eq_shift, interiorConformableDeriv_eq_shift,
      conformableDeriv_div (sub_pos.mpr ht_gt) hf' hg' hg0']
    simp only [add_sub_cancel, div_eq_mul_inv, inv_pow]

/-- **Counterexample to the printed sign in `Theorem \ref{t5.2}(iii)`**: at $a = 0$, $t = 1$,
$f = \mathrm{id}$, and $g \equiv 1$, the left-hand side equals $1$ whereas
$(f(1)\,T_0^\alpha g(1) - g(1)\,T_0^\alpha f(1)) g(1)^{-2} = -1$. -/
theorem new_div_paper_sign_counterexample {α : ℝ} (_hα : α ∈ Set.Ioc 0 1) :
    let f : ℝ → ℝ := id
    let g : ℝ → ℝ := fun _ ↦ 1
    newConformableDeriv 0 α (fun s ↦ f s * (g s)⁻¹) 1 ≠
      (f 1 * newConformableDeriv 0 α g 1 - g 1 * newConformableDeriv 0 α f 1) * (g 1)⁻¹ ^ 2 := by
  intro f g
  have h1 : newConformableDeriv 0 α id 1 = 1 := by
    rw [newConformableDeriv_eq_interior one_ne_zero,
      interiorConformableDeriv_eq_rpow_mul_deriv 0 α id zero_lt_one, sub_zero, Real.one_rpow,
      deriv_id, mul_one]
  have h0 : newConformableDeriv 0 α (fun _ ↦ 1) 1 = 0 := by
    rw [newConformableDeriv_eq_interior one_ne_zero, interiorConformableDeriv_eq_shift,
      conformableDeriv_const]
  have hid : (fun s : ℝ ↦ id s * ((fun _ : ℝ ↦ (1 : ℝ)) s)⁻¹) = id := by
    ext s
    simp
  dsimp only [f, g]
  rw [hid, h1, h0]
  norm_num

/-- **`Theorem \ref{t5.2}(iv)` (constant rule)**: the modified conformable derivative of the
constant function $1$ is $0$ everywhere. -/
theorem new_const_one (a α t : ℝ) :
    newConformableDeriv a α (fun _ ↦ 1) t = 0 := by
  by_cases ht : t = a
  · subst ht
    by_cases hα : α = 1
    · subst hα
      rw [newConformableDeriv_one_at_terminal]
      exact (hasDerivWithinAt_const t (Set.Ici t) (1 : ℝ)).derivWithin (uniqueDiffWithinAt_Ici t)
    · exact newConformableDeriv_at_terminal_of_ne_one _ hα
  · rw [newConformableDeriv_eq_interior ht, interiorConformableDeriv_eq_shift,
      conformableDeriv_const]

/-- **`Theorem \ref{t5.2}(v)`**: for $\alpha \in (0, 1]$, $t \in J \subseteq [a, \infty)$, and
$(t, \alpha) \ne (a, 1)$, $T_a^\alpha f(t) = (t - a)^{1 - \alpha} f'(t)$. -/
theorem new_eq_rpow_mul_derivWithin {a α : ℝ} (hα : α ∈ Set.Ioc 0 1) {J : Set ℝ}
    (hJ : J ⊆ Set.Ici a) (f : ℝ → ℝ) {t : ℝ} (ht : t ∈ J) (hne : t ≠ a ∨ α ≠ 1) :
    newConformableDeriv a α f t = (t - a) ^ (1 - α) * derivWithin f (Set.Ici a) t := by
  rcases (hJ ht).eq_or_lt with rfl | ht_gt
  · have hα1 : α ≠ 1 := hne.resolve_left (not_not.mpr rfl)
    have h1α : 0 < 1 - α := sub_pos.mpr (lt_of_le_of_ne hα.2 hα1)
    simp [newConformableDeriv_at_terminal_of_ne_one _ hα1, Real.zero_rpow h1α.ne']
  · rw [newConformableDeriv_eq_interior ht_gt.ne',
      interiorConformableDeriv_eq_rpow_mul_deriv a α f ht_gt,
      derivWithin_of_mem_nhds (Ici_mem_nhds ht_gt)]

end AlgebraicRules

/-! ### 4. Order Change and Characterization (`Theorem \ref{t5.3}`, `Corollary \ref{c5.4}`) -/

section OrderChange

/-- **`Theorem \ref{t5.3}` (differentiability transfer across orders)**: if $t_0 \in [a, \infty)$
and $\alpha \in (0, 1)$ are such that $T_a^\alpha f(t_0)$ exists, then $T_a^\beta f(t_0)$ exists
for every $\beta \in (0, 1]$. -/
theorem newConformableDifferentiableAt_of_order_change {a α β t₀ : ℝ} {f : ℝ → ℝ}
    (ht₀ : t₀ ∈ Set.Ici a) (hα : α ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioc 0 1)
    (hf : NewConformableDifferentiableAt a α f t₀) :
    NewConformableDifferentiableAt a β f t₀ := by
  rcases ht₀.eq_or_lt with rfl | ht_gt
  · exact (new_terminal_simultaneous_orders (Set.Ioo_subset_Ioc_self hα) hβ).mp hf
  · rw [newConformableDifferentiableAt_of_ne ht_gt.ne',
      interiorConformableDifferentiableAt_iff_differentiableAt ht_gt] at hf ⊢
    exact hf

/-- **`Theorem \ref{t5.3}` (first order-change formula)**: for $t_0 \in [a, \infty)$,
$\alpha \in (0, 1)$, and $\beta \in (0, 1]$ with $t_0 \ne a$ or $\alpha < \beta$,
$T_a^\alpha f(t_0) = (t_0 - a)^{\beta - \alpha} T_a^\beta f(t_0)$. -/
theorem new_order_change {a α β t₀ : ℝ} {f : ℝ → ℝ}
    (ht₀ : t₀ ∈ Set.Ici a) (hα : α ∈ Set.Ioo 0 1) (_hβ : β ∈ Set.Ioc 0 1)
    (hcond : t₀ ≠ a ∨ α < β) :
    newConformableDeriv a α f t₀ = (t₀ - a) ^ (β - α) * newConformableDeriv a β f t₀ := by
  rcases ht₀.eq_or_lt with rfl | ht_gt
  · have hαβ : α < β := hcond.resolve_left (not_not.mpr rfl)
    have hβα : 0 < β - α := sub_pos.mpr hαβ
    have hα1 : α ≠ 1 := hα.2.ne
    simp [newConformableDeriv_at_terminal_of_ne_one _ hα1, Real.zero_rpow hβα.ne']
  · have hpos : 0 < t₀ - a := sub_pos.mpr ht_gt
    rw [newConformableDeriv_eq_interior ht_gt.ne', newConformableDeriv_eq_interior ht_gt.ne',
      interiorConformableDeriv_eq_rpow_mul_deriv a α f ht_gt,
      interiorConformableDeriv_eq_rpow_mul_deriv a β f ht_gt, ← mul_assoc, ← Real.rpow_add hpos]
    congr 2
    ring

/-- **`Theorem \ref{t5.3}` (terminal order-change formula for $\beta < \alpha$)**: at $t_0 = a$
with $0 < \beta < \alpha < 1$,
$T_a^\beta f(a) = (a - a)^{\alpha - \beta} T_a^\alpha f(a)$. -/
theorem new_order_change_terminal_lt {a α β : ℝ} (f : ℝ → ℝ)
    (hα : α ∈ Set.Ioo 0 1) (hβα : β < α) :
    newConformableDeriv a β f a = (a - a) ^ (α - β) * newConformableDeriv a α f a := by
  have hβ1 : β ≠ 1 := (lt_trans hβα hα.2).ne
  have hαβ : 0 < α - β := sub_pos.mpr hβα
  simp [newConformableDeriv_at_terminal_of_ne_one _ hβ1, Real.zero_rpow hαβ.ne']

/-- **`Corollary \ref{c5.4}` (relation-level characterization)**: for $t_0 \in [a, \infty)$ and
$\alpha \in (0, 1)$, $f$ has modified $\alpha$-conformable derivative $f'$ at $t_0$ if and only if
$f$ has right/ordinary derivative $d$ within $[a, \infty)$ at $t_0$ and
$f' = (t_0 - a)^{1 - \alpha} d$. -/
theorem new_iff_hasDerivWithinAt {a α t₀ f' : ℝ} {f : ℝ → ℝ}
    (ht₀ : t₀ ∈ Set.Ici a) (hα : α ∈ Set.Ioo 0 1) :
    HasNewConformableDerivAt a α f f' t₀ ↔
      ∃ d : ℝ, HasDerivWithinAt f d (Set.Ici a) t₀ ∧ f' = (t₀ - a) ^ (1 - α) * d := by
  rcases ht₀.eq_or_lt with rfl | ht_gt
  · have hα1 : α ≠ 1 := hα.2.ne
    have h1α : 0 < 1 - α := sub_pos.mpr hα.2
    simp only [hasNewConformableDerivAt_at_terminal, hasNewTerminalConformableDeriv_iff, hα1,
      ↓reduceIte, sub_self, Real.zero_rpow h1α.ne', zero_mul]
    constructor
    · rintro ⟨hd, rfl⟩
      exact ⟨derivWithin f (Set.Ici a) a, hd.hasDerivWithinAt, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨hd.differentiableWithinAt, rfl⟩
  · have hpos : 0 < t₀ - a := sub_pos.mpr ht_gt
    have hmul : (t₀ - a) ^ (1 - α) * (t₀ - a) ^ (α - 1) = 1 := by
      rw [← Real.rpow_add hpos]
      simp
    have hmul' : (t₀ - a) ^ (α - 1) * (t₀ - a) ^ (1 - α) = 1 := by
      rw [mul_comm, hmul]
    rw [hasNewConformableDerivAt_of_ne ht_gt.ne',
      hasInteriorConformableDerivAt_iff_hasDerivAt ht_gt]
    constructor
    · intro hd
      refine ⟨(t₀ - a) ^ (α - 1) * f', hd.hasDerivWithinAt, ?_⟩
      rw [← mul_assoc, hmul, one_mul]
    · rintro ⟨d, hd, rfl⟩
      have hda : HasDerivAt f d t₀ := hd.hasDerivAt (Ici_mem_nhds ht_gt)
      simpa [← mul_assoc, hmul'] using hda

/-- **`Corollary \ref{c5.4}` (differentiability equivalence)**: for $t_0 \in [a, \infty)$ and
$\alpha \in (0, 1)$, $f$ is $\alpha$-conformably differentiable at $t_0$ if and only if $f$ is
differentiable within $[a, \infty)$ at $t_0$. -/
theorem new_differentiableAt_iff {a α t₀ : ℝ} {f : ℝ → ℝ}
    (ht₀ : t₀ ∈ Set.Ici a) (hα : α ∈ Set.Ioo 0 1) :
    NewConformableDifferentiableAt a α f t₀ ↔ DifferentiableWithinAt ℝ f (Set.Ici a) t₀ := by
  rcases ht₀.eq_or_lt with rfl | ht_gt
  · exact new_terminal_iff_differentiableWithinAt (Set.Ioo_subset_Ioc_self hα)
  · rw [newConformableDifferentiableAt_of_ne ht_gt.ne',
      interiorConformableDifferentiableAt_iff_differentiableAt ht_gt]
    exact ⟨fun h ↦ h.differentiableWithinAt, fun h ↦ h.differentiableAt (Ici_mem_nhds ht_gt)⟩

/-- **`Corollary \ref{c5.4}` (derivative formula)**: for $t_0 \in [a, \infty)$ and
$\alpha \in (0, 1)$, $T_a^\alpha f(t_0) = (t_0 - a)^{1 - \alpha} f'(t_0)$. -/
theorem new_eq_rpow_mul_derivWithin_Ici {a α t₀ : ℝ} (f : ℝ → ℝ)
    (ht₀ : t₀ ∈ Set.Ici a) (hα : α ∈ Set.Ioo 0 1) :
    newConformableDeriv a α f t₀ = (t₀ - a) ^ (1 - α) * derivWithin f (Set.Ici a) t₀ :=
  new_eq_rpow_mul_derivWithin (Set.Ioo_subset_Ioc_self hα) Set.Subset.rfl f ht₀
    (Or.inr hα.2.ne)

end OrderChange

/-! ### 5. Fundamental Theorem of Modified Conformable Calculus (`Theorem \ref{t5.5}`) -/

section FundamentalTheorem

/-- **`Theorem \ref{t5.5}` (improper integral form)**: for $\alpha \in (0, 1)$, if
$f \in C_a^\alpha([a, \infty), \mathbb{R})$ under `Definition \ref{d4.1}` and
$s \mapsto (s - a)^{\alpha - 1} T_a^\alpha f(s)$ is locally interval-integrable on $(a, t_0]$,
then $I_a^\alpha T_a^\alpha f(t_0)$ converges to $f(t_0) - f(a)$ for every $t_0 > a$. -/
theorem hasConformableIntegral_new_deriv {a α t₀ : ℝ} {f : ℝ → ℝ}
    (hα : α ∈ Set.Ioo 0 1) (hf : NewConformableDifferentiableOn a α f (Set.Ici a))
    (ht₀ : t₀ ∈ Set.Ioi a)
    (hint : ∀ u ∈ Set.Ioc a t₀,
      IntervalIntegrable (fun s ↦ (s - a) ^ (α - 1) * newConformableDeriv a α f s)
        MeasureTheory.volume u t₀) :
    HasConformableIntegral a α (newConformableDeriv a α f) (f t₀ - f a) t₀ := by
  refine ⟨hint, ?_⟩
  have hcont_a : ContinuousWithinAt f (Set.Ici a) a :=
    new_continuousWithinAt_of_differentiableAt (Set.Ioo_subset_Ioc_self hα)
      (Set.mem_Ici.mpr le_rfl) (hf a (Set.mem_Ici.mpr le_rfl))
  have hlim_a : Filter.Tendsto f (𝓝[>] a) (𝓝 (f a)) :=
    hcont_a.tendsto.mono_left (nhdsWithin_mono a Set.Ioi_subset_Ici_self)
  have hlim_sub : Filter.Tendsto (fun u ↦ f t₀ - f u) (𝓝[>] a) (𝓝 (f t₀ - f a)) :=
    tendsto_const_nhds.sub hlim_a
  refine hlim_sub.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ht₀] with u hu
  have h_eq_on : Set.EqOn
      (fun s ↦ (s - a) ^ (α - 1) * newConformableDeriv a α f s) (deriv f) (Set.uIcc u t₀) := by
    intro s hs
    dsimp only
    rw [Set.uIcc_of_le hu.2.le] at hs
    have has : a < s := lt_of_lt_of_le hu.1 hs.1
    have hpos : 0 < s - a := sub_pos.mpr has
    rw [newConformableDeriv_eq_interior has.ne',
      interiorConformableDeriv_eq_rpow_mul_deriv a α f has, ← mul_assoc, ← Real.rpow_add hpos]
    simp
  have hint_deriv : IntervalIntegrable (deriv f) MeasureTheory.volume u t₀ :=
    IntervalIntegrable.congr (fun s hs ↦ h_eq_on (Set.uIoc_subset_uIcc hs))
      (hint u ⟨hu.1, hu.2.le⟩)
  have hderiv_on : ∀ s ∈ Set.uIcc u t₀, HasDerivAt f (deriv f s) s := by
    intro s hs
    rw [Set.uIcc_of_le hu.2.le] at hs
    have has : a < s := lt_of_lt_of_le hu.1 hs.1
    have hdiff_s : DifferentiableAt ℝ f s :=
      (interiorConformableDifferentiableAt_iff_differentiableAt has).mp
        ((newConformableDifferentiableAt_of_ne has.ne').mp (hf s (Set.Ioi_subset_Ici_self has)))
    exact hdiff_s.hasDerivAt
  rw [intervalIntegral.integral_congr h_eq_on,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_on hint_deriv]

/-- **`Theorem \ref{t5.5}`**: for $\alpha \in (0, 1)$, if
$f \in C_a^\alpha([a, \infty), \mathbb{R})$ under `Definition \ref{d4.1}` and
$s \mapsto (s - a)^{\alpha - 1} T_a^\alpha f(s)$ is locally interval-integrable on $(a, t_0]$,
then $I_a^\alpha T_a^\alpha f(t_0) = f(t_0) - f(a)$ for every $t_0 > a$. -/
theorem conformableIntegral_new_deriv {a α t₀ : ℝ} {f : ℝ → ℝ}
    (hα : α ∈ Set.Ioo 0 1) (hf : NewConformableDifferentiableOn a α f (Set.Ici a))
    (ht₀ : t₀ ∈ Set.Ioi a)
    (hint : ∀ u ∈ Set.Ioc a t₀,
      IntervalIntegrable (fun s ↦ (s - a) ^ (α - 1) * newConformableDeriv a α f s)
        MeasureTheory.volume u t₀) :
    conformableIntegral a α (newConformableDeriv a α f) t₀ = f t₀ - f a :=
  (hasConformableIntegral_new_deriv hα hf ht₀ hint).conformableIntegral

end FundamentalTheorem

/-! ### 6. Intended-Domain Joint Non-Vacuity Witness -/

section Witness

/-- **Intended-domain joint witness**: on $f(t) = (t - a)^2 + 3(t - a) + 5$ with arbitrary lower
terminal $a \in \mathbb{R}$, order $\alpha = 1/2$, and $t_0 = a + 4$, $f$ belongs to
$C_a^{1/2}([a, \infty), \mathbb{R})$, $T_a^{1/2} f(a) = 0$, $T_a^1 f(a) = 3$,
$T_a^{1/2} f(a + 4) = 22$, and $I_a^{1/2} T_a^{1/2} f(a + 4) = f(a + 4) - f(a) = 28$. -/
theorem modified_calculus_domain_witness (a : ℝ) :
    let f : ℝ → ℝ := fun t ↦ (t - a) ^ 2 + 3 * (t - a) + 5
    NewConformableDifferentiableOn a (1 / 2) f (Set.Ici a) ∧
      newConformableDeriv a (1 / 2) f a = 0 ∧
      newConformableDeriv a 1 f a = 3 ∧
      newConformableDeriv a (1 / 2) f (a + 4) = 22 ∧
      conformableIntegral a (1 / 2) (newConformableDeriv a (1 / 2) f) (a + 4) = 28 := by
  intro f
  have hderiv : ∀ t : ℝ, HasDerivAt f (2 * (t - a) + 3) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ s - a) 1 t := (hasDerivAt_id t).sub_const a
    have h2 : HasDerivAt (fun s : ℝ ↦ (s - a) ^ 2) (2 * (t - a) ^ (2 - 1) * 1) t :=
      h1.pow 2
    have h3 : HasDerivAt (fun s : ℝ ↦ 3 * (s - a)) (3 * 1) t := h1.const_mul 3
    convert (h2.add h3).add_const 5 using 1
    ring
  have hf_on : NewConformableDifferentiableOn a (1 / 2) f (Set.Ici a) := by
    intro t ht
    exact (new_differentiableAt_iff ht ⟨by norm_num, by norm_num⟩).mpr
      (hderiv t).differentiableAt.differentiableWithinAt
  have hterm_half : newConformableDeriv a (1 / 2) f a = 0 :=
    newConformableDeriv_at_terminal_of_ne_one f (by norm_num)
  have hterm_one : newConformableDeriv a 1 f a = 3 := by
    rw [newConformableDeriv_one_at_terminal,
      (hderiv a).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici a)]
    ring
  have hat_four : newConformableDeriv a (1 / 2) f (a + 4) = 22 := by
    have hgt : a < a + 4 := by linarith
    rw [newConformableDeriv_eq_interior hgt.ne',
      interiorConformableDeriv_eq_rpow_mul_deriv a (1 / 2) f hgt, (hderiv (a + 4)).deriv]
    have hfour : ((a + 4 - a : ℝ) ^ (1 - (1 / 2 : ℝ))) = 2 := by
      have h4 : (a + 4 - a : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h4, ← Real.rpow_mul zero_le_two]
      norm_num
    rw [hfour]
    ring
  have hint_f : ∀ u ∈ Set.Ioc a (a + 4),
      IntervalIntegrable (fun s ↦ (s - a) ^ ((1 / 2 : ℝ) - 1) * newConformableDeriv a (1 / 2) f s)
        MeasureTheory.volume u (a + 4) := by
    intro u hu
    have hcont : IntervalIntegrable (fun s : ℝ ↦ 2 * (s - a) + 3)
        MeasureTheory.volume u (a + 4) :=
      Continuous.intervalIntegrable (by continuity) u (a + 4)
    refine IntervalIntegrable.congr (fun s hs ↦ ?_) hcont
    rw [Set.uIoc_of_le hu.2] at hs
    have has : a < s := lt_trans hu.1 hs.1
    have hpos : 0 < s - a := sub_pos.mpr has
    rw [newConformableDeriv_eq_interior has.ne',
      interiorConformableDeriv_eq_rpow_mul_deriv a (1 / 2) f has, (hderiv s).deriv, ← mul_assoc,
      ← Real.rpow_add hpos]
    simp
  have hint_val : conformableIntegral a (1 / 2) (newConformableDeriv a (1 / 2) f) (a + 4) = 28 := by
    rw [conformableIntegral_new_deriv ⟨by norm_num, by norm_num⟩ hf_on (by linarith : a < a + 4)
      hint_f]
    dsimp only [f]
    ring
  exact ⟨hf_on, hterm_half, hterm_one, hat_four, hint_val⟩

end Witness

end Papers.arxiv_2409_02944
