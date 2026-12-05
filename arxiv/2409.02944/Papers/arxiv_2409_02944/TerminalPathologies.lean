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

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Lower-Terminal Pathologies of the Classical Conformable Derivative

Formalizes the lower-terminal analysis in Section 2 (`Remark \ref{r2.10}`, `Example`,
`Theorem \ref{t2.12}`, `Corollary \ref{c2.13}`, and the order trichotomy) and the counterexamples
in Section 3 (`Problem Statement`) of Kiskinov, Petkova, and Zahariev (`arXiv:2409.02944v1`):

* Insensitivity of the classical Khalil--Abdeljawad conformable derivative `Definition \ref{d2.2}`
  to jumps at the lower terminal `a`, breaking the fundamental theorem of conformable calculus
  without right continuity at `a` (`Remark \ref{r2.10}` and `Example`).
* Vanishing of lower-order terminal derivatives `T_a^\beta f(a) = 0` for `0 < \beta < \alpha`
  whenever `T_a^\alpha f(a)` exists (`Theorem \ref{t2.12}`), non-existence of higher-order
  terminal derivatives for `\beta \in (\alpha, 1]` when `T_a^\alpha f(a) \ne 0`
  (`Corollary \ref{c2.13}`), and the resulting order trichotomy.
* Explicit counterexamples showing that `Definition \ref{d2.2}` fails right continuity at `a`,
  simultaneous differentiability across orders `\alpha, \beta \in (0, 1]`, and equivalence with
  the right first derivative `f'_+(a)` (`Section \ref{sec:3}`).

## Main declarations

* `jumpAtTerminal`, `khalilConformableDeriv_jumpAtTerminal`, `jumpAtTerminal_counterexample`,
  `jumpAtTerminal_concrete_witness`: jump perturbation at `a` and failure of the fundamental
  theorem of conformable calculus without right continuity.
* `hasKhalilConformableDerivAt_terminal_zero_of_lt`, `khalil_terminal_eq_zero_of_lt`,
  `not_khalil_terminal_differentiable_of_gt`, `khalil_terminal_order_trichotomy`: lower-terminal
  vanishing (`Theorem \ref{t2.12}`), non-existence (`Corollary \ref{c2.13}`), and order
  trichotomy.
* `khalil_terminal_violates_right_continuity`, `khalil_terminal_violates_simultaneous_orders`,
  `khalil_terminal_violates_first_deriv_equivalence`: counterexamples to points 2--5 of
  `Section \ref{sec:3}`.

## Source correspondence

* `main.tex` (`arXiv:2409.02944v1`):
  * `Remark \ref{r2.10}` & `Example` (lines 338--368): `jumpAtTerminal`,
    `khalilConformableDeriv_jumpAtTerminal`, `jumpAtTerminal_counterexample`,
    `jumpAtTerminal_concrete_witness`.
  * `Theorem \ref{t2.12}` (lines 382--390): `hasKhalilConformableDerivAt_terminal_zero_of_lt`,
    `khalil_terminal_eq_zero_of_lt`.
  * `Corollary \ref{c2.13}` & order trichotomy (lines 396--417):
    `not_khalil_terminal_differentiable_of_gt`, `khalil_terminal_order_trichotomy`.
  * `Section \ref{sec:3}` (`Problem Statement`, lines 432--454):
    `khalil_terminal_violates_right_continuity`, `khalil_terminal_violates_simultaneous_orders`,
    `khalil_terminal_violates_first_deriv_equivalence`.

## Formalization Notes

None for the results formalized in this file.
-/

public section

open Filter Set MeasureTheory intervalIntegral
open scoped Topology

namespace Papers.arxiv_2409_02944

/-! ### 1. Lower-Terminal Jump Perturbation (`Remark \ref{r2.10}` & `Example`) -/

section JumpPerturbation

/-- Jump perturbation of `f` at the lower terminal `a` by `c`, matching the counterexample
construction in Section 2 (`Example` following `Remark \ref{r2.10}`) of `arXiv:2409.02944v1`. -/
noncomputable def jumpAtTerminal (a c : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical exact if t = a then f t + c else f t

/-- Definitional unfolding of `jumpAtTerminal`. -/
theorem jumpAtTerminal_def (a c : ℝ) (f : ℝ → ℝ) (t : ℝ)
    [Decidable (t = a)] :
    jumpAtTerminal a c f t = if t = a then f t + c else f t := by
  classical
  unfold jumpAtTerminal
  exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Pointwise evaluation formula for `jumpAtTerminal`. -/
@[simp, grind =]
theorem jumpAtTerminal_apply (a c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    jumpAtTerminal a c f t = if t = a then f t + c else f t := by
  classical
  exact jumpAtTerminal_def a c f t

/-- Evaluation of `jumpAtTerminal` at the lower terminal `a`. -/
theorem jumpAtTerminal_self (a c : ℝ) (f : ℝ → ℝ) :
    jumpAtTerminal a c f a = f a + c := by
  simp [jumpAtTerminal_apply]

/-- Evaluation of `jumpAtTerminal` away from the lower terminal `a`. -/
theorem jumpAtTerminal_of_ne {a c : ℝ} {f : ℝ → ℝ} {t : ℝ} (ht : t ≠ a) :
    jumpAtTerminal a c f t = f t := by
  simp [jumpAtTerminal_apply, ht]

private lemma hasInteriorConformableDerivAt_jumpAtTerminal {a α c : ℝ} {f : ℝ → ℝ} {f' t : ℝ}
    (ht : t ≠ a) :
    HasInteriorConformableDerivAt a α (jumpAtTerminal a c f) f' t ↔
      HasInteriorConformableDerivAt a α f f' t := by
  have hcont : Continuous (fun θ : ℝ ↦ t + θ * (t - a) ^ (1 - α)) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hev : ∀ᶠ θ in 𝓝[≠] (0 : ℝ),
      conformableDiffQuotAt a α (jumpAtTerminal a c f) t θ = conformableDiffQuotAt a α f t θ := by
    have h0 : t + (0 : ℝ) * (t - a) ^ (1 - α) ≠ a := by simpa using ht
    have hmem : {θ : ℝ | t + θ * (t - a) ^ (1 - α) ≠ a} ∈ 𝓝 (0 : ℝ) :=
      (hcont.isOpen_preimage _ isOpen_ne).mem_nhds h0
    filter_upwards [nhdsWithin_le_nhds hmem] with θ hθ
    simp only [conformableDiffQuotAt_apply, jumpAtTerminal_of_ne hθ, jumpAtTerminal_of_ne ht]
  simp only [hasInteriorConformableDerivAt_def]
  exact ⟨fun h ↦ h.congr' hev, fun h ↦ h.congr' (hev.mono fun _ hθ ↦ hθ.symm)⟩

private lemma interiorConformableDeriv_jumpAtTerminal {a α c : ℝ} {f : ℝ → ℝ} {t : ℝ}
    (ht : t ≠ a) :
    interiorConformableDeriv a α (jumpAtTerminal a c f) t = interiorConformableDeriv a α f t := by
  by_cases h : InteriorConformableDifferentiableAt a α f t
  · have h' : HasInteriorConformableDerivAt a α (jumpAtTerminal a c f)
        (interiorConformableDeriv a α f t) t :=
      (hasInteriorConformableDerivAt_jumpAtTerminal ht).mpr h.hasInteriorConformableDerivAt
    exact h'.interiorConformableDeriv
  · have h' : ¬ InteriorConformableDifferentiableAt a α (jumpAtTerminal a c f) t := by
      rintro ⟨f', hf'⟩
      exact h ⟨f', (hasInteriorConformableDerivAt_jumpAtTerminal ht).mp hf'⟩
    rw [interiorConformableDeriv_zero_of_not_differentiableAt h',
      interiorConformableDeriv_zero_of_not_differentiableAt h]

private lemma hasKhalilTerminalConformableDeriv_jumpAtTerminal {a α c : ℝ} {f : ℝ → ℝ} {f' : ℝ} :
    HasKhalilTerminalConformableDeriv a α (jumpAtTerminal a c f) f' ↔
      HasKhalilTerminalConformableDeriv a α f f' := by
  have hev_deriv : interiorConformableDeriv a α (jumpAtTerminal a c f) =ᶠ[𝓝[>] a]
      interiorConformableDeriv a α f := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : a < t)
    exact interiorConformableDeriv_jumpAtTerminal ht.ne'
  constructor
  · rintro ⟨⟨ε, hε, hdiff⟩, htend⟩
    refine ⟨⟨ε, hε, fun t ht ↦ ?_⟩, htend.congr' hev_deriv⟩
    rcases hdiff t ht with ⟨d, hd⟩
    exact ⟨d, (hasInteriorConformableDerivAt_jumpAtTerminal ht.1.ne').mp hd⟩
  · rintro ⟨⟨ε, hε, hdiff⟩, htend⟩
    refine ⟨⟨ε, hε, fun t ht ↦ ?_⟩, htend.congr' (hev_deriv.mono fun _ h ↦ h.symm)⟩
    rcases hdiff t ht with ⟨d, hd⟩
    exact ⟨d, (hasInteriorConformableDerivAt_jumpAtTerminal ht.1.ne').mpr hd⟩

/-- **Invariance under lower-terminal jumps (`Remark \ref{r2.10}`)**: adding a jump `c` at `t = a`
preserves classical `α`-conformable differentiability and the value of `khalilConformableDeriv`
at every point `t ∈ [a, ∞)`, including at `t = a` itself. -/
theorem khalilConformableDeriv_jumpAtTerminal (a α c : ℝ) (f : ℝ → ℝ) {t : ℝ}
    (_ht : t ∈ Set.Ici a) :
    (KhalilConformableDifferentiableAt a α (jumpAtTerminal a c f) t ↔
      KhalilConformableDifferentiableAt a α f t) ∧
      khalilConformableDeriv a α (jumpAtTerminal a c f) t = khalilConformableDeriv a α f t := by
  by_cases hta : t = a
  · subst hta
    refine ⟨?_, ?_⟩
    · constructor
      · rintro ⟨d, hd⟩
        exact ⟨d, hasKhalilConformableDerivAt_at_terminal.mpr
          (hasKhalilTerminalConformableDeriv_jumpAtTerminal.mp
            (hasKhalilConformableDerivAt_at_terminal.mp hd))⟩
      · rintro ⟨d, hd⟩
        exact ⟨d, hasKhalilConformableDerivAt_at_terminal.mpr
          (hasKhalilTerminalConformableDeriv_jumpAtTerminal.mpr
            (hasKhalilConformableDerivAt_at_terminal.mp hd))⟩
    · by_cases h : KhalilConformableDifferentiableAt t α f t
      · have hd : HasKhalilConformableDerivAt t α (jumpAtTerminal t c f)
            (khalilConformableDeriv t α f t) t :=
          hasKhalilConformableDerivAt_at_terminal.mpr
            (hasKhalilTerminalConformableDeriv_jumpAtTerminal.mpr
              (hasKhalilConformableDerivAt_at_terminal.mp h.hasKhalilConformableDerivAt))
        exact hd.khalilConformableDeriv
      · have h' : ¬ KhalilConformableDifferentiableAt t α (jumpAtTerminal t c f) t := by
          rintro ⟨d, hd⟩
          exact h ⟨d, hasKhalilConformableDerivAt_at_terminal.mpr
            (hasKhalilTerminalConformableDeriv_jumpAtTerminal.mp
              (hasKhalilConformableDerivAt_at_terminal.mp hd))⟩
        rw [khalilConformableDeriv_zero_of_not_differentiableAt h',
          khalilConformableDeriv_zero_of_not_differentiableAt h]
  · simp only [khalilConformableDifferentiableAt_of_ne hta, khalilConformableDeriv_eq_interior hta,
      interiorConformableDifferentiableAt_iff, hasInteriorConformableDerivAt_jumpAtTerminal hta,
      interiorConformableDeriv_jumpAtTerminal hta, and_self]

/-- **Counterexample to the fundamental theorem without right continuity (`Example`, lines
349--368)**: if `f ∈ C_a^\alpha([a, \infty), \mathbb{R})` is right-continuous at `a` and `c \ne 0`,
then `g = jumpAtTerminal a c f` still belongs to `C_a^\alpha([a, \infty), \mathbb{R})` and has
the same conformable integral `I_a^\alpha T_a^\alpha g(t) = I_a^\alpha T_a^\alpha f(t)` for
every `t > a`, yet whenever `I_a^\alpha T_a^\alpha f(t) = f(t) - f(a)` one has
`I_a^\alpha T_a^\alpha g(t) \ne g(t) - g(a)`. -/
theorem jumpAtTerminal_counterexample {a α c t : ℝ} {f : ℝ → ℝ}
    (_hα : α ∈ Set.Ioo 0 1)
    (hf : KhalilConformableDifferentiableOn a α f (Set.Ici a))
    (_hf_cont : ContinuousWithinAt f (Set.Ici a) a)
    (hc : c ≠ 0) (ht : t ∈ Set.Ioi a) :
    KhalilConformableDifferentiableOn a α (jumpAtTerminal a c f) (Set.Ici a) ∧
      conformableIntegral a α (khalilConformableDeriv a α (jumpAtTerminal a c f)) t =
        conformableIntegral a α (khalilConformableDeriv a α f) t ∧
      (conformableIntegral a α (khalilConformableDeriv a α f) t = f t - f a →
        conformableIntegral a α (khalilConformableDeriv a α (jumpAtTerminal a c f)) t ≠
          jumpAtTerminal a c f t - jumpAtTerminal a c f a) := by
  have hdiff_on : KhalilConformableDifferentiableOn a α (jumpAtTerminal a c f) (Set.Ici a) := by
    intro s hs
    exact (khalilConformableDeriv_jumpAtTerminal a α c f hs).1.mpr (hf s hs)
  have hderiv_eq : khalilConformableDeriv a α (jumpAtTerminal a c f) =
      khalilConformableDeriv a α f := by
    ext s
    by_cases hsa : s = a
    · subst hsa
      exact (khalilConformableDeriv_jumpAtTerminal s α c f (Set.mem_Ici.mpr le_rfl)).2
    · rw [khalilConformableDeriv_eq_interior hsa, khalilConformableDeriv_eq_interior hsa,
        interiorConformableDeriv_jumpAtTerminal hsa]
  refine ⟨hdiff_on, ?_, ?_⟩
  · rw [hderiv_eq]
  · intro hftc hcontra
    rw [hderiv_eq, hftc, jumpAtTerminal_of_ne ht.ne', jumpAtTerminal_self] at hcontra
    exact hc (by linarith)

/-- Concrete instantiation of `jumpAtTerminal_counterexample` with `a = 0`, `α = 1 / 2`, `f = id`,
`c = 1`, and `t = 1`. -/
theorem jumpAtTerminal_concrete_witness :
    KhalilConformableDifferentiableOn 0 (1 / 2) (jumpAtTerminal 0 1 id) (Set.Ici 0) ∧
      conformableIntegral 0 (1 / 2)
        (khalilConformableDeriv 0 (1 / 2) (jumpAtTerminal 0 1 id)) 1 = 1 ∧
      jumpAtTerminal 0 1 id 1 - jumpAtTerminal 0 1 id 0 = 0 ∧
      conformableIntegral 0 (1 / 2)
        (khalilConformableDeriv 0 (1 / 2) (jumpAtTerminal 0 1 id)) 1 ≠
        jumpAtTerminal 0 1 id 1 - jumpAtTerminal 0 1 id 0 := by
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have hid_pos : ∀ s : ℝ, 0 < s →
      HasInteriorConformableDerivAt 0 (1 / 2) id (s ^ (1 / 2 : ℝ)) s := by
    intro s hs
    refine (hasInteriorConformableDerivAt_iff_hasDerivAt hs).mpr ?_
    convert hasDerivAt_id s using 1
    rw [sub_zero, ← Real.rpow_add hs]
    norm_num
  have hf_on : KhalilConformableDifferentiableOn 0 (1 / 2) id (Set.Ici 0) := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0
      refine ⟨0, hasKhalilConformableDerivAt_at_terminal.mpr ?_⟩
      refine ⟨⟨1, zero_lt_one, fun u hu ↦ ⟨_, hid_pos u hu.1⟩⟩, ?_⟩
      have hcont : Continuous (fun u : ℝ ↦ u ^ (1 / 2 : ℝ)) :=
        Real.continuous_rpow_const (by norm_num)
      have hlim : Filter.Tendsto (fun u : ℝ ↦ u ^ (1 / 2 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h0 : (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
        simpa [h0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      exact (hid_pos u hu).interiorConformableDeriv.symm
    · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      exact ⟨s ^ (1 / 2 : ℝ), (hasKhalilConformableDerivAt_of_ne hs0).mpr (hid_pos s hs_pos)⟩
  have hint_id : conformableIntegral 0 (1 / 2) (khalilConformableDeriv 0 (1 / 2) id) 1 = 1 := by
    have hint : HasConformableIntegral 0 (1 / 2) (khalilConformableDeriv 0 (1 / 2) id) 1 1 := by
      have heq_one : ∀ s : ℝ, 0 < s →
          (s - 0) ^ ((1 / 2 : ℝ) - 1) * khalilConformableDeriv 0 (1 / 2) id s = 1 := by
        intro s hs
        rw [khalilConformableDeriv_eq_interior hs.ne', (hid_pos s hs).interiorConformableDeriv,
          sub_zero, ← Real.rpow_add hs]
        norm_num
      refine ⟨?_, ?_⟩
      · intro u hu
        refine intervalIntegrable_const (c := (1 : ℝ)).congr fun s hs ↦ ?_
        rw [Set.uIoc_of_le hu.2] at hs
        exact (heq_one s (lt_trans hu.1 hs.1)).symm
      · have hlim : Filter.Tendsto (fun u : ℝ ↦ (1 : ℝ) - u) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          have hcont : Continuous (fun u : ℝ ↦ (1 : ℝ) - u) := continuous_const.sub continuous_id
          simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
        refine hlim.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
        have hcongr : Set.EqOn
            (fun s ↦ (s - 0) ^ ((1 / 2 : ℝ) - 1) * khalilConformableDeriv 0 (1 / 2) id s)
            (fun _ ↦ (1 : ℝ)) (Set.uIcc u 1) := by
          intro s hs
          rw [Set.uIcc_of_le hu.2.le] at hs
          exact heq_one s (lt_of_lt_of_le hu.1 hs.1)
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul,
          mul_one]
    exact hint.conformableIntegral
  have hce := jumpAtTerminal_counterexample (a := 0) (α := 1 / 2) (c := 1) (t := 1) (f := id)
    hα hf_on continuous_id.continuousWithinAt one_ne_zero (by norm_num)
  have hval : jumpAtTerminal 0 1 id 1 - jumpAtTerminal 0 1 id 0 = 0 := by
    simp [jumpAtTerminal_apply]
  refine ⟨hce.1, ?_, hval, ?_⟩
  · rw [hce.2.1, hint_id]
  · exact hce.2.2 (by simpa using hint_id)

end JumpPerturbation

/-! ### 2. Lower-Terminal Order Vanishing (`Theorem \ref{t2.12}`, `Corollary \ref{c2.13}`) -/

section TerminalOrder

/-- **`Theorem \ref{t2.12}` (in `HasKhalilConformableDerivAt` form)**: if `f` has a classical
conformable derivative of order `α ∈ (0, 1]` at the lower terminal `a`, then for every
`β ∈ (0, α)`, `f` has classical conformable derivative `0` of order `β` at `a`. -/
theorem hasKhalilConformableDerivAt_terminal_zero_of_lt {a α β : ℝ} {f : ℝ → ℝ}
    (_hα : α ∈ Set.Ioc 0 1) (hf : KhalilConformableDifferentiableAt a α f a)
    (hβ : β ∈ Set.Ioo 0 α) :
    HasKhalilConformableDerivAt a β f 0 a := by
  rcases hasKhalilConformableDerivAt_at_terminal.mp hf.hasKhalilConformableDerivAt with
    ⟨⟨ε, hε, hdiff⟩, htend⟩
  refine hasKhalilConformableDerivAt_at_terminal.mpr ⟨⟨ε, hε, fun t ht ↦ ?_⟩, ?_⟩
  · exact (interiorConformableDifferentiableAt_iff_differentiableAt ht.1).mpr
      ((interiorConformableDifferentiableAt_iff_differentiableAt ht.1).mp (hdiff t ht))
  · have hpow_cont : Continuous (fun t : ℝ ↦ (t - a) ^ (α - β)) :=
      (continuous_id.sub continuous_const).rpow_const (fun _ ↦ Or.inr (sub_pos.mpr hβ.2).le)
    have hpow_lim0 : Filter.Tendsto (fun t : ℝ ↦ (t - a) ^ (α - β)) (𝓝 a) (𝓝 0) := by
      have h0 : (a - a) ^ (α - β) = 0 := by
        rw [sub_self]
        exact Real.zero_rpow (sub_pos.mpr hβ.2).ne'
      have hc := hpow_cont.tendsto a
      rwa [h0] at hc
    have hpow_lim : Filter.Tendsto (fun t : ℝ ↦ (t - a) ^ (α - β)) (𝓝[>] a) (𝓝 0) :=
      hpow_lim0.mono_left nhdsWithin_le_nhds
    have hprod := hpow_lim.mul htend
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : a < t)
    rw [interiorConformableDeriv_eq_rpow_mul_deriv a β f ht,
      interiorConformableDeriv_eq_rpow_mul_deriv a α f ht,
      ← mul_assoc, ← Real.rpow_add (sub_pos.mpr ht)]
    congr 2
    ring

/-- **`Theorem \ref{t2.12}`**: if `f` is classically `α`-conformably differentiable at the lower
terminal `a` for some `α ∈ (0, 1]`, then for every `β ∈ (0, α)`, `f` is classically
`β`-conformably differentiable at `a` and `khalilConformableDeriv a β f a = 0`. -/
theorem khalil_terminal_eq_zero_of_lt {a α β : ℝ} {f : ℝ → ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hf : KhalilConformableDifferentiableAt a α f a)
    (hβ : β ∈ Set.Ioo 0 α) :
    KhalilConformableDifferentiableAt a β f a ∧ khalilConformableDeriv a β f a = 0 := by
  have hd := hasKhalilConformableDerivAt_terminal_zero_of_lt hα hf hβ
  exact ⟨⟨0, hd⟩, hd.khalilConformableDeriv⟩

/-- **`Corollary \ref{c2.13}`**: if `f` is classically `α`-conformably differentiable at the lower
terminal `a` for some `α ∈ (0, 1]` with `khalilConformableDeriv a α f a ≠ 0`, then for every
`β ∈ (α, 1]`, `f` is not classically `β`-conformably differentiable at `a`. -/
theorem not_khalil_terminal_differentiable_of_gt {a α β : ℝ} {f : ℝ → ℝ}
    (hα : α ∈ Set.Ioc 0 1) (_hf : KhalilConformableDifferentiableAt a α f a)
    (hf0 : khalilConformableDeriv a α f a ≠ 0) (hβ : β ∈ Set.Ioc α 1) :
    ¬ KhalilConformableDifferentiableAt a β f a := by
  intro hfβ
  have hβ01 : β ∈ Set.Ioc 0 1 := ⟨lt_trans hα.1 hβ.1, hβ.2⟩
  have hα0β : α ∈ Set.Ioo 0 β := ⟨hα.1, hβ.1⟩
  exact hf0 (khalil_terminal_eq_zero_of_lt hβ01 hfβ hα0β).2

/-- **Order trichotomy at the lower terminal (lines 405--417)**: if `α ∈ (0, 1)` and
`HasKhalilConformableDerivAt a α f c a` with `c ≠ 0`, then for every `β ∈ (0, 1]`:
* `T_a^\beta f(a) = 0` when `0 < \beta < \alpha`;
* `T_a^\beta f(a) = c` when `\beta = \alpha`;
* `T_a^\beta f(a)` does not exist when `\alpha < \beta \le 1`. -/
theorem khalil_terminal_order_trichotomy {a α β c : ℝ} {f : ℝ → ℝ}
    (hα : α ∈ Set.Ioo 0 1) (hfc : HasKhalilConformableDerivAt a α f c a)
    (hc : c ≠ 0) (hβ : β ∈ Set.Ioc 0 1) :
    (β < α → HasKhalilConformableDerivAt a β f 0 a) ∧
      (β = α → HasKhalilConformableDerivAt a β f c a) ∧
      (α < β → ¬ KhalilConformableDifferentiableAt a β f a) := by
  have hα01 : α ∈ Set.Ioc 0 1 := ⟨hα.1, hα.2.le⟩
  refine ⟨fun hlt ↦ hasKhalilConformableDerivAt_terminal_zero_of_lt hα01 ⟨c, hfc⟩ ⟨hβ.1, hlt⟩,
    fun heq ↦ heq ▸ hfc, fun hgt ↦ ?_⟩
  exact not_khalil_terminal_differentiable_of_gt hα01 ⟨c, hfc⟩
    (by rwa [hfc.khalilConformableDeriv]) ⟨hgt, hβ.2⟩

end TerminalOrder

/-! ### 3. Counterexamples to `Definition \ref{d2.2}` (`Section \ref{sec:3}`) -/

section ProblemStatement

/-- **Failure of right continuity (`Section \ref{sec:3}`, item 2)**: `f(t) = 1` at `t = 0` and
`0` elsewhere satisfies `HasKhalilConformableDerivAt 0 (1 / 2) f 0 0` under `Definition \ref{d2.2}`,
yet `f` is not right-continuous at `0`. -/
theorem khalil_terminal_violates_right_continuity :
    let f : ℝ → ℝ := fun t ↦ if t = 0 then 1 else 0
    HasKhalilConformableDerivAt 0 (1 / 2) f 0 0 ∧ ¬ ContinuousWithinAt f (Set.Ici 0) 0 := by
  dsimp only
  set f : ℝ → ℝ := fun t ↦ if t = 0 then 1 else 0
  have hf_eq : f = jumpAtTerminal 0 1 (fun _ ↦ 0) := by
    ext t
    simp [f, jumpAtTerminal_apply]
  have h0_pos : ∀ t : ℝ, 0 < t →
      HasInteriorConformableDerivAt 0 (1 / 2) (fun _ ↦ (0 : ℝ)) 0 t := by
    intro t ht
    refine (hasInteriorConformableDerivAt_iff_hasDerivAt ht).mpr ?_
    simpa using hasDerivAt_const t (0 : ℝ)
  have h0_term : HasKhalilConformableDerivAt 0 (1 / 2) (fun _ ↦ (0 : ℝ)) 0 0 := by
    refine hasKhalilConformableDerivAt_at_terminal.mpr ?_
    refine ⟨⟨1, zero_lt_one, fun t ht ↦ ⟨0, h0_pos t ht.1⟩⟩, ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (h0_pos t ht).interiorConformableDeriv.symm
  refine ⟨?_, ?_⟩
  · rw [hf_eq]
    refine hasKhalilConformableDerivAt_at_terminal.mpr
      (hasKhalilTerminalConformableDeriv_jumpAtTerminal.mpr ?_)
    exact hasKhalilConformableDerivAt_at_terminal.mp h0_term
  · intro hcont
    have hlim1 : Filter.Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h1 : f 0 = 1 := by simp [f]
      simpa [h1] using hcont.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have hlim0 : Filter.Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [f, ht.ne']
    exact one_ne_zero (tendsto_nhds_unique hlim1 hlim0)

private lemma hasKhalilConformableDerivAt_sqrt_zero :
    HasKhalilConformableDerivAt 0 (1 / 2) (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (1 / 2) 0 := by
  refine hasKhalilConformableDerivAt_at_terminal.mpr ?_
  have hpos : ∀ t : ℝ, 0 < t →
      HasInteriorConformableDerivAt 0 (1 / 2) (fun s : ℝ ↦ s ^ (1 / 2 : ℝ)) (1 / 2) t := by
    intro t ht
    refine (hasInteriorConformableDerivAt_iff_shift).mpr ?_
    convert hasConformableDerivAt_rpow (1 / 2) (1 / 2) ht using 1
    · ext s
      simp
    · rw [sub_self, Real.rpow_zero, mul_one]
    · rw [sub_zero]
  refine ⟨⟨1, zero_lt_one, fun t ht ↦ ⟨1 / 2, hpos t ht.1⟩⟩, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact (hpos t ht).interiorConformableDeriv.symm

/-- **Failure of simultaneous existence across orders (`Section \ref{sec:3}`, item 3)**:
`f(t) = t ^ (1 / 2)` is classically `(1 / 2)`-conformably differentiable at `0` with derivative
`1 / 2`, yet is not `1`-conformably differentiable at `0` under `Definition \ref{d2.2}`. -/
theorem khalil_terminal_violates_simultaneous_orders :
    let f : ℝ → ℝ := fun t ↦ t ^ (1 / 2 : ℝ)
    HasKhalilConformableDerivAt 0 (1 / 2) f (1 / 2) 0 ∧
      ¬ KhalilConformableDifferentiableAt 0 1 f 0 := by
  dsimp only
  have hhalf := hasKhalilConformableDerivAt_sqrt_zero
  refine ⟨hhalf, ?_⟩
  exact not_khalil_terminal_differentiable_of_gt (by norm_num) ⟨1 / 2, hhalf⟩
    (by rw [hhalf.khalilConformableDeriv]; norm_num) (by norm_num)

/-- **Failure of equivalence with the right first derivative (`Section \ref{sec:3}`, items 4--5)**:
both directions fail under `Definition \ref{d2.2}`:
1. `f₁(t) = t ^ (1 / 2)` is `(1 / 2)`-conformably differentiable at `0` without having a right
   derivative at `0`;
2. `f₂(t) = t ^ 2 * Real.sin t⁻¹` (with `f₂ 0 = 0`) has right derivative `0` at `0` yet is not
   `1`-conformably differentiable at `0`, refuting `T_0^1 f₂(0) = (f₂)'_+(0)`. -/
theorem khalil_terminal_violates_first_deriv_equivalence :
    let f₁ : ℝ → ℝ := fun t ↦ t ^ (1 / 2 : ℝ)
    let f₂ : ℝ → ℝ := fun t ↦ t ^ 2 * Real.sin t⁻¹
    (HasKhalilConformableDerivAt 0 (1 / 2) f₁ (1 / 2) 0 ∧
      ¬ DifferentiableWithinAt ℝ f₁ (Set.Ici 0) 0) ∧
    (HasDerivWithinAt f₂ 0 (Set.Ici 0) 0 ∧
      ¬ KhalilConformableDifferentiableAt 0 1 f₂ 0) := by
  dsimp only
  set f₁ : ℝ → ℝ := fun t ↦ t ^ (1 / 2 : ℝ)
  set f₂ : ℝ → ℝ := fun t ↦ t ^ 2 * Real.sin t⁻¹
  refine ⟨⟨hasKhalilConformableDerivAt_sqrt_zero, ?_⟩, ?_, ?_⟩
  · intro hdiff
    have hsl : Filter.Tendsto (slope f₁ 0) (𝓝[>] (0 : ℝ))
        (𝓝 (derivWithin f₁ (Set.Ici 0) 0)) := by
      have hsl' := (hasDerivWithinAt_iff_tendsto_slope.mp hdiff.hasDerivWithinAt)
      have hsub : Set.Ioi (0 : ℝ) ⊆ Set.Ici 0 \ {0} := fun t ht ↦ ⟨ht.le, ht.ne'⟩
      exact hsl'.mono_left (nhdsWithin_mono _ hsub)
    have hcont : Continuous f₁ := Real.continuous_rpow_const (by norm_num)
    have hlim0 : Filter.Tendsto f₁ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : f₁ 0 = 0 := Real.zero_rpow (by norm_num)
      simpa [h0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hprod := hlim0.mul hsl
    rw [zero_mul] at hprod
    have hconst : Filter.Tendsto (fun t : ℝ ↦ f₁ t * slope f₁ 0 t) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hf0 : f₁ 0 = 0 := Real.zero_rpow (by norm_num)
      have hsq : f₁ t * f₁ t = t := by
        simp only [f₁, ← Real.rpow_add ht]
        norm_num
      simp only [slope, hf0, sub_zero, vsub_eq_sub, smul_eq_mul]
      calc
        (1 : ℝ) = t * t⁻¹ := (mul_inv_cancel₀ ht.ne').symm
        _ = (f₁ t * f₁ t) * t⁻¹ := by rw [hsq]
        _ = f₁ t * (t⁻¹ * f₁ t) := by ring
    exact zero_ne_one (tendsto_nhds_unique hprod hconst)
  · refine HasDerivAt.hasDerivWithinAt ?_
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (g := fun t : ℝ ↦ ‖t‖) (fun t ↦ ?_)
      (continuous_norm.tendsto 0 |>.mono_left nhdsWithin_le_nhds |>.trans_eq (by simp))
    by_cases ht : t = 0
    · simp [ht, f₂]
    · have hsl : t⁻¹ • (f₂ (0 + t) - f₂ 0) = t * Real.sin t⁻¹ := by
        simp only [f₂, zero_pow (by norm_num : 2 ≠ 0), zero_mul, sub_zero, zero_add, smul_eq_mul]
        field_simp [ht]
      rw [hsl, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg t) (Real.abs_sin_le_one _)
  · intro hdiff1
    rcases hasKhalilConformableDerivAt_at_terminal.mp hdiff1.hasKhalilConformableDerivAt with
      ⟨_, htend⟩
    have hderiv_pos : ∀ t : ℝ, 0 < t →
        interiorConformableDeriv 0 1 f₂ t = 2 * t * Real.sin t⁻¹ - Real.cos t⁻¹ := by
      intro t ht
      rw [interiorConformableDeriv_eq_rpow_mul_deriv 0 1 f₂ ht, sub_self, Real.rpow_zero, one_mul]
      have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hd2 : HasDerivAt (fun s : ℝ ↦ Real.sin s⁻¹) (Real.cos t⁻¹ * (-(t ^ 2)⁻¹)) t :=
        (Real.hasDerivAt_sin t⁻¹).comp t (hasDerivAt_inv ht.ne')
      have hdmul : HasDerivAt f₂ (2 * t * Real.sin t⁻¹ + t ^ 2 * (Real.cos t⁻¹ * -(t ^ 2)⁻¹)) t :=
        hd1.mul hd2
      rw [hdmul.deriv]
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
      calc
        2 * t * Real.sin t⁻¹ + t ^ 2 * (Real.cos t⁻¹ * -(t ^ 2)⁻¹) =
            2 * t * Real.sin t⁻¹ - Real.cos t⁻¹ * (t ^ 2 * (t ^ 2)⁻¹) := by ring
        _ = 2 * t * Real.sin t⁻¹ - Real.cos t⁻¹ := by rw [mul_inv_cancel₀ ht2, mul_one]
    let x : ℕ → ℝ := fun n ↦ (((n + 1 : ℕ) : ℝ) * (2 * Real.pi))⁻¹
    let y : ℕ → ℝ := fun n ↦ (Real.pi + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi))⁻¹
    have hx_pos : ∀ n : ℕ, 0 < x n := fun n ↦
      inv_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) Real.two_pi_pos)
    have hy_pos : ∀ n : ℕ, 0 < y n := fun n ↦
      inv_pos.mpr (add_pos_of_pos_of_nonneg Real.pi_pos
        (mul_nonneg (Nat.cast_nonneg _) Real.two_pi_pos.le))
    have hx_tend : Filter.Tendsto x atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hx_pos⟩
      refine tendsto_inv_atTop_zero.comp ?_
      exact (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const
        Real.two_pi_pos
    have hy_tend : Filter.Tendsto y atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hy_pos⟩
      refine tendsto_inv_atTop_zero.comp ?_
      exact tendsto_const_nhds.add_atTop
        ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const
          Real.two_pi_pos)
    have hsin2 : ∀ n : ℕ, Real.sin (((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) = 0 := by
      intro n
      have harg : ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) = ((2 * (n + 1) : ℕ) : ℝ) * Real.pi := by
        push_cast
        ring
      rw [harg, Real.sin_nat_mul_pi]
    have hcos2 : ∀ n : ℕ, Real.cos (((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) = 1 := by
      intro n
      have harg : ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) = ((2 * (n + 1) : ℕ) : ℝ) * Real.pi := by
        push_cast
        ring
      rw [harg, Real.cos_nat_mul_pi, pow_mul, neg_one_sq, one_pow]
    have hx_lim : Filter.Tendsto (fun n ↦ interiorConformableDeriv 0 1 f₂ (x n))
        atTop (𝓝 (-1)) := by
      refine tendsto_const_nhds.congr fun n ↦ ?_
      rw [hderiv_pos (x n) (hx_pos n)]
      have hinv : (x n)⁻¹ = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := inv_inv _
      rw [hinv, hsin2, hcos2]
      ring
    have hy_lim : Filter.Tendsto (fun n ↦ interiorConformableDeriv 0 1 f₂ (y n)) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr fun n ↦ ?_
      rw [hderiv_pos (y n) (hy_pos n)]
      have hinv : (y n)⁻¹ = Real.pi + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := inv_inv _
      rw [hinv, Real.sin_add, Real.cos_add, Real.sin_pi, Real.cos_pi, hsin2, hcos2]
      ring
    have hL1 : khalilConformableDeriv 0 1 f₂ 0 = -1 :=
      tendsto_nhds_unique (htend.comp hx_tend) hx_lim
    have hL2 : khalilConformableDeriv 0 1 f₂ 0 = 1 :=
      tendsto_nhds_unique (htend.comp hy_tend) hy_lim
    linarith

end ProblemStatement

end Papers.arxiv_2409_02944
