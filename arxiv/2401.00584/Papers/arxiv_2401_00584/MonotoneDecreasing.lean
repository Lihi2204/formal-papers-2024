/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Hassi, H. S. V. de Snoo, "Representing
   maps for semibounded forms and their Lebesgue‐type decompositions", arXiv:2401.00584,
   https://arxiv.org/abs/2401.00584, DOI: https://doi.org/10.1112/jlms.70368. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00584.ResolventOrder

/-!
# Monotone Nonincreasing Sequences of Semibounded Forms

Formalizes Section 7b (`main.tex:2440-2529`) of `arXiv:2401.00584`:

1. **Monotonicity of lower bounds** (`main.tex:2447-2450`): `c ≤ m(t_n) ≤ m(t_m)` for `m ≤ n`.
2. **Nonincreasing monotone form limit** (`Lemma`, `\eqref{grijpcc}`, `\eqref{grijpcq}`,
   `main.tex:2454-2469`): constructs `limitFormDec` on `⋃ n, dom t_n`, proves `c ≤ t ≤ t_n`,
   `t_n[φ] ↘ t[φ]`, universality, and uniqueness.
3. **Section 7b convergence theorem** (`main.tex:2479-2506`): for a nonincreasing sequence of
   closed semibounded forms `t_n ≥ c`, the associated self-adjoint relations `A_{t_n}` converge in
   the strong resolvent and strong graph sense to a self-adjoint relation `A_∞ ≥ c` whose closed
   form `t_∞` equals `clos t_reg`, together with:
   - `(a)` `t` is closable iff `t ⊂ t_∞`;
   - `(b)` `t` is closed iff `t = t_∞`;
   - `(c)` (Case-1 repair) `t - c` is singular iff `A_∞ - c` is singular (equivalently
     `(A_∞ - c)_reg = 0`, and `ran (A_∞ - c) = {0}` when `dom t` is dense), with the `c = 0`
     specialization and a genuine `ℂ` counterexample (`not_monotoneDecreasing_partC_literal`) to
     the literal unshifted `(c)` at `main.tex:2504`.

All theorems in this module use only the standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_00584.lowerBound_antitone_of_formLe`: monotonicity `c ≤ m(t_n) ≤ m(t_m)`.
* `Papers.arxiv_2401_00584.limitFormDec`: monotone nonincreasing form limit `t` on `⋃ n, dom t_n`.
* `Papers.arxiv_2401_00584.monotoneDecreasing_theorem`,
  `Papers.arxiv_2401_00584.monotoneDecreasing_theorem_zero`: Section 7b convergence theorem and
  its `c = 0` specialization.
* `Papers.arxiv_2401_00584.not_monotoneDecreasing_partC_literal`: genuine `ℂ` counterexample to
  the literal unshifted `(c)` at `main.tex:2504`.

## Source correspondence

Corresponds to Section 7 of `arXiv:2401.00584` (`main.tex:2440-2529`).

## Formalization Notes

In the final theorem of Section 7 (`main.tex:2504`, with `\eqref{grijpaa}` at `main.tex:2443`),
part `(c)` states *"t is singular if and only if A_∞ - c is singular"* for an arbitrary lower
bound `c` satisfying `c < t_n ≤ t_m`. When `c < m(t)`, `t` can be singular while `A_∞ - c` is not
singular. `not_monotoneDecreasing_partC_literal` refutes the literal statement on `H = ℂ` with
`c = -1` and `t_n[φ, ψ] = (n + 1)⁻¹ ⟪ψ, φ⟫_ℂ`, while `monotoneDecreasing_theorem` and
`isSingularForm_shiftSub_iff_isRelSingular_relShiftSub` give the sharp repair (`t - c` is
singular iff `A_∞ - c` is singular) and `monotoneDecreasing_theorem_zero` gives the `c = 0` case.
-/

public section

noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate InnerProductSpace LinearPMap

namespace Papers.arxiv_2401_00584

section MonotoneDecreasing

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Lower-bound antinequality (`main.tex:2447-2450`) -/

/-- If `t₁` is semibounded and `t₁ ≤ t₂` with `t₂.domain ≠ ⊥`, then `m(t₁) ≤ m(t₂)`
(`main.tex:2447-2450`). -/
theorem lowerBound_anti_of_formLe {t₁ t₂ : SesquilinearForm H}
    (ht₁ : t₁.IsSemibounded) (hle : FormLe t₁ t₂) (hne₂ : t₂.domain ≠ ⊥) :
    t₁.lowerBound ≤ t₂.lowerBound :=
  SesquilinearForm.le_lowerBound_of_hasLowerBound
    ((SesquilinearForm.hasLowerBound_lowerBound ht₁).of_formLe hle) hne₂

/-- For a nonincreasing sequence `t_n ≤ t_m` (`m ≤ n`) of semibounded forms, the greatest lower
bounds satisfy `c ≤ m(t_n) ≤ m(t_m)` whenever `t_m.domain ≠ ⊥`. -/
theorem lowerBound_antitone_of_formLe {t_n : ℕ → SesquilinearForm H} {c : ℝ}
    (hc_n : ∀ n, (t_n n).HasLowerBound c)
    (hanti : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n n) (t_n m))
    {m n : ℕ} (hmn : m ≤ n) (hne : (t_n m).domain ≠ ⊥) :
    c ≤ (t_n n).lowerBound ∧ (t_n n).lowerBound ≤ (t_n m).lowerBound := by
  have hdom : (t_n m).domain ≤ (t_n n).domain := ((formLe_def _ _).mp (hanti hmn)).1
  have hne_n : (t_n n).domain ≠ ⊥ := fun hbot ↦ by
    apply hne
    rw [eq_bot_iff]
    exact hdom.trans hbot.le
  exact ⟨SesquilinearForm.le_lowerBound_of_hasLowerBound (hc_n n) hne_n,
    lowerBound_anti_of_formLe ((SesquilinearForm.isSemibounded_def _).mpr ⟨c, hc_n n⟩)
      (hanti hmn) hne⟩

/-! ### Nonincreasing monotone form limit (`main.tex:2454-2469`) -/

private lemma diag_eq_of_eq {u v : SesquilinearForm H} (h : u = v)
    {x : H} (hu : x ∈ u.domain) (hv : x ∈ v.domain) :
    u.diag ⟨x, hu⟩ = v.diag ⟨x, hv⟩ := by
  subst h; rfl

private lemma eq_formClosure_self_of_isClosedForm {t : SesquilinearForm H}
    (hsem : t.IsSemibounded) (hcl : IsClosedForm t) :
    t = formClosure t hsem hcl.isClosableForm :=
  formExtends_antisymm (formExtends_formClosure t hsem hcl.isClosableForm)
    (formExtends_formClosure_of_isClosedForm hsem hcl.isClosableForm (formExtends_refl t) hsem hcl)

private lemma domain_mono_of_antitone {t_n : ℕ → SesquilinearForm H}
    (hanti : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n n) (t_n m)) :
    Monotone fun n ↦ (t_n n).domain := fun _ _ hmn ↦
  ((formLe_def _ _).mp (hanti hmn)).1

/-- The monotone nonincreasing limit domain `⋃ n, dom t_n` (`\eqref{grijpcc}`). -/
def limitFormDecDom (t_n : ℕ → SesquilinearForm H) : Submodule ℂ H :=
  ⨆ n : ℕ, (t_n n).domain

theorem mem_limitFormDecDom_iff {t_n : ℕ → SesquilinearForm H}
    (hanti : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n n) (t_n m)) (x : H) :
    x ∈ limitFormDecDom t_n ↔ ∃ n : ℕ, x ∈ (t_n n).domain :=
  Submodule.mem_iSup_of_directed (fun n ↦ (t_n n).domain)
    (domain_mono_of_antitone hanti).directed_le

private def decDiagVal (t_n : ℕ → SesquilinearForm H) (x : H) : ℝ :=
  sInf { r : ℝ | ∃ (n : ℕ) (h : x ∈ (t_n n).domain), r = ((t_n n).diag ⟨x, h⟩).re }

private lemma decDiagVal_eq_ciInf_tail (t_n : ℕ → SesquilinearForm H) {c : ℝ}
    (hc_n : ∀ n, (t_n n).HasLowerBound c)
    (hanti : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n n) (t_n m))
    (x : H) {N : ℕ} (hxN : x ∈ (t_n N).domain)
    (htail : ∀ k : ℕ, x ∈ (t_n (N + k)).domain := fun k ↦
      domain_mono_of_antitone hanti (Nat.le_add_right N k) hxN) :
    decDiagVal t_n x = ⨅ k : ℕ, ((t_n (N + k)).diag ⟨x, htail k⟩).re := by
  let S : Set ℝ :=
    { r : ℝ | ∃ (n : ℕ) (h : x ∈ (t_n n).domain), r = ((t_n n).diag ⟨x, h⟩).re }
  have hS_ne : S.Nonempty := ⟨((t_n N).diag ⟨x, hxN⟩).re, N, hxN, rfl⟩
  have hS_bdd : BddBelow S := ⟨c * ‖x‖ ^ 2, by
    rintro _ ⟨n, h, rfl⟩
    exact ((SesquilinearForm.hasLowerBound_def _ _).mp (hc_n n) ⟨x, h⟩).2⟩
  have htail_bdd : BddBelow (Set.range fun k : ℕ ↦ ((t_n (N + k)).diag ⟨x, htail k⟩).re) :=
    ⟨c * ‖x‖ ^ 2, by
      rintro _ ⟨k, rfl⟩
      exact ((SesquilinearForm.hasLowerBound_def _ _).mp (hc_n (N + k)) ⟨x, htail k⟩).2⟩
  apply le_antisymm
  · refine le_ciInf fun k ↦ csInf_le hS_bdd ⟨N + k, htail k, rfl⟩
  · refine le_csInf hS_ne ?_
    rintro _ ⟨n, hn, rfl⟩
    have hle_diag : ((t_n (N + n)).diag ⟨x, htail n⟩).re ≤ ((t_n n).diag ⟨x, hn⟩).re :=
      (((formLe_def _ _).mp (hanti (Nat.le_add_left n N))).2 ⟨x, hn⟩).2.2
    exact (ciInf_le htail_bdd n).trans hle_diag

private lemma tendsto_decDiagVal_tail (t_n : ℕ → SesquilinearForm H) {c : ℝ}
    (hc_n : ∀ n, (t_n n).HasLowerBound c)
    (hanti : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n n) (t_n m))
    (x : H) {N : ℕ} (hxN : x ∈ (t_n N).domain)
    (htail : ∀ k : ℕ, x ∈ (t_n (N + k)).domain := fun k ↦
      domain_mono_of_antitone hanti (Nat.le_add_right N k) hxN) :
    Antitone (fun k : ℕ ↦ ((t_n (N + k)).diag ⟨x, htail k⟩).re) ∧
      Tendsto (fun k : ℕ ↦ ((t_n (N + k)).diag ⟨x, htail k⟩).re) atTop
        (𝓝 (decDiagVal t_n x)) := by
  have h_anti : Antitone (fun k : ℕ ↦ ((t_n (N + k)).diag ⟨x, htail k⟩).re) := fun m n hmn ↦
    (((formLe_def _ _).mp (hanti (Nat.add_le_add_left hmn N))).2 ⟨x, htail m⟩).2.2
  have h_bdd : BddBelow (Set.range fun k : ℕ ↦ ((t_n (N + k)).diag ⟨x, htail k⟩).re) :=
    ⟨c * ‖x‖ ^ 2, by
      rintro _ ⟨k, rfl⟩
      exact ((SesquilinearForm.hasLowerBound_def _ _).mp (hc_n (N + k)) ⟨x, htail k⟩).2⟩
  refine ⟨h_anti, ?_⟩
  rw [decDiagVal_eq_ciInf_tail t_n hc_n hanti x hxN htail]
  exact tendsto_atTop_ciInf h_anti h_bdd

private def decFormVal (t_n : ℕ → SesquilinearForm H) (x y : H) : ℂ :=
  (1 / 4 : ℂ) *
    ((((decDiagVal t_n (x + y) : ℝ) : ℂ) - ((decDiagVal t_n (x - y) : ℝ) : ℂ)) +
      Complex.I * (((decDiagVal t_n (x + Complex.I • y) : ℝ) : ℂ) -
        ((decDiagVal t_n (x - Complex.I • y) : ℝ) : ℂ)))

private lemma tendsto_decFormVal_tail (t_n : ℕ → SesquilinearForm H) {c : ℝ}
    (hc_n : ∀ n, (t_n n).HasLowerBound c)
    (hanti : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n n) (t_n m))
    (x y : H) {N : ℕ} (hxN : x ∈ (t_n N).domain) (hyN : y ∈ (t_n N).domain)
    (hx : ∀ k : ℕ, x ∈ (t_n (N + k)).domain := fun k ↦
      domain_mono_of_antitone hanti (Nat.le_add_right N k) hxN)
    (hy : ∀ k : ℕ, y ∈ (t_n (N + k)).domain := fun k ↦
      domain_mono_of_antitone hanti (Nat.le_add_right N k) hyN) :
    Tendsto (fun k : ℕ ↦ (t_n (N + k)).form ⟨x, hx k⟩ ⟨y, hy k⟩) atTop
      (𝓝 (decFormVal t_n x y)) := by
  have hxy : x + y ∈ (t_n N).domain := (t_n N).domain.add_mem hxN hyN
  have hxy_sub : x - y ∈ (t_n N).domain := (t_n N).domain.sub_mem hxN hyN
  have hxyI : x + Complex.I • y ∈ (t_n N).domain :=
    (t_n N).domain.add_mem hxN ((t_n N).domain.smul_mem Complex.I hyN)
  have hxyI_sub : x - Complex.I • y ∈ (t_n N).domain :=
    (t_n N).domain.sub_mem hxN ((t_n N).domain.smul_mem Complex.I hyN)
  have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_decDiagVal_tail t_n hc_n hanti (x + y) hxy).2
  have h2 := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_decDiagVal_tail t_n hc_n hanti (x - y) hxy_sub).2
  have h3 := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_decDiagVal_tail t_n hc_n hanti (x + Complex.I • y) hxyI).2
  have h4 := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_decDiagVal_tail t_n hc_n hanti (x - Complex.I • y) hxyI_sub).2
  have hcomb := (tendsto_const_nhds (x := (1 / 4 : ℂ))).mul
    ((h1.sub h2).add ((tendsto_const_nhds (x := Complex.I)).mul (h3.sub h4)))
  refine hcomb.congr fun k ↦ ?_
  dsimp only [Function.comp_def]
  have him : ∀ z : (t_n (N + k)).domain,
      (((t_n (N + k)).diag z).re : ℂ) = (t_n (N + k)).diag z := fun z ↦
    Complex.ext rfl ((SesquilinearForm.hasLowerBound_def _ _).mp (hc_n (N + k)) z).1.symm
  have hpol := SesquilinearForm.four_mul_form_eq_polarization (t_n (N + k)) ⟨x, hx k⟩ ⟨y, hy k⟩
  have heq : (t_n (N + k)).form ⟨x, hx k⟩ ⟨y, hy k⟩ =
      (1 / 4 : ℂ) * ((4 : ℂ) * (t_n (N + k)).form ⟨x, hx k⟩ ⟨y, hy k⟩) := by ring
  rw [heq, hpol]
  congr 2
  · congr 1
    · exact him (⟨x, hx k⟩ + ⟨y, hy k⟩)
    · exact him (⟨x, hx k⟩ - ⟨y, hy k⟩)
  · congr 2
    · exact him (⟨x, hx k⟩ + Complex.I • ⟨y, hy k⟩)
    · exact him (⟨x, hx k⟩ - Complex.I • ⟨y, hy k⟩)

private lemma decFormVal_add_left (t_n : ℕ → SesquilinearForm H) {c : ℝ}
    (hc_n : ∀ n, (t_n n).HasLowerBound c)
    (hanti : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n n) (t_n m))
    (x₁ x₂ y : limitFormDecDom t_n) :
    decFormVal t_n (x₁.1 + x₂.1) y.1 = decFormVal t_n x₁.1 y.1 + decFormVal t_n x₂.1 y.1 := by
  obtain ⟨N₁, hN₁⟩ := (mem_limitFormDecDom_iff hanti _).mp x₁.2
  obtain ⟨N₂, hN₂⟩ := (mem_limitFormDecDom_iff hanti _).mp x₂.2
  obtain ⟨Ny, hNy⟩ := (mem_limitFormDecDom_iff hanti _).mp y.2
  let N := max N₁ (max N₂ Ny)
  have hx₁N : (x₁ : H) ∈ (t_n N).domain :=
    domain_mono_of_antitone hanti (le_max_left _ _) hN₁
  have hx₂N : (x₂ : H) ∈ (t_n N).domain :=
    domain_mono_of_antitone hanti ((le_max_left N₂ Ny).trans (le_max_right _ _)) hN₂
  have hyN : (y : H) ∈ (t_n N).domain :=
    domain_mono_of_antitone hanti ((le_max_right N₂ Ny).trans (le_max_right _ _)) hNy
  have hsumN : x₁.1 + x₂.1 ∈ (t_n N).domain := (t_n N).domain.add_mem hx₁N hx₂N
  have ht1 := tendsto_decFormVal_tail t_n hc_n hanti x₁.1 y.1 hx₁N hyN
  have ht2 := tendsto_decFormVal_tail t_n hc_n hanti x₂.1 y.1 hx₂N hyN
  have ht12 := tendsto_decFormVal_tail t_n hc_n hanti (x₁.1 + x₂.1) y.1 hsumN hyN
  refine tendsto_nhds_unique ht12 ((ht1.add ht2).congr fun k ↦ ?_)
  exact ((t_n (N + k)).form.map_add ⟨x₁.1, _⟩ ⟨x₂.1, _⟩).symm |> fun h ↦
    congrArg (fun f : (t_n (N + k)).domain →ₗ⋆[ℂ] ℂ ↦ f ⟨y.1, _⟩) h

private lemma decFormVal_smul_left (t_n : ℕ → SesquilinearForm H) {c : ℝ}
    (hc_n : ∀ n, (t_n n).HasLowerBound c)
    (hanti : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n n) (t_n m))
    (a : ℂ) (x y : limitFormDecDom t_n) :
    decFormVal t_n (a • x.1) y.1 = a * decFormVal t_n x.1 y.1 := by
  obtain ⟨Nx, hNx⟩ := (mem_limitFormDecDom_iff hanti _).mp x.2
  obtain ⟨Ny, hNy⟩ := (mem_limitFormDecDom_iff hanti _).mp y.2
  let N := max Nx Ny
  have hxN : (x : H) ∈ (t_n N).domain := domain_mono_of_antitone hanti (le_max_left _ _) hNx
  have hyN : (y : H) ∈ (t_n N).domain := domain_mono_of_antitone hanti (le_max_right _ _) hNy
  have haxN : a • x.1 ∈ (t_n N).domain := (t_n N).domain.smul_mem a hxN
  have ht1 := tendsto_decFormVal_tail t_n hc_n hanti x.1 y.1 hxN hyN
  have hta := tendsto_decFormVal_tail t_n hc_n hanti (a • x.1) y.1 haxN hyN
  refine tendsto_nhds_unique hta ((ht1.const_mul a).congr fun k ↦ ?_)
  have h := (t_n (N + k)).form.map_smul a ⟨x.1, domain_mono_of_antitone hanti
    (Nat.le_add_right N k) hxN⟩
  exact (congrArg (fun f : (t_n (N + k)).domain →ₗ⋆[ℂ] ℂ ↦ f ⟨y.1, _⟩) h).symm

private lemma decFormVal_add_right (t_n : ℕ → SesquilinearForm H) {c : ℝ}
    (hc_n : ∀ n, (t_n n).HasLowerBound c)
    (hanti : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n n) (t_n m))
    (x y₁ y₂ : limitFormDecDom t_n) :
    decFormVal t_n x.1 (y₁.1 + y₂.1) = decFormVal t_n x.1 y₁.1 + decFormVal t_n x.1 y₂.1 := by
  obtain ⟨Nx, hNx⟩ := (mem_limitFormDecDom_iff hanti _).mp x.2
  obtain ⟨N₁, hN₁⟩ := (mem_limitFormDecDom_iff hanti _).mp y₁.2
  obtain ⟨N₂, hN₂⟩ := (mem_limitFormDecDom_iff hanti _).mp y₂.2
  let N := max Nx (max N₁ N₂)
  have hxN : (x : H) ∈ (t_n N).domain := domain_mono_of_antitone hanti (le_max_left _ _) hNx
  have hy₁N : (y₁ : H) ∈ (t_n N).domain :=
    domain_mono_of_antitone hanti ((le_max_left N₁ N₂).trans (le_max_right _ _)) hN₁
  have hy₂N : (y₂ : H) ∈ (t_n N).domain :=
    domain_mono_of_antitone hanti ((le_max_right N₁ N₂).trans (le_max_right _ _)) hN₂
  have hsumN : y₁.1 + y₂.1 ∈ (t_n N).domain := (t_n N).domain.add_mem hy₁N hy₂N
  have ht1 := tendsto_decFormVal_tail t_n hc_n hanti x.1 y₁.1 hxN hy₁N
  have ht2 := tendsto_decFormVal_tail t_n hc_n hanti x.1 y₂.1 hxN hy₂N
  have ht12 := tendsto_decFormVal_tail t_n hc_n hanti x.1 (y₁.1 + y₂.1) hxN hsumN
  refine tendsto_nhds_unique ht12 ((ht1.add ht2).congr fun k ↦ ?_)
  exact ((t_n (N + k)).form ⟨x.1, _⟩).map_add ⟨y₁.1, _⟩ ⟨y₂.1, _⟩ |>.symm

private lemma decFormVal_smul_right (t_n : ℕ → SesquilinearForm H) {c : ℝ}
    (hc_n : ∀ n, (t_n n).HasLowerBound c)
    (hanti : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n n) (t_n m))
    (a : ℂ) (x y : limitFormDecDom t_n) :
    decFormVal t_n x.1 (a • y.1) = (starRingEnd ℂ a) * decFormVal t_n x.1 y.1 := by
  obtain ⟨Nx, hNx⟩ := (mem_limitFormDecDom_iff hanti _).mp x.2
  obtain ⟨Ny, hNy⟩ := (mem_limitFormDecDom_iff hanti _).mp y.2
  let N := max Nx Ny
  have hxN : (x : H) ∈ (t_n N).domain := domain_mono_of_antitone hanti (le_max_left _ _) hNx
  have hyN : (y : H) ∈ (t_n N).domain := domain_mono_of_antitone hanti (le_max_right _ _) hNy
  have hayN : a • y.1 ∈ (t_n N).domain := (t_n N).domain.smul_mem a hyN
  have ht1 := tendsto_decFormVal_tail t_n hc_n hanti x.1 y.1 hxN hyN
  have hta := tendsto_decFormVal_tail t_n hc_n hanti x.1 (a • y.1) hxN hayN
  refine tendsto_nhds_unique hta ((ht1.const_mul (starRingEnd ℂ a)).congr fun k ↦ ?_)
  have h := LinearMap.map_smulₛₗ
    ((t_n (N + k)).form ⟨x.1, domain_mono_of_antitone hanti (Nat.le_add_right N k) hxN⟩)
    a ⟨y.1, domain_mono_of_antitone hanti (Nat.le_add_right N k) hyN⟩
  rw [smul_eq_mul] at h
  exact h.symm

/-- The monotone nonincreasing form limit `t` (`main.tex:2454-2469`). -/
def limitFormDec (t_n : ℕ → SesquilinearForm H) (c : ℝ)
    (hc_n : ∀ n, (t_n n).HasLowerBound c)
    (hanti : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n n) (t_n m)) : SesquilinearForm H where
  domain := limitFormDecDom t_n
  form :=
    { toFun := fun φ ↦
        { toFun := fun ψ ↦ decFormVal t_n φ.1 ψ.1
          map_add' := fun ψ₁ ψ₂ ↦ decFormVal_add_right t_n hc_n hanti φ ψ₁ ψ₂
          map_smul' := fun a ψ ↦ decFormVal_smul_right t_n hc_n hanti a φ ψ }
      map_add' := fun φ₁ φ₂ ↦ by
        ext ψ
        exact decFormVal_add_left t_n hc_n hanti φ₁ φ₂ ψ
      map_smul' := fun a φ ↦ by
        ext ψ
        exact decFormVal_smul_left t_n hc_n hanti a φ ψ }

@[simp]
theorem limitFormDec_domain (t_n : ℕ → SesquilinearForm H) (c : ℝ)
    (hc_n : ∀ n, (t_n n).HasLowerBound c)
    (hanti : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n n) (t_n m)) :
    (limitFormDec t_n c hc_n hanti).domain = ⨆ n : ℕ, (t_n n).domain := by
  rfl

theorem mem_domain_limitFormDec_iff (t_n : ℕ → SesquilinearForm H) (c : ℝ)
    (hc_n : ∀ n, (t_n n).HasLowerBound c)
    (hanti : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n n) (t_n m)) (x : H) :
    x ∈ (limitFormDec t_n c hc_n hanti).domain ↔ ∃ n : ℕ, x ∈ (t_n n).domain :=
  mem_limitFormDecDom_iff hanti x

private lemma limitFormDec_diag_eq_decDiagVal (t_n : ℕ → SesquilinearForm H) (c : ℝ)
    (hc_n : ∀ n, (t_n n).HasLowerBound c)
    (hanti : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n n) (t_n m))
    (φ : (limitFormDec t_n c hc_n hanti).domain) :
    (limitFormDec t_n c hc_n hanti).diag φ = ((decDiagVal t_n φ.1 : ℝ) : ℂ) := by
  obtain ⟨N, hN⟩ := (mem_limitFormDecDom_iff hanti _).mp φ.2
  have h1 := tendsto_decFormVal_tail t_n hc_n hanti φ.1 φ.1 hN hN
  have h2 := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_decDiagVal_tail t_n hc_n hanti φ.1 hN).2
  have h1' : Tendsto (fun k : ℕ ↦ ((((t_n (N + k)).diag
      ⟨φ.1, domain_mono_of_antitone hanti (Nat.le_add_right N k) hN⟩).re : ℝ) : ℂ))
      atTop (𝓝 (decFormVal t_n φ.1 φ.1)) :=
    h1.congr fun k ↦ by
      rw [← SesquilinearForm.diag_def]
      exact Complex.ext rfl ((SesquilinearForm.hasLowerBound_def _ _).mp (hc_n (N + k)) _).1
  exact tendsto_nhds_unique h1' h2

theorem hasLowerBound_limitFormDec (t_n : ℕ → SesquilinearForm H) (c : ℝ)
    (hc_n : ∀ n, (t_n n).HasLowerBound c)
    (hanti : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n n) (t_n m)) :
    (limitFormDec t_n c hc_n hanti).HasLowerBound c := by
  rw [SesquilinearForm.hasLowerBound_def]
  intro φ
  rw [limitFormDec_diag_eq_decDiagVal, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  obtain ⟨N, hN⟩ := (mem_limitFormDecDom_iff hanti _).mp φ.2
  have hlim := (tendsto_decDiagVal_tail t_n hc_n hanti φ.1 hN).2
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦
    ((SesquilinearForm.hasLowerBound_def _ _).mp (hc_n (N + k)) ⟨φ.1, _⟩).2)

theorem isSemibounded_limitFormDec (t_n : ℕ → SesquilinearForm H) (c : ℝ)
    (hc_n : ∀ n, (t_n n).HasLowerBound c)
    (hanti : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n n) (t_n m)) :
    (limitFormDec t_n c hc_n hanti).IsSemibounded :=
  (SesquilinearForm.isSemibounded_def _).mpr ⟨c, hasLowerBound_limitFormDec t_n c hc_n hanti⟩

/-- Monotonicity (`\eqref{grijpcq}`, `main.tex:2464-2466`): `t ≤ t_n` for all `n`. -/
theorem limitFormDec_formLe (t_n : ℕ → SesquilinearForm H) (c : ℝ)
    (hc_n : ∀ n, (t_n n).HasLowerBound c)
    (hanti : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n n) (t_n m)) (n : ℕ) :
    FormLe (limitFormDec t_n c hc_n hanti) (t_n n) := by
  rw [formLe_def]
  have hdom : (t_n n).domain ≤ (limitFormDec t_n c hc_n hanti).domain := fun x hx ↦
    (mem_domain_limitFormDec_iff t_n c hc_n hanti x).mpr ⟨n, hx⟩
  refine ⟨hdom, fun φ ↦ ?_⟩
  have hφ_t : (φ : H) ∈ (limitFormDec t_n c hc_n hanti).domain := hdom φ.2
  have him_t : ((limitFormDec t_n c hc_n hanti).diag ⟨φ.1, hφ_t⟩).im = 0 :=
    ((SesquilinearForm.hasLowerBound_def _ _).mp
      (hasLowerBound_limitFormDec t_n c hc_n hanti) ⟨φ.1, hφ_t⟩).1
  have him_n : ((t_n n).diag φ).im = 0 :=
    ((SesquilinearForm.hasLowerBound_def _ _).mp (hc_n n) φ).1
  refine ⟨him_t, him_n, ?_⟩
  rw [limitFormDec_diag_eq_decDiagVal, Complex.ofReal_re,
    decDiagVal_eq_ciInf_tail t_n hc_n hanti φ.1 φ.2]
  have hbdd : BddBelow (Set.range fun k : ℕ ↦ ((t_n (n + k)).diag
      ⟨φ.1, domain_mono_of_antitone hanti (Nat.le_add_right n k) φ.2⟩).re) :=
    ⟨c * ‖(φ : H)‖ ^ 2, by
      rintro _ ⟨k, rfl⟩
      exact ((SesquilinearForm.hasLowerBound_def _ _).mp (hc_n (n + k)) ⟨φ.1, _⟩).2⟩
  exact ciInf_le hbdd 0

/-- Tail pointwise decreasing convergence `t_{N+k}[φ] ↘ t[φ]` (`\eqref{grijpcq}`,
`main.tex:2466-2467`). -/
theorem tendsto_diag_limitFormDec_tail (t_n : ℕ → SesquilinearForm H) (c : ℝ)
    (hc_n : ∀ n, (t_n n).HasLowerBound c)
    (hanti : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n n) (t_n m))
    (φ : (limitFormDec t_n c hc_n hanti).domain)
    {N : ℕ} (hφN : (φ : H) ∈ (t_n N).domain)
    (htail : ∀ k : ℕ, (φ : H) ∈ (t_n (N + k)).domain := fun k ↦
      ((formLe_def _ _).mp (hanti (Nat.le_add_right N k))).1 hφN) :
    Antitone (fun k : ℕ ↦ ((t_n (N + k)).diag ⟨φ.1, htail k⟩).re) ∧
      Tendsto (fun k : ℕ ↦ ((t_n (N + k)).diag ⟨φ.1, htail k⟩).re) atTop
        (𝓝 ((limitFormDec t_n c hc_n hanti).diag φ).re) ∧
      Tendsto (fun k : ℕ ↦ (t_n (N + k)).diag ⟨φ.1, htail k⟩) atTop
        (𝓝 ((limitFormDec t_n c hc_n hanti).diag φ)) := by
  have hdiag := limitFormDec_diag_eq_decDiagVal t_n c hc_n hanti φ
  have ht := tendsto_decDiagVal_tail t_n hc_n hanti φ.1 hφN htail
  have hre : ((limitFormDec t_n c hc_n hanti).diag φ).re = decDiagVal t_n φ.1 := by
    rw [hdiag, Complex.ofReal_re]
  refine ⟨ht.1, hre ▸ ht.2, ?_⟩
  have hseq : (fun k : ℕ ↦ (t_n (N + k)).diag ⟨φ.1, htail k⟩) = fun k : ℕ ↦
      ((((t_n (N + k)).diag ⟨φ.1, htail k⟩).re : ℝ) : ℂ) := funext fun k ↦
    Complex.ext rfl ((SesquilinearForm.hasLowerBound_def _ _).mp (hc_n (N + k)) _).1
  rw [hseq, hdiag]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp ht.2

/-- Eventual decreasing convergence `t_n[φ] ↘ t[φ]` for `φ ∈ dom t` (`\eqref{grijpcq}`). -/
theorem tendsto_diag_limitFormDec (t_n : ℕ → SesquilinearForm H) (c : ℝ)
    (hc_n : ∀ n, (t_n n).HasLowerBound c)
    (hanti : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n n) (t_n m))
    (φ : (limitFormDec t_n c hc_n hanti).domain) :
    ∃ N : ℕ, ∃ htail : ∀ k : ℕ, (φ : H) ∈ (t_n (N + k)).domain,
      Antitone (fun k : ℕ ↦ ((t_n (N + k)).diag ⟨φ.1, htail k⟩).re) ∧
      Tendsto (fun k : ℕ ↦ ((t_n (N + k)).diag ⟨φ.1, htail k⟩).re) atTop
        (𝓝 ((limitFormDec t_n c hc_n hanti).diag φ).re) := by
  obtain ⟨N, hN⟩ := (mem_domain_limitFormDec_iff t_n c hc_n hanti φ.1).mp φ.2
  have htail : ∀ k : ℕ, (φ : H) ∈ (t_n (N + k)).domain := fun k ↦
    domain_mono_of_antitone hanti (Nat.le_add_right N k) hN
  have ht := tendsto_diag_limitFormDec_tail t_n c hc_n hanti φ hN htail
  exact ⟨N, htail, ht.1, ht.2.1⟩

/-- Universality (`main.tex:2465`): if `u ≤ t_n` for all `n`, then `u ≤ limitFormDec t_n`. -/
theorem le_limitFormDec_of_forall_formLe {t_n : ℕ → SesquilinearForm H} {c : ℝ}
    {hc_n : ∀ n, (t_n n).HasLowerBound c}
    {hanti : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n n) (t_n m)} {u : SesquilinearForm H}
    (hle : ∀ n : ℕ, FormLe u (t_n n)) :
    FormLe u (limitFormDec t_n c hc_n hanti) := by
  have hdom : (limitFormDec t_n c hc_n hanti).domain ≤ u.domain := by
    rw [limitFormDec_domain]
    exact iSup_le fun n ↦ ((formLe_def _ _).mp (hle n)).1
  rw [formLe_def]
  refine ⟨hdom, fun φ ↦ ?_⟩
  obtain ⟨N, hN⟩ := (mem_domain_limitFormDec_iff t_n c hc_n hanti φ.1).mp φ.2
  have htail : ∀ k : ℕ, (φ : H) ∈ (t_n (N + k)).domain := fun k ↦
    domain_mono_of_antitone hanti (Nat.le_add_right N k) hN
  have ht := (tendsto_diag_limitFormDec_tail t_n c hc_n hanti φ hN htail).2.1
  have him_u : (u.diag ⟨φ.1, hdom φ.2⟩).im = 0 :=
    (((formLe_def _ _).mp (hle N)).2 ⟨φ.1, hN⟩).1
  have him_t : ((limitFormDec t_n c hc_n hanti).diag φ).im = 0 :=
    ((SesquilinearForm.hasLowerBound_def _ _).mp
      (hasLowerBound_limitFormDec t_n c hc_n hanti) φ).1
  refine ⟨him_u, him_t, ge_of_tendsto ht (Filter.Eventually.of_forall fun k ↦ ?_)⟩
  exact (((formLe_def _ _).mp (hle (N + k))).2 ⟨φ.1, htail k⟩).2.2

/-- Uniqueness of the monotone nonincreasing form limit (`main.tex:2457-2467`). -/
theorem eq_limitFormDec {t_n : ℕ → SesquilinearForm H} {c : ℝ}
    {hc_n : ∀ n, (t_n n).HasLowerBound c}
    {hanti : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n n) (t_n m)} {u : SesquilinearForm H}
    (hsym : u.IsSymmetric)
    (hdom : u.domain = (limitFormDec t_n c hc_n hanti).domain)
    (htend : ∀ φ : u.domain, ∃ N : ℕ, ∃ htail : ∀ k : ℕ, (φ : H) ∈ (t_n (N + k)).domain,
      Tendsto (fun k : ℕ ↦ ((t_n (N + k)).diag ⟨φ.1, htail k⟩).re) atTop (𝓝 (u.diag φ).re)) :
    u = limitFormDec t_n c hc_n hanti := by
  refine SesquilinearForm.eq_of_isSymmetric_of_diag_eq hsym
    (isSemibounded_limitFormDec t_n c hc_n hanti).isSymmetric hdom fun φ ↦ ?_
  have hφ_u : (φ : H) ∈ u.domain := by rw [hdom]; exact φ.2
  obtain ⟨N₁, h1, ht1⟩ := htend ⟨φ.1, hφ_u⟩
  obtain ⟨N₂, hN₂⟩ := (mem_domain_limitFormDec_iff t_n c hc_n hanti φ.1).mp φ.2
  let M := max N₁ N₂
  have hφM : (φ : H) ∈ (t_n M).domain :=
    domain_mono_of_antitone hanti (le_max_right N₁ N₂) hN₂
  have htailM : ∀ k : ℕ, (φ : H) ∈ (t_n (M + k)).domain := fun k ↦
    domain_mono_of_antitone hanti (Nat.le_add_right M k) hφM
  have ht2 := (tendsto_diag_limitFormDec_tail t_n c hc_n hanti φ hφM htailM).2.1
  have ht1_shift : Tendsto (fun k : ℕ ↦ ((t_n (M + k)).diag ⟨φ.1, htailM k⟩).re) atTop
      (𝓝 (u.diag ⟨φ.1, hφ_u⟩).re) := by
    have hshift : Tendsto (fun k : ℕ ↦ ((t_n (N₁ + (k + (M - N₁)))).diag
        ⟨φ.1, h1 (k + (M - N₁))⟩).re) atTop (𝓝 (u.diag ⟨φ.1, hφ_u⟩).re) :=
      ht1.comp (tendsto_add_atTop_nat (M - N₁))
    refine hshift.congr fun k ↦ ?_
    have heq : N₁ + (k + (M - N₁)) = M + k := by omega
    congr 1
    exact diag_eq_of_eq (congrArg t_n heq) _ _
  have hre : (u.diag ⟨φ.1, hφ_u⟩).re = ((limitFormDec t_n c hc_n hanti).diag φ).re :=
    tendsto_nhds_unique ht1_shift ht2
  have him1 : (u.diag ⟨φ.1, hφ_u⟩).im = 0 :=
    (SesquilinearForm.isSymmetric_iff_forall_im_eq_zero u).mp hsym ⟨φ.1, hφ_u⟩
  have him2 : ((limitFormDec t_n c hc_n hanti).diag φ).im = 0 :=
    ((SesquilinearForm.hasLowerBound_def _ _).mp
      (hasLowerBound_limitFormDec t_n c hc_n hanti) φ).1
  exact Complex.ext hre (him1.trans him2.symm)

/-! ### Resolvent uniqueness, shifts of regular parts, and singularity equivalence -/

/-- Two semibounded self-adjoint relations with the same resolvent at some `γ < c` are equal. -/
theorem eq_of_relResolventSub_eq [CompleteSpace H]
    {A₁ A₂ : Submodule ℂ (H × H)}
    (hA₁ : IsSelfAdjointRel A₁) (hA₂ : IsSelfAdjointRel A₂)
    {c : ℝ} (hc₁ : RelHasLowerBound A₁ c) (hc₂ : RelHasLowerBound A₂ c)
    {γ : ℝ} (hγ : γ < c)
    (heq : relResolventSub A₁ hA₁ hc₁ hγ = relResolventSub A₂ hA₂ hc₂ hγ) :
    A₁ = A₂ := by
  ext ⟨u, v⟩
  rw [mem_iff_relResolventSub A₁ hA₁ hc₁ hγ, mem_iff_relResolventSub A₂ hA₂ hc₂ hγ, heq]

/-- Uniqueness of strong resolvent limits for self-adjoint relations bounded below by `c`. -/
theorem eq_of_tendstoStrongResolvent [CompleteSpace H]
    {A_n : ℕ → Submodule ℂ (H × H)} {A₁ A₂ : Submodule ℂ (H × H)}
    (hA_n : ∀ n, IsSelfAdjointRel (A_n n)) (hA₁ : IsSelfAdjointRel A₁) (hA₂ : IsSelfAdjointRel A₂)
    {c : ℝ} (hc_n : ∀ n, RelHasLowerBound (A_n n) c)
    (hc₁ : RelHasLowerBound A₁ c) (hc₂ : RelHasLowerBound A₂ c)
    (ht₁ : TendstoStrongResolvent A_n A₁ hA_n hA₁ c hc_n hc₁)
    (ht₂ : TendstoStrongResolvent A_n A₂ hA_n hA₂ c hc_n hc₂) :
    A₁ = A₂ := by
  rw [tendstoStrongResolvent_def] at ht₁ ht₂
  refine eq_of_relResolventSub_eq hA₁ hA₂ hc₁ hc₂ (by linarith : c - 1 < c) ?_
  ext x
  exact tendsto_nhds_unique (ht₁ (c - 1) (by linarith) x) (ht₂ (c - 1) (by linarith) x)

/-- Uniqueness of strong graph limits for self-adjoint relations bounded below by `c`. -/
theorem eq_of_tendstoStrongGraph [CompleteSpace H]
    {A_n : ℕ → Submodule ℂ (H × H)} {A₁ A₂ : Submodule ℂ (H × H)}
    (hA_n : ∀ n, IsSelfAdjointRel (A_n n)) (hA₁ : IsSelfAdjointRel A₁) (hA₂ : IsSelfAdjointRel A₂)
    {c : ℝ} (hc_n : ∀ n, RelHasLowerBound (A_n n) c)
    (hc₁ : RelHasLowerBound A₁ c) (hc₂ : RelHasLowerBound A₂ c)
    (hg₁ : TendstoStrongGraph A_n A₁) (hg₂ : TendstoStrongGraph A_n A₂) :
    A₁ = A₂ :=
  eq_of_tendstoStrongResolvent hA_n hA₁ hA₂ hc_n hc₁ hc₂
    ((tendstoStrongResolvent_iff_tendstoStrongGraph hA_n hA₁ hc_n hc₁).mpr hg₁)
    ((tendstoStrongResolvent_iff_tendstoStrongGraph hA_n hA₂ hc_n hc₂).mpr hg₂)

/-- Shift equivariance of the regular part: `(t - a)_reg = t_reg - a`. -/
theorem formRegPart_shiftSub [CompleteSpace H] (t : SesquilinearForm H) (hsem : t.IsSemibounded)
    (a : ℝ) :
    formRegPart (t.shiftSub a) ((SesquilinearForm.isSemibounded_shiftSub_iff t a).mpr hsem) =
      (formRegPart t hsem).shiftSub a := by
  obtain ⟨c₀, hc₀⟩ := (SesquilinearForm.isSemibounded_def t).mp hsem
  obtain ⟨K, _, _, _, Q, hQ⟩ := exists_minimalRepresentingMap t hc₀
  have hQa : IsRepresentingMap (t.shiftSub a) (c₀ - a) Q := by
    rw [isRepresentingMap_def]
    refine ⟨hQ.isRepresentingMap.domain_eq, fun φ ψ ↦ ?_⟩
    have hmemφ : (φ : H) ∈ t.domain := (SetLike.ext_iff.mp hQ.isRepresentingMap.domain_eq _).mp φ.2
    have hmemψ : (ψ : H) ∈ t.domain := (SetLike.ext_iff.mp hQ.isRepresentingMap.domain_eq _).mp ψ.2
    change t.form ⟨φ.1, hmemφ⟩ ⟨ψ.1, hmemψ⟩ - (a : ℂ) * ⟪(ψ : H), (φ : H)⟫_ℂ -
      ((c₀ - a : ℝ) : ℂ) * ⟪(ψ : H), (φ : H)⟫_ℂ = ⟪Q ψ, Q φ⟫_ℂ
    have hs := hQ.isRepresentingMap.form_eq φ ψ
    change t.form ⟨φ.1, _⟩ ⟨ψ.1, _⟩ = (c₀ : ℂ) * ⟪(ψ : H), (φ : H)⟫_ℂ + ⟪Q ψ, Q φ⟫_ℂ at hs
    rw [hs]
    push_cast
    ring
  rw [formRegPart_eq_formOfRep hsem hQ.isRepresentingMap,
    formRegPart_eq_formOfRep ((SesquilinearForm.isSemibounded_shiftSub_iff t a).mpr hsem) hQa,
    formOfRep_shiftSub]

private lemma eq_zero_of_isNonnegative_of_diag_eq_zero {s : SesquilinearForm H}
    (hs : s.IsNonnegative) (hdiag : ∀ φ : s.domain, s.diag φ = 0) (φ ψ : s.domain) :
    s.form φ ψ = 0 := by
  have hre : (s.diag φ).re = 0 := by rw [hdiag φ, Complex.zero_re]
  exact hs.form_eq_zero_of_diag_re_eq_zero_left hre ψ

/-- Equivalence characterizing singularity of `t - c` via singularity of `A_∞ - c` whenever
`clos t_reg = t_∞ = formOfRel A_∞` (`main.tex:2504`, Case-1 repair). -/
theorem isSingularForm_shiftSub_iff_isRelSingular_relShiftSub [CompleteSpace H]
    {t : SesquilinearForm H} {c : ℝ} (hc : t.HasLowerBound c)
    {A_inf : Submodule ℂ (H × H)} (hA_inf : IsSelfAdjointRel A_inf)
    (hcA_inf : RelHasLowerBound A_inf c)
    (hsem : t.IsSemibounded := (SesquilinearForm.isSemibounded_def t).mpr ⟨c, hc⟩)
    (ht_cl : formClosure (formRegPart t hsem) (isSemibounded_formRegPart t hsem)
        (isClosableForm_formRegPart t hsem) = formOfRel A_inf hA_inf hcA_inf c le_rfl) :
    IsSingularForm (t.shiftSub c) ↔ Submodule.IsRelSingular (relShiftSub A_inf c) := by
  let tc := t.shiftSub c
  have htc_nn : tc.IsNonnegative := SesquilinearForm.IsNonnegative.shiftSub hc
  have hsem_tc : tc.IsSemibounded := htc_nn.isSemibounded
  have htr_shift : formRegPart tc hsem_tc = (formRegPart t hsem).shiftSub c :=
    formRegPart_shiftSub t hsem c
  have hcl_tr : formClosure (formRegPart tc hsem_tc) (isSemibounded_formRegPart tc hsem_tc)
      (isClosableForm_formRegPart tc hsem_tc) =
      (formOfRel A_inf hA_inf hcA_inf c le_rfl).shiftSub c := by
    have hcongr : ∀ {u₁ u₂ : SesquilinearForm H} (_hu : u₁ = u₂)
        {hs₁ : u₁.IsSemibounded} {hc₁ : IsClosableForm u₁}
        {hs₂ : u₂.IsSemibounded} {hc₂ : IsClosableForm u₂},
        formClosure u₁ hs₁ hc₁ = formClosure u₂ hs₂ hc₂ := by
      rintro u₁ u₂ rfl _ _ _ _; rfl
    have h1 := hcongr htr_shift
      (hs₁ := isSemibounded_formRegPart tc hsem_tc)
      (hc₁ := isClosableForm_formRegPart tc hsem_tc)
      (hs₂ := (SesquilinearForm.isSemibounded_shiftSub_iff _ c).mpr
        (isSemibounded_formRegPart t hsem))
      (hc₂ := (isClosableForm_shiftSub_iff _ c).mpr (isClosableForm_formRegPart t hsem))
    rw [h1, formClosure_shiftSub (formRegPart t hsem) (isSemibounded_formRegPart t hsem)
      (isClosableForm_formRegPart t hsem) c, ht_cl]
  let t_inf := formOfRel A_inf hA_inf hcA_inf c le_rfl
  let t_inf_c := t_inf.shiftSub c
  have hsem_inf : t_inf.IsSemibounded :=
    (isRepresentingMap_formOfRel A_inf hA_inf hcA_inf c le_rfl).isSemibounded
  have hcl_inf : IsClosedForm t_inf := isClosedForm_formOfRel A_inf hA_inf hcA_inf c le_rfl
  have hinf_c_nn : t_inf_c.IsNonnegative :=
    SesquilinearForm.IsNonnegative.shiftSub (hasLowerBound_formOfRel A_inf hA_inf hcA_inf c le_rfl)
  have hinf_c_cl : IsClosedForm t_inf_c := (isClosedForm_shiftSub_iff t_inf c).mpr hcl_inf
  let B := relShiftSub A_inf c
  have hB_sa : IsSelfAdjointRel B := (isSelfAdjointRel_relShiftSub_iff A_inf c).mpr hA_inf
  have hB_eq : symFormRel t_inf_c = B := by
    rw [symFormRel_shiftSub, symFormRel_formOfRel]
  have hB_closed : IsClosed (B : Set (H × H)) := by
    rw [(isSelfAdjointRel_def B).mp hB_sa]; exact B.isClosed_adjoint
  have hB_indet : B.relIndet = t_inf_c.domainᗮ := by
    rw [← hB_eq, (symFormRel_eq_extFormRel_of_isClosedForm hinf_c_nn.isSemibounded hinf_c_cl),
      (relIndet_and_dom_thm1 t_inf_c hinf_c_nn.isSemibounded).2.1]
  constructor
  · intro hsing
    have hdiag_trc : ∀ φ : (formRegPart tc hsem_tc).domain,
        (formRegPart tc hsem_tc).diag φ = 0 := fun φ ↦ by
      rw [SesquilinearForm.diag_def]
      exact formRegPart_eq_zero_of_isSingularForm hsing φ φ
    have hdiag_infc : ∀ φ : t_inf_c.domain, t_inf_c.diag φ = 0 := fun φ ↦ by
      have hφ_cl : (φ : H) ∈ (formClosure (formRegPart tc hsem_tc)
          (isSemibounded_formRegPart tc hsem_tc)
          (isClosableForm_formRegPart tc hsem_tc)).domain := by
        rw [hcl_tr]; exact φ.2
      obtain ⟨ξ, hξ⟩ := (mem_domain_formClosure_iff (isSemibounded_formRegPart tc hsem_tc)
        (isClosableForm_formRegPart tc hsem_tc) (φ : H)).mp hφ_cl
      have hlim := tendsto_form_formClosure (isSemibounded_formRegPart tc hsem_tc)
        (isClosableForm_formRegPart tc hsem_tc) hξ hξ hφ_cl hφ_cl
      have hseq0 : (fun n ↦ (formRegPart tc hsem_tc).form (ξ n) (ξ n)) = fun _ ↦ 0 :=
        funext fun n ↦ hdiag_trc (ξ n)
      rw [hseq0] at hlim
      have h0 := tendsto_nhds_unique hlim tendsto_const_nhds
      rw [← SesquilinearForm.diag_def] at h0
      have hdiag_aux : ∀ {u v : SesquilinearForm H} (_h : u = v)
          (hu : (φ : H) ∈ u.domain) (hv : (φ : H) ∈ v.domain),
          u.diag ⟨φ.1, hu⟩ = v.diag ⟨φ.1, hv⟩ := by
        rintro u v rfl _ _; rfl
      exact (hdiag_aux hcl_tr hφ_cl φ.2).symm.trans h0
    rw [Submodule.isRelSingular_iff_relRange_le_relIndet_topologicalClosure,
      hB_closed.submodule_topologicalClosure_eq, hB_indet]
    rintro y hy
    obtain ⟨x, hx⟩ := Submodule.mem_relRange.mp hy
    have hB_eq' : symFormRel t_inf_c = relShiftSub A_inf c := hB_eq
    rw [← hB_eq', mem_symFormRel] at hx
    obtain ⟨hx_dom, hpair⟩ := hx
    rw [Submodule.mem_orthogonal]
    intro ψ hψ
    have hp := hpair ⟨ψ, hψ⟩
    rw [eq_zero_of_isNonnegative_of_diag_eq_zero hinf_c_nn hdiag_infc ⟨x, hx_dom⟩ ⟨ψ, hψ⟩] at hp
    exact hp.symm
  · intro hsing
    rw [Submodule.isRelSingular_iff_relRange_le_relIndet_topologicalClosure,
      hB_closed.submodule_topologicalClosure_eq, hB_indet] at hsing
    have hcore := isFormCore_relDom_of_isClosedForm hinf_c_nn.isSemibounded hinf_c_cl
    rw [hB_eq] at hcore
    have hdiag_core : ∀ φ : (t_inf_c.restrict B.relDom).domain,
        (t_inf_c.restrict B.relDom).diag φ = 0 := fun φ ↦ by
      obtain ⟨y, hy⟩ := Submodule.mem_relDom.mp φ.2.2
      have hy_ind : y ∈ t_inf_c.domainᗮ := hsing (Submodule.mem_relRange.mpr ⟨(φ : H), hy⟩)
      have hy_sym : ((φ : H), y) ∈ symFormRel t_inf_c := by
        rw [hB_eq]
        exact hy
      have hmem := (mem_symFormRel.mp hy_sym).2 ⟨(φ : H), φ.2.1⟩
      rw [SesquilinearForm.restrict_diag, SesquilinearForm.diag_def]
      have hsub : (⟨(φ : H), (mem_symFormRel.mp hy_sym).1⟩ : t_inf_c.domain) =
          ⟨φ.1, φ.2.1⟩ := Subtype.ext rfl
      change t_inf_c.form ⟨φ.1, φ.2.1⟩ ⟨φ.1, φ.2.1⟩ = 0
      rw [← hsub, hmem, (Submodule.mem_orthogonal _ _).mp hy_ind (φ : H) φ.2.1]
    have hsem_core := hinf_c_nn.isSemibounded.restrict B.relDom
    have hclos_core := isClosableForm_restrict_of_isClosedForm hinf_c_nn.isSemibounded
      hinf_c_cl B.relDom
    have hcl_core_eq := ((isFormCore_def _ _ _ _).mp hcore).2 hsem_core hclos_core
    have hdiag_infc : ∀ φ : t_inf_c.domain, t_inf_c.diag φ = 0 := fun φ ↦ by
      have hφ_cl : (φ : H) ∈ (formClosure (t_inf_c.restrict B.relDom)
          hsem_core hclos_core).domain := by
        rw [hcl_core_eq]; exact φ.2
      obtain ⟨ξ, hξ⟩ := (mem_domain_formClosure_iff hsem_core hclos_core (φ : H)).mp hφ_cl
      have hlim := tendsto_form_formClosure hsem_core hclos_core hξ hξ hφ_cl hφ_cl
      have hseq0 : (fun n ↦ (t_inf_c.restrict B.relDom).form (ξ n) (ξ n)) = fun _ ↦ 0 :=
        funext fun n ↦ hdiag_core (ξ n)
      rw [hseq0] at hlim
      have h0 := tendsto_nhds_unique hlim tendsto_const_nhds
      rw [← SesquilinearForm.diag_def] at h0
      have hdiag_aux : ∀ {u v : SesquilinearForm H} (_h : u = v)
          (hu : (φ : H) ∈ u.domain) (hv : (φ : H) ∈ v.domain),
          u.diag ⟨φ.1, hu⟩ = v.diag ⟨φ.1, hv⟩ := by
        rintro u v rfl _ _; rfl
      exact (hdiag_aux hcl_core_eq hφ_cl φ.2).symm.trans h0
    have hext := (formExtends_def _ _).mp
      (formExtends_formClosure (formRegPart tc hsem_tc) (isSemibounded_formRegPart tc hsem_tc)
        (isClosableForm_formRegPart tc hsem_tc))
    have hdiag_trc : ∀ φ : (formRegPart tc hsem_tc).domain,
        (formRegPart tc hsem_tc).diag φ = 0 := fun φ ↦ by
      have hφ_inf : (φ : H) ∈ t_inf_c.domain := by
        change (φ : H) ∈ ((formOfRel A_inf hA_inf hcA_inf c le_rfl).shiftSub c).domain
        rw [← hcl_tr]
        exact hext.1 φ.2
      have h1 := (hext.2 φ φ).symm
      have hdiag_aux : ∀ {u v : SesquilinearForm H} (_h : u = v)
          (hu : (φ : H) ∈ u.domain) (hv : (φ : H) ∈ v.domain),
          u.diag ⟨φ.1, hu⟩ = v.diag ⟨φ.1, hv⟩ := by
        rintro u v rfl _ _; rfl
      rw [← hdiag_infc ⟨φ.1, hφ_inf⟩]
      exact h1.trans (hdiag_aux hcl_tr (hext.1 φ.2) hφ_inf)
    have htrc_nn : (formRegPart tc hsem_tc).IsNonnegative :=
      (SesquilinearForm.isNonnegative_def _).mpr
        (hasLowerBound_formRegPart_of_hasLowerBound ((SesquilinearForm.isNonnegative_def tc).mp
          htc_nn))
    have hsum := formRegPart_add_formSingPart tc hsem_tc
    have htc_eq_sing : tc = formSingPart tc hsem_tc := by
      have hdom_eq : tc.domain = (formSingPart tc hsem_tc).domain :=
        (formSingPart_domain tc hsem_tc).symm
      refine SesquilinearForm.eq_of_isSymmetric_of_diag_eq htc_nn.isSymmetric
        (isNonnegative_formSingPart tc hsem_tc).isSymmetric hdom_eq fun φ ↦ ?_
      have hφ_trc : (φ : H) ∈ (formRegPart tc hsem_tc).domain := by
        rw [formRegPart_domain, ← formSingPart_domain tc hsem_tc]; exact φ.2
      have hφ_sum : (φ : H) ∈ (formRegPart tc hsem_tc + formSingPart tc hsem_tc).domain := by
        rw [SesquilinearForm.add_domain]
        exact ⟨hφ_trc, φ.2⟩
      have hsum_diag : (formRegPart tc hsem_tc + formSingPart tc hsem_tc).diag ⟨φ.1, hφ_sum⟩ =
          tc.diag ⟨φ.1, hdom_eq.symm.le φ.2⟩ :=
        diag_eq_of_eq hsum hφ_sum (hdom_eq.symm.le φ.2)
      rw [SesquilinearForm.add_diag, hdiag_trc ⟨φ.1, hφ_trc⟩, zero_add] at hsum_diag
      exact hsum_diag.symm
    change IsSingularForm tc
    rw [htc_eq_sing]
    exact isSingularForm_formSingPart tc hsem_tc

/-- Equivalence with vanishing of the orthogonal operator part `(A_∞ - c)_reg = 0` (no density
hypothesis on `dom t`). -/
theorem isSingularForm_shiftSub_iff_relOpPart_eq_zero [CompleteSpace H]
    {t : SesquilinearForm H} {c : ℝ} (hc : t.HasLowerBound c)
    {A_inf : Submodule ℂ (H × H)} (hA_inf : IsSelfAdjointRel A_inf)
    (hcA_inf : RelHasLowerBound A_inf c)
    (hsem : t.IsSemibounded := (SesquilinearForm.isSemibounded_def t).mpr ⟨c, hc⟩)
    (ht_cl : formClosure (formRegPart t hsem) (isSemibounded_formRegPart t hsem)
        (isClosableForm_formRegPart t hsem) = formOfRel A_inf hA_inf hcA_inf c le_rfl) :
    let hB : IsSelfAdjointRel (relShiftSub A_inf c) :=
      (isSelfAdjointRel_relShiftSub_iff A_inf c).mpr hA_inf
    IsSingularForm (t.shiftSub c) ↔
      ∀ x : (relOpPart (relShiftSub A_inf c) hB).domain,
        relOpPart (relShiftSub A_inf c) hB x = 0 := by
  intro hB
  rw [isSingularForm_shiftSub_iff_isRelSingular_relShiftSub hc hA_inf hcA_inf hsem ht_cl,
    Submodule.isRelSingular_iff_relRange_le_relIndet_topologicalClosure]
  have hB_closed : IsClosed ((relShiftSub A_inf c : Submodule ℂ (H × H)) : Set (H × H)) := by
    rw [(isSelfAdjointRel_def (relShiftSub A_inf c)).mp hB]
    exact (relShiftSub A_inf c).isClosed_adjoint
  rw [hB_closed.submodule_topologicalClosure_eq]
  constructor
  · intro hsing x
    have hmem := relOpPart_mem (relShiftSub A_inf c) hB x
    have hy_ind : (((relOpPart (relShiftSub A_inf c) hB x : ↥(relShiftSub A_inf c).relIndetᗮ) :
        H)) ∈ (relShiftSub A_inf c).relIndet :=
      hsing (Submodule.mem_relRange.mpr ⟨(x : H), hmem⟩)
    have hy_orth : (((relOpPart (relShiftSub A_inf c) hB x :
        ↥(relShiftSub A_inf c).relIndetᗮ) : H)) ∈ (relShiftSub A_inf c).relIndetᗮ :=
      (relOpPart (relShiftSub A_inf c) hB x).2
    exact Subtype.ext (inner_self_eq_zero.mp (hy_orth _ hy_ind))
  · intro hzero y hy
    obtain ⟨x, hx⟩ := Submodule.mem_relRange.mp hy
    have hx_dom : x ∈ (relShiftSub A_inf c).relDom := Submodule.mem_relDom.mpr ⟨y, hx⟩
    have hx_orth : x ∈ (relShiftSub A_inf c).relIndetᗮ := relDom_le_orthogonal_relIndet hB hx_dom
    let x₀ : (relOpPart (relShiftSub A_inf c) hB).domain := ⟨⟨x, hx_orth⟩, hx_dom⟩
    have h1 := relOpPart_mem (relShiftSub A_inf c) hB x₀
    have h0 : ((relOpPart (relShiftSub A_inf c) hB x₀ :
        ↥(relShiftSub A_inf c).relIndetᗮ) : H) = 0 :=
      congrArg Subtype.val (hzero x₀)
    rw [h0] at h1
    have hsub := (relShiftSub A_inf c).sub_mem hx h1
    have heq : ((0 : H), y) = (x - ((x₀ : ↥(relShiftSub A_inf c).relIndetᗮ) : H), y - 0) :=
      Prod.ext (sub_self x).symm (sub_zero y).symm
    exact Submodule.mem_relIndet.mpr (heq ▸ hsub)

/-- Under density `Dense (t.domain : Set H)`, `(A_∞ - c)` has trivial indeterminate part, so
`t - c` is singular iff `ran (A_∞ - c) = {0}` (i.e., `∀ p ∈ A_∞ - c, p.2 = 0`). -/
theorem isSingularForm_shiftSub_iff_snd_eq_zero_of_dense [CompleteSpace H]
    {t : SesquilinearForm H} {c : ℝ} (hc : t.HasLowerBound c)
    (hdense : Dense (t.domain : Set H))
    {A_inf : Submodule ℂ (H × H)} (hA_inf : IsSelfAdjointRel A_inf)
    (hcA_inf : RelHasLowerBound A_inf c)
    (hsem : t.IsSemibounded := (SesquilinearForm.isSemibounded_def t).mpr ⟨c, hc⟩)
    (ht_cl : formClosure (formRegPart t hsem) (isSemibounded_formRegPart t hsem)
        (isClosableForm_formRegPart t hsem) = formOfRel A_inf hA_inf hcA_inf c le_rfl) :
    IsSingularForm (t.shiftSub c) ↔ ∀ p ∈ relShiftSub A_inf c, p.2 = 0 := by
  let t_inf := formOfRel A_inf hA_inf hcA_inf c le_rfl
  have hsem_inf : t_inf.IsSemibounded :=
    (isRepresentingMap_formOfRel A_inf hA_inf hcA_inf c le_rfl).isSemibounded
  have hcl_inf : IsClosedForm t_inf := isClosedForm_formOfRel A_inf hA_inf hcA_inf c le_rfl
  have hext := (formExtends_def _ _).mp
    (formExtends_formClosure (formRegPart t hsem) (isSemibounded_formRegPart t hsem)
      (isClosableForm_formRegPart t hsem))
  have hdom_le : t.domain ≤ t_inf.domain := by
    dsimp only [t_inf]
    rw [← formRegPart_domain t hsem, ← ht_cl]
    exact hext.1
  have hdense_inf : Dense (t_inf.domain : Set H) := hdense.mono hdom_le
  have hbot : (relShiftSub A_inf c).relIndet = ⊥ := by
    rw [relIndet_relShiftSub, ← symFormRel_formOfRel A_inf hA_inf hcA_inf c le_rfl,
      symFormRel_eq_extFormRel_of_isClosedForm hsem_inf hcl_inf,
      (relIndet_and_dom_thm1 t_inf hsem_inf).2.1, eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    have hzero : ∀ y ∈ (t_inf.domain : Set H), ⟪x, y⟫_ℂ = 0 := fun y hy ↦ by
      rw [← inner_conj_symm, (Submodule.mem_orthogonal _ _).mp hx y hy, map_zero]
    have hall : ∀ y : H, ⟪x, y⟫_ℂ = 0 := fun y ↦
      congrFun (Continuous.ext_on hdense_inf (innerSL ℂ x).continuous continuous_const hzero) y
    exact inner_self_eq_zero.mp (hall x)
  have hB : IsSelfAdjointRel (relShiftSub A_inf c) :=
    (isSelfAdjointRel_relShiftSub_iff A_inf c).mpr hA_inf
  have hB_closed : IsClosed ((relShiftSub A_inf c : Submodule ℂ (H × H)) : Set (H × H)) := by
    rw [(isSelfAdjointRel_def (relShiftSub A_inf c)).mp hB]
    exact (relShiftSub A_inf c).isClosed_adjoint
  rw [isSingularForm_shiftSub_iff_isRelSingular_relShiftSub hc hA_inf hcA_inf hsem ht_cl,
    Submodule.isRelSingular_iff_relRange_le_relIndet_topologicalClosure,
    hB_closed.submodule_topologicalClosure_eq, hbot]
  constructor
  · intro h p hp
    exact (Submodule.mem_bot ℂ).mp (h (Submodule.mem_relRange.mpr ⟨p.1, hp⟩))
  · intro h y hy
    obtain ⟨x, hx⟩ := Submodule.mem_relRange.mp hy
    rw [Submodule.mem_bot]
    exact h (x, y) hx

/-! ### Section 7b main theorem (`main.tex:2479-2506`) -/

/-- The monotone convergence theorem for nonincreasing sequences of closed semibounded forms
(`main.tex:2479-2506`), including strong graph / strong resolvent convergence `A_{t_n} → A_∞`,
`clos t_reg = t_∞`, `(a)`, `(b)`, and the Case-1 repaired `(c)` (`t - c` is singular iff
`A_∞ - c` is singular). -/
theorem monotoneDecreasing_theorem [CompleteSpace H]
    (t_n : ℕ → SesquilinearForm H) (c : ℝ)
    (hc_n : ∀ n, (t_n n).HasLowerBound c)
    (hanti : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n n) (t_n m))
    (hcl_n : ∀ n : ℕ, IsClosedForm (t_n n)) :
    let t := limitFormDec t_n c hc_n hanti
    let hsem_t := isSemibounded_limitFormDec t_n c hc_n hanti
    let tr := formRegPart t hsem_t
    let t_cl := formClosure tr (isSemibounded_formRegPart t hsem_t)
      (isClosableForm_formRegPart t hsem_t)
    let A_n : ℕ → Submodule ℂ (H × H) := fun n ↦ symFormRel (t_n n)
    have hsem_n : ∀ n, (t_n n).IsSemibounded :=
      fun n ↦ (SesquilinearForm.isSemibounded_def _).mpr ⟨c, hc_n n⟩
    have hA_n : ∀ n, IsSelfAdjointRel (A_n n) :=
      fun n ↦ (friedrichs_rep_theorem.{u, u} (t_n n) (hsem_n n) (hcl_n n)).1
    have hcA_n : ∀ n, RelHasLowerBound (A_n n) c :=
      fun n ↦ relHasLowerBound_symFormRel (hc_n n)
    ∃ (A_inf : Submodule ℂ (H × H)) (hA_inf : IsSelfAdjointRel A_inf)
      (hcA_inf : RelHasLowerBound A_inf c) (t_inf : SesquilinearForm H),
      t_inf = formOfRel A_inf hA_inf hcA_inf c le_rfl ∧
      symFormRel t_inf = A_inf ∧
      TendstoStrongGraph A_n A_inf ∧
      TendstoStrongResolvent A_n A_inf hA_n hA_inf c hcA_n hcA_inf ∧
      t_cl = t_inf ∧
      (IsClosableForm t ↔ FormExtends t t_inf) ∧
      (IsClosedForm t ↔ t = t_inf) ∧
      (IsSingularForm (t.shiftSub c) ↔ Submodule.IsRelSingular (relShiftSub A_inf c)) := by
  intro t hsem_t tr t_cl A_n hsem_n hA_n hcA_n
  let R_n : ℕ → H →L[ℂ] H :=
    fun n ↦ relResolventSub (A_n n) (hA_n n) (hcA_n n) (by linarith : c - 1 < c)
  have hR_mono : Monotone R_n := fun m n hmn ↦
    (formLe_iff_relResolventSub_le (hsem_n n) (hcl_n n) (hsem_n m) (hcl_n m)
      (hc_n n) (hc_n m)).mp (hanti hmn)
  have hR_bdd : ∀ n, R_n n ≤ (1 : H →L[ℂ] H) := fun n ↦ by
    dsimp only [R_n]
    rw [relResolventSub_c_sub_one]
    exact relResolventAddOne_le_one _ _ _
  have hsa1 : IsSelfAdjoint (1 : H →L[ℂ] H) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun _ _ ↦ rfl
  obtain ⟨L, _, hL_lim, hR_le_L, hL_le_1⟩ :=
    ContinuousLinearMap.exists_sotLimit_of_monotone_bddAbove hsa1 hR_mono hR_bdd
  have hL0 : 0 ≤ L := (zero_le_relResolventSub (A_n 0) (hA_n 0) (hcA_n 0) _).trans (hR_le_L 0)
  let B_L := relOfContraction L
  have hB_sa : IsSelfAdjointRel B_L := isSelfAdjointRel_relOfContraction hL0 hL_le_1
  have hB_nn : RelIsNonneg B_L := relIsNonneg_relOfContraction hL0 hL_le_1
  let A_inf := relShiftAdd B_L c
  have hA_inf : IsSelfAdjointRel A_inf := (isSelfAdjointRel_relShiftAdd_iff B_L c).mpr hB_sa
  have hcA_inf : RelHasLowerBound A_inf c :=
    (relHasLowerBound_relShiftAdd_iff B_L c c).mpr (by simpa using (relIsNonneg_def _).mp hB_nn)
  let t_inf := formOfRel A_inf hA_inf hcA_inf c le_rfl
  have ht_inf_rep := isRepresentingMap_formOfRel A_inf hA_inf hcA_inf c le_rfl
  have ht_inf_sem : t_inf.IsSemibounded := ht_inf_rep.isSemibounded
  have ht_inf_cl : IsClosedForm t_inf := isClosedForm_formOfRel A_inf hA_inf hcA_inf c le_rfl
  have ht_inf_lb : t_inf.HasLowerBound c := hasLowerBound_formOfRel A_inf hA_inf hcA_inf c le_rfl
  have hsym_inf : symFormRel t_inf = A_inf := symFormRel_formOfRel A_inf hA_inf hcA_inf c le_rfl
  have hR_inf_eq : relResolventSub A_inf hA_inf hcA_inf (by linarith : c - 1 < c) = L := by
    rw [relResolventSub_c_sub_one]
    have hcongr : ∀ {X Y : Submodule ℂ (H × H)} (_h : X = Y)
        (hX : IsSelfAdjointRel X) (hnnX : RelIsNonneg X)
        (hY : IsSelfAdjointRel Y) (hnnY : RelIsNonneg Y),
        relResolventAddOne X hX hnnX = relResolventAddOne Y hY hnnY := by
      rintro X Y rfl _ _ _ _; rfl
    rw [hcongr (relShiftSub_relShiftAdd B_L c) _ _ hB_sa hB_nn,
      relResolventAddOne_relOfContraction hL0 hL_le_1]
  have ht_inf_le_tn : ∀ n, FormLe t_inf (t_n n) := fun n ↦
    (formLe_iff_relResolventSub_le ht_inf_sem ht_inf_cl (hsem_n n) (hcl_n n)
      ht_inf_lb (hc_n n)).mpr (by
        have hcongr_R : ∀ {X Y : Submodule ℂ (H × H)} (_h : X = Y)
            (hX : IsSelfAdjointRel X) (hcX : RelHasLowerBound X c)
            (hY : IsSelfAdjointRel Y) (hcY : RelHasLowerBound Y c),
            relResolventSub X hX hcX (by linarith : c - 1 < c) =
              relResolventSub Y hY hcY (by linarith : c - 1 < c) := by
          rintro X Y rfl _ _ _ _; rfl
        rw [hcongr_R hsym_inf _ _ hA_inf hcA_inf, hR_inf_eq]
        exact hR_le_L n)
  have ht_inf_le_t : FormLe t_inf t := le_limitFormDec_of_forall_formLe ht_inf_le_tn
  have ht_inf_le_tr : FormLe t_inf tr :=
    formLe_formRegPart_of_isClosableForm ht_inf_sem ht_inf_cl.isClosableForm hsem_t ht_inf_le_t
  have hsem_tr := isSemibounded_formRegPart t hsem_t
  have hclos_tr := isClosableForm_formRegPart t hsem_t
  have hsem_tcl := isSemibounded_formClosure tr hsem_tr hclos_tr
  have hcl_tcl := isClosedForm_formClosure tr hsem_tr hclos_tr
  have hlb_tcl : t_cl.HasLowerBound c :=
    (hasLowerBound_formClosure_iff hsem_tr hclos_tr c).mpr
      (hasLowerBound_formRegPart_of_hasLowerBound (hasLowerBound_limitFormDec t_n c hc_n hanti))
  have ht_inf_le_tcl : FormLe t_inf t_cl := by
    have hcl_inf_eq : formClosure t_inf ht_inf_sem ht_inf_cl.isClosableForm = t_inf :=
      (eq_formClosure_self_of_isClosedForm ht_inf_sem ht_inf_cl).symm
    rw [← hcl_inf_eq]
    exact formLe_formClosure ht_inf_sem ht_inf_cl.isClosableForm hsem_tr hclos_tr ht_inf_le_tr
  have htcl_le_tn : ∀ n, FormLe t_cl (t_n n) := fun n ↦ by
    have htr_le_tn : FormLe tr (t_n n) :=
      formLe_trans (formLe_formRegPart_self t hsem_t) (limitFormDec_formLe t_n c hc_n hanti n)
    have hcl_n_eq : formClosure (t_n n) (hsem_n n) (hcl_n n).isClosableForm = t_n n :=
      (eq_formClosure_self_of_isClosedForm (hsem_n n) (hcl_n n)).symm
    rw [← hcl_n_eq]
    exact formLe_formClosure hsem_tr hclos_tr (hsem_n n) (hcl_n n).isClosableForm htr_le_tn
  let R_cl := relResolventSub (symFormRel t_cl)
    (friedrichs_rep_theorem.{u, u} t_cl hsem_tcl hcl_tcl).1
    (relHasLowerBound_symFormRel hlb_tcl) (by linarith : c - 1 < c)
  have hRn_le_Rcl : ∀ n, R_n n ≤ R_cl := fun n ↦
    (formLe_iff_relResolventSub_le hsem_tcl hcl_tcl (hsem_n n) (hcl_n n) hlb_tcl (hc_n n)).mp
      (htcl_le_tn n)
  have hRcl_le_L : R_cl ≤ L := by
    have h := (formLe_iff_relResolventSub_le ht_inf_sem ht_inf_cl hsem_tcl hcl_tcl
      ht_inf_lb hlb_tcl).mp ht_inf_le_tcl
    have hcongr_R : ∀ {X Y : Submodule ℂ (H × H)} (_h : X = Y)
        (hX : IsSelfAdjointRel X) (hcX : RelHasLowerBound X c)
        (hY : IsSelfAdjointRel Y) (hcY : RelHasLowerBound Y c),
        relResolventSub X hX hcX (by linarith : c - 1 < c) =
          relResolventSub Y hY hcY (by linarith : c - 1 < c) := by
      rintro X Y rfl _ _ _ _; rfl
    rwa [hcongr_R hsym_inf _ _ hA_inf hcA_inf, hR_inf_eq] at h
  have hL_le_Rcl : L ≤ R_cl :=
    ContinuousLinearMap.le_of_tendsto_pointwise (Filter.Eventually.of_forall hRn_le_Rcl) hL_lim
      fun _ ↦ tendsto_const_nhds
  have hRcl_eq_L : R_cl = L := le_antisymm hRcl_le_L hL_le_Rcl
  have htcl_le_inf : FormLe t_cl t_inf :=
    (formLe_iff_relResolventSub_le hsem_tcl hcl_tcl ht_inf_sem ht_inf_cl hlb_tcl ht_inf_lb).mpr
      (by
        have hcongr_R : ∀ {X Y : Submodule ℂ (H × H)} (_h : X = Y)
            (hX : IsSelfAdjointRel X) (hcX : RelHasLowerBound X c)
            (hY : IsSelfAdjointRel Y) (hcY : RelHasLowerBound Y c),
            relResolventSub X hX hcX (by linarith : c - 1 < c) =
              relResolventSub Y hY hcY (by linarith : c - 1 < c) := by
          rintro X Y rfl _ _ _ _; rfl
        rw [hcongr_R hsym_inf _ _ hA_inf hcA_inf, hR_inf_eq]
        exact hRcl_eq_L.symm.le)
  have htcl_eq_inf : t_cl = t_inf :=
    formLe_antisymm_of_isSymmetric hsem_tcl.isSymmetric ht_inf_sem.isSymmetric
      htcl_le_inf ht_inf_le_tcl
  have hconv : TendstoStrongGraph A_n A_inf ∧
      TendstoStrongResolvent A_n A_inf hA_n hA_inf c hcA_n hcA_inf :=
    tendstoStrongResolvent_of_tendsto_pointwise_sub_one hA_n hA_inf hcA_n hcA_inf fun x ↦ by
      rw [hR_inf_eq]
      exact hL_lim x
  have hpartA : IsClosableForm t ↔ FormExtends t t_inf := by
    constructor
    · intro hclos
      have htr_eq : tr = t := formRegPart_eq_self_of_isClosableForm hsem_t hclos
      have htcl_eq : t_cl = formClosure t hsem_t hclos := by
        have hcongr : ∀ {u₁ u₂ : SesquilinearForm H} (_hu : u₁ = u₂)
            {hs₁ : u₁.IsSemibounded} {hc₁ : IsClosableForm u₁}
            {hs₂ : u₂.IsSemibounded} {hc₂ : IsClosableForm u₂},
            formClosure u₁ hs₁ hc₁ = formClosure u₂ hs₂ hc₂ := by
          rintro u₁ u₂ rfl _ _ _ _; rfl
        exact hcongr htr_eq
      rw [← htcl_eq_inf, htcl_eq]
      exact formExtends_formClosure t hsem_t hclos
    · intro hext
      exact isClosableForm_of_extends_isClosedForm hext ht_inf_sem ht_inf_cl
  have hpartB : IsClosedForm t ↔ t = t_inf := by
    constructor
    · intro hcl
      have htr_eq : tr = t := formRegPart_eq_self_of_isClosableForm hsem_t hcl.isClosableForm
      have htcl_eq : t = formClosure t hsem_t hcl.isClosableForm :=
        eq_formClosure_self_of_isClosedForm hsem_t hcl
      have hcongr : ∀ {u₁ u₂ : SesquilinearForm H} (_hu : u₁ = u₂)
          {hs₁ : u₁.IsSemibounded} {hc₁ : IsClosableForm u₁}
          {hs₂ : u₂.IsSemibounded} {hc₂ : IsClosableForm u₂},
          formClosure u₁ hs₁ hc₁ = formClosure u₂ hs₂ hc₂ := by
        rintro u₁ u₂ rfl _ _ _ _; rfl
      calc t = formClosure t hsem_t hcl.isClosableForm := htcl_eq
        _ = t_cl := (hcongr htr_eq).symm
        _ = t_inf := htcl_eq_inf
    · intro ht_eq
      rw [ht_eq]
      exact ht_inf_cl
  have hpartC : IsSingularForm (t.shiftSub c) ↔ Submodule.IsRelSingular (relShiftSub A_inf c) :=
    isSingularForm_shiftSub_iff_isRelSingular_relShiftSub
      (hasLowerBound_limitFormDec t_n c hc_n hanti) hA_inf hcA_inf hsem_t htcl_eq_inf
  exact ⟨A_inf, hA_inf, hcA_inf, t_inf, rfl, hsym_inf, hconv.1, hconv.2, htcl_eq_inf,
    hpartA, hpartB, hpartC⟩

/-- Special case `c = 0` of `monotoneDecreasing_theorem`: for a nonincreasing sequence of closed
nonnegative forms `0 ≤ t_n ≤ t_m`, part `(c)` holds verbatim without shift: `t` is singular iff
`A_∞` is singular. -/
theorem monotoneDecreasing_theorem_zero [CompleteSpace H]
    (t_n : ℕ → SesquilinearForm H)
    (hc_n : ∀ n, (t_n n).IsNonnegative)
    (hanti : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n n) (t_n m))
    (hcl_n : ∀ n : ℕ, IsClosedForm (t_n n)) :
    let t := limitFormDec t_n 0 (fun n ↦ (SesquilinearForm.isNonnegative_def _).mp (hc_n n)) hanti
    let hsem_t := isSemibounded_limitFormDec t_n 0 _ hanti
    let t_cl := formClosure (formRegPart t hsem_t) (isSemibounded_formRegPart t hsem_t)
      (isClosableForm_formRegPart t hsem_t)
    let A_n : ℕ → Submodule ℂ (H × H) := fun n ↦ symFormRel (t_n n)
    have hsem_n : ∀ n, (t_n n).IsSemibounded := fun n ↦ (hc_n n).isSemibounded
    have hA_n : ∀ n, IsSelfAdjointRel (A_n n) :=
      fun n ↦ (friedrichs_rep_theorem.{u, u} (t_n n) (hsem_n n) (hcl_n n)).1
    have hcA_n : ∀ n, RelHasLowerBound (A_n n) 0 :=
      fun n ↦ relHasLowerBound_symFormRel ((SesquilinearForm.isNonnegative_def _).mp (hc_n n))
    ∃ (A_inf : Submodule ℂ (H × H)) (hA_inf : IsSelfAdjointRel A_inf)
      (hcA_inf : RelHasLowerBound A_inf 0) (t_inf : SesquilinearForm H),
      t_inf = formOfRel A_inf hA_inf hcA_inf 0 le_rfl ∧
      symFormRel t_inf = A_inf ∧
      TendstoStrongGraph A_n A_inf ∧
      TendstoStrongResolvent A_n A_inf hA_n hA_inf 0 hcA_n hcA_inf ∧
      t_cl = t_inf ∧
      (IsClosableForm t ↔ FormExtends t t_inf) ∧
      (IsClosedForm t ↔ t = t_inf) ∧
      (IsSingularForm t ↔ Submodule.IsRelSingular A_inf) := by
  obtain ⟨A_inf, hA_inf, hcA_inf, t_inf, ht_eq, hsym_eq, hsg, hsr, hcl_eq, hA, hB, hC⟩ :=
    monotoneDecreasing_theorem t_n 0
      (fun n ↦ (SesquilinearForm.isNonnegative_def _).mp (hc_n n)) hanti hcl_n
  rw [SesquilinearForm.shiftSub_zero, relShiftSub_zero] at hC
  exact ⟨A_inf, hA_inf, hcA_inf, t_inf, ht_eq, hsym_eq, hsg, hsr, hcl_eq, hA, hB, hC⟩

/-! ### Genuine counterexample to literal `(c)` (`main.tex:2504`) -/

private def scaledZeroForm (a : ℝ) : SesquilinearForm ℂ where
  domain := ⊤
  form :=
    { toFun := fun φ ↦
        { toFun := fun ψ ↦ (a : ℂ) * ⟪(ψ : ℂ), (φ : ℂ)⟫_ℂ
          map_add' := fun ψ₁ ψ₂ ↦ by simp only [Submodule.coe_add, inner_add_left, mul_add]
          map_smul' := fun r ψ ↦ by
            rw [SetLike.val_smul, inner_smul_left, smul_eq_mul]
            ring }
      map_add' := fun φ₁ φ₂ ↦ by
        ext ψ
        simp only [Submodule.coe_add, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          inner_add_right, mul_add]
      map_smul' := fun r φ ↦ by
        ext ψ
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        rw [SetLike.val_smul, inner_smul_right]
        ring }

private lemma mem_scaledZeroForm_domain (a : ℝ) (x : ℂ) :
    x ∈ (scaledZeroForm a).domain := by
  unfold scaledZeroForm
  trivial

private lemma scaledZeroForm_diag (a : ℝ) (φ : (scaledZeroForm a).domain) :
    (scaledZeroForm a).diag φ = ((a * ‖(φ : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  change (a : ℂ) * ⟪(φ : ℂ), (φ : ℂ)⟫_ℂ = _
  rw [inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

private lemma isClosedForm_scaledZeroForm {a : ℝ} (ha : 0 ≤ a) :
    IsClosedForm (scaledZeroForm a) := by
  let B : ℂ →L[ℂ] ℂ := ((Real.sqrt a : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)
  let Q : ℂ →ₗ.[ℂ] ℂ :=
    { domain := ⊤
      toFun := B.toLinearMap.comp (Submodule.subtype ⊤) }
  have hQ_rep : IsRepresentingMap (scaledZeroForm a) 0 Q := by
    rw [isRepresentingMap_def]
    refine ⟨by unfold scaledZeroForm; rfl, fun φ ψ ↦ ?_⟩
    rw [Complex.ofReal_zero, zero_mul, sub_zero]
    change (a : ℂ) * ⟪(ψ : ℂ), (φ : ℂ)⟫_ℂ = ⟪B (ψ : ℂ), B (φ : ℂ)⟫_ℂ
    simp only [B, smul_apply, one_apply_eq_self, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt ha]
  have hQ_cl : Q.IsClosed := by
    have hgr : (Q.graph : Set (ℂ × ℂ)) = {p : ℂ × ℂ | B p.1 = p.2} := by
      ext ⟨x, y⟩
      simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨z, hz1, hz2⟩
        rw [← hz1, ← hz2]
        rfl
      · intro hy
        exact ⟨⟨x, trivial⟩, rfl, hy⟩
    rw [LinearPMap.IsClosed, hgr]
    exact isClosed_eq (B.continuous.comp continuous_fst) continuous_snd
  exact (isClosedForm_iff_isClosed hQ_rep).mpr hQ_cl

/-- Counterexample to the literal statement `(c)` at `main.tex:2504` (`t` singular iff `A_∞ - c`
singular) under `\eqref{grijpaa}` (`main.tex:2443`): on `H = ℂ` with `c = -1` and
`t_n[φ, ψ] = (n + 1)⁻¹ ⟪ψ, φ⟫_ℂ`, every `t_n` is closed with `-1 < m(t_n)`, `t_n ↘ t = 0` is
singular, yet `A_∞ = graph 0` satisfies `A_∞ - (-1) = graph 1`, which is not singular. -/
theorem not_monotoneDecreasing_partC_literal :
    ∃ (t_n : ℕ → SesquilinearForm ℂ) (c : ℝ)
      (hc_n : ∀ n, (t_n n).HasLowerBound c)
      (hanti : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n n) (t_n m)),
      (∀ n, IsClosedForm (t_n n) ∧ c < (t_n n).lowerBound) ∧
      let t := limitFormDec t_n c hc_n hanti
      IsSingularForm t ∧
      ∀ A_inf : Submodule ℂ (ℂ × ℂ), IsSelfAdjointRel A_inf →
        RelHasLowerBound A_inf c →
        TendstoStrongGraph (fun n ↦ symFormRel (t_n n)) A_inf →
        ¬ Submodule.IsRelSingular (relShiftSub A_inf c) := by
  let t_n : ℕ → SesquilinearForm ℂ := fun n ↦ scaledZeroForm (((n + 1 : ℕ) : ℝ)⁻¹)
  let c : ℝ := -1
  have hpos_n : ∀ n : ℕ, 0 ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := fun n ↦ by positivity
  have hc_n : ∀ n, (t_n n).HasLowerBound c := fun n ↦ by
    rw [SesquilinearForm.hasLowerBound_def]
    intro φ
    rw [scaledZeroForm_diag, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, ?_⟩
    have h0 : 0 ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ‖(φ : ℂ)‖ ^ 2 := mul_nonneg (hpos_n n) (sq_nonneg _)
    nlinarith [sq_nonneg ‖(φ : ℂ)‖]
  have hanti : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n n) (t_n m) := fun {m n} hmn ↦ by
    rw [formLe_def]
    refine ⟨fun x _ ↦ mem_scaledZeroForm_domain _ x, fun φ ↦ ?_⟩
    rw [scaledZeroForm_diag, scaledZeroForm_diag, Complex.ofReal_im, Complex.ofReal_im,
      Complex.ofReal_re, Complex.ofReal_re]
    refine ⟨rfl, rfl, mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)⟩
    have h1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have h2 : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hmn
    exact inv_anti₀ h1 h2
  have hcl_lb : ∀ n : ℕ, IsClosedForm (t_n n) ∧ c < (t_n n).lowerBound := fun n ↦ by
    refine ⟨isClosedForm_scaledZeroForm (hpos_n n), ?_⟩
    have hne : (t_n n).domain ≠ ⊥ := by
      intro hbot
      have h1 : (1 : ℂ) ∈ (⊥ : Submodule ℂ ℂ) := hbot ▸ mem_scaledZeroForm_domain _ 1
      rw [Submodule.mem_bot] at h1
      exact one_ne_zero h1
    have h0 : (t_n n).HasLowerBound 0 := by
      rw [SesquilinearForm.hasLowerBound_def]
      intro φ
      rw [scaledZeroForm_diag, Complex.ofReal_im, Complex.ofReal_re, zero_mul]
      exact ⟨rfl, mul_nonneg (hpos_n n) (sq_nonneg _)⟩
    have hle0 := SesquilinearForm.le_lowerBound_of_hasLowerBound h0 hne
    linarith
  refine ⟨t_n, c, hc_n, hanti, hcl_lb, ?_⟩
  dsimp only
  let t := limitFormDec t_n c hc_n hanti
  have ht_dom : t.domain = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact (mem_domain_limitFormDec_iff t_n c hc_n hanti x).mpr
      ⟨0, mem_scaledZeroForm_domain _ x⟩
  have ht_diag0 : ∀ φ : t.domain, t.diag φ = 0 := fun φ ↦ by
    have htail := (tendsto_diag_limitFormDec_tail t_n c hc_n hanti φ (N := 0)
      (mem_scaledZeroForm_domain _ φ.1)).2.2
    have h0 : Tendsto (fun k : ℕ ↦ (t_n (0 + k)).diag
        ⟨φ.1, mem_scaledZeroForm_domain _ φ.1⟩) atTop (𝓝 0) := by
      have hseq : (fun k : ℕ ↦ (t_n (0 + k)).diag ⟨φ.1, mem_scaledZeroForm_domain _ φ.1⟩) =
          fun k : ℕ ↦ ((((k + 1 : ℕ) : ℝ)⁻¹ * ‖(φ : ℂ)‖ ^ 2 : ℝ) : ℂ) := funext fun k ↦ by
        change (scaledZeroForm (((0 + k + 1 : ℕ) : ℝ)⁻¹)).diag
          ⟨φ.1, mem_scaledZeroForm_domain _ φ.1⟩ = _
        rw [zero_add, scaledZeroForm_diag]
      rw [hseq]
      have hreal : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹ * ‖(φ : ℂ)‖ ^ 2) atTop (𝓝 0) := by
        have hinv : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
        simpa only [zero_mul] using hinv.mul tendsto_const_nhds
      have hc_lim : Tendsto (fun k : ℕ ↦ ((((k + 1 : ℕ) : ℝ)⁻¹ * ‖(φ : ℂ)‖ ^ 2 : ℝ) : ℂ))
          atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
      rwa [Complex.ofReal_zero] at hc_lim
    exact tendsto_nhds_unique htail h0
  have ht_nn : t.IsNonnegative := by
    rw [SesquilinearForm.isNonnegative_iff]
    intro φ
    rw [ht_diag0 φ, Complex.zero_im, Complex.zero_re]
    exact ⟨rfl, le_rfl⟩
  have ht_sing : IsSingularForm t := (isSingularForm_def t).mpr
    ⟨ht_nn, fun φ ↦ ⟨fun _ ↦ φ, tendsto_const_nhds, by simp [ht_diag0 φ]⟩⟩
  refine ⟨ht_sing, fun A_inf hA_inf hcA_inf hsg ↦ ?_⟩
  obtain ⟨A₀, hA₀, hcA₀, t₀, _, hsym₀, hsg₀, _, hcl₀, _, _, _⟩ :=
    monotoneDecreasing_theorem t_n c hc_n hanti (fun n ↦ (hcl_lb n).1)
  have hA_eq : A_inf = A₀ :=
    eq_of_tendstoStrongGraph (fun n ↦ (friedrichs_rep_theorem.{0, 0} _
      ((SesquilinearForm.isSemibounded_def _).mpr ⟨c, hc_n n⟩) (hcl_lb n).1).1)
      hA_inf hA₀ (fun n ↦ relHasLowerBound_symFormRel (hc_n n)) hcA_inf hcA₀ hsg hsg₀
  have hsem_t := isSemibounded_limitFormDec t_n c hc_n hanti
  have hcl_t : IsClosedForm t := by
    rw [isClosedForm_def]
    intro φ x _
    refine ⟨by rw [ht_dom]; trivial, ?_⟩
    have hdiag_n : ∀ n, t.diag (φ n - ⟨x, by rw [ht_dom]; trivial⟩) = 0 := fun n ↦ ht_diag0 _
    simp [hdiag_n]
  have htr_eq : formRegPart t hsem_t = t := formRegPart_eq_self_of_isClosableForm hsem_t
    hcl_t.isClosableForm
  have ht_cl_eq : formClosure (formRegPart t hsem_t) (isSemibounded_formRegPart t hsem_t)
      (isClosableForm_formRegPart t hsem_t) = t := by
    have hcongr : ∀ {u₁ u₂ : SesquilinearForm ℂ} (_hu : u₁ = u₂)
        {hs₁ : u₁.IsSemibounded} {hc₁ : IsClosableForm u₁}
        {hs₂ : u₂.IsSemibounded} {hc₂ : IsClosableForm u₂},
        formClosure u₁ hs₁ hc₁ = formClosure u₂ hs₂ hc₂ := by
      rintro u₁ u₂ rfl _ _ _ _; rfl
    rw [hcongr htr_eq]
    exact (eq_formClosure_self_of_isClosedForm hsem_t hcl_t).symm
  have ht₀_t : t₀ = t := hcl₀.symm.trans ht_cl_eq
  have hA_sym : A_inf = symFormRel t := by
    rw [hA_eq, ← hsym₀, ht₀_t]
  have hmem_10 : ((1 : ℂ), (0 : ℂ)) ∈ A_inf := by
    rw [hA_sym, mem_symFormRel]
    refine ⟨by rw [ht_dom]; trivial, fun ψ ↦ ?_⟩
    rw [eq_zero_of_isNonnegative_of_diag_eq_zero ht_nn ht_diag0 ⟨1, _⟩ ψ, inner_zero_right]
  have hmem_11 : ((1 : ℂ), (1 : ℂ)) ∈ relShiftSub A_inf c := by
    rw [mem_relShiftSub]
    convert hmem_10 using 2
    dsimp only [c]
    simp
  have hB_sa : IsSelfAdjointRel (relShiftSub A_inf c) :=
    (isSelfAdjointRel_relShiftSub_iff A_inf c).mpr hA_inf
  have hB_closed : IsClosed ((relShiftSub A_inf c : Submodule ℂ (ℂ × ℂ)) : Set (ℂ × ℂ)) := by
    rw [(isSelfAdjointRel_def (relShiftSub A_inf c)).mp hB_sa]
    exact (relShiftSub A_inf c).isClosed_adjoint
  intro hsing_B
  rw [Submodule.isRelSingular_iff_relRange_le_relIndet_topologicalClosure,
    hB_closed.submodule_topologicalClosure_eq] at hsing_B
  have h01 : ((0 : ℂ), (1 : ℂ)) ∈ relShiftSub A_inf c :=
    Submodule.mem_relIndet.mp (hsing_B (Submodule.mem_relRange.mpr ⟨(1 : ℂ), hmem_11⟩))
  rw [mem_relShiftSub, smul_zero, add_zero, hA_sym, mem_symFormRel] at h01
  obtain ⟨_, hpair⟩ := h01
  have h1 := hpair ⟨(1 : ℂ), by rw [ht_dom]; trivial⟩
  rw [eq_zero_of_isNonnegative_of_diag_eq_zero ht_nn ht_diag0 ⟨0, _⟩ ⟨1, _⟩] at h1
  simp at h1

end MonotoneDecreasing

end Papers.arxiv_2401_00584
