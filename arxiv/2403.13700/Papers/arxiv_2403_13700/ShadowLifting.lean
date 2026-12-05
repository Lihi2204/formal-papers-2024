module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reynald Affeldt, Alessandro Bruni,
   Ekaterina Komendantskaya, Natalia Ślusarz, Kathrin Stark, "Taming Differentiable Logics with
   Coq Formalisation", arXiv:2403.13700, https://arxiv.org/abs/2403.13700. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2403_13700.DL2
public import Papers.arxiv_2403_13700.Fuzzy
public import Papers.arxiv_2403_13700.STL
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Differentiability: Partial Derivatives, L'Hôpital's Rule, and Shadow-Lifting

This module formalizes Section 5 of Affeldt, Bruni, Komendantskaya, Ślusarz, and Stark,
*"Taming Differentiable Logics with Coq Formalisation"* (`arXiv:2403.13700`), completing all
remaining positive and negative shadow-lifting entries of Table 2 together with L'Hôpital's rule
and Varnai et al.'s impossibility trade-off.

## Main definitions

- `errVec`, `constVec`, `partialDeriv`: Coordinate basis vector (`err_vec`), constant vector
  (`const_mx`), and partial derivative (`partial`, Section 5.1).
- `ShadowLifting`, `ShadowLiftingOn`: Shadow-lifting property on `p > 0` (Section 5.1 Coq
  definition) and on arbitrary nonzero domain values `p ∈ D \ {0}` (Definition 3).
- `dl2AndVec`, `productAndVec`, `godelAndVec`, `lukasiewiczAndVec`, `yagerAndVec`,
  `stlAndLt0Vec`, `stlAndGt0Vec`, `stlAndVec`: Vector-indexed conjunction semantics.

## Main results

- **L'Hôpital's rule (Section 5.3)**:
  - `lhopital_right`, `lhopital_left`: Exact Coq statements (`lhopital_right`, `main.tex:1375`).
  - `lhopital_right_punctured`, `lhopital_left_punctured`: Sharper repaired prose statements
    assuming differentiability on `U \ {a}` plus continuity at `a`.
  - `lhopital_prose_counterexample`: Concrete counterexample showing that the prose theorem
    (`main.tex:1357-1363`) requires continuity at `a`.
- **Shadow-lifting for DL2 and Product (Section 5.2)**:
  - `shadowlifting_dl2_and_eq` (`= 1`, `shadowlifting_dl2_andE`) and `shadowlifting_dl2`.
  - `shadowlifting_product_and_eq` (`= p ^ M`, `shadowlifting_product_andE`) and
    `shadowlifting_product`.
- **Failure of shadow-lifting for Gödel, Łukasiewicz, and Yager (Table 2)**:
  - `godel_not_shadowlifting`, `lukasiewicz_not_shadowlifting`, `yager_not_shadowlifting` for
    every arity `M + 2 ≥ 2`.
- **Shadow-lifting for STL (Section 5.4)**:
  - `shadowlifting_stl_and_lt0_cvg_at_left` (`shadowlifting_stl_and_lt0_cvg_at_left`),
    `shadowlifting_stl_and_lt0_cvg_at_right`, and `shadowlifting_stl_and_lt0` (`= (M + 1)⁻¹`)
    for all `p ≠ 0`.
  - `shadowlifting_stl_and_gt0_cvg_at_left`, `shadowlifting_stl_and_gt0_cvg_at_right`, and
    `shadowlifting_stl_and_gt0` (`= (M + 1)⁻¹`) for all `p ≠ 0`.
  - `shadowlifting_stl_and_eq` and `shadowlifting_stl` / `shadowlifting_stl_on_univ` for the full
    piecewise `stlAndVec` at all `p ≠ 0`.
- **Varnai et al.'s trade-off (`main.tex:882-883`)**:
  - `no_fderiv_idempotent_assoc_shadowLifting`: No binary conjunction can simultaneously be
    idempotent, associative, Fréchet differentiable at `(p, p)`, and have positive partial
    derivatives.
-/

public section

namespace Papers.arxiv_2403_13700

open Filter Topology

/-! ### 1. Error Vectors, Partial Derivatives, and Shadow-Lifting (Section 5.1) -/

/-- Standard basis vector with `1` at coordinate `i` and `0` elsewhere (`err_vec`, Section 5.1). -/
def errVec {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) → ℝ :=
  Pi.single i 1

/-- Constant vector with every coordinate equal to `p` (`const_mx`, Section 5.1). -/
def constVec {n : ℕ} (p : ℝ) : Fin (n + 1) → ℝ :=
  fun _ ↦ p

/-- Partial derivative of `f : ℝ^{n+1} → ℝ` at `a` along coordinate `i` (`partial`,
Section 5.1). -/
noncomputable def partialDeriv {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ)
    (a : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  deriv (fun h : ℝ ↦ f (a + h • errVec i)) 0

/-- Shadow-lifting property for `p > 0` (`shadow_lifting`, Section 5.1 `main.tex:1314`). -/
def ShadowLifting {M : ℕ} (f : (Fin (M + 1) → ℝ) → ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → ∀ i : Fin (M + 1), 0 < partialDeriv f (constVec p) i

/-- Domain-aware shadow-lifting property for all nonzero `p ∈ D` (Definition 3,
`main.tex:791-803`). -/
def ShadowLiftingOn {M : ℕ} (D : Set ℝ) (f : (Fin (M + 1) → ℝ) → ℝ) : Prop :=
  ∀ p ∈ D, p ≠ 0 → ∀ i : Fin (M + 1), 0 < partialDeriv f (constVec p) i

/-- Characterization of `ShadowLifting`. -/
theorem shadowLifting_iff {M : ℕ} {f : (Fin (M + 1) → ℝ) → ℝ} :
    ShadowLifting f ↔ ∀ p : ℝ, 0 < p → ∀ i : Fin (M + 1), 0 < partialDeriv f (constVec p) i :=
  Iff.rfl

/-- Characterization of `ShadowLiftingOn`. -/
theorem shadowLiftingOn_iff {M : ℕ} {D : Set ℝ} {f : (Fin (M + 1) → ℝ) → ℝ} :
    ShadowLiftingOn D f ↔
      ∀ p ∈ D, p ≠ 0 → ∀ i : Fin (M + 1), 0 < partialDeriv f (constVec p) i :=
  Iff.rfl

/-- `HasDerivAt` along coordinate `i` is equivalent to convergence of the deleted-neighborhood
difference quotient (`main.tex:1298-1304`). -/
theorem hasDerivAt_partial_iff_tendsto {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    {a : Fin (n + 1) → ℝ} {i : Fin (n + 1)} {L : ℝ} :
    HasDerivAt (fun h : ℝ ↦ f (a + h • errVec i)) L 0 ↔
      Tendsto (fun h : ℝ ↦ h⁻¹ * (f (a + h • errVec i) - f a)) (𝓝[≠] 0) (𝓝 L) := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul]

/-- A `HasDerivAt` certificate determines `partialDeriv`. -/
theorem partialDeriv_eq_of_hasDerivAt {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    {a : Fin (n + 1) → ℝ} {i : Fin (n + 1)} {L : ℝ}
    (h : HasDerivAt (fun h : ℝ ↦ f (a + h • errVec i)) L 0) :
    partialDeriv f a i = L :=
  h.deriv

/-- Strict positivity of `partialDeriv` is equivalent to genuine differentiability with a strictly
positive partial derivative (ruling out totalized-`deriv` junk values). -/
theorem partialDeriv_pos_iff_exists_hasDerivAt {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    {a : Fin (n + 1) → ℝ} {i : Fin (n + 1)} :
    0 < partialDeriv f a i ↔
      ∃ L > 0, HasDerivAt (fun h : ℝ ↦ f (a + h • errVec i)) L 0 := by
  constructor
  · intro hpos
    have hdiff : DifferentiableAt ℝ (fun h : ℝ ↦ f (a + h • errVec i)) 0 :=
      differentiableAt_of_deriv_ne_zero hpos.ne'
    exact ⟨partialDeriv f a i, hpos, hdiff.hasDerivAt⟩
  · rintro ⟨L, hL, h⟩
    rw [partialDeriv_eq_of_hasDerivAt h]
    exact hL

private theorem tendsto_nhdsNE_zero_of_lt_gt {g : ℝ → ℝ} {L : ℝ}
    (hleft : Tendsto g (𝓝[<] 0) (𝓝 L)) (hright : Tendsto g (𝓝[>] 0) (𝓝 L)) :
    Tendsto g (𝓝[≠] 0) (𝓝 L) := by
  have hunion : (𝓝[≠] (0 : ℝ)) = 𝓝[<] 0 ⊔ 𝓝[>] 0 := by
    rw [← nhdsWithin_union, Set.Iio_union_Ioi]
  rw [hunion]
  exact hleft.sup hright

/-- Permutation identity reducing coordinate perturbation at arbitrary `i` to the head position
`(p + h) :: replicate M p` (Section 5.4 WLOG step). -/
theorem ofFn_constVec_add_smul_errVec_perm {M : ℕ} (p h : ℝ) (i : Fin (M + 1)) :
    (List.ofFn (constVec p + h • errVec i)).Perm ((p + h) :: List.replicate M p) := by
  have hperm := Equiv.Perm.ofFn_comp_perm (Equiv.swap i 0) (constVec p + h • errVec i)
  refine hperm.symm.trans ?_
  rw [List.ofFn_succ]
  have h0 : ((constVec p + h • errVec i) ∘ Equiv.swap i 0) 0 = p + h := by
    simp [constVec, errVec, Equiv.swap_apply_right]
  have htail : (fun j : Fin M ↦ ((constVec p + h • errVec i) ∘ Equiv.swap i 0) j.succ) =
      fun _ ↦ p := by
    funext j
    have hne : Equiv.swap i 0 j.succ ≠ i := by
      intro heq
      have h0j : (0 : Fin (M + 1)) = j.succ := by
        apply (Equiv.swap i 0).injective
        rw [Equiv.swap_apply_right, heq]
      exact Fin.succ_ne_zero j h0j.symm
    simp [constVec, errVec, Pi.single_eq_of_ne hne]
  rw [h0, htail, List.ofFn_const]

/-! ### 2. L'Hôpital's Rule (Section 5.3) -/

/-- Right-sided L'Hôpital's rule matching the exact Coq statement (`lhopital_right`,
Section 5.3 `main.tex:1375-1382`). -/
theorem lhopital_right {f df g dg : ℝ → ℝ} {a l : ℝ} {U : Set ℝ}
    (hU : U ∈ 𝓝 a)
    (hfdf : ∀ x ∈ U, HasDerivAt f (df x) x)
    (hgdg : ∀ x ∈ U, HasDerivAt g (dg x) x)
    (hfa0 : f a = 0) (hga0 : g a = 0)
    (hcdg : ∀ᶠ x in 𝓝[≠] a, dg x ≠ 0)
    (hlim : Tendsto (fun x ↦ df x / dg x) (𝓝[>] a) (𝓝 l)) :
    Tendsto (fun x ↦ f x / g x) (𝓝[>] a) (𝓝 l) := by
  have hff' : ∀ᶠ x in 𝓝[>] a, HasDerivAt f (df x) x :=
    eventually_of_mem (nhdsWithin_le_nhds hU) hfdf
  have hgg' : ∀ᶠ x in 𝓝[>] a, HasDerivAt g (dg x) x :=
    eventually_of_mem (nhdsWithin_le_nhds hU) hgdg
  have hg' : ∀ᶠ x in 𝓝[>] a, dg x ≠ 0 :=
    hcdg.filter_mono (nhdsWithin_mono a (fun _ hx ↦ ne_of_gt hx))
  have hfa : Tendsto f (𝓝[>] a) (𝓝 0) := by
    have hc := (hfdf a (mem_of_mem_nhds hU)).continuousAt.tendsto
    rw [hfa0] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hga : Tendsto g (𝓝[>] a) (𝓝 0) := by
    have hc := (hgdg a (mem_of_mem_nhds hU)).continuousAt.tendsto
    rw [hga0] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  exact HasDerivAt.lhopital_zero_nhdsGT hff' hgg' hg' hfa hga hlim

/-- Left-sided L'Hôpital's rule (Section 5.3 `main.tex:1388`). -/
theorem lhopital_left {f df g dg : ℝ → ℝ} {a l : ℝ} {U : Set ℝ}
    (hU : U ∈ 𝓝 a)
    (hfdf : ∀ x ∈ U, HasDerivAt f (df x) x)
    (hgdg : ∀ x ∈ U, HasDerivAt g (dg x) x)
    (hfa0 : f a = 0) (hga0 : g a = 0)
    (hcdg : ∀ᶠ x in 𝓝[≠] a, dg x ≠ 0)
    (hlim : Tendsto (fun x ↦ df x / dg x) (𝓝[<] a) (𝓝 l)) :
    Tendsto (fun x ↦ f x / g x) (𝓝[<] a) (𝓝 l) := by
  have hff' : ∀ᶠ x in 𝓝[<] a, HasDerivAt f (df x) x :=
    eventually_of_mem (nhdsWithin_le_nhds hU) hfdf
  have hgg' : ∀ᶠ x in 𝓝[<] a, HasDerivAt g (dg x) x :=
    eventually_of_mem (nhdsWithin_le_nhds hU) hgdg
  have hg' : ∀ᶠ x in 𝓝[<] a, dg x ≠ 0 :=
    hcdg.filter_mono (nhdsWithin_mono a (fun _ hx ↦ ne_of_lt hx))
  have hfa : Tendsto f (𝓝[<] a) (𝓝 0) := by
    have hc := (hfdf a (mem_of_mem_nhds hU)).continuousAt.tendsto
    rw [hfa0] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hga : Tendsto g (𝓝[<] a) (𝓝 0) := by
    have hc := (hgdg a (mem_of_mem_nhds hU)).continuousAt.tendsto
    rw [hga0] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  exact HasDerivAt.lhopital_zero_nhdsLT hff' hgg' hg' hfa hga hlim

/-- Repaired prose version of right-sided L'Hôpital's rule (Section 5.3 `main.tex:1357-1363`):
differentiability on `U \ {a}` together with continuity at `a` (and `f a = g a = 0`) suffices. -/
theorem lhopital_right_punctured {f df g dg : ℝ → ℝ} {a l : ℝ} {U : Set ℝ}
    (hU : IsOpen U) (haU : a ∈ U)
    (hfdf : ∀ x ∈ U, x ≠ a → HasDerivAt f (df x) x)
    (hgdg : ∀ x ∈ U, x ≠ a → HasDerivAt g (dg x) x)
    (hcf : ContinuousAt f a) (hcg : ContinuousAt g a)
    (hfa0 : f a = 0) (hga0 : g a = 0)
    (hcdg : ∀ x ∈ U, x ≠ a → dg x ≠ 0)
    (hlim : Tendsto (fun x ↦ df x / dg x) (𝓝[>] a) (𝓝 l)) :
    Tendsto (fun x ↦ f x / g x) (𝓝[>] a) (𝓝 l) := by
  have hUev : ∀ᶠ x in 𝓝[>] a, x ∈ U := nhdsWithin_le_nhds (hU.mem_nhds haU)
  have hgt : ∀ᶠ x in 𝓝[>] a, a < x := self_mem_nhdsWithin
  have hff' : ∀ᶠ x in 𝓝[>] a, HasDerivAt f (df x) x :=
    (hUev.and hgt).mono fun x ⟨hxU, hxgt⟩ ↦ hfdf x hxU (ne_of_gt hxgt)
  have hgg' : ∀ᶠ x in 𝓝[>] a, HasDerivAt g (dg x) x :=
    (hUev.and hgt).mono fun x ⟨hxU, hxgt⟩ ↦ hgdg x hxU (ne_of_gt hxgt)
  have hg' : ∀ᶠ x in 𝓝[>] a, dg x ≠ 0 :=
    (hUev.and hgt).mono fun x ⟨hxU, hxgt⟩ ↦ hcdg x hxU (ne_of_gt hxgt)
  have hfa : Tendsto f (𝓝[>] a) (𝓝 0) :=
    (hfa0 ▸ hcf.tendsto).mono_left nhdsWithin_le_nhds
  have hga : Tendsto g (𝓝[>] a) (𝓝 0) :=
    (hga0 ▸ hcg.tendsto).mono_left nhdsWithin_le_nhds
  exact HasDerivAt.lhopital_zero_nhdsGT hff' hgg' hg' hfa hga hlim

/-- Repaired prose version of left-sided L'Hôpital's rule assuming differentiability on `U \ {a}`
and continuity at `a`. -/
theorem lhopital_left_punctured {f df g dg : ℝ → ℝ} {a l : ℝ} {U : Set ℝ}
    (hU : IsOpen U) (haU : a ∈ U)
    (hfdf : ∀ x ∈ U, x ≠ a → HasDerivAt f (df x) x)
    (hgdg : ∀ x ∈ U, x ≠ a → HasDerivAt g (dg x) x)
    (hcf : ContinuousAt f a) (hcg : ContinuousAt g a)
    (hfa0 : f a = 0) (hga0 : g a = 0)
    (hcdg : ∀ x ∈ U, x ≠ a → dg x ≠ 0)
    (hlim : Tendsto (fun x ↦ df x / dg x) (𝓝[<] a) (𝓝 l)) :
    Tendsto (fun x ↦ f x / g x) (𝓝[<] a) (𝓝 l) := by
  have hUev : ∀ᶠ x in 𝓝[<] a, x ∈ U := nhdsWithin_le_nhds (hU.mem_nhds haU)
  have hlt : ∀ᶠ x in 𝓝[<] a, x < a := self_mem_nhdsWithin
  have hff' : ∀ᶠ x in 𝓝[<] a, HasDerivAt f (df x) x :=
    (hUev.and hlt).mono fun x ⟨hxU, hxlt⟩ ↦ hfdf x hxU (ne_of_lt hxlt)
  have hgg' : ∀ᶠ x in 𝓝[<] a, HasDerivAt g (dg x) x :=
    (hUev.and hlt).mono fun x ⟨hxU, hxlt⟩ ↦ hgdg x hxU (ne_of_lt hxlt)
  have hg' : ∀ᶠ x in 𝓝[<] a, dg x ≠ 0 :=
    (hUev.and hlt).mono fun x ⟨hxU, hxlt⟩ ↦ hcdg x hxU (ne_of_lt hxlt)
  have hfa : Tendsto f (𝓝[<] a) (𝓝 0) :=
    (hfa0 ▸ hcf.tendsto).mono_left nhdsWithin_le_nhds
  have hga : Tendsto g (𝓝[<] a) (𝓝 0) :=
    (hga0 ▸ hcg.tendsto).mono_left nhdsWithin_le_nhds
  exact HasDerivAt.lhopital_zero_nhdsLT hff' hgg' hg' hfa hga hlim

/-- Counterexample showing that the prose L'Hôpital statement (`main.tex:1357-1363`,
differentiable on `U \ {a}` with `f a = g a = 0` but no continuity hypothesis at `a`) fails for
`f x = if x = 0 then 0 else 1` and `g x = x` on `U = (-1, 1)` at `a = 0`. -/
theorem lhopital_prose_counterexample :
    ∃ (f df g dg : ℝ → ℝ) (a l : ℝ) (U : Set ℝ),
      IsOpen U ∧ a ∈ U ∧
      (∀ x ∈ U, x ≠ a → HasDerivAt f (df x) x) ∧
      (∀ x ∈ U, x ≠ a → HasDerivAt g (dg x) x) ∧
      (∀ x ∈ U, x ≠ a → dg x ≠ 0) ∧
      f a = 0 ∧ g a = 0 ∧
      Tendsto (fun x ↦ df x / dg x) (𝓝[>] a) (𝓝 l) ∧
      ¬Tendsto (fun x ↦ f x / g x) (𝓝[>] a) (𝓝 l) := by
  classical
  refine ⟨fun x ↦ if x = 0 then 0 else 1, fun _ ↦ 0, id, fun _ ↦ 1, 0, 0, Set.Ioo (-1) 1,
    isOpen_Ioo, ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, by simp, rfl, ?_, ?_⟩
  · intro x _ hx
    refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact ite_eq_right hy
  · intro x _ _
    exact hasDerivAt_id x
  · intro _ _ _
    norm_num
  · simp
  · intro htend
    have hlt1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), (if x = 0 then (0 : ℝ) else 1) / id x < 1 :=
      htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    have hIoo : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 :=
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)
    obtain ⟨x, hxlt, hx0, hx1⟩ := (hlt1.and hIoo).exists
    rw [ite_eq_right (ne_of_gt hx0), id] at hxlt
    have hge1 : 1 ≤ (1 : ℝ) / x := (one_le_div hx0).2 hx1.le
    linarith

/-! ### 3. Shadow-Lifting for DL2 and Product (Section 5.2) -/

/-- Vector-indexed DL2 conjunction `∑ j, v j` (`dl2_and`, Section 5.2). -/
def dl2AndVec {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, v j

/-- `dl2AndVec` agrees with `dl2And (List.ofFn v)`. -/
theorem dl2AndVec_eq_dl2And {n : ℕ} (v : Fin n → ℝ) :
    dl2AndVec v = dl2And (List.ofFn v) := by
  rw [dl2And_eq_sum]
  simp [dl2AndVec, Fin.sum_univ_def, List.ofFn_eq_map]

/-- Exact partial derivative of `dl2AndVec` at `constVec p`: `∂_i dl2AndVec (p, ..., p) = 1`
for all `p : ℝ` (generalizing `shadowlifting_dl2_andE`, Section 5.2 `main.tex:1336`). -/
theorem hasDerivAt_dl2AndVec {M : ℕ} (p : ℝ) (i : Fin (M + 1)) :
    HasDerivAt (fun h : ℝ ↦ dl2AndVec (constVec p + h • errVec i)) 1 0 := by
  have heq : (fun h : ℝ ↦ dl2AndVec (constVec p + h • errVec i)) =
      fun h : ℝ ↦ ((M + 1 : ℕ) : ℝ) * p + h := by
    funext h
    simp only [dl2AndVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, constVec, errVec,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
  rw [heq]
  exact (hasDerivAt_id (0 : ℝ)).const_add (((M + 1 : ℕ) : ℝ) * p)

/-- `shadowlifting_dl2_andE` (Section 5.2 `main.tex:1336`): every partial derivative of `dl2AndVec`
at `constVec p` equals `1`. -/
theorem shadowlifting_dl2_and_eq {M : ℕ} (p : ℝ) (i : Fin (M + 1)) :
    partialDeriv (dl2AndVec (n := M + 1)) (constVec p) i = 1 :=
  partialDeriv_eq_of_hasDerivAt (hasDerivAt_dl2AndVec p i)

/-- DL2 satisfies `ShadowLifting` (Table 2, Section 5.2). -/
theorem shadowlifting_dl2 {M : ℕ} : ShadowLifting (dl2AndVec (n := M + 1)) := by
  rw [shadowLifting_iff]
  intro p _ i
  rw [shadowlifting_dl2_and_eq]
  norm_num

/-- DL2 satisfies `ShadowLiftingOn` on its domain `(-∞, 0]` (Definition 3, Table 2). -/
theorem shadowlifting_dl2_on_Iic {M : ℕ} :
    ShadowLiftingOn (Set.Iic 0) (dl2AndVec (n := M + 1)) := by
  rw [shadowLiftingOn_iff]
  intro p _ _ i
  rw [shadowlifting_dl2_and_eq]
  norm_num

/-- Vector-indexed Product conjunction `∏ j, v j` (`product_and`, Section 5.2). -/
def productAndVec {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∏ j : Fin n, v j

/-- `productAndVec` agrees with `productAnd (List.ofFn v)`. -/
theorem productAndVec_eq_productAnd {n : ℕ} (v : Fin n → ℝ) :
    productAndVec v = productAnd (List.ofFn v) := by
  rw [productAnd_eq_prod]
  simp [productAndVec, Fin.prod_univ_def, List.ofFn_eq_map]

/-- Exact partial derivative of `productAndVec` at `constVec p`:
`∂_i productAndVec (p, ..., p) = p ^ M` (Section 5.2 `main.tex:1346`). -/
theorem hasDerivAt_productAndVec {M : ℕ} (p : ℝ) (i : Fin (M + 1)) :
    HasDerivAt (fun h : ℝ ↦ productAndVec (constVec p + h • errVec i)) (p ^ M) 0 := by
  have heq : (fun h : ℝ ↦ productAndVec (constVec p + h • errVec i)) =
      fun h : ℝ ↦ (p + h) * p ^ M := by
    funext h
    rw [productAndVec_eq_productAnd, productAnd_eq_prod]
    have hperm := (ofFn_constVec_add_smul_errVec_perm p h i).prod_eq
    simpa [List.prod_cons, List.prod_replicate] using hperm
  rw [heq]
  have hd : HasDerivAt (fun h : ℝ ↦ (p + h) * p ^ M) (1 * p ^ M) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add p).mul_const (p ^ M)
  simpa using hd

/-- `shadowlifting_product_andE` (Section 5.2 `main.tex:1346`): every partial derivative of
`productAndVec` at `constVec p` equals `p ^ M`. -/
theorem shadowlifting_product_and_eq {M : ℕ} (p : ℝ) (i : Fin (M + 1)) :
    partialDeriv (productAndVec (n := M + 1)) (constVec p) i = p ^ M :=
  partialDeriv_eq_of_hasDerivAt (hasDerivAt_productAndVec p i)

/-- Product fuzzy logic satisfies `ShadowLifting` (Table 2, Section 5.2). -/
theorem shadowlifting_product {M : ℕ} : ShadowLifting (productAndVec (n := M + 1)) := by
  rw [shadowLifting_iff]
  intro p hp i
  rw [shadowlifting_product_and_eq]
  exact pow_pos hp M

/-- Product fuzzy logic satisfies `ShadowLiftingOn` on `[0, 1]` (Definition 3, Table 2). -/
theorem shadowlifting_product_on_Icc {M : ℕ} :
    ShadowLiftingOn (Set.Icc 0 1) (productAndVec (n := M + 1)) := by
  rw [shadowLiftingOn_iff]
  intro p hp hpne i
  rw [shadowlifting_product_and_eq]
  have hpos : 0 < p := lt_of_le_of_ne hp.1 hpne.symm
  exact pow_pos hpos M

/-! ### 4. Failure of Shadow-Lifting for Gödel, Łukasiewicz, and Yager (Table 2) -/

/-- Vector-indexed Gödel conjunction `godelAnd (List.ofFn v)`. -/
def godelAndVec {M : ℕ} (v : Fin (M + 1) → ℝ) : ℝ :=
  godelAnd (List.ofFn v)

/-- Vector-indexed Łukasiewicz conjunction `lukasiewiczAnd (List.ofFn v)`. -/
def lukasiewiczAndVec {M : ℕ} (v : Fin (M + 1) → ℝ) : ℝ :=
  lukasiewiczAnd (List.ofFn v)

/-- Vector-indexed Yager conjunction `yagerAnd q (List.ofFn v)`. -/
noncomputable def yagerAndVec (q : ℝ) {M : ℕ} (v : Fin (M + 1) → ℝ) : ℝ :=
  yagerAnd q (List.ofFn v)

/-- Gödel fuzzy logic fails shadow-lifting for every arity `M + 2 ≥ 2`: at `p = 1/2`, the
coordinate slice `h ↦ min(1/2 + h, 1/2)` is not differentiable at `0` (Table 2, Section 5). -/
theorem godel_not_shadowlifting (M : ℕ) :
    ¬ShadowLifting (godelAndVec (M := M + 1)) := by
  rw [shadowLifting_iff]
  intro hsl
  have hpos := hsl (1 / 2) (by norm_num) 0
  obtain ⟨L, hLpos, hderiv⟩ := partialDeriv_pos_iff_exists_hasDerivAt.1 hpos
  have hslice : ∀ h : ℝ, godelAndVec (constVec (1 / 2 : ℝ) + h • errVec (0 : Fin (M + 2))) =
      min (1 / 2 + h) (1 / 2) := by
    intro h
    unfold godelAndVec
    rw [godelAnd_perm (ofFn_constVec_add_smul_errVec_perm (1 / 2) h (0 : Fin (M + 2))),
      godelAnd_cons, godelAnd_replicate (by norm_num)]
  have htend : Tendsto (fun h : ℝ ↦ h⁻¹ * (min (1 / 2 + h) (1 / 2) - 1 / 2)) (𝓝[≠] 0) (𝓝 L) := by
    have h0 := hasDerivAt_partial_iff_tendsto.1 hderiv
    have hval0 : godelAndVec (constVec (n := M + 1) (1 / 2 : ℝ)) = 1 / 2 := by
      have := hslice 0
      simpa using this
    simpa only [hslice, hval0] using h0
  have hgt : Tendsto (fun h : ℝ ↦ h⁻¹ * (min (1 / 2 + h) (1 / 2) - 1 / 2)) (𝓝[>] 0) (𝓝 L) :=
    htend.mono_left (nhdsWithin_mono 0 (fun _ hx ↦ ne_of_gt hx))
  have hgt0 : Tendsto (fun h : ℝ ↦ h⁻¹ * (min (1 / 2 + h) (1 / 2) - 1 / 2)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : (0 : ℝ) < h)
    rw [min_eq_right (by linarith), sub_self, mul_zero]
  have hL0 : L = 0 := tendsto_nhds_unique hgt hgt0
  linarith

/-- Łukasiewicz fuzzy logic fails shadow-lifting for every arity `M + 2 ≥ 2`: near
`p = 1 / (2 * (M + 2)) ∈ (0, 1)`, the conjunction is locally constant `0` (Table 2). -/
theorem lukasiewicz_not_shadowlifting (M : ℕ) :
    ¬ShadowLifting (lukasiewiczAndVec (M := M + 1)) := by
  rw [shadowLifting_iff]
  intro hsl
  set p : ℝ := 1 / (2 * ((M + 2 : ℕ) : ℝ))
  have hp : 0 < p := by positivity
  have hpos := hsl p hp 0
  have hzero : (fun h : ℝ ↦ lukasiewiczAndVec (constVec p + h • errVec (0 : Fin (M + 2)))) =ᶠ[𝓝 0]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2)]
      with h hh
    unfold lukasiewiczAndVec
    have hperm := ofFn_constVec_add_smul_errVec_perm p h (0 : Fin (M + 2))
    rw [lukasiewiczAnd_eq, hperm.sum_eq, hperm.length_eq]
    simp only [List.sum_cons, List.sum_replicate, nsmul_eq_mul, List.length_cons,
      List.length_replicate]
    have hsum : p + h + (M + 1 : ℕ) * p = ((M + 2 : ℕ) : ℝ) * p + h := by
      push_cast
      ring
    have hmp : ((M + 2 : ℕ) : ℝ) * p = 1 / 2 := by
      simp only [p]
      have hne : ((M + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    have hle : p + h + (M + 1 : ℕ) * p - ((M + 1 + 1 : ℕ) : ℝ) + 1 ≤ 0 := by
      have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have h2 : ((M + 1 + 1 : ℕ) : ℝ) = (M : ℝ) + 2 := by push_cast; ring
      rw [hsum, hmp, h2]
      linarith [hh.2]
    exact max_eq_right hle
  have hd0 : HasDerivAt (fun h : ℝ ↦ lukasiewiczAndVec
      (constVec p + h • errVec (0 : Fin (M + 2)))) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero
  rw [partialDeriv_eq_of_hasDerivAt hd0] at hpos
  linarith

/-- Yager fuzzy logic (`q > 0`) fails shadow-lifting for every arity `M + 2 ≥ 2`: at
`p = (1 - (M + 2)^(-1/q)) / 2 ∈ (0, 1)`, the conjunction is locally constant `0` (Table 2). -/
theorem yager_not_shadowlifting {q : ℝ} (hq : 0 < q) (M : ℕ) :
    ¬ShadowLifting (yagerAndVec q (M := M + 1)) := by
  rw [shadowLifting_iff]
  intro hsl
  set N : ℝ := ((M + 2 : ℕ) : ℝ)
  have hNgt1 : 1 < N := by
    simp only [N]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) M]
  have hNpos : 0 < N := by linarith
  set r : ℝ := (N⁻¹) ^ q⁻¹
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (inv_pos.2 hNpos) q⁻¹
  have hr_lt1 : r < 1 := by
    have hinv_lt1 : N⁻¹ < 1 := inv_lt_one_of_one_lt₀ hNgt1
    exact Real.rpow_lt_one (inv_nonneg.2 hNpos.le) hinv_lt1 (inv_pos.2 hq)
  set p : ℝ := (1 - r) / 2
  have hp_pos : 0 < p := by
    simp only [p]
    linarith
  have h1p_gt : r < 1 - p := by
    simp only [p]
    linarith
  have hsum_gt1 : 1 < (1 - p) ^ q + ((M + 1 : ℕ) : ℝ) * (1 - p) ^ q := by
    have hrpow : r ^ q = N⁻¹ := Real.rpow_inv_rpow (inv_nonneg.2 hNpos.le) hq.ne'
    have hgt : r ^ q < (1 - p) ^ q := Real.rpow_lt_rpow hr_pos.le h1p_gt hq
    have hcomb : (1 - p) ^ q + ((M + 1 : ℕ) : ℝ) * (1 - p) ^ q = N * (1 - p) ^ q := by
      simp only [N]
      push_cast
      ring
    rw [hcomb, hrpow] at *
    have := mul_lt_mul_of_pos_left hgt hNpos
    rwa [mul_inv_cancel₀ hNpos.ne'] at this
  have hcont : ContinuousAt (fun h : ℝ ↦ (1 - (p + h)) ^ q + ((M + 1 : ℕ) : ℝ) * (1 - p) ^ q)
      0 := by
    have h1 : ContinuousAt (fun h : ℝ ↦ 1 - (p + h)) 0 :=
      continuousAt_const.sub (continuousAt_const.add continuousAt_id)
    have hne : 1 - (p + (0 : ℝ)) ≠ 0 := by linarith
    have h2 : ContinuousAt (fun h : ℝ ↦ (1 - (p + h)) ^ q) 0 :=
      ContinuousAt.comp (g := fun x : ℝ ↦ x ^ q) (f := fun h : ℝ ↦ 1 - (p + h))
        (Real.continuousAt_rpow_const (1 - (p + 0)) q (Or.inl hne)) h1
    exact h2.add continuousAt_const
  have hev_gt1 : ∀ᶠ h in 𝓝 (0 : ℝ), 1 < (1 - (p + h)) ^ q + ((M + 1 : ℕ) : ℝ) * (1 - p) ^ q :=
    hcont.eventually (lt_mem_nhds (by simpa using hsum_gt1))
  have hzero : (fun h : ℝ ↦ yagerAndVec q (constVec p + h • errVec (0 : Fin (M + 2)))) =ᶠ[𝓝 0]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hev_gt1] with h hh
    unfold yagerAndVec
    have hperm :=
      (ofFn_constVec_add_smul_errVec_perm p h (0 : Fin (M + 2))).map (fun a : ℝ ↦ (1 - a) ^ q)
    rw [yagerAnd_eq, hperm.sum_eq]
    simp only [List.map_cons, List.map_replicate, List.sum_cons, List.sum_replicate, nsmul_eq_mul]
    have hrpow1 : 1 < ((1 - (p + h)) ^ q + ((M + 1 : ℕ) : ℝ) * (1 - p) ^ q) ^ q⁻¹ :=
      Real.one_lt_rpow hh (inv_pos.2 hq)
    exact max_eq_right (by linarith)
  have hpos := hsl p hp_pos 0
  have hd0 : HasDerivAt (fun h : ℝ ↦ yagerAndVec q
      (constVec p + h • errVec (0 : Fin (M + 2)))) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero
  rw [partialDeriv_eq_of_hasDerivAt hd0] at hpos
  linarith

/-! ### 5. Shadow-Lifting for STL (Section 5.4) -/

/-- Vector-indexed `stlAndLt0` (`stl_and_lt0 ∘ seq_of_rV`, Section 5.4). -/
noncomputable def stlAndLt0Vec (ν : ℝ) {M : ℕ} (v : Fin (M + 1) → ℝ) : ℝ :=
  stlAndLt0 ν (List.ofFn v)

/-- Vector-indexed `stlAndGt0` (`stl_and_gt0 ∘ seq_of_rV`, Section 5.4). -/
noncomputable def stlAndGt0Vec (ν : ℝ) {M : ℕ} (v : Fin (M + 1) → ℝ) : ℝ :=
  stlAndGt0 ν (List.ofFn v)

/-- Vector-indexed full piecewise STL conjunction `stlAnd ν (List.ofFn v)`. -/
noncomputable def stlAndVec (ν : ℝ) {M : ℕ} (v : Fin (M + 1) → ℝ) : ℝ :=
  stlAnd ν (List.ofFn v)

private theorem tendsto_stl_lt0_aux_left {p : ℝ} (hp : p ≠ 0) :
    Tendsto (fun h : ℝ ↦ ((p + h) * Real.exp (-h / (p + h)) - p) / h) (𝓝[<] 0) (𝓝 0) := by
  let U : Set ℝ := {h : ℝ | p + h ≠ 0}
  have hUopen : IsOpen U := isOpen_ne.preimage (continuous_const.add continuous_id)
  have hUmem : U ∈ 𝓝 (0 : ℝ) := hUopen.mem_nhds (by simpa [U] using hp)
  let f : ℝ → ℝ := fun h ↦ (p + h) * Real.exp (-h / (p + h)) - p
  let df : ℝ → ℝ := fun h ↦ Real.exp (-h / (p + h)) * (h / (p + h))
  refine lhopital_left (f := f) (df := df) (g := id) (dg := fun _ ↦ 1) (a := 0) (l := 0)
    hUmem ?_ ?_ (by simp [f]) rfl (Eventually.of_forall fun _ ↦ one_ne_zero) ?_
  · intro h hh
    have hph : p + h ≠ 0 := hh
    have h1 : HasDerivAt (fun t : ℝ ↦ p + t) 1 h := (hasDerivAt_id h).const_add p
    have h2 : HasDerivAt (fun t : ℝ ↦ -t / (p + t)) (-p / (p + h) ^ 2) h := by
      have hnum : HasDerivAt (fun t : ℝ ↦ -t) (-1) h := (hasDerivAt_id h).neg
      have hdiv := hnum.fun_div h1 hph
      convert hdiv using 1
      field_simp
      ring
    have h3 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / (p + t)))
        (Real.exp (-h / (p + h)) * (-p / (p + h) ^ 2)) h := h2.exp
    have h4 := (h1.mul h3).sub_const p
    have hderiv_eq : 1 * Real.exp (-h / (p + h)) +
        (p + h) * (Real.exp (-h / (p + h)) * (-p / (p + h) ^ 2)) = df h := by
      simp only [df]
      field_simp
      ring
    rw [hderiv_eq] at h4
    exact h4
  · intro h _
    exact hasDerivAt_id h
  · have hcont : ContinuousAt (fun h : ℝ ↦ df h / 1) 0 := by
      simp only [div_one, df]
      have harg : ContinuousAt (fun h : ℝ ↦ -h / (p + h)) 0 :=
        continuousAt_id.neg.div (continuousAt_const.add continuousAt_id) (by simpa using hp)
      have hfrac : ContinuousAt (fun h : ℝ ↦ h / (p + h)) 0 :=
        continuousAt_id.div (continuousAt_const.add continuousAt_id) (by simpa using hp)
      exact (Real.continuous_exp.continuousAt.comp harg).mul hfrac
    have hlim0 : Tendsto (fun h : ℝ ↦ df h / 1) (𝓝 0) (𝓝 0) := by
      simpa [df] using hcont.tendsto
    exact hlim0.mono_left nhdsWithin_le_nhds

private theorem tendsto_stl_lt0_aux_right {p : ℝ} (hp : p ≠ 0) :
    Tendsto (fun h : ℝ ↦ (p * (Real.exp (h / p) - 1)) / h) (𝓝[>] 0) (𝓝 1) := by
  let f : ℝ → ℝ := fun h ↦ p * (Real.exp (h / p) - 1)
  let df : ℝ → ℝ := fun h ↦ Real.exp (h / p)
  refine lhopital_right (f := f) (df := df) (g := id) (dg := fun _ ↦ 1) (a := 0) (l := 1)
    Filter.univ_mem ?_ ?_ (by simp [f]) rfl (Eventually.of_forall fun _ ↦ one_ne_zero) ?_
  · intro h _
    have h1 : HasDerivAt (fun t : ℝ ↦ t / p) (1 / p) h := (hasDerivAt_id h).div_const p
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (t / p) - 1) (Real.exp (h / p) * (1 / p)) h :=
      h1.exp.sub_const 1
    have h3 := h2.const_mul p
    have hderiv_eq : p * (Real.exp (h / p) * (1 / p)) = df h := by
      simp only [df]
      field_simp
    rw [hderiv_eq] at h3
    exact h3
  · intro h _
    exact hasDerivAt_id h
  · have hcont : ContinuousAt (fun h : ℝ ↦ df h / 1) 0 := by
      simp only [div_one, df]
      exact Real.continuous_exp.continuousAt.comp (continuousAt_id.div_const p)
    have hlim0 : Tendsto (fun h : ℝ ↦ df h / 1) (𝓝 0) (𝓝 1) := by
      simpa [df] using hcont.tendsto
    exact hlim0.mono_left nhdsWithin_le_nhds

/-- Left-limit convergence for `stlAndLt0Vec` (`shadowlifting_stl_and_lt0_cvg_at_left`,
Section 5.4 `main.tex:1421`), proved for all `p ≠ 0` (covering both `p < 0` and `p > 0`). -/
theorem shadowlifting_stl_and_lt0_cvg_at_left (ν : ℝ) {M : ℕ} {p : ℝ} (hp : p ≠ 0)
    (i : Fin (M + 1)) :
    Tendsto (fun h : ℝ ↦ h⁻¹ * (stlAndLt0Vec ν (constVec p + h • errVec i) -
        stlAndLt0Vec ν (constVec (n := M) p))) (𝓝[<] 0) (𝓝 (((M + 1 : ℕ) : ℝ)⁻¹)) := by
  have hval0 : stlAndLt0Vec ν (constVec (n := M) p) = p := by
    unfold stlAndLt0Vec constVec
    rw [List.ofFn_const]
    exact stlAndLt0_replicate ν M p
  have hcont_exp : ContinuousAt (fun h : ℝ ↦ Real.exp (ν * (-h / (p + h)))) 0 := by
    have harg : ContinuousAt (fun h : ℝ ↦ ν * (-h / (p + h))) 0 :=
      continuousAt_const.mul
        (continuousAt_id.neg.div (continuousAt_const.add continuousAt_id) (by simpa using hp))
    exact Real.continuous_exp.continuousAt.comp harg
  have hden0 : (1 : ℝ) + (M : ℝ) * Real.exp (ν * (-(0 : ℝ) / (p + 0))) = ((M + 1 : ℕ) : ℝ) := by
    simp only [neg_zero, zero_div, mul_zero, Real.exp_zero, mul_one, Nat.cast_add, Nat.cast_one]
    ring
  have hterm1 : Tendsto (fun h : ℝ ↦ (1 : ℝ) / (1 + (M : ℝ) * Real.exp (ν * (-h / (p + h)))))
      (𝓝[<] 0) (𝓝 (((M + 1 : ℕ) : ℝ)⁻¹)) := by
    have hc : ContinuousAt (fun h : ℝ ↦ (1 : ℝ) / (1 + (M : ℝ) * Real.exp (ν * (-h / (p + h)))))
        0 := by
      refine continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul hcont_exp)) ?_
      rw [hden0]
      positivity
    have hlim0 : Tendsto (fun h : ℝ ↦ (1 : ℝ) / (1 + (M : ℝ) * Real.exp (ν * (-h / (p + h)))))
        (𝓝 0) (𝓝 (((M + 1 : ℕ) : ℝ)⁻¹)) := by
      have hv : (1 : ℝ) / (1 + (M : ℝ) * Real.exp (ν * (-(0 : ℝ) / (p + 0)))) =
          ((M + 1 : ℕ) : ℝ)⁻¹ := by
        rw [hden0, one_div]
      simpa only [hv] using hc.tendsto
    exact hlim0.mono_left nhdsWithin_le_nhds
  have hterm2_coeff : Tendsto (fun h : ℝ ↦
      ((M : ℝ) * Real.exp (ν * (-h / (p + h)))) /
        (1 + (M : ℝ) * Real.exp (ν * (-h / (p + h)))))
      (𝓝[<] 0) (𝓝 ((M : ℝ) / ((M + 1 : ℕ) : ℝ))) := by
    have hc : ContinuousAt (fun h : ℝ ↦
        ((M : ℝ) * Real.exp (ν * (-h / (p + h)))) /
          (1 + (M : ℝ) * Real.exp (ν * (-h / (p + h))))) 0 := by
      refine (continuousAt_const.mul hcont_exp).div
        (continuousAt_const.add (continuousAt_const.mul hcont_exp)) ?_
      rw [hden0]
      positivity
    have hlim0 : Tendsto (fun h : ℝ ↦
        ((M : ℝ) * Real.exp (ν * (-h / (p + h)))) /
          (1 + (M : ℝ) * Real.exp (ν * (-h / (p + h)))))
        (𝓝 0) (𝓝 ((M : ℝ) / ((M + 1 : ℕ) : ℝ))) := by
      have hv : ((M : ℝ) * Real.exp (ν * (-(0 : ℝ) / (p + 0)))) /
          (1 + (M : ℝ) * Real.exp (ν * (-(0 : ℝ) / (p + 0)))) =
          (M : ℝ) / ((M + 1 : ℕ) : ℝ) := by
        rw [hden0]
        simp
      simpa only [hv] using hc.tendsto
    exact hlim0.mono_left nhdsWithin_le_nhds
  have hsum : Tendsto (fun h : ℝ ↦
      (1 : ℝ) / (1 + (M : ℝ) * Real.exp (ν * (-h / (p + h)))) +
      (((M : ℝ) * Real.exp (ν * (-h / (p + h)))) /
        (1 + (M : ℝ) * Real.exp (ν * (-h / (p + h))))) *
      (((p + h) * Real.exp (-h / (p + h)) - p) / h))
      (𝓝[<] 0) (𝓝 (((M + 1 : ℕ) : ℝ)⁻¹)) := by
    have h2 := hterm2_coeff.mul (tendsto_stl_lt0_aux_left hp)
    simpa using hterm1.add h2
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : h < 0)
  rw [hval0]
  unfold stlAndLt0Vec
  rw [stlAndLt0_perm ν (ofFn_constVec_add_smul_errVec_perm p h i),
      stlAndLt0_add_replicate_of_neg ν M p hh]
  have hne : h ≠ 0 := ne_of_lt hh
  have hden_pos : 0 < 1 + (M : ℝ) * Real.exp (ν * (-h / (p + h))) := by positivity
  have hden_ne : 1 + (M : ℝ) * Real.exp (ν * (-h / (p + h))) ≠ 0 := hden_pos.ne'
  field_simp
  ring

/-- Right-limit convergence for `stlAndLt0Vec` (Section 5.4 `main.tex:1471-1483`), proved for all
`p ≠ 0`. -/
theorem shadowlifting_stl_and_lt0_cvg_at_right (ν : ℝ) {M : ℕ} {p : ℝ} (hp : p ≠ 0)
    (i : Fin (M + 1)) :
    Tendsto (fun h : ℝ ↦ h⁻¹ * (stlAndLt0Vec ν (constVec p + h • errVec i) -
        stlAndLt0Vec ν (constVec (n := M) p))) (𝓝[>] 0) (𝓝 (((M + 1 : ℕ) : ℝ)⁻¹)) := by
  have hval0 : stlAndLt0Vec ν (constVec (n := M) p) = p := by
    unfold stlAndLt0Vec constVec
    rw [List.ofFn_const]
    exact stlAndLt0_replicate ν M p
  cases M with
  | zero =>
    have hcongr : (fun h : ℝ ↦ h⁻¹ * (stlAndLt0Vec ν (constVec p + h • errVec i) -
        stlAndLt0Vec ν (constVec (n := 0) p))) =ᶠ[𝓝[>] 0] fun _ ↦ (1 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with h (hh : (0 : ℝ) < h)
      rw [hval0]
      unfold stlAndLt0Vec
      rw [stlAndLt0_perm ν (ofFn_constVec_add_smul_errVec_perm p h i),
          stlAndLt0_add_replicate_of_pos ν 0 p hh]
      simp only [↓reduceIte, add_sub_cancel_left]
      exact inv_mul_cancel₀ (ne_of_gt hh)
    have h1 : (((0 + 1 : ℕ) : ℝ)⁻¹) = 1 := by norm_num
    rw [h1]
    exact tendsto_const_nhds.congr' hcongr.symm
  | succ k =>
    have hcont_exp : ContinuousAt (fun h : ℝ ↦ Real.exp (ν * (h / p))) 0 :=
      Real.continuous_exp.continuousAt.comp (continuousAt_const.mul (continuousAt_id.div_const p))
    have hden0 : Real.exp (ν * ((0 : ℝ) / p)) + ((k + 1 : ℕ) : ℝ) = ((k + 1 + 1 : ℕ) : ℝ) := by
      simp only [zero_div, mul_zero, Real.exp_zero, Nat.cast_add, Nat.cast_one]
      ring
    have hcoeff : Tendsto (fun h : ℝ ↦
        Real.exp (ν * (h / p)) / (Real.exp (ν * (h / p)) + ((k + 1 : ℕ) : ℝ)))
        (𝓝[>] 0) (𝓝 (((k + 1 + 1 : ℕ) : ℝ)⁻¹)) := by
      have hc : ContinuousAt (fun h : ℝ ↦
          Real.exp (ν * (h / p)) / (Real.exp (ν * (h / p)) + ((k + 1 : ℕ) : ℝ))) 0 := by
        refine hcont_exp.div (hcont_exp.add continuousAt_const) ?_
        rw [hden0]
        positivity
      have hlim0 : Tendsto (fun h : ℝ ↦
          Real.exp (ν * (h / p)) / (Real.exp (ν * (h / p)) + ((k + 1 : ℕ) : ℝ)))
          (𝓝 0) (𝓝 (((k + 1 + 1 : ℕ) : ℝ)⁻¹)) := by
        have hv : Real.exp (ν * ((0 : ℝ) / p)) /
            (Real.exp (ν * ((0 : ℝ) / p)) + ((k + 1 : ℕ) : ℝ)) = ((k + 1 + 1 : ℕ) : ℝ)⁻¹ := by
          rw [hden0, zero_div, mul_zero, Real.exp_zero, one_div]
        simpa only [hv] using hc.tendsto
      exact hlim0.mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun h : ℝ ↦
        (Real.exp (ν * (h / p)) / (Real.exp (ν * (h / p)) + ((k + 1 : ℕ) : ℝ))) *
        ((p * (Real.exp (h / p) - 1)) / h))
        (𝓝[>] 0) (𝓝 (((k + 1 + 1 : ℕ) : ℝ)⁻¹)) := by
      simpa using hcoeff.mul (tendsto_stl_lt0_aux_right hp)
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : (0 : ℝ) < h)
    rw [hval0]
    unfold stlAndLt0Vec
    rw [stlAndLt0_perm ν (ofFn_constVec_add_smul_errVec_perm p h i),
        stlAndLt0_add_replicate_of_pos ν (k + 1) p hh]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hne : h ≠ 0 := ne_of_gt hh
    have hden_ne : Real.exp (ν * (h / p)) + ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- Exact `HasDerivAt` certificate for `stlAndLt0Vec` at `constVec p` for all `p ≠ 0`. -/
theorem hasDerivAt_stlAndLt0Vec (ν : ℝ) {M : ℕ} {p : ℝ} (hp : p ≠ 0) (i : Fin (M + 1)) :
    HasDerivAt (fun h : ℝ ↦ stlAndLt0Vec ν (constVec p + h • errVec i))
      (((M + 1 : ℕ) : ℝ)⁻¹) 0 := by
  rw [hasDerivAt_partial_iff_tendsto]
  exact tendsto_nhdsNE_zero_of_lt_gt
    (shadowlifting_stl_and_lt0_cvg_at_left ν hp i)
    (shadowlifting_stl_and_lt0_cvg_at_right ν hp i)

/-- `shadowlifting_stl_and_lt0` (Section 5.4 `main.tex:1413`), generalized to all `p ≠ 0`. -/
theorem shadowlifting_stl_and_lt0 (ν : ℝ) {M : ℕ} {p : ℝ} (hp : p ≠ 0) (i : Fin (M + 1)) :
    partialDeriv (stlAndLt0Vec ν (M := M)) (constVec p) i = ((M + 1 : ℕ) : ℝ)⁻¹ :=
  partialDeriv_eq_of_hasDerivAt (hasDerivAt_stlAndLt0Vec ν hp i)

/-- Left-limit convergence for `stlAndGt0Vec` (Section 5.4, Varnai et al. `a_min > 0` branch),
proved for all `p ≠ 0`. -/
theorem shadowlifting_stl_and_gt0_cvg_at_left (ν : ℝ) {M : ℕ} {p : ℝ} (hp : p ≠ 0)
    (i : Fin (M + 1)) :
    Tendsto (fun h : ℝ ↦ h⁻¹ * (stlAndGt0Vec ν (constVec p + h • errVec i) -
        stlAndGt0Vec ν (constVec (n := M) p))) (𝓝[<] 0) (𝓝 (((M + 1 : ℕ) : ℝ)⁻¹)) := by
  have hval0 : stlAndGt0Vec ν (constVec (n := M) p) = p := by
    unfold stlAndGt0Vec constVec
    rw [List.ofFn_const]
    exact stlAndGt0_replicate ν M p
  have hcont_exp : ContinuousAt (fun h : ℝ ↦ Real.exp (-ν * (-h / (p + h)))) 0 := by
    have harg : ContinuousAt (fun h : ℝ ↦ -ν * (-h / (p + h))) 0 :=
      continuousAt_const.mul
        (continuousAt_id.neg.div (continuousAt_const.add continuousAt_id) (by simpa using hp))
    exact Real.continuous_exp.continuousAt.comp harg
  have hden0 : (1 : ℝ) + (M : ℝ) * Real.exp (-ν * (-(0 : ℝ) / (p + 0))) = ((M + 1 : ℕ) : ℝ) := by
    simp only [neg_zero, zero_div, mul_zero, Real.exp_zero, mul_one, Nat.cast_add, Nat.cast_one]
    ring
  have htend : Tendsto (fun h : ℝ ↦ (1 : ℝ) / (1 + (M : ℝ) * Real.exp (-ν * (-h / (p + h)))))
      (𝓝[<] 0) (𝓝 (((M + 1 : ℕ) : ℝ)⁻¹)) := by
    have hc : ContinuousAt (fun h : ℝ ↦ (1 : ℝ) / (1 + (M : ℝ) * Real.exp (-ν * (-h / (p + h)))))
        0 := by
      refine continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul hcont_exp)) ?_
      rw [hden0]
      positivity
    have hlim0 : Tendsto (fun h : ℝ ↦ (1 : ℝ) / (1 + (M : ℝ) * Real.exp (-ν * (-h / (p + h)))))
        (𝓝 0) (𝓝 (((M + 1 : ℕ) : ℝ)⁻¹)) := by
      have hv : (1 : ℝ) / (1 + (M : ℝ) * Real.exp (-ν * (-(0 : ℝ) / (p + 0)))) =
          ((M + 1 : ℕ) : ℝ)⁻¹ := by
        rw [hden0, one_div]
      simpa only [hv] using hc.tendsto
    exact hlim0.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : h < 0)
  rw [hval0]
  unfold stlAndGt0Vec
  rw [stlAndGt0_perm ν (ofFn_constVec_add_smul_errVec_perm p h i),
      stlAndGt0_add_replicate_of_neg ν M p hh]
  have hne : h ≠ 0 := ne_of_lt hh
  have hden_ne : 1 + (M : ℝ) * Real.exp (-ν * (-h / (p + h))) ≠ 0 := by positivity
  field_simp
  ring

/-- Right-limit convergence for `stlAndGt0Vec` (Section 5.4, Varnai et al. `a_min > 0` branch),
valid for every `p : ℝ` (applied on `p ≠ 0` in `hasDerivAt_stlAndGt0Vec`). -/
theorem shadowlifting_stl_and_gt0_cvg_at_right (ν : ℝ) {M : ℕ} (p : ℝ)
    (i : Fin (M + 1)) :
    Tendsto (fun h : ℝ ↦ h⁻¹ * (stlAndGt0Vec ν (constVec p + h • errVec i) -
        stlAndGt0Vec ν (constVec (n := M) p))) (𝓝[>] 0) (𝓝 (((M + 1 : ℕ) : ℝ)⁻¹)) := by
  have hval0 : stlAndGt0Vec ν (constVec (n := M) p) = p := by
    unfold stlAndGt0Vec constVec
    rw [List.ofFn_const]
    exact stlAndGt0_replicate ν M p
  cases M with
  | zero =>
    have hcongr : (fun h : ℝ ↦ h⁻¹ * (stlAndGt0Vec ν (constVec p + h • errVec i) -
        stlAndGt0Vec ν (constVec (n := 0) p))) =ᶠ[𝓝[>] 0] fun _ ↦ (1 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with h (hh : (0 : ℝ) < h)
      rw [hval0]
      unfold stlAndGt0Vec
      rw [stlAndGt0_perm ν (ofFn_constVec_add_smul_errVec_perm p h i),
          stlAndGt0_add_replicate_of_pos ν 0 p hh]
      simp only [↓reduceIte, add_sub_cancel_left]
      exact inv_mul_cancel₀ (ne_of_gt hh)
    have h1 : (((0 + 1 : ℕ) : ℝ)⁻¹) = 1 := by norm_num
    rw [h1]
    exact tendsto_const_nhds.congr' hcongr.symm
  | succ k =>
    have hcont_exp : ContinuousAt (fun h : ℝ ↦ Real.exp (-ν * (h / p))) 0 :=
      Real.continuous_exp.continuousAt.comp (continuousAt_const.mul (continuousAt_id.div_const p))
    have hden0 : Real.exp (-ν * ((0 : ℝ) / p)) + ((k + 1 : ℕ) : ℝ) = ((k + 1 + 1 : ℕ) : ℝ) := by
      simp only [zero_div, mul_zero, Real.exp_zero, Nat.cast_add, Nat.cast_one]
      ring
    have htend : Tendsto (fun h : ℝ ↦
        Real.exp (-ν * (h / p)) / (Real.exp (-ν * (h / p)) + ((k + 1 : ℕ) : ℝ)))
        (𝓝[>] 0) (𝓝 (((k + 1 + 1 : ℕ) : ℝ)⁻¹)) := by
      have hc : ContinuousAt (fun h : ℝ ↦
          Real.exp (-ν * (h / p)) / (Real.exp (-ν * (h / p)) + ((k + 1 : ℕ) : ℝ))) 0 := by
        refine hcont_exp.div (hcont_exp.add continuousAt_const) ?_
        rw [hden0]
        positivity
      have hlim0 : Tendsto (fun h : ℝ ↦
          Real.exp (-ν * (h / p)) / (Real.exp (-ν * (h / p)) + ((k + 1 : ℕ) : ℝ)))
          (𝓝 0) (𝓝 (((k + 1 + 1 : ℕ) : ℝ)⁻¹)) := by
        have hv : Real.exp (-ν * ((0 : ℝ) / p)) /
            (Real.exp (-ν * ((0 : ℝ) / p)) + ((k + 1 : ℕ) : ℝ)) = ((k + 1 + 1 : ℕ) : ℝ)⁻¹ := by
          rw [hden0, zero_div, mul_zero, Real.exp_zero, one_div]
        simpa only [hv] using hc.tendsto
      exact hlim0.mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : (0 : ℝ) < h)
    rw [hval0]
    unfold stlAndGt0Vec
    rw [stlAndGt0_perm ν (ofFn_constVec_add_smul_errVec_perm p h i),
        stlAndGt0_add_replicate_of_pos ν (k + 1) p hh]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hne : h ≠ 0 := ne_of_gt hh
    have hden_ne : Real.exp (-ν * (h / p)) + ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- Exact `HasDerivAt` certificate for `stlAndGt0Vec` at `constVec p` for all `p ≠ 0`. -/
theorem hasDerivAt_stlAndGt0Vec (ν : ℝ) {M : ℕ} {p : ℝ} (hp : p ≠ 0) (i : Fin (M + 1)) :
    HasDerivAt (fun h : ℝ ↦ stlAndGt0Vec ν (constVec p + h • errVec i))
      (((M + 1 : ℕ) : ℝ)⁻¹) 0 := by
  rw [hasDerivAt_partial_iff_tendsto]
  exact tendsto_nhdsNE_zero_of_lt_gt
    (shadowlifting_stl_and_gt0_cvg_at_left ν hp i)
    (shadowlifting_stl_and_gt0_cvg_at_right ν p i)

/-- Partial derivative of `stlAndGt0Vec` at `constVec p` equals `(M + 1)⁻¹` for all `p ≠ 0`
(Section 5.4). -/
theorem shadowlifting_stl_and_gt0 (ν : ℝ) {M : ℕ} {p : ℝ} (hp : p ≠ 0) (i : Fin (M + 1)) :
    partialDeriv (stlAndGt0Vec ν (M := M)) (constVec p) i = ((M + 1 : ℕ) : ℝ)⁻¹ :=
  partialDeriv_eq_of_hasDerivAt (hasDerivAt_stlAndGt0Vec ν hp i)

/-- Complete `HasDerivAt` certificate for the full piecewise STL conjunction `stlAndVec ν` at
`constVec p` for every `p ≠ 0` (combining both the `a_min < 0` and `a_min > 0` branches of
Section 5.4). -/
theorem hasDerivAt_stlAndVec (ν : ℝ) {M : ℕ} {p : ℝ} (hp : p ≠ 0) (i : Fin (M + 1)) :
    HasDerivAt (fun h : ℝ ↦ stlAndVec ν (constVec p + h • errVec i))
      (((M + 1 : ℕ) : ℝ)⁻¹) 0 := by
  rcases lt_or_gt_of_ne hp with hneg | hpos
  · refine (hasDerivAt_stlAndLt0Vec ν hp i).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (by linarith : (0 : ℝ) < -p)] with h (hh : h < -p)
    unfold stlAndVec stlAndLt0Vec
    have hperm := ofFn_constVec_add_smul_errVec_perm p h i
    rw [stlAnd_perm ν hperm, stlAndLt0_perm ν hperm]
    have hmin_lt : listMin (p + h) (List.replicate M p) < 0 := by
      have hle : listMin (p + h) (List.replicate M p) ≤ p + h :=
        listMin_le_of_mem List.mem_cons_self
      linarith
    exact stlAnd_cons_of_min_neg ν hmin_lt
  · refine (hasDerivAt_stlAndGt0Vec ν hp i).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (by linarith : -p < (0 : ℝ))] with h (hh : -p < h)
    unfold stlAndVec stlAndGt0Vec
    have hperm := ofFn_constVec_add_smul_errVec_perm p h i
    rw [stlAnd_perm ν hperm, stlAndGt0_perm ν hperm]
    have hmin_pos : 0 < listMin (p + h) (List.replicate M p) := by
      rw [lt_listMin_iff]
      intro x hx
      simp only [List.mem_cons, List.mem_replicate] at hx
      rcases hx with rfl | ⟨_, rfl⟩
      · linarith
      · exact hpos
    exact stlAnd_cons_of_min_pos ν hmin_pos

/-- Exact partial derivative of the full piecewise STL conjunction `stlAndVec ν` at `constVec p`
equals `(M + 1)⁻¹` for every `p ≠ 0` (Table 2, Section 5.4). -/
theorem shadowlifting_stl_and_eq (ν : ℝ) {M : ℕ} {p : ℝ} (hp : p ≠ 0) (i : Fin (M + 1)) :
    partialDeriv (stlAndVec ν (M := M)) (constVec p) i = ((M + 1 : ℕ) : ℝ)⁻¹ :=
  partialDeriv_eq_of_hasDerivAt (hasDerivAt_stlAndVec ν hp i)

/-- STL satisfies `ShadowLifting` (`p > 0`, Section 5.1 and Table 2). -/
theorem shadowlifting_stl (ν : ℝ) {M : ℕ} : ShadowLifting (stlAndVec ν (M := M)) := by
  rw [shadowLifting_iff]
  intro p hp i
  rw [shadowlifting_stl_and_eq ν hp.ne' i]
  positivity

/-- STL satisfies `ShadowLiftingOn Set.univ` (`p ≠ 0`, Definition 3 and Table 2). -/
theorem shadowlifting_stl_on_univ (ν : ℝ) {M : ℕ} :
    ShadowLiftingOn Set.univ (stlAndVec ν (M := M)) := by
  rw [shadowLiftingOn_iff]
  intro p _ hp i
  rw [shadowlifting_stl_and_eq ν hp i]
  positivity

/-! ### 6. Varnai et al.'s Impossibility Trade-Off (`main.tex:882-883`) -/

/-- Impossibility trade-off cited in Section 2.3 (`main.tex:882-883`, Varnai et al.):
no binary operation `f : ℝ × ℝ → ℝ` can simultaneously be idempotent, associative, Fréchet
differentiable at `(p, p)`, and have strictly positive partial derivatives at `(p, p)`. -/
theorem no_fderiv_idempotent_assoc_shadowLifting {f : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {p : ℝ}
    (hidem : ∀ x, f (x, x) = x)
    (hassoc : ∀ x y z, f (f (x, y), z) = f (x, f (y, z)))
    (hf : HasFDerivAt f L (p, p))
    (hpos₁ : 0 < L (1, 0)) (hpos₂ : 0 < L (0, 1)) : False := by
  have hdiag : HasDerivAt (fun x : ℝ ↦ f (x, x)) (L (1, 1)) p := by
    have hpair : HasDerivAt (fun x : ℝ ↦ (x, x)) (1, 1) p :=
      (hasDerivAt_id p).prodMk (hasDerivAt_id p)
    exact HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ ↦ (x, x)) p hf hpair
  have hdiag_id : HasDerivAt (fun x : ℝ ↦ f (x, x)) 1 p := by
    have heq : (fun x : ℝ ↦ f (x, x)) = id := funext hidem
    rw [heq]
    exact hasDerivAt_id p
  have hsum1 : L (1, 0) + L (0, 1) = 1 := by
    have hL11 : L (1, 1) = 1 := hdiag.unique hdiag_id
    have hadd : ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) := by ext <;> norm_num
    rw [hadd, map_add] at hL11
    exact hL11
  let g : ℝ → ℝ := fun x ↦ f (x, p)
  have hgp : g p = p := hidem p
  have hgg : ∀ x, g (g x) = g x := fun x ↦ by
    simp only [g, hassoc, hidem]
  have hg : HasDerivAt g (L (1, 0)) p := by
    have hpair : HasDerivAt (fun x : ℝ ↦ (x, p)) (1, 0) p :=
      (hasDerivAt_id p).prodMk (hasDerivAt_const p p)
    exact HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ ↦ (x, p)) p hf hpair
  have hgg_deriv : HasDerivAt (fun x ↦ g (g x)) (L (1, 0) * L (1, 0)) p := by
    have hg' : HasDerivAt g (L (1, 0)) (g p) := hgp.symm ▸ hg
    exact hg'.comp p hg
  have hgg_eq : HasDerivAt (fun x ↦ g (g x)) (L (1, 0)) p := by
    have heq : (fun x ↦ g (g x)) = g := funext hgg
    rw [heq]
    exact hg
  have hL1 : L (1, 0) = 1 := by
    have hsq : L (1, 0) * L (1, 0) = L (1, 0) := hgg_deriv.unique hgg_eq
    have hfac : L (1, 0) * (L (1, 0) - 1) = 0 := by linarith
    rcases mul_eq_zero.1 hfac with h0 | h1
    · linarith
    · linarith
  let k : ℝ → ℝ := fun z ↦ f (p, z)
  have hkp : k p = p := hidem p
  have hkk : ∀ z, k (k z) = k z := fun z ↦ by
    simp only [k, ← hassoc, hidem]
  have hk : HasDerivAt k (L (0, 1)) p := by
    have hpair : HasDerivAt (fun z : ℝ ↦ (p, z)) (0, 1) p :=
      (hasDerivAt_const p p).prodMk (hasDerivAt_id p)
    exact hf.comp_hasDerivAt p hpair
  have hkk_deriv : HasDerivAt (fun z ↦ k (k z)) (L (0, 1) * L (0, 1)) p := by
    have hk' : HasDerivAt k (L (0, 1)) (k p) := hkp.symm ▸ hk
    exact hk'.comp p hk
  have hkk_eq : HasDerivAt (fun z ↦ k (k z)) (L (0, 1)) p := by
    have heq : (fun z ↦ k (k z)) = k := funext hkk
    rw [heq]
    exact hk
  have hL2 : L (0, 1) = 1 := by
    have hsq : L (0, 1) * L (0, 1) = L (0, 1) := hkk_deriv.unique hkk_eq
    have hfac : L (0, 1) * (L (0, 1) - 1) = 0 := by linarith
    rcases mul_eq_zero.1 hfac with h0 | h1
    · linarith
    · linarith
  linarith

end Papers.arxiv_2403_13700
