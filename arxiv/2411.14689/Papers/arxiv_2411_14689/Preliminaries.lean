module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Allen Alexander, Bryan Dawson,
   "Hyperreal differentiation with an idempotent ultrafilter", arXiv:2411.14689,
   https://arxiv.org/abs/2411.14689v1, DOI: https://doi.org/10.4115/jla.2024.16.6. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.Nonstandard.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.MetricSpace.Basic

/-!
# Section 2: Hyperreal Preliminaries

Formalization of the preliminaries section of Samuel Allen Alexander and Bryan Dawson,
*"Hyperreal differentiation with an idempotent ultrafilter"* (`arXiv:2411.14689`), in Lean with
standard Lean axioms.

This module sets up the ultrafilter hyperreal field `HyperrealAt p` at an ultrafilter `p` on `ℝ`,
function germs `ofRealFun p f`, partial germs `partialGerm p D f` extended by `0` outside their
domains, existence of derivative germs `HasDerivGerm p f`, internal extensions
`nonstandardExt p f` and the canonical infinite hyperreal `omegaReal p`, and the two
ill-definedness counterexamples showing why `[f]' = [f']` fails for general free ultrafilters.

## Main declarations

- `Papers.arxiv_2411_14689.HyperrealAt`: the ultrafilter hyperreal field at `p : Ultrafilter ℝ`.
- `Papers.arxiv_2411_14689.ofRealFun`: the hyperreal germ `[f]_p` represented by `f : ℝ → ℝ`,
  together with `ofRealFun_def`, `ofRealFun_eq_iff`, `ofRealFun_add`, `ofRealFun_sub`,
  `ofRealFun_mul`, `ofRealFun_neg`, and `ofRealFun_const`.
- `Papers.arxiv_2411_14689.HasGermAt`, `Papers.arxiv_2411_14689.partialGerm`,
  `Papers.arxiv_2411_14689.subtypeGerm`, `Papers.arxiv_2411_14689.HasDerivGerm`,
  `Papers.arxiv_2411_14689.exists_Ioo_differentiableAt_of_hasDerivGerm`,
  `Papers.arxiv_2411_14689.partialGerm_deriv_eq`: partial and subtype function germs extended
  by `0` outside their domain, existence of differentiable points in `(0, ε)` for right-zero-limit
  ultrafilters, and identification of the derivative germ with `ofRealFun p (deriv f)`.
- `Papers.arxiv_2411_14689.nonstandardExt`, `Papers.arxiv_2411_14689.omegaReal`,
  `Papers.arxiv_2411_14689.ofRealFun_eq_nonstandardExt_omegaReal`,
  `Papers.arxiv_2411_14689.omegaReal_ne_ofReal`: internal function extensions, the canonical
  hyperreal `Ω = [id]_p`, the identity `[f]_p = *f(Ω)`, and `Ω ∉ ℝ` for free ultrafilters.
- `Papers.arxiv_2411_14689.exists_free_ultrafilter_deriv_ne`,
  `Papers.arxiv_2411_14689.exists_eq_germ_not_hasDerivGerm`: ill-definedness of naive hyperreal
  differentiation on everywhere-differentiable functions and on general functions with derivative
  germs.

## Source correspondence

- `main.tex` (`\section{Preliminaries}`):
  - `\label{hyperrealsdefn}`: `HyperrealAt`, `ofRealFun`.
  - `\label{undefdconvention}`: `HasGermAt`, `partialGerm`, `subtypeGerm`, `HasDerivGerm`,
    `exists_Ioo_differentiableAt_of_hasDerivGerm`, `partialGerm_deriv_eq`.
  - `\label{illdefdprop}`: `exists_free_ultrafilter_deriv_ne`, `exists_eq_germ_not_hasDerivGerm`.

## Formalization notes

- Preceding `\label{firsttheorem}` (`main.tex:290–293`), the prose
  remark states that for `p ∈ 0⁺`, `[f']_p` exists iff every `(0, ε)` contains a point where `f`
  is differentiable. The forward implication holds (`exists_Ioo_differentiableAt_of_hasDerivGerm`),
  while the converse fails even for idempotent `p ∈ 0⁺`
  (`Papers.arxiv_2411_14689.counterexample_dense_diff_not_mem_idempotent`).
-/

public section

namespace Papers.arxiv_2411_14689

/-- The hyperreal field constructed from an ultrafilter `p` on `ℝ`. -/
abbrev HyperrealAt (p : Ultrafilter ℝ) : Type :=
  Filter.Germ.HyperrealOn p

/-- The hyperreal germ `[f]_p` represented by a function `f : ℝ → ℝ`. -/
@[expose]
def ofRealFun (p : Ultrafilter ℝ) (f : ℝ → ℝ) : HyperrealAt p :=
  Filter.Germ.HyperrealOn.ofFun p f

/-- Definitional unfolding of `ofRealFun`. -/
theorem ofRealFun_def (p : Ultrafilter ℝ) (f : ℝ → ℝ) :
    ofRealFun p f = Filter.Germ.HyperrealOn.ofFun p f :=
  rfl

/-- Two functions represent the same hyperreal at `p` if and only if they agree `p`-almost
everywhere. -/
@[simp, grind =]
theorem ofRealFun_eq_iff (p : Ultrafilter ℝ) (f g : ℝ → ℝ) :
    ofRealFun p f = ofRealFun p g ↔ ∀ᶠ x in p, f x = g x :=
  Filter.Germ.ofFun_eq_iff p f g

/-- Hyperreal germ representation commutes with pointwise addition. -/
@[simp, grind =]
theorem ofRealFun_add (p : Ultrafilter ℝ) (f g : ℝ → ℝ) :
    ofRealFun p (f + g) = ofRealFun p f + ofRealFun p g :=
  rfl

/-- Hyperreal germ representation commutes with pointwise subtraction. -/
@[simp, grind =]
theorem ofRealFun_sub (p : Ultrafilter ℝ) (f g : ℝ → ℝ) :
    ofRealFun p (f - g) = ofRealFun p f - ofRealFun p g :=
  rfl

/-- Hyperreal germ representation commutes with pointwise multiplication. -/
@[simp, grind =]
theorem ofRealFun_mul (p : Ultrafilter ℝ) (f g : ℝ → ℝ) :
    ofRealFun p (f * g) = ofRealFun p f * ofRealFun p g :=
  rfl

/-- Hyperreal germ representation commutes with pointwise negation. -/
@[simp, grind =]
theorem ofRealFun_neg (p : Ultrafilter ℝ) (f : ℝ → ℝ) :
    ofRealFun p (-f) = -ofRealFun p f :=
  rfl

/-- Hyperreal germ representation sends constant functions to embedded real numbers. -/
@[simp]
theorem ofRealFun_const (p : Ultrafilter ℝ) (c : ℝ) :
    ofRealFun p (fun _ ↦ c) = Filter.Germ.ofReal p c :=
  rfl

/-- Predicate expressing that a partial function with domain `D : Set ℝ` has a well-defined germ
along `p`, namely `D ∈ p`. -/
@[expose]
def HasGermAt (p : Ultrafilter ℝ) (D : Set ℝ) : Prop :=
  D ∈ p

/-- Definitional unfolding of `HasGermAt`. -/
theorem hasGermAt_def (p : Ultrafilter ℝ) (D : Set ℝ) : HasGermAt p D ↔ D ∈ p :=
  Iff.rfl

/-- A domain `D` has a germ at `p` if and only if `D ∈ p`. -/
@[simp, grind =]
theorem hasGermAt_iff (p : Ultrafilter ℝ) (D : Set ℝ) : HasGermAt p D ↔ D ∈ p :=
  Iff.rfl

/-- The hyperreal germ of a partial function `f` defined on `D : Set ℝ`, extended by `0` outside
`D`. -/
noncomputable def partialGerm (p : Ultrafilter ℝ) (D : Set ℝ) (f : ℝ → ℝ) : HyperrealAt p :=
  by classical exact ofRealFun p (fun x ↦ if x ∈ D then f x else 0)

/-- Definitional unfolding of `partialGerm`. -/
theorem partialGerm_def (p : Ultrafilter ℝ) (D : Set ℝ) (f : ℝ → ℝ) :
    partialGerm p D f = by classical exact ofRealFun p (fun x ↦ if x ∈ D then f x else 0) := by
  rfl

/-- Partial germs depend only on the values of the function on its domain `D`. -/
theorem partialGerm_congr {p : Ultrafilter ℝ} {D : Set ℝ} {f g : ℝ → ℝ}
    (h : ∀ x ∈ D, f x = g x) : partialGerm p D f = partialGerm p D g := by
  classical
  rw [partialGerm_def, partialGerm_def]
  congr 1
  ext x
  split_ifs with hx
  · exact h x hx
  · rfl

/-- The hyperreal germ of a subtype function `f : D → ℝ` (`D : Set ℝ`), extended by `0` outside
`D`. -/
noncomputable def subtypeGerm (p : Ultrafilter ℝ) {D : Set ℝ} (f : D → ℝ) : HyperrealAt p :=
  by classical exact ofRealFun p (fun x ↦ if hx : x ∈ D then f ⟨x, hx⟩ else 0)

/-- Definitional unfolding of `subtypeGerm`. -/
theorem subtypeGerm_def (p : Ultrafilter ℝ) {D : Set ℝ} (f : D → ℝ) :
    subtypeGerm p f =
      by classical exact ofRealFun p (fun x ↦ if hx : x ∈ D then f ⟨x, hx⟩ else 0) := by
  rfl

/-- `subtypeGerm p f` coincides with `partialGerm p D` applied to its zero-extension outside
`D`. -/
theorem subtypeGerm_eq_partialGerm (p : Ultrafilter ℝ) {D : Set ℝ} (f : D → ℝ) :
    subtypeGerm p f =
      partialGerm p D (fun x ↦ by classical exact if hx : x ∈ D then f ⟨x, hx⟩ else 0) := by
  classical
  rw [subtypeGerm_def, partialGerm_def]
  congr 1
  ext x
  split_ifs with hx
  · rfl
  · rfl

/-- A partial germ `partialGerm p D F` equals `subtypeGerm p f` whenever `F` agrees with `f`
on `D`. -/
theorem partialGerm_eq_subtypeGerm {p : Ultrafilter ℝ} {D : Set ℝ} {F : ℝ → ℝ} {f : D → ℝ}
    (h : ∀ (x : ℝ) (hx : x ∈ D), F x = f ⟨x, hx⟩) :
    partialGerm p D F = subtypeGerm p f := by
  rw [subtypeGerm_eq_partialGerm]
  refine partialGerm_congr fun x hx ↦ ?_
  classical
  simp [hx, h x hx]

/-- `subtypeGerm p f` equals `partialGerm p D F` whenever `F` agrees with `f` on `D`. -/
theorem subtypeGerm_eq_partialGerm_of_eq {p : Ultrafilter ℝ} {D : Set ℝ}
    {f : D → ℝ} {F : ℝ → ℝ} (h : ∀ (x : ℝ) (hx : x ∈ D), F x = f ⟨x, hx⟩) :
    subtypeGerm p f = partialGerm p D F :=
  (partialGerm_eq_subtypeGerm h).symm

/-- Subtype germs depend only on the values of the function on `D`. -/
theorem subtypeGerm_congr {p : Ultrafilter ℝ} {D : Set ℝ} {f g : D → ℝ}
    (h : ∀ x : D, f x = g x) : subtypeGerm p f = subtypeGerm p g := by
  classical
  rw [subtypeGerm_def, subtypeGerm_def]
  congr 1
  ext x
  split_ifs with hx
  · exact h ⟨x, hx⟩
  · rfl

/-- When `D ∈ p`, `partialGerm p D F` equals `ofRealFun p F`. -/
theorem partialGerm_eq_ofRealFun {p : Ultrafilter ℝ} {D : Set ℝ} (hD : D ∈ p) (F : ℝ → ℝ) :
    partialGerm p D F = ofRealFun p F := by
  classical
  rw [partialGerm_def, ofRealFun_eq_iff]
  filter_upwards [hD] with x hx
  simp [hx]

/-- When `D ∈ p` and `F` agrees with `f` on `D`, `subtypeGerm p f` equals `ofRealFun p F`. -/
theorem subtypeGerm_eq_ofRealFun {p : Ultrafilter ℝ} {D : Set ℝ} (hD : D ∈ p)
    {f : D → ℝ} {F : ℝ → ℝ} (h : ∀ (x : ℝ) (hx : x ∈ D), F x = f ⟨x, hx⟩) :
    subtypeGerm p f = ofRealFun p F := by
  rw [subtypeGerm_eq_partialGerm_of_eq h, partialGerm_eq_ofRealFun hD F]

/-- Predicate expressing that the derivative germ `[f']_p` exists, i.e. the set of points where
`f` is differentiable belongs to `p`. -/
@[expose]
def HasDerivGerm (p : Ultrafilter ℝ) (f : ℝ → ℝ) : Prop :=
  {x : ℝ | DifferentiableAt ℝ f x} ∈ p

/-- Definitional unfolding of `HasDerivGerm`. -/
theorem hasDerivGerm_def (p : Ultrafilter ℝ) (f : ℝ → ℝ) :
    HasDerivGerm p f ↔ {x : ℝ | DifferentiableAt ℝ f x} ∈ p :=
  Iff.rfl

/-- `HasDerivGerm p f` holds if and only if `{x : ℝ | DifferentiableAt ℝ f x} ∈ p`. -/
theorem hasDerivGerm_iff (p : Ultrafilter ℝ) (f : ℝ → ℝ) :
    HasDerivGerm p f ↔ {x : ℝ | DifferentiableAt ℝ f x} ∈ p :=
  Iff.rfl

/-- For a right-zero-limit ultrafilter `p` on `ℝ`, if `[f']_p` exists then every punctured
right neighborhood `(0, ε)` contains a point where `f` is differentiable. -/
theorem exists_Ioo_differentiableAt_of_hasDerivGerm {p : Ultrafilter ℝ}
    (hp0 : Ultrafilter.IsRightZeroLimit p) {f : ℝ → ℝ} (hf : HasDerivGerm p f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) ε, DifferentiableAt ℝ f δ :=
  Filter.nonempty_of_mem (Filter.inter_mem (hp0 ε hε) hf)

/-- The partial germ of `deriv f` restricted to the differentiability locus of `f` coincides with
`ofRealFun p (deriv f)` because `deriv f` vanishes at points of non-differentiability. -/
theorem partialGerm_deriv_eq (p : Ultrafilter ℝ) (f : ℝ → ℝ) :
    partialGerm p {x : ℝ | DifferentiableAt ℝ f x} (deriv f) = ofRealFun p (deriv f) := by
  rw [partialGerm_def]
  congr 1
  ext x
  split_ifs with hx
  · rfl
  · exact (deriv_zero_of_not_differentiableAt hx).symm

/-- The nonstandard extension `*f : HyperrealAt p → HyperrealAt p` of a function `f : ℝ → ℝ`. -/
@[expose]
def nonstandardExt (p : Ultrafilter ℝ) (f : ℝ → ℝ) : HyperrealAt p → HyperrealAt p :=
  Filter.Germ.nonstandardMap p f

/-- Definitional unfolding of `nonstandardExt`. -/
theorem nonstandardExt_def (p : Ultrafilter ℝ) (f : ℝ → ℝ) :
    nonstandardExt p f = Filter.Germ.nonstandardMap p f :=
  rfl

/-- Action of the nonstandard extension `nonstandardExt p f` on a germ `ofRealFun p g`. -/
@[simp, grind =]
theorem nonstandardExt_ofRealFun (p : Ultrafilter ℝ) (f g : ℝ → ℝ) :
    nonstandardExt p f (ofRealFun p g) = ofRealFun p (f ∘ g) :=
  rfl

/-- The canonical infinite hyperreal `Ω = [id]_p` represented by the identity function on `ℝ`. -/
@[expose]
def omegaReal (p : Ultrafilter ℝ) : HyperrealAt p :=
  ofRealFun p id

/-- Definitional unfolding of `omegaReal`. -/
theorem omegaReal_def (p : Ultrafilter ℝ) : omegaReal p = ofRealFun p id :=
  rfl

/-- For every `f : ℝ → ℝ`, the hyperreal germ `[f]_p` equals `*f(Ω)`. -/
theorem ofRealFun_eq_nonstandardExt_omegaReal (p : Ultrafilter ℝ) (f : ℝ → ℝ) :
    ofRealFun p f = nonstandardExt p f (omegaReal p) :=
  rfl

/-- For any free ultrafilter `p` on `ℝ`, the canonical hyperreal `Ω = [id]_p` is not a standard
real number. -/
theorem omegaReal_ne_ofReal {p : Ultrafilter ℝ} (hp : Ultrafilter.IsFree p) (r : ℝ) :
    omegaReal p ≠ Filter.Germ.ofReal p r := by
  intro h
  rw [omegaReal_def, ← ofRealFun_const, ofRealFun_eq_iff] at h
  rw [Ultrafilter.isFree_iff_singleton_notMem] at hp
  have hmem : ({r} : Set ℝ) ∈ p := by
    filter_upwards [h] with x hx
    exact hx
  exact hp r hmem

/-- There exist a free ultrafilter `p` on `ℝ` and everywhere-differentiable functions `f, g` such
that `[f]_p = [g]_p` while `[f']_p ≠ [g']_p`. -/
theorem exists_free_ultrafilter_deriv_ne :
    ∃ p : Ultrafilter ℝ, Ultrafilter.IsFree p ∧
      ∃ f g : ℝ → ℝ, Differentiable ℝ f ∧ Differentiable ℝ g ∧
        ofRealFun p f = ofRealFun p g ∧ ofRealFun p (deriv f) ≠ ofRealFun p (deriv g) := by
  let q : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
  let p : Ultrafilter ℝ := q.map Nat.cast
  have hp_free : Ultrafilter.IsFree p := by
    rw [Ultrafilter.isFree_iff_singleton_notMem]
    intro a ha
    obtain ⟨N, hN⟩ := exists_nat_gt a
    have h1 : (Nat.cast : ℕ → ℝ) ⁻¹' {a} ∈ q := ha
    have h2 : Set.Ici N ∈ q := Ultrafilter.of_le Filter.atTop (Filter.Ici_mem_atTop N)
    have hempty : ((Nat.cast : ℕ → ℝ) ⁻¹' {a} ∩ Set.Ici N) = ∅ := by
      ext m
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ici,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl hm
      have hNm : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      linarith
    have hmem := Filter.inter_mem h1 h2
    rw [hempty] at hmem
    exact q.empty_notMem hmem
  have hnat_mem : Set.range (Nat.cast : ℕ → ℝ) ∈ p :=
    Filter.mem_map.mpr (Filter.univ_mem' fun n ↦ ⟨n, rfl⟩)
  let f : ℝ → ℝ := fun _ ↦ 0
  let g : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * x)
  have hf_diff : Differentiable ℝ f := differentiable_const 0
  have hg_diff : Differentiable ℝ g :=
    Real.differentiable_sin.comp (differentiable_id.const_mul Real.pi)
  have hfg_eq : ofRealFun p f = ofRealFun p g := by
    rw [ofRealFun_eq_iff]
    filter_upwards [hnat_mem] with x hx
    rcases hx with ⟨n, rfl⟩
    simp [f, g, mul_comm Real.pi (n : ℝ), Real.sin_nat_mul_pi]
  have hderiv_ne : ofRealFun p (deriv f) ≠ ofRealFun p (deriv g) := by
    intro heq
    rw [ofRealFun_eq_iff] at heq
    have hmem := Filter.inter_mem heq hnat_mem
    have hempty : ({x : ℝ | deriv f x = deriv g x} ∩ Set.range (Nat.cast : ℕ → ℝ)) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_range,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro hdx ⟨n, rfl⟩
      have hdf : deriv f (n : ℝ) = 0 := deriv_const (n : ℝ) 0
      have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi (n : ℝ) := by
        simpa using (hasDerivAt_id (n : ℝ)).const_mul Real.pi
      have hsin : HasDerivAt g (Real.cos (Real.pi * (n : ℝ)) * Real.pi) (n : ℝ) :=
        (Real.hasDerivAt_sin (Real.pi * (n : ℝ))).comp (n : ℝ) hlin
      have hdg : deriv g (n : ℝ) = (-1 : ℝ) ^ n * Real.pi := by
        rw [hsin.deriv, mul_comm Real.pi (n : ℝ), Real.cos_nat_mul_pi]
      rw [hdf, hdg] at hdx
      have hne : (-1 : ℝ) ^ n * Real.pi ≠ 0 :=
        mul_ne_zero (pow_ne_zero n (by norm_num)) Real.pi_ne_zero
      exact hne hdx.symm
    rw [hempty] at hmem
    exact p.empty_notMem hmem
  exact ⟨p, hp_free, f, g, hf_diff, hg_diff, hfg_eq, hderiv_ne⟩

private lemma not_continuousAt_indicator_of_dense_of_dense_compl {A : Set ℝ}
    (hA : Dense A) (hAc : Dense Aᶜ) (x : ℝ) :
    ¬ ContinuousAt (fun y : ℝ ↦ by classical exact if y ∈ A then (1 : ℝ) else 0) x := by
  classical
  intro hcont
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont (1 / 2) (by norm_num)
  by_cases hx : x ∈ A
  · obtain ⟨y, hyx, hyAc⟩ := Metric.dense_iff.mp hAc x δ hδ
    have hy : y ∉ A := hyAc
    have hlt := hball (Metric.mem_ball.mp hyx)
    simp only [hx, hy, ↓reduceIte, Real.dist_eq, zero_sub, abs_neg, abs_one] at hlt
    norm_num at hlt
  · obtain ⟨y, hyx, hyA⟩ := Metric.dense_iff.mp hA x δ hδ
    have hlt := hball (Metric.mem_ball.mp hyx)
    simp only [hx, hyA, ↓reduceIte, Real.dist_eq, sub_zero, abs_one] at hlt
    norm_num at hlt

/-- For every free ultrafilter `p` on `ℝ` and every function `f : ℝ → ℝ` whose derivative germ
exists, there exists `g : ℝ → ℝ` with `[f]_p = [g]_p` whose derivative germ does not exist. -/
theorem exists_eq_germ_not_hasDerivGerm :
    ∀ p : Ultrafilter ℝ, Ultrafilter.IsFree p →
      ∀ f : ℝ → ℝ, HasDerivGerm p f →
        ∃ g : ℝ → ℝ, ofRealFun p f = ofRealFun p g ∧ ¬ HasDerivGerm p g := by
  classical
  intro p hp f hf
  let D : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  have hD : Dense D := Rat.denseRange_cast
  have hDc_eq : Dᶜ = {x : ℝ | Irrational x} := by
    ext x
    simp [D, Irrational]
  have hDc : Dense Dᶜ := by
    rw [hDc_eq]
    exact dense_irrational
  suffices h : ∀ A : Set ℝ, Dense A → Dense Aᶜ → Aᶜ ∈ p →
      ∃ g : ℝ → ℝ, ofRealFun p f = ofRealFun p g ∧ ¬ HasDerivGerm p g by
    rcases Ultrafilter.mem_or_compl_mem p D with hDp | hDcp
    · exact h Dᶜ hDc (by simpa using hD) (by simpa using hDp)
    · exact h D hD hDc hDcp
  intro A hA hAc hAcp
  let χA : ℝ → ℝ := fun x ↦ if x ∈ A then 1 else 0
  let g : ℝ → ℝ := fun x ↦ f x + χA x
  refine ⟨g, ?_, ?_⟩
  · rw [ofRealFun_eq_iff]
    filter_upwards [hAcp] with x hx
    have hxA : x ∉ A := hx
    simp [g, χA, hxA]
  · intro hg
    have hmem : ({x : ℝ | DifferentiableAt ℝ g x} ∩ {x : ℝ | DifferentiableAt ℝ f x}) ∈ p :=
      Filter.inter_mem hg hf
    obtain ⟨x, hgx, hfx⟩ := p.nonempty_of_mem hmem
    have hsub : DifferentiableAt ℝ (fun y ↦ g y - f y) x := hgx.sub hfx
    have hfun : (fun y ↦ g y - f y) = χA := by
      ext y
      simp [g]
    rw [hfun] at hsub
    exact not_continuousAt_indicator_of_dense_of_dense_compl hA hAc x hsub.continuousAt

end Papers.arxiv_2411_14689

end
