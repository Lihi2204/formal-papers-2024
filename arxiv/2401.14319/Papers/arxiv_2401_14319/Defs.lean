module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Katz, Ben Sela, "A Quantum
   "Lifting Theorem" for Constructions of Pseudorandom Generators from Random Oracles",
   arXiv:2401.14319, https://arxiv.org/abs/2401.14319. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueAdversary
public import CslibFrontier.Foundations.Quantum.Measurement.Readout
public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option

/-!
# Core Definitions for Quantum Lifting of PRGs from Random Oracles (`arXiv:2401.14319`)

This module defines the mathematical models and security experiments from Sections 2 and 3 of
Jonathan Katz and Ben Sela, *"A Quantum 'Lifting Theorem' for Constructions of Pseudorandom
Generators from Random Oracles"* (`arXiv:2401.14319`, `main.tex:147–440`):

## Main definitions

* `Papers.arxiv_2401_14319.Oracle`, `PartialFunc`: total oracles `H : {0,1}^n → {0,1}^m` and
  partial functions `h : {0,1}^n → Option {0,1}^m` with domain `dom`, consistency `Consistent`,
  reprogramming `reprogram` (`H^{(f)}`), restriction difference `sdiffPartial` (`τ \ h`), and
  union `unionPartial` (`f ∪ g`).
* `Papers.arxiv_2401_14319.QuantumOracleAlg`: quantum oracle algorithms built directly on
  `Cslib.Quantum.ValueState`, `Cslib.Quantum.runValue`, `Cslib.Quantum.addStep` (bitwise XOR
  oracle `|x⟩|y⟩ ↦ |x⟩|y ⊕ H(x)⟩`), `Cslib.Quantum.querySlice`, and `Cslib.Quantum.measureOut`.
* `Papers.arxiv_2401_14319.IsDeltaDeterministic`, `DeltaEquiv`: `δ`-deterministic quantum
  oracle algorithms (`main.tex:239–254`) and `δ`-equivalence `≃_δ`.
* `Papers.arxiv_2401_14319.ClassicalQueryTree`, `ClassicalDetAlg`, `ClassicalRandAlg`:
  deterministic and randomized classical oracle query algorithms with exact query transcripts and
  query counts.
* `Papers.arxiv_2401_14319.prgExp`, `randExp`, `prgAdvantage`, `condOracle`, `condTranscript`:
  PRG distinguishing games and conditional oracle/transcript distributions `O_g`, `O_{g,h}`,
  `T_g`, `T_{g,h}` (`main.tex:262–267, 344–440`).
-/

public section

namespace Papers.arxiv_2401_14319

open Cslib Cslib.Quantum Cslib.Probability Finset
open scoped BigOperators ENNReal

/-! ### Oracles and partial functions (`main.tex:149–160`) -/

/-- Total oracle functions `Func_{n,m} = {H : {0,1}^n → {0,1}^m}` (`main.tex:151`). -/
abbrev Oracle (n m : ℕ) : Type := BitString n → BitString m

/-- Partial functions from `{0,1}^n` to `{0,1}^m` (`main.tex:151–159`). -/
abbrev PartialFunc (n m : ℕ) : Type := BitString n → Option (BitString m)

section PartialFuncAPI

variable {n m : ℕ}

/-- The empty partial function with empty domain. -/
@[expose] def emptyPartial : PartialFunc n m := fun _ ↦ none

/-- The domain `D_h = {x ∈ {0,1}^n | h(x) is defined}` of a partial function `h`. -/
def dom (h : PartialFunc n m) : Finset (BitString n) :=
  Finset.univ.filter fun x ↦ (h x).isSome

/-- Membership characterization for the domain of a partial function. -/
theorem mem_dom_iff {h : PartialFunc n m} {x : BitString n} :
    x ∈ dom h ↔ (h x).isSome := by
  simp [dom]

/-- Membership in `dom h` expressed existentially. -/
theorem mem_dom_iff_exists {h : PartialFunc n m} {x : BitString n} :
    x ∈ dom h ↔ ∃ y, h x = some y := by
  simp [dom, Option.isSome_iff_exists]

/-- The empty partial function has empty domain. -/
@[simp] theorem dom_emptyPartial : dom (emptyPartial : PartialFunc n m) = ∅ := by
  ext x
  simp [dom, emptyPartial]

/-- Updating a partial function at a single point `x` with value `y`. -/
def updatePartial (h : PartialFunc n m) (x : BitString n) (y : BitString m) :
    PartialFunc n m :=
  Function.update h x (some y)

/-- Evaluating `updatePartial` at the updated point returns `some y`. -/
@[simp] theorem updatePartial_self (h : PartialFunc n m) (x : BitString n) (y : BitString m) :
    updatePartial h x y x = some y := by
  simp [updatePartial]

/-- Evaluating `updatePartial` at another point leaves `h` unchanged. -/
theorem updatePartial_of_ne (h : PartialFunc n m) {x x' : BitString n} (hx : x' ≠ x)
    (y : BitString m) : updatePartial h x y x' = h x' := by
  simp [updatePartial, hx]

/-- The domain of `updatePartial h x y` inserts `x` into `dom h`. -/
@[simp] theorem dom_updatePartial (h : PartialFunc n m) (x : BitString n) (y : BitString m) :
    dom (updatePartial h x y) = insert x (dom h) := by
  ext z
  by_cases hz : z = x
  · subst hz
    simp [mem_dom_iff]
  · simp [mem_dom_iff, updatePartial_of_ne h hz, hz]

/-- A total oracle `H` is consistent with a partial function `h` (`H ∈ Func_{n,m}(h)`,
`main.tex:152`) iff `H(x) = y` whenever `h(x) = some y`. -/
def Consistent (H : Oracle n m) (h : PartialFunc n m) : Prop :=
  ∀ x y, h x = some y → H x = y

/-- Characterization of `Consistent H h`. -/
theorem consistent_iff {H : Oracle n m} {h : PartialFunc n m} :
    Consistent H h ↔ ∀ x y, h x = some y → H x = y := by
  rfl

/-- Applying consistency at a defined point. -/
theorem Consistent.apply {H : Oracle n m} {h : PartialFunc n m} (hc : Consistent H h)
    {x : BitString n} {y : BitString m} (hxy : h x = some y) : H x = y :=
  hc x y hxy

/-- Decidability of oracle consistency on finite domains. -/
instance instDecidableConsistent (H : Oracle n m) (h : PartialFunc n m) :
    Decidable (Consistent H h) :=
  inferInstanceAs (Decidable (∀ x y, h x = some y → H x = y))

/-- Every oracle is consistent with the empty partial function. -/
@[simp] theorem consistent_emptyPartial (H : Oracle n m) : Consistent H emptyPartial := by
  intro x y hxy
  simp [emptyPartial] at hxy

/-- Consistency characterization for `updatePartial`. -/
theorem consistent_updatePartial_iff {H : Oracle n m} {h : PartialFunc n m}
    {x : BitString n} {y : BitString m} :
    Consistent H (updatePartial h x y) ↔ H x = y ∧ ∀ z w, z ≠ x → h z = some w → H z = w := by
  constructor
  · intro hcons
    refine ⟨hcons x y (updatePartial_self h x y), fun z w hz hzw ↦ ?_⟩
    exact hcons z w (by rw [updatePartial_of_ne h hz]; exact hzw)
  · rintro ⟨hxy, hrest⟩ z w hzw
    by_cases hz : z = x
    · subst hz
      simp only [updatePartial_self, Option.some.injEq] at hzw
      exact hzw ▸ hxy
    · rw [updatePartial_of_ne h hz] at hzw
      exact hrest z w hz hzw

/-- If `H` is consistent with `h`, then `H` is consistent with `updatePartial h x (H x)`. -/
theorem consistent_updatePartial_of_consistent {H : Oracle n m} {h : PartialFunc n m}
    (hcons : Consistent H h) (x : BitString n) :
    Consistent H (updatePartial h x (H x)) := by
  rw [consistent_updatePartial_iff]
  exact ⟨rfl, fun z w _ hzw ↦ hcons z w hzw⟩

/-- The finite set `Func_{n,m}(h)` of all oracles consistent with `h` (`main.tex:152`). -/
def consistentFinset (h : PartialFunc n m) : Finset (Oracle n m) :=
  Finset.univ.filter fun H ↦ Consistent H h

/-- Filter characterization of `consistentFinset h`. -/
theorem consistentFinset_eq_filter (h : PartialFunc n m) :
    consistentFinset h = Finset.univ.filter fun H ↦ Consistent H h := by
  rfl

/-- Membership characterization for `consistentFinset h`. -/
@[simp] theorem mem_consistentFinset {H : Oracle n m} {h : PartialFunc n m} :
    H ∈ consistentFinset h ↔ Consistent H h := by
  simp [consistentFinset]

/-- Every partial function admits at least one consistent total oracle. -/
theorem consistentFinset_nonempty (h : PartialFunc n m) : (consistentFinset h).Nonempty := by
  refine ⟨fun x ↦ (h x).getD 0, ?_⟩
  rw [mem_consistentFinset]
  intro x y hxy
  simp [hxy]

/-- The uniform distribution over all oracles `O` on `Func_{n,m}` (`main.tex:351`). -/
noncomputable def uniformOracle (n m : ℕ) : PMF (Oracle n m) :=
  PMF.uniformOfFintype (Oracle n m)

/-- Point mass of `uniformOracle n m`. -/
@[simp] theorem uniformOracle_apply (n m : ℕ) (H : Oracle n m) :
    uniformOracle n m H = (Fintype.card (Oracle n m) : ℝ≥0∞)⁻¹ := by
  simp [uniformOracle]

/-- The uniform distribution over `Func_{n,m}(h)` (`main.tex:467`). -/
noncomputable def uniformConsistent (h : PartialFunc n m) : PMF (Oracle n m) :=
  PMF.uniformOfFinset (consistentFinset h) (consistentFinset_nonempty h)

/-- Point mass of `uniformConsistent h`. -/
theorem uniformConsistent_apply (h : PartialFunc n m) (H : Oracle n m) :
    uniformConsistent h H =
      if Consistent H h then ((consistentFinset h).card : ℝ≥0∞)⁻¹ else 0 := by
  simp [uniformConsistent, PMF.uniformOfFinset_apply]

/-- Oracle reprogramming `H^{(f)}` (`main.tex:153–158`): equals `f(x)` on `D_f` and `H(x)`
otherwise. -/
def reprogram (H : Oracle n m) (f : PartialFunc n m) : Oracle n m :=
  fun x ↦ (f x).getD (H x)

/-- Reprogramming at a point in `D_f` returns `f`'s value. -/
theorem reprogram_of_some (H : Oracle n m) {f : PartialFunc n m} {x : BitString n}
    {y : BitString m} (hfx : f x = some y) : reprogram H f x = y := by
  simp [reprogram, hfx]

/-- Reprogramming at a point outside `D_f` returns `H(x)`. -/
theorem reprogram_of_none (H : Oracle n m) {f : PartialFunc n m} {x : BitString n}
    (hfx : f x = none) : reprogram H f x = H x := by
  simp [reprogram, hfx]

/-- Reprogramming with the empty partial function leaves `H` unchanged. -/
@[simp] theorem reprogram_emptyPartial (H : Oracle n m) :
    reprogram H emptyPartial = H := by
  funext x
  simp [reprogram, emptyPartial]

/-- If `reprogram H f x ≠ H x`, then `x` lies in the domain of `f`. -/
theorem mem_dom_of_reprogram_ne {H : Oracle n m} {f : PartialFunc n m} {x : BitString n}
    (hne : reprogram H f x ≠ H x) : x ∈ dom f := by
  rw [mem_dom_iff_exists]
  cases hfx : f x with
  | none => exact absurd (reprogram_of_none H hfx) hne
  | some y => exact ⟨y, rfl⟩

/-- Reprogramming `H` by `f` is always consistent with `f`. -/
theorem consistent_reprogram (H : Oracle n m) (f : PartialFunc n m) :
    Consistent (reprogram H f) f := by
  intro x y hxy
  exact reprogram_of_some H hxy

/-- Restricting a partial function `τ` to the complement of `D_h` (`τ \ h`, `main.tex:508`). -/
def sdiffPartial (τ h : PartialFunc n m) : PartialFunc n m :=
  fun x ↦ if (h x).isSome then none else τ x

/-- Domain of `sdiffPartial τ h` is `dom τ \ dom h`. -/
@[simp] theorem dom_sdiffPartial (τ h : PartialFunc n m) :
    dom (sdiffPartial τ h) = dom τ \ dom h := by
  ext x
  by_cases hx : (h x).isSome
  · simp [mem_dom_iff, sdiffPartial, hx]
  · simp [mem_dom_iff, sdiffPartial, hx]

/-- Restriction of a total oracle `H` to the complement of `D_h` (`H \ h`, `main.tex:159`). -/
def oracleDiff (H : Oracle n m) (h : PartialFunc n m) : PartialFunc n m :=
  fun x ↦ if (h x).isSome then none else some (H x)

/-- Two partial functions are compatible if they agree on every point where both are defined
(`main.tex:159`). -/
def Compatible (f g : PartialFunc n m) : Prop :=
  ∀ x y₁ y₂, f x = some y₁ → g x = some y₂ → y₁ = y₂

/-- Union `f ∪ g` of partial functions (`main.tex:159`), preferring `f` on overlap. -/
def unionPartial (f g : PartialFunc n m) : PartialFunc n m :=
  fun x ↦ (f x).or (g x)

/-- Pointwise evaluation of `unionPartial f g`. -/
theorem unionPartial_apply (f g : PartialFunc n m) (x : BitString n) :
    unionPartial f g x = (f x).or (g x) := by
  rfl

/-- Left identity for `unionPartial` with `emptyPartial`. -/
@[simp] theorem unionPartial_emptyPartial_left (g : PartialFunc n m) :
    unionPartial emptyPartial g = g := by
  funext x
  simp [unionPartial, emptyPartial]

/-- Right identity for `unionPartial` with `emptyPartial`. -/
@[simp] theorem unionPartial_emptyPartial_right (f : PartialFunc n m) :
    unionPartial f emptyPartial = f := by
  funext x
  simp [unionPartial, emptyPartial]

/-- Domain of `unionPartial f g` is `dom f ∪ dom g`. -/
@[simp] theorem dom_unionPartial (f g : PartialFunc n m) :
    dom (unionPartial f g) = dom f ∪ dom g := by
  ext x
  cases hfx : f x <;> cases hgx : g x <;> simp [mem_dom_iff, unionPartial, hfx, hgx]

/-- Consistency with `unionPartial f g` for compatible partial functions `f, g` is equivalent to
consistency with both `f` and `g`. -/
theorem consistent_unionPartial_iff {H : Oracle n m} {f g : PartialFunc n m}
    (hcomp : Compatible f g) :
    Consistent H (unionPartial f g) ↔ Consistent H f ∧ Consistent H g := by
  constructor
  · intro hcons
    refine ⟨fun x y hfx ↦ hcons x y (by simp [unionPartial, hfx]), fun x y hgx ↦ ?_⟩
    cases hfx : f x with
    | none => exact hcons x y (by simp [unionPartial, hfx, hgx])
    | some y' =>
      have hy : y' = y := hcomp x y' y hfx hgx
      exact hy ▸ hcons x y' (by simp [unionPartial, hfx])
  · rintro ⟨hf, hg⟩ x y hxy
    cases hfx : f x with
    | none =>
      simp only [unionPartial, hfx, Option.none_or] at hxy
      exact hg x y hxy
    | some y' =>
      simp only [unionPartial, hfx, Option.some_or, Option.some.injEq] at hxy
      exact hxy ▸ hf x y' hfx

/-- If `H` is consistent with `h₀` and `τ` is compatible with `h₀`, then
`reprogram H (sdiffPartial τ h₀)` is consistent with `unionPartial h₀ τ`. -/
theorem consistent_reprogram_sdiffPartial {H : Oracle n m} {h₀ τ : PartialFunc n m}
    (hH : Consistent H h₀) (hcomp : Compatible h₀ τ) :
    Consistent (reprogram H (sdiffPartial τ h₀)) (unionPartial h₀ τ) := by
  rw [consistent_unionPartial_iff hcomp]
  constructor
  · intro x y hx
    have hnone : sdiffPartial τ h₀ x = none := by simp [sdiffPartial, hx]
    rw [reprogram_of_none H hnone]
    exact hH x y hx
  · intro x y hx
    cases h0x : h₀ x with
    | none =>
      have hsd : sdiffPartial τ h₀ x = some y := by simp [sdiffPartial, h0x, hx]
      exact reprogram_of_some H hsd
    | some y' =>
      have hnone : sdiffPartial τ h₀ x = none := by simp [sdiffPartial, h0x]
      rw [reprogram_of_none H hnone, hH x y' h0x]
      exact hcomp x y' y h0x hx

/-- Reprogramming a uniform oracle consistent with `h₀` by `τ \ h₀` yields the uniform
distribution on `Func_{n,m}(h₀ ∪ τ)` whenever `h₀` and `τ` are compatible. -/
theorem uniformConsistent_map_reprogram_sdiff {h₀ τ : PartialFunc n m}
    (hcomp : Compatible h₀ τ) :
    (uniformConsistent h₀).map (fun H ↦ reprogram H (sdiffPartial τ h₀)) =
      uniformConsistent (unionPartial h₀ τ) := by
  classical
  ext H₁
  rw [PMF.map_apply, uniformConsistent_apply]
  by_cases hH₁ : Consistent H₁ (unionPartial h₀ τ)
  · simp only [hH₁, ↓reduceIte]
    have hH₁_h₀ : Consistent H₁ h₀ := ((consistent_unionPartial_iff hcomp).mp hH₁).1
    have hH₁_τ : Consistent H₁ τ := ((consistent_unionPartial_iff hcomp).mp hH₁).2
    let fiber := (consistentFinset h₀).filter (fun H ↦ H₁ = reprogram H (sdiffPartial τ h₀))
    rw [tsum_fintype]
    have htsum :
        (∑ a : Oracle n m,
          if H₁ = reprogram a (sdiffPartial τ h₀) then uniformConsistent h₀ a else 0) =
          (fiber.card : ℝ≥0∞) * ((consistentFinset h₀).card : ℝ≥0∞)⁻¹ := by
      have hfib : ∑ H ∈ fiber, ((consistentFinset h₀).card : ℝ≥0∞)⁻¹ =
          ∑ H : Oracle n m,
            if Consistent H h₀ ∧ H₁ = reprogram H (sdiffPartial τ h₀) then
              ((consistentFinset h₀).card : ℝ≥0∞)⁻¹ else 0 := by
        rw [show fiber = Finset.univ.filter (fun H ↦
              Consistent H h₀ ∧ H₁ = reprogram H (sdiffPartial τ h₀)) by
            ext H; simp [fiber, mem_consistentFinset],
          Finset.sum_filter]
      rw [← show ∑ H ∈ fiber, ((consistentFinset h₀).card : ℝ≥0∞)⁻¹ =
          (fiber.card : ℝ≥0∞) * ((consistentFinset h₀).card : ℝ≥0∞)⁻¹ by simp [nsmul_eq_mul],
        hfib]
      refine Finset.sum_congr rfl fun H _ ↦ ?_
      rw [uniformConsistent_apply]
      by_cases hc : Consistent H h₀ <;>
        by_cases heq : H₁ = reprogram H (sdiffPartial τ h₀) <;>
        simp [hc, heq]
    have htsum' :
        (∑ a : Oracle n m,
          @ite ℝ≥0∞ (H₁ = reprogram a (sdiffPartial τ h₀)) (Classical.propDecidable _)
            (uniformConsistent h₀ a) 0) =
          (fiber.card : ℝ≥0∞) * ((consistentFinset h₀).card : ℝ≥0∞)⁻¹ := by
      refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans htsum
      by_cases h : H₁ = reprogram a (sdiffPartial τ h₀) <;> simp [h]
    rw [htsum']
    have hcard_cons (f : PartialFunc n m) :
        (consistentFinset f).card = (2 ^ m) ^ (2 ^ n - (dom f).card) := by
      let S := (dom f)ᶜ
      have hcard_S : S.card = 2 ^ n - (dom f).card := by
        simp [S, Finset.card_compl]
      let e : {H : Oracle n m // H ∈ consistentFinset f} ≃ (S → BitString m) :=
        { toFun := fun H x ↦ H.1 x.1
          invFun := fun g ↦ ⟨fun x ↦ if hx : x ∈ S then g ⟨x, hx⟩ else (f x).getD 0, by
            rw [mem_consistentFinset]
            intro x y hfx
            have hxS : x ∉ S := by
              simp [S, mem_dom_iff, hfx]
            simp [hxS, hfx]⟩
          left_inv := fun ⟨H, hH⟩ ↦ by
            apply Subtype.ext
            funext x
            rw [mem_consistentFinset] at hH
            by_cases hxS : x ∈ S
            · simp [hxS]
            · simp only [S, Finset.mem_compl, not_not, mem_dom_iff_exists] at hxS
              obtain ⟨y, hy⟩ := hxS
              have hxS' : x ∉ S := by simp [S, mem_dom_iff, hy]
              simp [hxS', hy, hH x y hy]
          right_inv := fun g ↦ by
            funext ⟨x, hx⟩
            simp [hx] }
      have h1 : (consistentFinset f).card = Fintype.card (S → BitString m) := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr e
      rw [h1, Fintype.card_fun, BitString.card, Fintype.card_coe, hcard_S]
    have hcard_fiber : fiber.card = (2 ^ m) ^ (dom (sdiffPartial τ h₀)).card := by
      let D := dom (sdiffPartial τ h₀)
      let e : {H : Oracle n m // H ∈ fiber} ≃ (D → BitString m) :=
        { toFun := fun H x ↦ H.1 x.1
          invFun := fun g ↦ ⟨fun x ↦ if hx : x ∈ D then g ⟨x, hx⟩ else H₁ x, by
            simp only [fiber, Finset.mem_filter, mem_consistentFinset]
            constructor
            · intro x y h0x
              have hxD : x ∉ D := by
                simp [D, dom_sdiffPartial, mem_dom_iff, h0x]
              simp [hxD, hH₁_h₀ x y h0x]
            · funext x
              by_cases hxD : x ∈ D
              · have hsd : (sdiffPartial τ h₀ x).isSome := (mem_dom_iff.mp hxD)
                obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsd
                have hτx : τ x = some y := by
                  simp only [sdiffPartial] at hy
                  split_ifs at hy with h0
                  exact hy
                rw [reprogram_of_some _ hy, hH₁_τ x y hτx]
              · have hnone : sdiffPartial τ h₀ x = none := by
                  by_contra hne
                  exact hxD (mem_dom_iff.mpr (Option.isSome_iff_ne_none.mpr hne))
                rw [reprogram_of_none _ hnone]
                simp [hxD]⟩
          left_inv := fun ⟨H, hH⟩ ↦ by
            apply Subtype.ext
            funext x
            simp only [fiber, Finset.mem_filter, mem_consistentFinset] at hH
            by_cases hxD : x ∈ D
            · simp [hxD]
            · have hnone : sdiffPartial τ h₀ x = none := by
                by_contra hne
                exact hxD (mem_dom_iff.mpr (Option.isSome_iff_ne_none.mpr hne))
              have hval := congrFun hH.2 x
              rw [reprogram_of_none _ hnone] at hval
              simp [hxD, hval]
          right_inv := fun g ↦ by
            funext ⟨x, hx⟩
            simp [hx] }
      have h1 : fiber.card = Fintype.card (D → BitString m) := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr e
      rw [h1, Fintype.card_fun, BitString.card, Fintype.card_coe]
    have hdom_union :
        (dom (unionPartial h₀ τ)).card = (dom h₀).card + (dom (sdiffPartial τ h₀)).card := by
      rw [dom_unionPartial, dom_sdiffPartial]
      have h1 := Finset.card_union_add_card_inter (dom h₀) (dom τ)
      have h2 := Finset.card_sdiff_add_card_inter (dom τ) (dom h₀)
      rw [Finset.inter_comm] at h2
      omega
    have hle_univ : (dom (unionPartial h₀ τ)).card ≤ 2 ^ n := by
      calc
        (dom (unionPartial h₀ τ)).card ≤ (Finset.univ : Finset (BitString n)).card :=
          Finset.card_le_univ _
        _ = 2 ^ n := by simp
    have hexp :
        2 ^ n - (dom h₀).card =
          (dom (sdiffPartial τ h₀)).card + (2 ^ n - (dom (unionPartial h₀ τ)).card) := by
      omega
    have hmul :
        (consistentFinset h₀).card =
          fiber.card * (consistentFinset (unionPartial h₀ τ)).card := by
      rw [hcard_cons h₀, hcard_fiber, hcard_cons (unionPartial h₀ τ), hexp, pow_add]
    have hfiber_ne : (fiber.card : ℝ≥0∞) ≠ 0 := by
      rw [hcard_fiber]
      exact_mod_cast pow_ne_zero _ (pow_ne_zero m (by norm_num : 2 ≠ 0))
    have hfiber_top : (fiber.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [hmul, Nat.cast_mul, ENNReal.mul_inv (Or.inl hfiber_ne) (Or.inl hfiber_top),
      ← mul_assoc, ENNReal.mul_inv_cancel hfiber_ne hfiber_top, one_mul]
  · simp only [hH₁, ↓reduceIte]
    rw [tsum_eq_zero_iff]
    intro H
    split_ifs with heq
    · rw [uniformConsistent_apply]
      split_ifs with hH
      · exfalso
        exact hH₁ (heq ▸ consistent_reprogram_sdiffPartial hH hcomp)
      · rfl
    · rfl

end PartialFuncAPI

/-! ### Quantum oracle algorithms (`main.tex:184–255`) -/

/-- A `Q`-query quantum oracle algorithm with classical input type `In`, classical output type
`Out`, finite workspace `W`, and quantum XOR oracle access to `H : {0,1}^n → {0,1}^m`
(`main.tex:184–203`).

Each oracle query applies `Cslib.Quantum.valueOracle Cslib.Quantum.addStep H` on
`Cslib.Quantum.ValueState (BitString n) (BitString m) W`, sending
`|x⟩|y⟩|w⟩ ↦ |x⟩|y ⊕ H(x)⟩|w⟩` via the Boolean-ring group law on `Cslib.BitString m`. -/
structure QuantumOracleAlg (n m : ℕ) (In Out W : Type*) [Fintype W] where
  /-- Number of quantum queries `Q` made to the oracle. -/
  queries : ℕ
  /-- Initial quantum state `|ψ_in(x)⟩` encoding classical input `x : In`. -/
  initState : In → ValueState (BitString n) (BitString m) W
  /-- The initial state has unit Euclidean norm for every input. -/
  norm_initState : ∀ x, ‖initState x‖ = 1
  /-- Input-dependent unitaries `U_0, U_1, ..., U_Q` interleaved with oracle queries. -/
  unitary : In → ℕ →
    ValueState (BitString n) (BitString m) W →ₗᵢ[ℂ]
      ValueState (BitString n) (BitString m) W
  /-- Classical readout map applied to the computational-basis measurement outcome. -/
  readout : (BitString n × BitString m × W) → Out

namespace QuantumOracleAlg

variable {n m : ℕ} {In Out W : Type*} [Fintype W]

/-- Quantum state after `t` queries of `A` on oracle `H` and input `x`. -/
noncomputable def stateAt (A : QuantumOracleAlg n m In Out W) (H : Oracle n m) (x : In)
    (t : ℕ) : ValueState (BitString n) (BitString m) W :=
  runValue addStep (A.unitary x) (A.initState x) H t

/-- Equation lemma characterizing `stateAt` via `Cslib.Quantum.runValue`. -/
theorem stateAt_eq_runValue (A : QuantumOracleAlg n m In Out W) (H : Oracle n m) (x : In)
    (t : ℕ) : A.stateAt H x t = runValue addStep (A.unitary x) (A.initState x) H t := by
  rfl

/-- Final quantum state `|φ_H(x)⟩` after all `A.queries` oracle queries (`main.tex:186`). -/
noncomputable def finalState (A : QuantumOracleAlg n m In Out W) (H : Oracle n m) (x : In) :
    ValueState (BitString n) (BitString m) W :=
  A.stateAt H x A.queries

/-- Equation lemma characterizing `finalState` via `Cslib.Quantum.runValue`. -/
theorem finalState_eq_runValue (A : QuantumOracleAlg n m In Out W) (H : Oracle n m) (x : In) :
    A.finalState H x = runValue addStep (A.unitary x) (A.initState x) H A.queries := by
  rfl

/-- Every intermediate state of `A` has unit norm. -/
@[simp] theorem norm_stateAt (A : QuantumOracleAlg n m In Out W) (H : Oracle n m) (x : In)
    (t : ℕ) : ‖A.stateAt H x t‖ = 1 := by
  rw [stateAt, norm_runValue, A.norm_initState x]

/-- The final state of `A` has unit norm. -/
@[simp] theorem norm_finalState (A : QuantumOracleAlg n m In Out W) (H : Oracle n m) (x : In) :
    ‖A.finalState H x‖ = 1 :=
  A.norm_stateAt H x A.queries

/-- Output distribution `y ← A^{|H⟩}(x)` from measuring `A.finalState H x` in the computational
basis and applying `A.readout` (`main.tex:186`). -/
noncomputable def run (A : QuantumOracleAlg n m In Out W) (H : Oracle n m) (x : In) : PMF Out :=
  measureOut (A.finalState H x) (A.norm_finalState H x) A.readout

/-- Equation lemma characterizing `QuantumOracleAlg.run` via `Cslib.Quantum.measureOut`. -/
theorem run_eq (A : QuantumOracleAlg n m In Out W) (H : Oracle n m) (x : In) :
    A.run H x = measureOut (A.finalState H x) (A.norm_finalState H x) A.readout := by
  rfl

/-- Probability of measuring a specific output `y` equals `measureProb` of its readout fiber. -/
theorem run_apply_toReal [DecidableEq Out] (A : QuantumOracleAlg n m In Out W) (H : Oracle n m)
    (x : In) (y : Out) :
    (A.run H x y).toReal =
      measureProb (A.finalState H x) (Finset.univ.filter fun p ↦ A.readout p = y) := by
  rw [run, measureOut_eq_ofReal_measureProb, ENNReal.toReal_ofReal (measureProb_nonneg _ _)]

/-- Query magnitude `q_z(|φ_t⟩)` at oracle input `z` on the `t`-th query (`main.tex:198`). -/
noncomputable def queryMagAtStep (A : QuantumOracleAlg n m In Out W) (H : Oracle n m) (x : In)
    (t : ℕ) (z : BitString n) : ℝ :=
  ‖querySlice z (A.stateAt H x t)‖ ^ 2

/-- Total query magnitude `q_z^H = ∑_{t=0}^{Q-1} q_z(|φ_t⟩)` at oracle input `z`
(`main.tex:202`). -/
noncomputable def queryMag (A : QuantumOracleAlg n m In Out W) (H : Oracle n m) (x : In)
    (z : BitString n) : ℝ :=
  ∑ t ∈ Finset.range A.queries, A.queryMagAtStep H x t z

/-- Explicit sum representation of `queryMag` via `querySlice` and `runValue`. -/
theorem queryMag_eq_sum (A : QuantumOracleAlg n m In Out W) (H : Oracle n m) (x : In)
    (z : BitString n) :
    A.queryMag H x z =
      ∑ t ∈ Finset.range A.queries,
        ‖querySlice z (runValue addStep (A.unitary x) (A.initState x) H t)‖ ^ 2 := by
  rfl

/-- Query magnitude at a single step is nonnegative. -/
theorem queryMagAtStep_nonneg (A : QuantumOracleAlg n m In Out W) (H : Oracle n m) (x : In)
    (t : ℕ) (z : BitString n) : 0 ≤ A.queryMagAtStep H x t z :=
  sq_nonneg _

/-- Total query magnitude at every point `z` is nonnegative. -/
theorem queryMag_nonneg (A : QuantumOracleAlg n m In Out W) (H : Oracle n m) (x : In)
    (z : BitString n) : 0 ≤ A.queryMag H x z :=
  Finset.sum_nonneg fun t _ ↦ A.queryMagAtStep_nonneg H x t z

/-- Sum of query magnitudes at step `t` over all oracle inputs equals `1`. -/
theorem sum_queryMagAtStep (A : QuantumOracleAlg n m In Out W) (H : Oracle n m) (x : In)
    (t : ℕ) : ∑ z : BitString n, A.queryMagAtStep H x t z = 1 := by
  simp only [queryMagAtStep, sum_sq_norm_querySlice, norm_stateAt, one_pow]

/-- Sum of total query magnitudes over all oracle inputs equals `A.queries` (`Q`). -/
theorem sum_queryMag (A : QuantumOracleAlg n m In Out W) (H : Oracle n m) (x : In) :
    ∑ z : BitString n, A.queryMag H x z = A.queries := by
  simp only [queryMag]
  rw [Finset.sum_comm]
  simp [sum_queryMagAtStep]

/-- A `0`-query quantum oracle algorithm's final state does not depend on the oracle. -/
theorem finalState_eq_of_queries_zero (A : QuantumOracleAlg n m In Out W) (hQ : A.queries = 0)
    (H₁ H₂ : Oracle n m) (x : In) : A.finalState H₁ x = A.finalState H₂ x := by
  simp [finalState, stateAt, hQ, runValue]

end QuantumOracleAlg

/-! ### Pseudo-determinism and `δ`-equivalence (`main.tex:239–254, 725`) -/

/-- A discrete distribution `p` is `δ`-deterministic if some value `y` occurs with probability at
least `1 - δ` (equivalently, `Pr[y' ≠ y] ≤ δ`, `main.tex:239–246`). -/
def IsDeltaDetDist {Out : Type*} (p : PMF Out) (δ : ℝ) : Prop :=
  ∃ y : Out, 1 - δ ≤ (p y).toReal

/-- Characterization of `IsDeltaDetDist p δ`. -/
theorem isDeltaDetDist_iff {Out : Type*} {p : PMF Out} {δ : ℝ} :
    IsDeltaDetDist p δ ↔ ∃ y : Out, 1 - δ ≤ (p y).toReal := by
  rfl

/-- Equivalence between `IsDeltaDetDist` and the source condition `Pr[y' ≠ y] ≤ δ`
(`main.tex:244`). -/
theorem isDeltaDetDist_iff_prob_ne_le {Out : Type*} [Finite Out] {p : PMF Out} {δ : ℝ} :
    IsDeltaDetDist p δ ↔ ∃ y : Out, (p.toOuterMeasure {y' | y' ≠ y}).toReal ≤ δ := by
  classical
  have : Fintype Out := Fintype.ofFinite Out
  have hsum (y : Out) : (p.toOuterMeasure {y' | y' ≠ y}).toReal + (p y).toReal = 1 := by
    have h1 : (p.toOuterMeasure {y' | y' ≠ y}).toReal =
        ∑ y' ∈ Finset.univ.erase y, (p y').toReal := by
      have hset : ({y' : Out | y' ≠ y} : Set Out) = ↑(Finset.univ.erase y) := by
        ext z
        simp
      rw [hset, PMF.toOuterMeasure_apply_finset,
        ENNReal.toReal_sum (fun a _ ↦ p.apply_ne_top a)]
    rw [h1, add_comm, Finset.add_sum_erase Finset.univ (fun a ↦ (p a).toReal) (Finset.mem_univ y),
      Cslib.Probability.PMF.sum_toReal]
  constructor <;> rintro ⟨y, hy⟩ <;> exact ⟨y, by linarith [hsum y]⟩

/-- A quantum-oracle algorithm `A` is `δ`-deterministic (`main.tex:253`) if for every oracle `H`
and every input `x`, `A.run H x` is `δ`-deterministic (with the majority value `y` allowed to
depend on both `H` and `x`). -/
def IsDeltaDeterministic {n m : ℕ} {In Out W : Type*} [Fintype W]
    (A : QuantumOracleAlg n m In Out W) (δ : ℝ) : Prop :=
  ∀ H x, IsDeltaDetDist (A.run H x) δ

/-- Characterization of `IsDeltaDeterministic A δ`. -/
theorem isDeltaDeterministic_iff {n m : ℕ} {In Out W : Type*} [Fintype W]
    {A : QuantumOracleAlg n m In Out W} {δ : ℝ} :
    IsDeltaDeterministic A δ ↔ ∀ H x, IsDeltaDetDist (A.run H x) δ := by
  rfl

/-- Applying `IsDeltaDeterministic` at a specific oracle `H` and input `x`. -/
theorem IsDeltaDeterministic.apply {n m : ℕ} {In Out W : Type*} [Fintype W]
    {A : QuantumOracleAlg n m In Out W} {δ : ℝ} (h : IsDeltaDeterministic A δ)
    (H : Oracle n m) (x : In) : IsDeltaDetDist (A.run H x) δ :=
  h H x

/-- Two distributions `p, q` are `δ`-equivalent (`p ≃_δ q`, `main.tex:725, 885`) if they share a
value attained with probability at least `1 - δ` by both. -/
def DeltaEquiv {Out : Type*} (p q : PMF Out) (δ : ℝ) : Prop :=
  ∃ y : Out, 1 - δ ≤ (p y).toReal ∧ 1 - δ ≤ (q y).toReal

/-- Characterization of `DeltaEquiv p q δ`. -/
theorem deltaEquiv_iff {Out : Type*} {p q : PMF Out} {δ : ℝ} :
    DeltaEquiv p q δ ↔ ∃ y : Out, 1 - δ ≤ (p y).toReal ∧ 1 - δ ≤ (q y).toReal := by
  rfl

/-- Sum of two distinct point masses of a `PMF` is at most `1`. -/
private theorem pmf_add_le_one {Out : Type*} (p : PMF Out) {y₁ y₂ : Out} (hne : y₁ ≠ y₂) :
    (p y₁).toReal + (p y₂).toReal ≤ 1 := by
  classical
  have h1 : p y₁ + p y₂ ≤ 1 := by
    calc
      p y₁ + p y₂ = ∑ y ∈ ({y₁, y₂} : Finset Out), p y := (Finset.sum_pair hne).symm
      _ ≤ ∑' y, p y := sum_le_tsum _
      _ = 1 := p.tsum_coe
  have h2 := ENNReal.toReal_mono ENNReal.one_ne_top h1
  rw [ENNReal.toReal_add (p.apply_ne_top y₁) (p.apply_ne_top y₂), ENNReal.toReal_one] at h2
  exact h2

/-- When `δ < 1/2`, a `δ`-deterministic distribution has a unique majority value. -/
theorem unique_of_isDeltaDetDist {Out : Type*} {p : PMF Out} {δ : ℝ}
    (hδ : δ < 1 / 2) {y₁ y₂ : Out}
    (h₁ : 1 - δ ≤ (p y₁).toReal) (h₂ : 1 - δ ≤ (p y₂).toReal) : y₁ = y₂ := by
  by_contra hne
  linarith [pmf_add_le_one p hne]

/-- Symmetry of `DeltaEquiv`. -/
theorem DeltaEquiv.symm {Out : Type*} {p q : PMF Out} {δ : ℝ} (h : DeltaEquiv p q δ) :
    DeltaEquiv q p δ :=
  let ⟨y, hp, hq⟩ := h
  ⟨y, hq, hp⟩

/-- Reflexivity of `DeltaEquiv` on `δ`-deterministic distributions. -/
theorem DeltaEquiv.refl_of_isDeltaDetDist {Out : Type*} {p : PMF Out} {δ : ℝ}
    (hp : IsDeltaDetDist p δ) : DeltaEquiv p p δ :=
  let ⟨y, hy⟩ := hp
  ⟨y, hy, hy⟩

/-- Transitivity of `DeltaEquiv` when `δ < 1/2`. -/
theorem DeltaEquiv.trans {Out : Type*} {p q r : PMF Out} {δ : ℝ}
    (hδ : δ < 1 / 2) (hpq : DeltaEquiv p q δ) (hqr : DeltaEquiv q r δ) :
    DeltaEquiv p r δ := by
  obtain ⟨y₁, hp₁, hq₁⟩ := hpq
  obtain ⟨y₂, hq₂, hr₂⟩ := hqr
  have hy : y₁ = y₂ := unique_of_isDeltaDetDist hδ hq₁ hq₂
  exact ⟨y₁, hp₁, hy ▸ hr₂⟩

/-- For a deterministic point mass `PMF.pure y₀` and `0 ≤ δ`, `DeltaEquiv p (PMF.pure y₀) δ`
means `1 - δ ≤ (p y₀).toReal`. -/
theorem deltaEquiv_pure_iff {Out : Type*} {p : PMF Out} {y₀ : Out} {δ : ℝ} (hδ : 0 ≤ δ) :
    DeltaEquiv p (PMF.pure y₀) δ ↔ 1 - δ ≤ (p y₀).toReal := by
  classical
  constructor
  · rintro ⟨y, hpy, hpure⟩
    by_cases hy : y = y₀
    · exact hy ▸ hpy
    · simp only [PMF.pure_apply, hy, ↓reduceIte, ENNReal.toReal_zero] at hpure
      have h1 : 1 - δ ≤ 0 := hpure
      exact h1.trans ENNReal.toReal_nonneg
  · intro h
    refine ⟨y₀, h, ?_⟩
    simp [hδ]

/-- For a `δ`-deterministic distribution `p` with `δ < 1/2`, the unique majority output `y`
maximizes `y ↦ (p y).toReal` (`arg max_y Pr[y ← p]`). -/
theorem isMax_of_isDeltaDetDist {Out : Type*} {p : PMF Out} {δ : ℝ}
    (hδ : δ < 1 / 2) {y : Out} (hy : 1 - δ ≤ (p y).toReal) (y' : Out) :
    (p y').toReal ≤ (p y).toReal := by
  by_cases h : y' = y
  · subst h; exact le_rfl
  · linarith [pmf_add_le_one p (Ne.symm h)]

/-- Noncomputable canonical majority output `value(p)` of a distribution `p` on a nonempty finite
type (achieving the unique `≥ 1 - δ` mass whenever `p` is `δ`-deterministic with `δ < 1/2`). -/
noncomputable def majorityValue {Out : Type*} [Fintype Out] [Nonempty Out] (p : PMF Out) : Out :=
  Classical.choose (Finset.exists_max_image Finset.univ (fun y ↦ (p y).toReal) Finset.univ_nonempty)

/-- The canonical `majorityValue p` maximizes point probability `(p y).toReal`. -/
theorem le_majorityValue {Out : Type*} [Fintype Out] [Nonempty Out] (p : PMF Out) (y : Out) :
    (p y).toReal ≤ (p (majorityValue p)).toReal :=
  (Classical.choose_spec
    (Finset.exists_max_image Finset.univ (fun y ↦ (p y).toReal) Finset.univ_nonempty)).2
    y (Finset.mem_univ y)

/-- If `p` is `δ`-deterministic with `δ < 1/2`, then `majorityValue p` attains probability
at least `1 - δ`. -/
theorem one_sub_le_majorityValue {Out : Type*} [Fintype Out] [Nonempty Out] {p : PMF Out}
    {δ : ℝ} (hp : IsDeltaDetDist p δ) :
    1 - δ ≤ (p (majorityValue p)).toReal := by
  obtain ⟨y, hy⟩ := hp
  exact hy.trans (le_majorityValue p y)

/-- For `δ`-deterministic distributions with `δ < 1/2`, `DeltaEquiv p q δ` holds iff their
majority values are equal. -/
theorem deltaEquiv_iff_majorityValue_eq {Out : Type*} [Fintype Out] [Nonempty Out]
    {p q : PMF Out} {δ : ℝ} (hδ : δ < 1 / 2)
    (hp : IsDeltaDetDist p δ) (hq : IsDeltaDetDist q δ) :
    DeltaEquiv p q δ ↔ majorityValue p = majorityValue q := by
  constructor
  · rintro ⟨y, hpy, hqy⟩
    have h1 := unique_of_isDeltaDetDist hδ (one_sub_le_majorityValue hp) hpy
    have h2 := unique_of_isDeltaDetDist hδ (one_sub_le_majorityValue hq) hqy
    exact h1.trans h2.symm
  · intro heq
    exact ⟨majorityValue p, one_sub_le_majorityValue hp, heq ▸ one_sub_le_majorityValue hq⟩

/-! ### Classical oracle query algorithms (`main.tex:190, 325, 345`) -/

/-- Adaptive classical oracle query tree over oracle inputs `X`, oracle outputs `Y`, and final
output `Out`. Each `query x cont` node models one classical query `H(x)` to the oracle. -/
inductive ClassicalQueryTree (X Y Out : Type*) where
  /-- Terminate and return `out` without making further queries. -/
  | leaf (out : Out)
  /-- Query the oracle at `x` and branch on the answer `y : Y`. -/
  | query (x : X) (cont : Y → ClassicalQueryTree X Y Out)

namespace ClassicalQueryTree

variable {X Y Out Out' : Type*}

/-- Evaluate a classical query tree on an oracle `H : X → Y`. -/
def eval (H : X → Y) : ClassicalQueryTree X Y Out → Out
  | .leaf out => out
  | .query x cont => eval H (cont (H x))

/-- Evaluating a leaf returns its output. -/
@[simp] theorem eval_leaf (H : X → Y) (out : Out) :
    (ClassicalQueryTree.leaf out).eval H = out := by
  rfl

/-- Evaluating a query node branches on `H x`. -/
@[simp] theorem eval_query (H : X → Y) (x : X) (cont : Y → ClassicalQueryTree X Y Out) :
    (ClassicalQueryTree.query x cont).eval H = (cont (H x)).eval H := by
  rfl

/-- Worst-case query depth of a classical query tree. -/
noncomputable def depth [Fintype Y] : ClassicalQueryTree X Y Out → ℕ
  | .leaf _ => 0
  | .query _ cont => 1 + Finset.univ.sup (fun y ↦ depth (cont y))

/-- A leaf has query depth `0`. -/
@[simp] theorem depth_leaf [Fintype Y] (out : Out) :
    (ClassicalQueryTree.leaf out : ClassicalQueryTree X Y Out).depth = 0 := by
  rfl

/-- A query node has depth `1 + sup_y depth (cont y)`. -/
@[simp] theorem depth_query [Fintype Y] (x : X) (cont : Y → ClassicalQueryTree X Y Out) :
    (ClassicalQueryTree.query x cont).depth = 1 + Finset.univ.sup (fun y ↦ (cont y).depth) := by
  rfl

/-- Exact query count along the execution path determined by `H`. -/
def queryCount (H : X → Y) : ClassicalQueryTree X Y Out → ℕ
  | .leaf _ => 0
  | .query x cont => 1 + queryCount H (cont (H x))

/-- Post-compose a query tree's output without making extra queries. -/
def map (f : Out → Out') : ClassicalQueryTree X Y Out → ClassicalQueryTree X Y Out'
  | .leaf out => .leaf (f out)
  | .query x cont => .query x (fun y ↦ map f (cont y))

/-- Evaluating `t.map f` applies `f` to `t.eval H`. -/
@[simp] theorem eval_map (f : Out → Out') (H : X → Y) (t : ClassicalQueryTree X Y Out) :
    (t.map f).eval H = f (t.eval H) := by
  induction t with
  | leaf out => rfl
  | query x cont ih => exact ih (H x)

/-- Post-composition preserves worst-case query depth. -/
@[simp] theorem depth_map [Fintype Y] (f : Out → Out') (t : ClassicalQueryTree X Y Out) :
    (t.map f).depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | query x cont ih =>
    simp only [map, depth]
    congr 1
    refine Finset.sup_congr rfl fun y _ ↦ ih y

/-- Sequential composition (monadic bind) of query trees. -/
def bind (t : ClassicalQueryTree X Y Out) (f : Out → ClassicalQueryTree X Y Out') :
    ClassicalQueryTree X Y Out' :=
  match t with
  | .leaf out => f out
  | .query x cont => .query x (fun y ↦ bind (cont y) f)

/-- Evaluating `t.bind f` evaluates `f (t.eval H)`. -/
@[simp] theorem eval_bind (t : ClassicalQueryTree X Y Out)
    (f : Out → ClassicalQueryTree X Y Out') (H : X → Y) :
    (t.bind f).eval H = (f (t.eval H)).eval H := by
  induction t with
  | leaf out => rfl
  | query x cont ih => exact ih (H x)

/-- Depth of `t.bind f` is at most `t.depth + d` when every continuation has depth `≤ d`. -/
theorem depth_bind_le [Fintype Y] (t : ClassicalQueryTree X Y Out)
    (f : Out → ClassicalQueryTree X Y Out') {d : ℕ} (hf : ∀ out, (f out).depth ≤ d) :
    (t.bind f).depth ≤ t.depth + d := by
  induction t with
  | leaf out => simpa [bind, depth] using hf out
  | query x cont ih =>
    simp only [bind, depth]
    have hsup : Finset.univ.sup (fun y ↦ (bind (cont y) f).depth) ≤
        Finset.univ.sup (fun y ↦ (cont y).depth) + d := by
      refine Finset.sup_le fun y _ ↦ (ih y).trans ?_
      exact Nat.add_le_add_right (Finset.le_sup (f := fun y ↦ (cont y).depth) (Finset.mem_univ y)) d
    omega

/-- Query count along any path is bounded by the worst-case depth. -/
theorem queryCount_le_depth [Fintype Y] (H : X → Y) (t : ClassicalQueryTree X Y Out) :
    t.queryCount H ≤ t.depth := by
  induction t with
  | leaf _ => simp [queryCount, depth]
  | query x cont ih =>
    simp only [queryCount, depth]
    have h := (ih (H x)).trans
      (Finset.le_sup (f := fun y ↦ (cont y).depth) (Finset.mem_univ (H x)))
    omega

/-- Query transcript `τ` recording all `(x, H x)` pairs queried during execution of `t` on `H`
(`main.tex:345`). -/
def transcript {n m : ℕ} (H : Oracle n m) :
    ClassicalQueryTree (BitString n) (BitString m) Out → PartialFunc n m
  | .leaf _ => emptyPartial
  | .query x cont => updatePartial (transcript H (cont (H x))) x (H x)

/-- A leaf produces the empty transcript. -/
@[simp] theorem transcript_leaf {n m : ℕ} (H : Oracle n m) (out : Out) :
    (ClassicalQueryTree.leaf out : ClassicalQueryTree (BitString n) (BitString m) Out).transcript
      H = emptyPartial := by
  rfl

/-- A query node records `(x, H x)` into the continuation's transcript. -/
@[simp] theorem transcript_query {n m : ℕ} (H : Oracle n m) (x : BitString n)
    (cont : BitString m → ClassicalQueryTree (BitString n) (BitString m) Out) :
    (ClassicalQueryTree.query x cont).transcript H =
      updatePartial ((cont (H x)).transcript H) x (H x) := by
  rfl

/-- The oracle `H` is always consistent with the transcript produced by running `t` on `H`. -/
theorem consistent_transcript {n m : ℕ} (H : Oracle n m)
    (t : ClassicalQueryTree (BitString n) (BitString m) Out) :
    Consistent H (t.transcript H) := by
  induction t with
  | leaf _ => exact consistent_emptyPartial H
  | query x cont ih => exact consistent_updatePartial_of_consistent (ih (H x)) x

/-- The domain size of the transcript is at most the path query count. -/
theorem card_dom_transcript_le_queryCount {n m : ℕ} (H : Oracle n m)
    (t : ClassicalQueryTree (BitString n) (BitString m) Out) :
    (dom (t.transcript H)).card ≤ t.queryCount H := by
  induction t with
  | leaf _ => simp [transcript, queryCount]
  | query x cont ih =>
    simp only [transcript, queryCount, dom_updatePartial]
    have hcard := Finset.card_insert_le x (dom (transcript H (cont (H x))))
    have hih := ih (H x)
    omega

/-- The domain size of the transcript is at most the worst-case depth. -/
theorem card_dom_transcript_le_depth {n m : ℕ} (H : Oracle n m)
    (t : ClassicalQueryTree (BitString n) (BitString m) Out) :
    (dom (t.transcript H)).card ≤ t.depth :=
  (card_dom_transcript_le_queryCount H t).trans (queryCount_le_depth H t)

/-- If another oracle `H'` is consistent with `t.transcript H`, then `t` produces the same output
and the same transcript on `H'` as on `H` (`main.tex:586, 660`). -/
theorem eval_and_transcript_eq_of_consistent {n m : ℕ} {H H' : Oracle n m}
    (t : ClassicalQueryTree (BitString n) (BitString m) Out)
    (hcons : Consistent H' (t.transcript H)) :
    t.eval H' = t.eval H ∧ t.transcript H' = t.transcript H := by
  induction t with
  | leaf _ => exact ⟨rfl, rfl⟩
  | query x cont ih =>
    simp only [transcript] at hcons
    have hHx : H' x = H x := hcons x (H x) (updatePartial_self _ x (H x))
    have hsub : Consistent H' (transcript H (cont (H x))) := by
      intro z w hzw
      by_cases hz : z = x
      · subst z
        have hHw : H x = w := consistent_transcript H (cont (H x)) x w hzw
        exact hHx.trans hHw
      · exact hcons z w (by rw [updatePartial_of_ne _ hz]; exact hzw)
    obtain ⟨heval, htrans⟩ := ih (H x) hsub
    refine ⟨?_, ?_⟩
    · simp only [eval, hHx, heval]
    · simp only [transcript, hHx, htrans]

/-- Two oracles produce the same transcript on `t` if and only if the second oracle is consistent
with the first oracle's transcript (`main.tex:660`). -/
theorem transcript_eq_iff_consistent {n m : ℕ} {H H' : Oracle n m}
    (t : ClassicalQueryTree (BitString n) (BitString m) Out) :
    t.transcript H' = t.transcript H ↔ Consistent H' (t.transcript H) := by
  constructor
  · intro heq
    rw [← heq]
    exact consistent_transcript H' t
  · intro hcons
    exact (eval_and_transcript_eq_of_consistent t hcons).2

end ClassicalQueryTree

/-- A deterministic classical algorithm making at most `queries` queries to an oracle
`H : {0,1}^n → {0,1}^m` (`main.tex:325, 689`). -/
structure ClassicalDetAlg (n m : ℕ) (In Out : Type*) where
  /-- Upper bound `Q` on the number of classical queries made on any input. -/
  queries : ℕ
  /-- Adaptive classical query tree for each input `x : In`. -/
  tree : In → ClassicalQueryTree (BitString n) (BitString m) Out
  /-- Every input's query tree has depth at most `queries`. -/
  depth_le : ∀ x, (tree x).depth ≤ queries

namespace ClassicalDetAlg

variable {n m : ℕ} {In Out : Type*}

/-- Deterministic output `G^H(x)` of a classical oracle algorithm. -/
def eval (G : ClassicalDetAlg n m In Out) (H : Oracle n m) (x : In) : Out :=
  (G.tree x).eval H

/-- Evaluation formula for `ClassicalDetAlg.eval`. -/
theorem eval_eq (G : ClassicalDetAlg n m In Out) (H : Oracle n m) (x : In) :
    G.eval H x = (G.tree x).eval H := by
  rfl

/-- Query transcript `τ` of `G^H(x)` (`main.tex:345`). -/
def transcript (G : ClassicalDetAlg n m In Out) (H : Oracle n m) (x : In) : PartialFunc n m :=
  (G.tree x).transcript H

/-- Transcript formula for `ClassicalDetAlg.transcript`. -/
theorem transcript_eq (G : ClassicalDetAlg n m In Out) (H : Oracle n m) (x : In) :
    G.transcript H x = (G.tree x).transcript H := by
  rfl

/-- `H` is consistent with `G.transcript H x`. -/
theorem consistent_transcript (G : ClassicalDetAlg n m In Out) (H : Oracle n m) (x : In) :
    Consistent H (G.transcript H x) :=
  ClassicalQueryTree.consistent_transcript H (G.tree x)

/-- Consistency with `G.transcript H x` preserves both output and transcript. -/
theorem eval_and_transcript_eq_of_consistent (G : ClassicalDetAlg n m In Out)
    {H H' : Oracle n m} {x : In} (hcons : Consistent H' (G.transcript H x)) :
    G.eval H' x = G.eval H x ∧ G.transcript H' x = G.transcript H x :=
  ClassicalQueryTree.eval_and_transcript_eq_of_consistent (G.tree x) hcons

/-- Probabilistic view of a deterministic classical algorithm as a point-mass `PMF`. -/
noncomputable def run (G : ClassicalDetAlg n m In Out) (H : Oracle n m) (x : In) : PMF Out :=
  PMF.pure (G.eval H x)

/-- Formula for `ClassicalDetAlg.run`. -/
theorem run_eq (G : ClassicalDetAlg n m In Out) (H : Oracle n m) (x : In) :
    G.run H x = PMF.pure (G.eval H x) := by
  rfl

/-- Every transcript of `G` has domain size at most `G.queries`. -/
theorem card_dom_transcript_le (G : ClassicalDetAlg n m In Out) (H : Oracle n m) (x : In) :
    (dom (G.transcript H x)).card ≤ G.queries :=
  (ClassicalQueryTree.card_dom_transcript_le_depth H (G.tree x)).trans (G.depth_le x)

end ClassicalDetAlg

/-- A randomized classical algorithm making at most `queries` adaptive classical queries to an
oracle `H : {0,1}^n → {0,1}^m`, followed by arbitrary oracle-free randomized postprocessing
(`main.tex:443–473`). -/
structure ClassicalRandAlg (n m : ℕ) (In Out : Type*) where
  /-- Upper bound on the number of classical queries made on any input. -/
  queries : ℕ
  /-- Query tree whose leaves output postprocessing distributions `PMF Out`. -/
  tree : In → ClassicalQueryTree (BitString n) (BitString m) (PMF Out)
  /-- Every input's query tree has depth at most `queries`. -/
  depth_le : ∀ x, (tree x).depth ≤ queries

namespace ClassicalRandAlg

variable {n m : ℕ} {In Out : Type*}

/-- Output distribution `B^H(x)` of a randomized classical oracle algorithm. -/
def run (B : ClassicalRandAlg n m In Out) (H : Oracle n m) (x : In) : PMF Out :=
  (B.tree x).eval H

/-- Formula for `ClassicalRandAlg.run`. -/
theorem run_eq (B : ClassicalRandAlg n m In Out) (H : Oracle n m) (x : In) :
    B.run H x = (B.tree x).eval H := by
  rfl

end ClassicalRandAlg

/-! ### PRG experiments and conditional distributions (`main.tex:262–267, 344–440`) -/

section PRGGames

variable {n m k l : ℕ}

/-- Real PRG experiment `PRG_{D,G}` (`main.tex:372–385`): sample `H ← O`, `s ← {0,1}^k`,
`g ← G^H(s)`, and output `D^H(g)`. -/
noncomputable def prgExp
    (G : Oracle n m → BitString k → PMF (BitString l))
    (D : Oracle n m → BitString l → PMF Bool) : PMF Bool :=
  (uniformOracle n m).bind fun H ↦
    (PMF.uniformOfFintype (BitString k)).bind fun s ↦
      (G H s).bind fun g ↦ D H g

/-- Explicit bind formula for `prgExp`. -/
theorem prgExp_eq
    (G : Oracle n m → BitString k → PMF (BitString l))
    (D : Oracle n m → BitString l → PMF Bool) :
    prgExp G D = (uniformOracle n m).bind fun H ↦
      (PMF.uniformOfFintype (BitString k)).bind fun s ↦ (G H s).bind fun g ↦ D H g := by
  rfl

/-- Ideal PRG experiment `Rand_{D,G}` (`main.tex:388–399`): sample `H ← O`, `g ← {0,1}^l`,
and output `D^H(g)`. -/
noncomputable def randExp
    (D : Oracle n m → BitString l → PMF Bool) : PMF Bool :=
  (uniformOracle n m).bind fun H ↦
    (PMF.uniformOfFintype (BitString l)).bind fun g ↦ D H g

/-- Explicit bind formula for `randExp`. -/
theorem randExp_eq (D : Oracle n m → BitString l → PMF Bool) :
    randExp D = (uniformOracle n m).bind fun H ↦
      (PMF.uniformOfFintype (BitString l)).bind fun g ↦ D H g := by
  rfl

/-- PRG distinguishing advantage `Adv_{D,G}^{PRG} = |Pr[PRG_{D,G} = 1] - Pr[Rand_{D,G} = 1]|`
(`main.tex:264, 364`). -/
noncomputable def prgAdvantage
    (G : Oracle n m → BitString k → PMF (BitString l))
    (D : Oracle n m → BitString l → PMF Bool) : ℝ :=
  |(prgExp G D true).toReal - (randExp D true).toReal|

/-- Explicit formula for `prgAdvantage`. -/
theorem prgAdvantage_eq
    (G : Oracle n m → BitString k → PMF (BitString l))
    (D : Oracle n m → BitString l → PMF Bool) :
    prgAdvantage G D = |(prgExp G D true).toReal - (randExp D true).toReal| := by
  rfl

/-- PRG distinguishing advantage is nonnegative. -/
theorem prgAdvantage_nonneg
    (G : Oracle n m → BitString k → PMF (BitString l))
    (D : Oracle n m → BitString l → PMF Bool) :
    0 ≤ prgAdvantage G D :=
  abs_nonneg _

/-- PRG distinguishing advantage is at most `1`. -/
theorem prgAdvantage_le_one
    (G : Oracle n m → BitString k → PMF (BitString l))
    (D : Oracle n m → BitString l → PMF Bool) :
    prgAdvantage G D ≤ 1 := by
  have h1 : (prgExp G D true).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one (prgExp G D) true)
  have h2 : (randExp D true).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one (randExp D) true)
  have h1' : 0 ≤ (prgExp G D true).toReal := ENNReal.toReal_nonneg
  have h2' : 0 ≤ (randExp D true).toReal := ENNReal.toReal_nonneg
  rw [prgAdvantage, abs_le]
  constructor <;> linarith

/-- Explicit expectation formula for `Pr[PRG_{D,G} = 1]`. -/
theorem prgExp_true_toReal
    (G : Oracle n m → BitString k → PMF (BitString l))
    (D : Oracle n m → BitString l → PMF Bool) :
    (prgExp G D true).toReal =
      ∑ H : Oracle n m, (uniformOracle n m H).toReal *
        ∑ s : BitString k, (PMF.uniformOfFintype (BitString k) s).toReal *
          ∑ g : BitString l, (G H s g).toReal * (D H g true).toReal := by
  simp only [prgExp, Cslib.Probability.PMF.bind_apply_toReal]

/-- Explicit expectation formula for `Pr[Rand_{D,G} = 1]`. -/
theorem randExp_true_toReal
    (D : Oracle n m → BitString l → PMF Bool) :
    (randExp D true).toReal =
      ∑ H : Oracle n m, (uniformOracle n m H).toReal *
        ∑ g : BitString l, (PMF.uniformOfFintype (BitString l) g).toReal *
          (D H g true).toReal := by
  simp only [randExp, Cslib.Probability.PMF.bind_apply_toReal]

/-- Pairs `(H, s)` consistent with partial function `h` whose deterministic PRG output is `g`
(`main.tex:349–351`). -/
def goodPairs (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (h : PartialFunc n m) : Finset (Oracle n m × BitString k) :=
  Finset.univ.filter fun p ↦ Consistent p.1 h ∧ G.eval p.1 p.2 = g

/-- Membership characterization for `goodPairs`. -/
@[simp] theorem mem_goodPairs {G : ClassicalDetAlg n m (BitString k) (BitString l)}
    {g : BitString l} {h : PartialFunc n m} {p : Oracle n m × BitString k} :
    p ∈ goodPairs G g h ↔ Consistent p.1 h ∧ G.eval p.1 p.2 = g := by
  simp [goodPairs]

/-- Condition `(g, h)` is realizable by `G`, i.e. `O_{g,h}` and `T_{g,h}` are defined
(`main.tex:349–351`). -/
abbrev CondDefined (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (h : PartialFunc n m) : Prop :=
  (goodPairs G g h).Nonempty

/-- String `g ∈ {0,1}^l` lies in the range of deterministic PRG `G` (`main.tex:349`). -/
abbrev InRange (G : ClassicalDetAlg n m (BitString k) (BitString l)) (g : BitString l) :
    Prop :=
  CondDefined G g emptyPartial

/-- Joint uniform distribution over `(H, s) ∈ goodPairs G g h`. -/
noncomputable def condJoint (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (h : PartialFunc n m) (hne : CondDefined G g h) :
    PMF (Oracle n m × BitString k) :=
  PMF.uniformOfFinset (goodPairs G g h) hne

/-- Point mass of `condJoint G g h hne`. -/
theorem condJoint_apply (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (h : PartialFunc n m) (hne : CondDefined G g h)
    (p : Oracle n m × BitString k) :
    condJoint G g h hne p =
      if p ∈ goodPairs G g h then ((goodPairs G g h).card : ℝ≥0∞)⁻¹ else 0 := by
  simp [condJoint]

/-- Support characterization for `condJoint G g h hne`. -/
theorem mem_support_condJoint_iff {G : ClassicalDetAlg n m (BitString k) (BitString l)}
    {g : BitString l} {h : PartialFunc n m} {hne : CondDefined G g h}
    {p : Oracle n m × BitString k} :
    p ∈ (condJoint G g h hne).support ↔ p ∈ goodPairs G g h := by
  exact PMF.mem_support_uniformOfFinset_iff hne p

/-- Conditional oracle distribution `O_{g,h}` (`main.tex:351`). -/
noncomputable def condOracle (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (h : PartialFunc n m) (hne : CondDefined G g h) : PMF (Oracle n m) :=
  (condJoint G g h hne).map Prod.fst

/-- Conditional transcript distribution `T_{g,h}` (`main.tex:349`). -/
noncomputable def condTranscript (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (h : PartialFunc n m) (hne : CondDefined G g h) : PMF (PartialFunc n m) :=
  (condJoint G g h hne).map fun p ↦ G.transcript p.1 p.2

/-- Map characterization of `condTranscript G g h hne`. -/
theorem condTranscript_eq_map (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (h : PartialFunc n m) (hne : CondDefined G g h) :
    condTranscript G g h hne = (condJoint G g h hne).map fun p ↦ G.transcript p.1 p.2 := by
  rfl

/-- Conditional oracle distribution `O_g` (`main.tex:351`). -/
noncomputable def oracleGivenOutput (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (hne : InRange G g) : PMF (Oracle n m) :=
  condOracle G g emptyPartial hne

/-- Formula identifying `oracleGivenOutput` with `condOracle` at `emptyPartial`. -/
theorem oracleGivenOutput_eq (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (hne : InRange G g) :
    oracleGivenOutput G g hne = condOracle G g emptyPartial hne := by
  rfl

/-- Conditional transcript distribution `T_g` (`main.tex:349`). -/
noncomputable def transcriptGivenOutput (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (hne : InRange G g) : PMF (PartialFunc n m) :=
  condTranscript G g emptyPartial hne

/-- Marginal output distribution of deterministic PRG `G` under uniform `(H, s)`. -/
noncomputable def prgOutputDist (G : ClassicalDetAlg n m (BitString k) (BitString l)) :
    PMF (BitString l) :=
  (PMF.uniformOfFintype (Oracle n m × BitString k)).map fun p ↦ G.eval p.1 p.2

/-- Conditional real experiment `PRG_{D,G}(g)` (`main.tex:411–421`). -/
noncomputable def prgExpGiven (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (D : Oracle n m → BitString l → PMF Bool)
    (g : BitString l) (hne : InRange G g) : PMF Bool :=
  (oracleGivenOutput G g hne).bind fun H ↦ D H g

/-- Explicit bind formula for `prgExpGiven`. -/
theorem prgExpGiven_eq (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (D : Oracle n m → BitString l → PMF Bool)
    (g : BitString l) (hne : InRange G g) :
    prgExpGiven G D g hne = (oracleGivenOutput G g hne).bind fun H ↦ D H g := by
  rfl

/-- Conditional ideal experiment `Rand_{D,G}(g)` (`main.tex:424–434`). -/
noncomputable def randExpGiven (D : Oracle n m → BitString l → PMF Bool)
    (g : BitString l) : PMF Bool :=
  (uniformOracle n m).bind fun H ↦ D H g

/-- Explicit bind formula for `randExpGiven`. -/
theorem randExpGiven_eq (D : Oracle n m → BitString l → PMF Bool) (g : BitString l) :
    randExpGiven D g = (uniformOracle n m).bind fun H ↦ D H g := by
  rfl

/-- Point mass of `condOracle G g h hne` at `H` is the fraction of `goodPairs G g h` with first
coordinate `H`. -/
theorem condOracle_apply (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (h : PartialFunc n m) (hne : CondDefined G g h) (H : Oracle n m) :
    condOracle G g h hne H =
      (((goodPairs G g h).filter fun p ↦ p.1 = H).card : ℝ≥0∞) /
        ((goodPairs G g h).card : ℝ≥0∞) := by
  classical
  rw [condOracle, condJoint, PMF.map_apply, tsum_fintype, div_eq_mul_inv]
  rw [← show ∑ p ∈ (goodPairs G g h).filter (fun p ↦ p.1 = H),
      ((goodPairs G g h).card : ℝ≥0∞)⁻¹ =
      (((goodPairs G g h).filter fun p ↦ p.1 = H).card : ℝ≥0∞) *
        ((goodPairs G g h).card : ℝ≥0∞)⁻¹ by simp [nsmul_eq_mul]]
  have hrhs : ∑ p ∈ (goodPairs G g h).filter (fun p ↦ p.1 = H),
      ((goodPairs G g h).card : ℝ≥0∞)⁻¹ =
      ∑ p : Oracle n m × BitString k,
        if p ∈ goodPairs G g h ∧ p.1 = H then ((goodPairs G g h).card : ℝ≥0∞)⁻¹ else 0 := by
    rw [show (goodPairs G g h).filter (fun p ↦ p.1 = H) =
          Finset.univ.filter (fun p ↦ p ∈ goodPairs G g h ∧ p.1 = H) by ext p; simp,
      Finset.sum_filter]
  rw [hrhs]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [PMF.uniformOfFinset_apply]
  by_cases h1 : p ∈ goodPairs G g h <;> by_cases h2 : p.1 = H
  · simp [h1, h2]
  · simp [h1, h2, Ne.symm h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Every oracle in the support of `condOracle G g h hne` is consistent with `h` and realizes `g`
for some seed `s`. -/
theorem mem_support_condOracle_iff {G : ClassicalDetAlg n m (BitString k) (BitString l)}
    {g : BitString l} {h : PartialFunc n m} {hne : CondDefined G g h} {H : Oracle n m} :
    H ∈ (condOracle G g h hne).support ↔ Consistent H h ∧ ∃ s, G.eval H s = g := by
  rw [PMF.mem_support_iff, condOracle_apply]
  have hcard_ne : ((goodPairs G g h).card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast hne.card_pos.ne'
  have hcard_top : ((goodPairs G g h).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ne_eq, ENNReal.div_eq_zero_iff]
  simp only [hcard_top, or_false, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    not_forall, not_not, mem_goodPairs]
  constructor
  · rintro ⟨⟨H', s⟩, ⟨hcons, heval⟩, rfl⟩
    exact ⟨hcons, s, heval⟩
  · rintro ⟨hcons, s, heval⟩
    exact ⟨(H, s), ⟨hcons, heval⟩, rfl⟩

/-- Every transcript `τ` in the support of `condTranscript G g h hne` is compatible with `h`. -/
theorem compatible_of_mem_support_condTranscript
    {G : ClassicalDetAlg n m (BitString k) (BitString l)}
    {g : BitString l} {h : PartialFunc n m} {hne : CondDefined G g h} {τ : PartialFunc n m}
    (hτ : τ ∈ (condTranscript G g h hne).support) : Compatible h τ := by
  rw [condTranscript, PMF.mem_support_map_iff] at hτ
  obtain ⟨⟨H, s⟩, hp, rfl⟩ := hτ
  rw [condJoint, PMF.mem_support_uniformOfFinset_iff, mem_goodPairs] at hp
  intro x y₁ y₂ h1 h2
  have hH1 : H x = y₁ := hp.1 x y₁ h1
  have hH2 : H x = y₂ := ClassicalQueryTree.consistent_transcript H (G.tree s) x y₂ h2
  exact hH1.symm.trans hH2

/-- Law of total probability decomposing `PRG_{D,G}` into `PRG_{D,G}(g)` (`main.tex:440`). -/
theorem prgExp_eq_sum_prgExpGiven (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (D : Oracle n m → BitString l → PMF Bool) :
    (prgExp G.run D true).toReal =
      ∑ g : BitString l,
        (prgOutputDist G g).toReal *
          if hne : InRange G g then (prgExpGiven G D g hne true).toReal else 0 := by
  classical
  have hcard_prod :
      (Fintype.card (Oracle n m × BitString k) : ℝ≥0∞) =
        (Fintype.card (Oracle n m) : ℝ≥0∞) * (Fintype.card (BitString k) : ℝ≥0∞) := by
    rw [Fintype.card_prod, Nat.cast_mul]
  have hLHS :
      (prgExp G.run D true) =
        ∑ p : Oracle n m × BitString k,
          ((Fintype.card (Oracle n m × BitString k) : ℝ≥0∞)⁻¹) * D p.1 (G.eval p.1 p.2) true := by
    simp only [prgExp, ClassicalDetAlg.run, uniformOracle, PMF.bind_apply, PMF.pure_apply,
      PMF.uniformOfFintype_apply, tsum_fintype, Fintype.sum_prod_type]
    rw [hcard_prod, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (ENNReal.natCast_ne_top _))]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single (G.eval H s)]
    · simp [mul_assoc]
    · intro g _ hg
      simp [hg]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hRHS_enn :
      (∑ p : Oracle n m × BitString k,
          ((Fintype.card (Oracle n m × BitString k) : ℝ≥0∞)⁻¹) * D p.1 (G.eval p.1 p.2) true) =
        ∑ g : BitString l,
          prgOutputDist G g *
            if hne : InRange G g then prgExpGiven G D g hne true else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (BitString l)))
      (g := fun p : Oracle n m × BitString k ↦ G.eval p.1 p.2) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hfilt_eq :
        Finset.univ.filter (fun p : Oracle n m × BitString k ↦ G.eval p.1 p.2 = g) =
          goodPairs G g emptyPartial := by
      ext p; simp [goodPairs]
    rw [hfilt_eq]
    have hpg : prgOutputDist G g =
        ((goodPairs G g emptyPartial).card : ℝ≥0∞) *
          (Fintype.card (Oracle n m × BitString k) : ℝ≥0∞)⁻¹ := by
      rw [prgOutputDist, PMF.map_apply, tsum_fintype]
      rw [← show ∑ p ∈ goodPairs G g emptyPartial,
          (Fintype.card (Oracle n m × BitString k) : ℝ≥0∞)⁻¹ =
          ((goodPairs G g emptyPartial).card : ℝ≥0∞) *
            (Fintype.card (Oracle n m × BitString k) : ℝ≥0∞)⁻¹ by simp [nsmul_eq_mul]]
      rw [← hfilt_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases h : G.eval p.1 p.2 = g
      · simp [h, PMF.uniformOfFintype_apply]
      · simp [h, Ne.symm h]
    by_cases hne : InRange G g
    · simp only [hne, ↓reduceDIte, hpg]
      have hprgG : prgExpGiven G D g hne true =
          ((goodPairs G g emptyPartial).card : ℝ≥0∞)⁻¹ *
            ∑ p ∈ goodPairs G g emptyPartial, D p.1 g true := by
        rw [prgExpGiven, oracleGivenOutput, condOracle, condJoint, PMF.bind_map, PMF.bind_apply,
          tsum_fintype]
        simp only [PMF.uniformOfFinset_apply, Function.comp_apply, ite_mul, zero_mul]
        rw [Finset.mul_sum, ← Finset.sum_filter (s := Finset.univ)]
        simp [hfilt_eq]
      rw [hprgG]
      have hcard_ne : ((goodPairs G g emptyPartial).card : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast hne.card_pos.ne'
      have hcard_top : ((goodPairs G g emptyPartial).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      calc
        ∑ p ∈ goodPairs G g emptyPartial,
            (Fintype.card (Oracle n m × BitString k) : ℝ≥0∞)⁻¹ * D p.1 (G.eval p.1 p.2) true
            = (Fintype.card (Oracle n m × BitString k) : ℝ≥0∞)⁻¹ *
                ∑ p ∈ goodPairs G g emptyPartial, D p.1 g true := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p hp ↦ ?_
              rw [(mem_goodPairs.mp hp).2]
        _ = ((goodPairs G g emptyPartial).card : ℝ≥0∞) *
              (Fintype.card (Oracle n m × BitString k) : ℝ≥0∞)⁻¹ *
              (((goodPairs G g emptyPartial).card : ℝ≥0∞)⁻¹ *
                ∑ p ∈ goodPairs G g emptyPartial, D p.1 g true) := by
              rw [mul_comm ((goodPairs G g emptyPartial).card : ℝ≥0∞), mul_assoc,
                ← mul_assoc ((goodPairs G g emptyPartial).card : ℝ≥0∞),
                ENNReal.mul_inv_cancel hcard_ne hcard_top, one_mul]
    · simp only [hne, ↓reduceDIte, mul_zero]
      have hempty : goodPairs G g emptyPartial = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [hempty]
  rw [hLHS, hRHS_enn, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [ENNReal.toReal_mul]
    split_ifs <;> simp
  · intro g _
    refine ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ?_
    split_ifs
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top

/-- Marginal decomposition of `Rand_{D,G}` into `Rand_{D,G}(g)`. -/
theorem randExp_eq_sum_randExpGiven (D : Oracle n m → BitString l → PMF Bool) :
    (randExp D true).toReal =
      ∑ g : BitString l,
        (PMF.uniformOfFintype (BitString l) g).toReal * (randExpGiven D g true).toReal := by
  rw [randExp_true_toReal]
  simp only [randExpGiven, Cslib.Probability.PMF.bind_apply_toReal]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun H _ ↦ ?_
  ring

end PRGGames

end Papers.arxiv_2401_14319
