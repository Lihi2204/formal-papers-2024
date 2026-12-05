module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerard Memmi, "Home Spaces and Invariants
   to Analyze Parameterized Petri Nets", arXiv:2403.11779, https://arxiv.org/abs/2403.11779.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Order.Antichain
public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2403_11779.Defs
public import Papers.arxiv_2403_11779.Semiflows

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Order.WellQuasiOrder
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 4: Generating Sets, Decomposition Theorems, and Extremums

This module formalizes Section 4 ("Generating sets and minimality") and Corollary 1 of Gerard
Memmi, *"Home Spaces and Invariants to Analyze
Parameterized Petri Nets"* (`arXiv:2403.11779`,
`main.tex:404-409, 442-696`).

## Main results

- Generating-set hierarchy and strictness (`main.tex:464-466, 480-482`):
  `isGeneratingSetOver_nnrat_of_nat`, `isGeneratingSetOver_rat_of_nnrat`,
  `exists_generatingSetOver_nnrat_not_nat`, `exists_generatingSetOver_rat_not_nnrat`,
  `exists_basis_generatingSetOver_rat`.
- Gordan's Lemma (`\label{lem: Gordan}`, `main.tex:487-490`): `gordan_lemma` (via
  `Mathlib.Order.WellQuasiOrder`).
- Theorem 1 (`\label{th: over N}`, `main.tex:525-531`):
  `isMinimalSemiflow_iff_mem_every_nat_generatingSet`,
  `minimalSemiflows_finite_and_generatingSet`.
- Theorem 2 (`\label{th: min support}`, `main.tex:570-577`):
  `minimalSupport_unique_minimalSemiflow`, `minimalSupport_singleton_generates_nnrat`,
  `minimalSupport_singleton_generates_rat`.
- Theorem 3 (`\label{th: decomp}`, `main.tex:583-591`): `support_decomp_over_nnrat`.
- Corollary 1 (`\label{prop: bound-for-support}`, `main.tex:404-409`) and Theorem 4
  (`\label{th: bounds}`, `main.tex:598-626`):
  `PetriNet.minSemiflowBound`, `PetriNet.minSemiflowBound_isLeast`,
  `marking_le_minSemiflowBound`, `semiflowIntersection_eq_biInter_generatingSet`,
  `minSemiflowBound_isLeast_generatingSet`, `minSemiflowBound_eq_finsetMin_generatingSet`,
  `maxSemiflowSupport_eq_biUnion_generatingSet`,
  `maxSemiflowSupport_eq_support_sum_generatingSet`, `maxSemiflowSupport_isGreatest`.
-/

public section

namespace Papers.arxiv_2403_11779

universe u v

section GeneratingSets

variable {P : Type u} {T : Type v} [Fintype P]

/-- Every generating set over `ℕ` is a generating set over `ℚ≥0` (`main.tex:464`). -/
theorem isGeneratingSetOver_nnrat_of_nat {pn : PetriNet P T} {G : Set (P → ℕ)}
    (hG : pn.IsGeneratingSetOver ℕ G) : pn.IsGeneratingSetOver ℚ≥0 G := by
  rw [pn.isGeneratingSetOver_iff] at hG ⊢
  refine ⟨hG.1, fun f hf => ?_⟩
  rcases hG.2 f hf with ⟨s, α, hsG, hsum⟩
  refine ⟨s, fun g => (α g : ℚ≥0), hsG, fun p => ?_⟩
  have hp := hsum p
  simp only [Nat.cast_id] at hp
  have hp' := congrArg (Nat.cast (R := ℚ≥0)) hp
  simpa using hp'

/-- Every generating set over `ℚ≥0` is a generating set over `ℚ` (`main.tex:464`). -/
theorem isGeneratingSetOver_rat_of_nnrat {pn : PetriNet P T} {G : Set (P → ℕ)}
    (hG : pn.IsGeneratingSetOver ℚ≥0 G) : pn.IsGeneratingSetOver ℚ G := by
  rw [pn.isGeneratingSetOver_iff] at hG ⊢
  refine ⟨hG.1, fun f hf => ?_⟩
  rcases hG.2 f hf with ⟨s, α, hsG, hsum⟩
  refine ⟨s, fun g => (α g : ℚ), hsG, fun p => ?_⟩
  have hp := congrArg (NNRat.castHom ℚ) (hsum p)
  simpa only [map_sum, map_mul, map_natCast, NNRat.coe_castHom] using hp

/-- Every generating set over `ℕ` is a generating set over `ℚ` (`main.tex:464`). -/
theorem isGeneratingSetOver_rat_of_nat {pn : PetriNet P T} {G : Set (P → ℕ)}
    (hG : pn.IsGeneratingSetOver ℕ G) : pn.IsGeneratingSetOver ℚ G :=
  isGeneratingSetOver_rat_of_nnrat (isGeneratingSetOver_nnrat_of_nat hG)

/-- Strictness of the generating-set hierarchy (`main.tex:465`): a generating set over `ℚ≥0`
need not be a generating set over `ℕ`. -/
theorem exists_generatingSetOver_nnrat_not_nat :
    ∃ (pn : PetriNet (Fin 1) Empty) (G : Set (Fin 1 → ℕ)),
      pn.IsGeneratingSetOver ℚ≥0 G ∧ ¬ pn.IsGeneratingSetOver ℕ G := by
  let pn : PetriNet (Fin 1) Empty := ⟨fun _ t => t.elim, fun _ t => t.elim⟩
  let g₂ : Fin 1 → ℕ := fun _ => 2
  refine ⟨pn, {g₂}, ?_, ?_⟩
  · rw [pn.isGeneratingSetOver_iff]
    refine ⟨fun _ _ => by rw [pn.isPosSemiflow_iff]; intro t; exact t.elim, fun f _ => ?_⟩
    refine ⟨{g₂}, fun _ => (f 0 : ℚ≥0) / 2, by simp, fun p => ?_⟩
    fin_cases p
    simp [g₂]
  · rw [pn.isGeneratingSetOver_iff]
    rintro ⟨_, hgen⟩
    have hf1 : pn.IsPosSemiflow (fun _ => 1) := by
      rw [pn.isPosSemiflow_iff]; intro t; exact t.elim
    rcases hgen (fun _ => 1) hf1 with ⟨s, α, hsG, hsum⟩
    have h0 := hsum 0
    simp only [Nat.cast_id] at h0
    have heven : 2 ∣ ∑ g ∈ s, α g * g 0 := by
      refine Finset.dvd_sum fun g hg => ?_
      have hgeq : g = g₂ := Set.mem_singleton_iff.mp (hsG hg)
      subst hgeq
      exact dvd_mul_left 2 (α g₂)
    rw [← h0] at heven
    omega

/-- Strictness of the generating-set hierarchy (`main.tex:465`): a generating set over `ℚ`
need not be a generating set over `ℚ≥0`. -/
theorem exists_generatingSetOver_rat_not_nnrat :
    ∃ (pn : PetriNet (Fin 2) Empty) (G : Set (Fin 2 → ℕ)),
      pn.IsGeneratingSetOver ℚ G ∧ ¬ pn.IsGeneratingSetOver ℚ≥0 G := by
  let pn : PetriNet (Fin 2) Empty := ⟨fun _ t => t.elim, fun _ t => t.elim⟩
  let g₁ : Fin 2 → ℕ := ![1, 0]
  let g₂ : Fin 2 → ℕ := ![1, 1]
  have hne : g₁ ≠ g₂ := fun h => by
    have := congrFun h 1
    simp [g₁, g₂] at this
  refine ⟨pn, {g₁, g₂}, ?_, ?_⟩
  · rw [pn.isGeneratingSetOver_iff]
    refine ⟨fun _ _ => by rw [pn.isPosSemiflow_iff]; intro t; exact t.elim, fun f _ => ?_⟩
    classical
    refine ⟨{g₁, g₂}, fun g => if g = g₁ then (f 0 : ℚ) - (f 1 : ℚ) else (f 1 : ℚ),
      by simp, fun p => ?_⟩
    rw [Finset.sum_pair hne]
    fin_cases p <;> simp [g₁, g₂, hne.symm]
  · rw [pn.isGeneratingSetOver_iff]
    rintro ⟨_, hgen⟩
    have hf : pn.IsPosSemiflow ![0, 1] := by
      rw [pn.isPosSemiflow_iff]; intro t; exact t.elim
    rcases hgen ![0, 1] hf with ⟨s, α, hsG, hsum⟩
    have h0 := hsum 0
    have h1 := hsum 1
    have hle : ∑ g ∈ s, α g * (g 1 : ℚ≥0) ≤ ∑ g ∈ s, α g * (g 0 : ℚ≥0) := by
      refine Finset.sum_le_sum fun g hg => ?_
      have hmem : g = g₁ ∨ g = g₂ := hsG hg
      rcases hmem with rfl | rfl <;> simp [g₁, g₂]
    rw [← h0, ← h1] at hle
    norm_num at hle

/-- Extracting a `ℚ`-linearly independent generating set (a basis of `𝒱(𝒢)`) from any
generating set `𝒢` over `ℚ` (`main.tex:480-482`). -/
theorem exists_basis_generatingSetOver_rat {pn : PetriNet P T} {G : Set (P → ℕ)}
    (hG : pn.IsGeneratingSetOver ℚ G) :
    ∃ B : Set (P → ℕ), B ⊆ G ∧ pn.IsGeneratingSetOver ℚ B ∧
      LinearIndependent ℚ (fun b : B => fun p : P => (b.1 p : ℚ)) := by
  classical
  let toRat : (P → ℕ) → (P → ℚ) := fun f p => (f p : ℚ)
  have htoRat_inj : Function.Injective toRat := fun f g h => by
    funext p
    have hp : (f p : ℚ) = (g p : ℚ) := congrFun h p
    exact_mod_cast hp
  rcases exists_linearIndependent ℚ (toRat '' G) with ⟨S, hSsub, hSspan, hSli⟩
  let B : Set (P → ℕ) := toRat ⁻¹' S
  have hBG : B ⊆ G := by
    intro b hb
    rcases hSsub hb with ⟨g, hg, hgb⟩
    rwa [← htoRat_inj hgb]
  have hBimage : toRat '' B = S := by
    ext x
    constructor
    · rintro ⟨b, hb, rfl⟩; exact hb
    · intro hx
      rcases hSsub hx with ⟨g, _, rfl⟩
      exact ⟨g, hx, rfl⟩
  have hBli : LinearIndependent ℚ (fun b : B => toRat b.1) := by
    have hcomp : (fun b : B => toRat b.1) =
        ((↑) : S → (P → ℚ)) ∘ (fun b : B => ⟨toRat b.1, b.2⟩) := rfl
    rw [hcomp]
    refine hSli.comp _ fun b₁ b₂ h => ?_
    exact Subtype.ext (htoRat_inj (congrArg Subtype.val h))
  refine ⟨B, hBG, ?_, hBli⟩
  rw [pn.isGeneratingSetOver_iff] at hG ⊢
  refine ⟨fun b hb => hG.1 b (hBG hb), fun f hf => ?_⟩
  rcases hG.2 f hf with ⟨s, α, hsG, hsum⟩
  have hf_mem : toRat f ∈ Submodule.span ℚ (toRat '' G) := by
    have hfeq : toRat f = ∑ g ∈ s, α g • toRat g := by
      funext p
      simp only [toRat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact hsum p
    rw [hfeq]
    exact Submodule.sum_mem _ fun g hg =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, hsG hg, rfl⟩)
  rw [← hSspan, ← hBimage, Finsupp.mem_span_image_iff_linearCombination] at hf_mem
  rcases hf_mem with ⟨l, hlB, hl_eq⟩
  refine ⟨l.support, fun b => l b, fun b hb => hlB (Finset.mem_coe.mp hb), fun p => ?_⟩
  have hp := congrFun hl_eq.symm p
  simpa [Finsupp.linearCombination_apply, Finsupp.sum, toRat] using hp

end GeneratingSets

/-! ### Gordan's Lemma and Theorem 1 (Decomposition over `ℕ`) (`main.tex:487-560`) -/

section GordanAndNatDecomp

variable {P : Type u} {T : Type v} [Fintype P]

/-- The set of minimal positive semiflows is an antichain under the componentwise order. -/
theorem minimalSemiflows_isAntichain (pn : PetriNet P T) :
    IsAntichain (· ≤ ·) { f : P → ℕ | pn.IsMinimalSemiflow f } := by
  intro f hf g hg hne hle
  rw [Set.mem_ofPred_eq, pn.isMinimalSemiflow_iff] at hf hg
  exact hne (hg.2.2 f hf.1 hf.2.1 hle)

/-- The set of minimal positive semiflows is finite
(by Dickson's lemma / `Pi.wellQuasiOrderedLE`). -/
theorem minimalSemiflows_finite (pn : PetriNet P T) :
    { f : P → ℕ | pn.IsMinimalSemiflow f }.Finite :=
  WellQuasiOrderedLE.finite_of_isAntichain (minimalSemiflows_isAntichain pn)

/-- Every positive semiflow is an `ℕ`-linear combination of minimal positive semiflows. -/
theorem minimalSemiflows_isGeneratingSetOver_nat (pn : PetriNet P T) :
    pn.IsGeneratingSetOver ℕ { f : P → ℕ | pn.IsMinimalSemiflow f } := by
  classical
  rw [pn.isGeneratingSetOver_iff]
  refine ⟨fun g hg => (pn.isMinimalSemiflow_iff g).mp hg |>.1, ?_⟩
  suffices h : ∀ n : ℕ, ∀ f : P → ℕ, ∑ p : P, f p = n → pn.IsPosSemiflow f →
      ∃ (s : Finset (P → ℕ)) (α : (P → ℕ) → ℕ),
        (↑s : Set (P → ℕ)) ⊆ { g | pn.IsMinimalSemiflow g } ∧
          ∀ p : P, f p = ∑ g ∈ s, α g * g p by
    intro f hf
    rcases h (∑ p : P, f p) f rfl hf with ⟨s, α, hs, hsum⟩
    exact ⟨s, α, hs, fun p => by simpa using hsum p⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hfn hf
    by_cases hf0 : f = 0
    · subst hf0
      exact ⟨∅, fun _ => 0, by simp, fun p => by simp⟩
    · by_cases hmin : pn.IsMinimalSemiflow f
      · refine ⟨{f}, fun _ => 1, ?_, fun p => by simp⟩
        simp [hmin]
      · rw [pn.isMinimalSemiflow_iff] at hmin
        push Not at hmin
        rcases hmin hf hf0 with ⟨g, hg, hg0, hgf, hne⟩
        have hfg : pn.IsPosSemiflow (f - g) := hf.sub hg hgf
        have hfg_add : g + (f - g) = f := funext fun p => Nat.add_sub_of_le (hgf p)
        have hsum_add : ∑ p : P, g p + ∑ p : P, (f - g) p = n := by
          rw [← Finset.sum_add_distrib, ← hfn]
          refine Finset.sum_congr rfl fun p _ => Nat.add_sub_of_le (hgf p)
        have hg_pos : 0 < ∑ p : P, g p := by
          have hex : ∃ p, g p ≠ 0 := by
            by_contra hall; push Not at hall
            exact hg0 (funext hall)
          rcases hex with ⟨p, hp⟩
          exact lt_of_lt_of_le (Nat.pos_of_ne_zero hp)
            (Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p))
        have hsub_pos : 0 < ∑ p : P, (f - g) p := by
          have hex : ∃ p, g p < f p := by
            by_contra hall; push Not at hall
            exact hne (funext fun p => le_antisymm (hgf p) (hall p))
          rcases hex with ⟨p, hp⟩
          exact lt_of_lt_of_le (Nat.sub_pos_of_lt hp)
            (Finset.single_le_sum (f := fun x => f x - g x)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ p))
        rcases ih (∑ p : P, g p) (by omega) g rfl hg with ⟨s₁, α₁, hs₁, hsum₁⟩
        rcases ih (∑ p : P, (f - g) p) (by omega) (f - g) rfl hfg with ⟨s₂, α₂, hs₂, hsum₂⟩
        refine ⟨s₁ ∪ s₂,
          fun h => (if h ∈ s₁ then α₁ h else 0) + (if h ∈ s₂ then α₂ h else 0),
          ?_, fun p => ?_⟩
        · rw [Finset.coe_union]
          exact Set.union_subset hs₁ hs₂
        · have h1 : ∑ h ∈ s₁ ∪ s₂, (if h ∈ s₁ then α₁ h else 0) * h p =
              ∑ h ∈ s₁, α₁ h * h p := by
            have hfilt : (s₁ ∪ s₂).filter (· ∈ s₁) = s₁ := by ext x; simp
            calc
              ∑ h ∈ s₁ ∪ s₂, (if h ∈ s₁ then α₁ h else 0) * h p
                  = ∑ h ∈ s₁ ∪ s₂, if h ∈ s₁ then α₁ h * h p else 0 := by
                    refine Finset.sum_congr rfl fun h _ => by split_ifs <;> simp
              _ = ∑ h ∈ (s₁ ∪ s₂).filter (· ∈ s₁), α₁ h * h p := (Finset.sum_filter _ _).symm
              _ = ∑ h ∈ s₁, α₁ h * h p := by rw [hfilt]
          have h2 : ∑ h ∈ s₁ ∪ s₂, (if h ∈ s₂ then α₂ h else 0) * h p =
              ∑ h ∈ s₂, α₂ h * h p := by
            have hfilt : (s₁ ∪ s₂).filter (· ∈ s₂) = s₂ := by ext x; simp
            calc
              ∑ h ∈ s₁ ∪ s₂, (if h ∈ s₂ then α₂ h else 0) * h p
                  = ∑ h ∈ s₁ ∪ s₂, if h ∈ s₂ then α₂ h * h p else 0 := by
                    refine Finset.sum_congr rfl fun h _ => by split_ifs <;> simp
              _ = ∑ h ∈ (s₁ ∪ s₂).filter (· ∈ s₂), α₂ h * h p := (Finset.sum_filter _ _).symm
              _ = ∑ h ∈ s₂, α₂ h * h p := by rw [hfilt]
          have hfp : f p = g p + (f - g) p := (congrFun hfg_add p).symm
          calc
            f p = g p + (f - g) p := hfp
            _ = ∑ h ∈ s₁, α₁ h * h p + ∑ h ∈ s₂, α₂ h * h p := by rw [hsum₁ p, hsum₂ p]
            _ = ∑ h ∈ s₁ ∪ s₂, (if h ∈ s₁ then α₁ h else 0) * h p +
                  ∑ h ∈ s₁ ∪ s₂, (if h ∈ s₂ then α₂ h else 0) * h p := by rw [h1, h2]
            _ = ∑ h ∈ s₁ ∪ s₂,
                  ((if h ∈ s₁ then α₁ h else 0) + (if h ∈ s₂ then α₂ h else 0)) * h p := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun h _ => (add_mul _ _ _).symm

/-- Lemma `\label{lem: Gordan}` (Gordan circa 1885, `main.tex:487-490`):
there exists a finite generating set over `ℕ` for `ℱ⁺`. -/
theorem gordan_lemma (pn : PetriNet P T) :
    ∃ G : Finset (P → ℕ), pn.IsGeneratingSetOver ℕ (G : Set (P → ℕ)) := by
  have hfin := minimalSemiflows_finite pn
  refine ⟨hfin.toFinset, ?_⟩
  simpa [Set.Finite.coe_toFinset] using minimalSemiflows_isGeneratingSetOver_nat pn

/-- Theorem `\label{th: over N}` (Decomposition over `ℕ`, `main.tex:525-531`), part 1:
a vector `f` is a minimal semiflow iff it belongs to every generating set of `ℱ⁺` over `ℕ`. -/
theorem isMinimalSemiflow_iff_mem_every_nat_generatingSet (pn : PetriNet P T) (f : P → ℕ) :
    pn.IsMinimalSemiflow f ↔ ∀ G : Set (P → ℕ), pn.IsGeneratingSetOver ℕ G → f ∈ G := by
  constructor
  · intro hf G hG
    rw [pn.isMinimalSemiflow_iff] at hf
    rw [pn.isGeneratingSetOver_iff] at hG
    rcases hG.2 f hf.1 with ⟨s, α, hsG, hsum⟩
    have hsum' : ∀ p : P, f p = ∑ g ∈ s, α g * g p := fun p => by
      simpa using hsum p
    have hex : ∃ g ∈ s, α g ≠ 0 ∧ g ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hf.2.1
      funext p
      rw [hsum' p]
      refine Finset.sum_eq_zero fun g hg => ?_
      by_cases hα : α g = 0
      · simp [hα]
      · simp [hall g hg hα]
    rcases hex with ⟨g, hgs, hαg, hg0⟩
    have hgle : g ≤ f := by
      intro p
      rw [hsum' p]
      calc
        g p ≤ α g * g p := Nat.le_mul_of_pos_left (g p) (Nat.pos_of_ne_zero hαg)
        _ ≤ ∑ h ∈ s, α h * h p :=
          Finset.single_le_sum (f := fun h => α h * h p) (fun _ _ => Nat.zero_le _) hgs
    have hgf : g = f := hf.2.2 g (hG.1 g (hsG hgs)) hg0 hgle
    exact hgf ▸ hsG hgs
  · intro hall
    exact hall { g | pn.IsMinimalSemiflow g } (minimalSemiflows_isGeneratingSetOver_nat pn)

/-- Theorem `\label{th: over N}` (Decomposition over `ℕ`, `main.tex:530`), part 2:
the set of minimal semiflows of `ℱ⁺` is a finite generating set over `ℕ`. -/
theorem minimalSemiflows_finite_and_generatingSet (pn : PetriNet P T) :
    { f : P → ℕ | pn.IsMinimalSemiflow f }.Finite ∧
      pn.IsGeneratingSetOver ℕ { f : P → ℕ | pn.IsMinimalSemiflow f } :=
  ⟨minimalSemiflows_finite pn, minimalSemiflows_isGeneratingSetOver_nat pn⟩

end GordanAndNatDecomp

/-! ### Theorem 2 (Minimal Support) and Theorem 3 (Decomposition over `ℚ⁺`) (`main.tex:568-593`) -/

section MinimalSupportAndRatDecomp

variable {P : Type u} {T : Type v} [Fintype P]

private theorem exists_reduced_posSemiflow {pn : PetriNet P T} {f g : P → ℕ}
    (hf : pn.IsPosSemiflow f) (hg : pn.IsPosSemiflow g)
    (hsub : Function.support g ⊆ Function.support f) (hg0 : g ≠ 0) :
    ∃ p₁ : P, g p₁ ≠ 0 ∧ f p₁ ≠ 0 ∧
      let h : P → ℕ := fun p => g p₁ * f p - f p₁ * g p
      pn.IsPosSemiflow h ∧
      (∀ p, f p₁ * g p ≤ g p₁ * f p) ∧
      Function.support h ⊆ Function.support f ∧
      h p₁ = 0 := by
  classical
  let sg : Finset P := Finset.univ.filter (fun p => g p ≠ 0)
  have hsg_ne : sg.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hg0
    funext p
    by_contra hp
    have : p ∈ sg := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
    rw [hemp] at this
    exact Finset.notMem_empty p this
  have hex_min := Finset.exists_min_image sg (fun p => (f p : ℚ) / (g p : ℚ)) hsg_ne
  rcases hex_min with ⟨p₁, hp₁_mem, hp₁_min⟩
  have hgp₁ : g p₁ ≠ 0 := (Finset.mem_filter.mp hp₁_mem).2
  have hfp₁ : f p₁ ≠ 0 := Function.mem_support.mp (hsub (Function.mem_support.mpr hgp₁))
  have hle : ∀ p : P, f p₁ * g p ≤ g p₁ * f p := by
    intro p
    by_cases hgp : g p = 0
    · simp [hgp]
    · have hp_mem : p ∈ sg := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hgp⟩
      have hrat := hp₁_min p hp_mem
      have hg1_pos : (0 : ℚ) < (g p₁ : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hgp₁)
      have hgp_pos : (0 : ℚ) < (g p : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hgp)
      rw [div_le_div_iff₀ hg1_pos hgp_pos] at hrat
      have hrat' : ((f p₁ * g p : ℕ) : ℚ) ≤ ((g p₁ * f p : ℕ) : ℚ) := by
        push_cast; linarith
      exact_mod_cast hrat'
  let h : P → ℕ := fun p => g p₁ * f p - f p₁ * g p
  have hh_sf : pn.IsPosSemiflow h := (hf.smul (g p₁)).sub (hg.smul (f p₁)) hle
  have hh_supp : Function.support h ⊆ Function.support f := by
    intro p hp
    simp only [Function.mem_support, h] at hp ⊢
    intro hfp
    have hgp : g p = 0 := by
      by_contra hgp'
      exact (Function.mem_support.mp (hsub (Function.mem_support.mpr hgp'))) hfp
    simp [hfp, hgp] at hp
  have hhp₁ : h p₁ = 0 := by
    simp only [h]
    rw [mul_comm (g p₁) (f p₁)]
    exact Nat.sub_self _
  exact ⟨p₁, hgp₁, hfp₁, hh_sf, hle, hh_supp, hhp₁⟩

private theorem minimalSupport_proportional {pn : PetriNet P T} {I : Set P}
    (hI : pn.IsMinimalSupport I) {f g : P → ℕ}
    (hf : pn.IsPosSemiflow f) (hfs : Function.support f = I)
    (hg : pn.IsPosSemiflow g) (hgs : Function.support g = I) :
    ∃ p₁ : P, g p₁ ≠ 0 ∧ f p₁ ≠ 0 ∧ g p₁ • f = f p₁ • g := by
  have hI' := (pn.isMinimalSupport_iff I).mp hI
  have hg0 : g ≠ 0 := by
    intro h0
    rcases hI'.2.1 with ⟨p, hp⟩
    rw [← hgs, h0, Function.support_zero] at hp
    exact hp
  rcases exists_reduced_posSemiflow hf hg (by rw [hfs, hgs]) hg0 with
    ⟨p₁, hgp₁, hfp₁, hh_sf, hle, hh_supp, hhp₁⟩
  have hh0 : (fun p => g p₁ * f p - f p₁ * g p) = 0 := by
    by_contra hne
    have hstrict : Function.support (fun p => g p₁ * f p - f p₁ * g p) ⊂ I := by
      refine ssubset_iff_subset_ne.mpr ⟨hfs ▸ hh_supp, fun heq => ?_⟩
      have hp₁_I : p₁ ∈ I := hgs ▸ Function.mem_support.mpr hgp₁
      rw [← heq] at hp₁_I
      exact hp₁_I hhp₁
    exact hI'.2.2 _ hh_sf hne hstrict
  refine ⟨p₁, hgp₁, hfp₁, funext fun p => ?_⟩
  have hsub0 : g p₁ * f p - f p₁ * g p = 0 := congrFun hh0 p
  have hle_p := hle p
  simp only [Pi.smul_apply, smul_eq_mul]
  omega

/-- Theorem `\label{th: min support}` (Minimal support, `main.tex:570-574`), part (i):
for every minimal support `I`, there is a unique minimal semiflow `f` with `‖f‖ = I`, and
every `g ∈ ℱ⁺` with `‖g‖ = I` is an `ℕ`-multiple of `f`. -/
theorem minimalSupport_unique_minimalSemiflow {pn : PetriNet P T} {I : Set P}
    (hI : pn.IsMinimalSupport I) :
    ∃! f : P → ℕ, pn.IsMinimalSemiflow f ∧ Function.support f = I ∧
      ∀ g, pn.IsPosSemiflow g → Function.support g = I → ∃ k : ℕ, g = k • f := by
  have hI' := (pn.isMinimalSupport_iff I).mp hI
  rcases hI'.1 with ⟨g₀, hg₀, hg₀s⟩
  let d : ℕ := Finset.univ.gcd g₀
  have hd_pos : 0 < d := by
    rcases hI'.2.1 with ⟨p, hp⟩
    have hgp : g₀ p ≠ 0 := Function.mem_support.mp (hg₀s.symm ▸ hp)
    by_contra hd0
    have hd0' : d = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hd0)
    have hdvd : d ∣ g₀ p := Finset.gcd_dvd (Finset.mem_univ p)
    rw [hd0', zero_dvd_iff] at hdvd
    exact hgp hdvd
  let f : P → ℕ := fun p => g₀ p / d
  have hdf : d • f = g₀ := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, f]
    exact Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ p))
  have hf_sf : pn.IsPosSemiflow f := by
    rw [pn.isPosSemiflow_iff] at hg₀ ⊢
    intro t
    have ht := hg₀ t
    rw [← hdf, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul] at ht
    exact Nat.eq_of_mul_eq_mul_left hd_pos ht
  have hf_supp : Function.support f = I := by
    have := support_smul_nat_eq (Nat.ne_of_gt hd_pos) f
    rw [hdf, hg₀s] at this
    exact this.symm
  have hf_gcd : Finset.univ.gcd f = 1 := by
    have hmul : d * Finset.univ.gcd f = d := by
      have h1 : (Finset.univ.gcd fun p : P => d * f p) = d * Finset.univ.gcd f := by
        simpa using (Finset.gcd_mul_left (s := (Finset.univ : Finset P)) (f := f) (a := d))
      have h2 : (fun p => d * f p) = g₀ := hdf
      rw [h2] at h1
      exact h1.symm
    have : d * Finset.univ.gcd f = d * 1 := by simpa using hmul
    exact Nat.eq_of_mul_eq_mul_left hd_pos this
  have hf_mult : ∀ g, pn.IsPosSemiflow g → Function.support g = I → ∃ k : ℕ, g = k • f := by
    intro g hg hgs
    rcases minimalSupport_proportional hI hg hgs hf_sf hf_supp with ⟨p₁, hfp₁, _, hprop⟩
    let a : ℕ := f p₁
    let b : ℕ := g p₁
    let c : ℕ := Nat.gcd a b
    have hc_pos : 0 < c := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero hfp₁)
    let a' : ℕ := a / c
    let b' : ℕ := b / c
    have ha_eq : c * a' = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
    have hb_eq : c * b' = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
    have hcop : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hc_pos
    have hprop' : ∀ p, a' * g p = b' * f p := by
      intro p
      have hp := congrFun hprop p
      simp only [Pi.smul_apply, smul_eq_mul] at hp
      have : c * (a' * g p) = c * (b' * f p) := by
        calc
          c * (a' * g p) = (c * a') * g p := (mul_assoc _ _ _).symm
          _ = a * g p := by rw [ha_eq]
          _ = b * f p := hp
          _ = (c * b') * f p := by rw [hb_eq]
          _ = c * (b' * f p) := mul_assoc _ _ _
      exact Nat.eq_of_mul_eq_mul_left hc_pos this
    have ha'_dvd_all : ∀ p ∈ (Finset.univ : Finset P), a' ∣ f p := by
      intro p _
      have hdvd : a' ∣ b' * f p := ⟨g p, (hprop' p).symm⟩
      exact hcop.dvd_of_dvd_mul_left hdvd
    have ha'_dvd_one : a' ∣ 1 := by
      rw [← hf_gcd]
      exact Finset.dvd_gcd ha'_dvd_all
    have ha'_one : a' = 1 := Nat.eq_one_of_dvd_one ha'_dvd_one
    refine ⟨b', funext fun p => ?_⟩
    have hp := hprop' p
    rw [ha'_one, one_mul] at hp
    simpa [Pi.smul_apply, smul_eq_mul] using hp
  have hf_ne0 : f ≠ 0 := by
    intro h0
    rcases hI'.2.1 with ⟨p, hp⟩
    rw [← hf_supp, h0, Function.support_zero] at hp
    exact hp
  have hf_min : pn.IsMinimalSemiflow f := by
    rw [pn.isMinimalSemiflow_iff]
    refine ⟨hf_sf, hf_ne0, fun g hg hg0 hgf => ?_⟩
    have hgsub : Function.support g ⊆ I := by
      intro p hp
      rw [← hf_supp]
      intro hfp
      have : g p ≤ 0 := hfp ▸ hgf p
      exact hp (Nat.eq_zero_of_le_zero this)
    have hgs : Function.support g = I := by
      by_contra hne
      exact hI'.2.2 g hg hg0 (ssubset_iff_subset_ne.mpr ⟨hgsub, hne⟩)
    rcases hf_mult g hg hgs with ⟨k, rfl⟩
    have hk_ne0 : k ≠ 0 := by
      rintro rfl; exact hg0 (by simp)
    have hk_le1 : k ≤ 1 := by
      rcases hI'.2.1 with ⟨p, hp⟩
      have hfp : 0 < f p := Nat.pos_of_ne_zero (Function.mem_support.mp (hf_supp.symm ▸ hp))
      have hp_le : k * f p ≤ 1 * f p := by simpa using hgf p
      exact Nat.le_of_mul_le_mul_right hp_le hfp
    have hk1 : k = 1 := by omega
    simp [hk1]
  refine ⟨f, ⟨hf_min, hf_supp, hf_mult⟩, ?_⟩
  rintro f' ⟨hf'_min, hf'_supp, _⟩
  have hf'_sf := (pn.isMinimalSemiflow_iff f').mp hf'_min |>.1
  rcases hf_mult f' hf'_sf hf'_supp with ⟨k, rfl⟩
  have hk_ne0 : k ≠ 0 := by
    rintro rfl
    exact ((pn.isMinimalSemiflow_iff _).mp hf'_min).2.1 (by simp)
  have hle : f ≤ k • f := fun p => Nat.le_mul_of_pos_left (f p) (Nat.pos_of_ne_zero hk_ne0)
  exact (((pn.isMinimalSemiflow_iff _).mp hf'_min).2.2 f hf_sf hf_ne0 hle).symm

/-- Theorem `\label{th: min support}` (`main.tex:576`), part (ii) over `ℚ≥0`:
any positive semiflow `g` with minimal support `I` generates `ℱ⁺_I` over `ℚ≥0`. -/
theorem minimalSupport_singleton_generates_nnrat {pn : PetriNet P T} {I : Set P}
    (hI : pn.IsMinimalSupport I) {g : P → ℕ} (hg : pn.IsPosSemiflow g)
    (hgs : Function.support g = I) :
    ∀ h, pn.IsPosSemiflow h → Function.support h = I →
      ∃ α : ℚ≥0, ∀ p : P, (h p : ℚ≥0) = α * (g p : ℚ≥0) := by
  intro h hh hhs
  rcases minimalSupport_proportional hI hh hhs hg hgs with ⟨p₁, hgp₁, _, hprop⟩
  refine ⟨(h p₁ : ℚ≥0) / (g p₁ : ℚ≥0), fun p => ?_⟩
  have hp := congrFun hprop p
  simp only [Pi.smul_apply, smul_eq_mul] at hp
  have hp_q : (g p₁ : ℚ≥0) * (h p : ℚ≥0) = (h p₁ : ℚ≥0) * (g p : ℚ≥0) := by
    exact_mod_cast hp
  have hg_ne : (g p₁ : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hgp₁
  rw [div_mul_eq_mul_div, ← hp_q, mul_div_cancel_left₀ _ hg_ne]

/-- Theorem `\label{th: min support}` (`main.tex:576`), part (ii) over `ℚ`:
any positive semiflow `g` with minimal support `I` generates `ℱ⁺_I` over `ℚ`. -/
theorem minimalSupport_singleton_generates_rat {pn : PetriNet P T} {I : Set P}
    (hI : pn.IsMinimalSupport I) {g : P → ℕ} (hg : pn.IsPosSemiflow g)
    (hgs : Function.support g = I) :
    ∀ h, pn.IsPosSemiflow h → Function.support h = I →
      ∃ α : ℚ, ∀ p : P, (h p : ℚ) = α * (g p : ℚ) := by
  intro h hh hhs
  rcases minimalSupport_singleton_generates_nnrat hI hg hgs h hh hhs with ⟨α, hα⟩
  refine ⟨(α : ℚ), fun p => ?_⟩
  have hp := congrArg (NNRat.cast (K := ℚ)) (hα p)
  simpa using hp

/-- Theorem `\label{th: decomp}` (Decomposition over `ℚ⁺`, `main.tex:583-591`):
any support `I` of a positive semiflow is covered by the finite family `M` of minimal supports
included in `I`, and every `f ∈ ℱ⁺` with `‖f‖ ⊆ I` is a `ℚ≥0`-linear combination of any choice
of positive semiflows `g_J` with `‖g_J‖ = J` (`J ∈ M`). -/
theorem support_decomp_over_nnrat {pn : PetriNet P T} {I : Set P}
    (hI : ∃ f₀, pn.IsPosSemiflow f₀ ∧ Function.support f₀ = I) :
    let M : Set (Set P) := { J | pn.IsMinimalSupport J ∧ J ⊆ I }
    M.Finite ∧
      I = ⋃ J ∈ M, J ∧
      ∀ (g : Set P → P → ℕ),
        (∀ J ∈ M, pn.IsPosSemiflow (g J) ∧ Function.support (g J) = J) →
        ∀ f, pn.IsPosSemiflow f → Function.support f ⊆ I →
          ∃ (s : Finset (Set P)) (α : Set P → ℚ≥0),
            (↑s : Set (Set P)) ⊆ M ∧
            ∀ p : P, (f p : ℚ≥0) = ∑ J ∈ s, α J * (g J p : ℚ≥0) := by
  classical
  intro M
  have hMfin : M.Finite := Set.toFinite M
  have hdecomp : ∀ (g : Set P → P → ℕ),
      (∀ J ∈ M, pn.IsPosSemiflow (g J) ∧ Function.support (g J) = J) →
      ∀ f, pn.IsPosSemiflow f → Function.support f ⊆ I →
        ∃ (s : Finset (Set P)) (α : Set P → ℚ≥0),
          (↑s : Set (Set P)) ⊆ M ∧
          ∀ p : P, (f p : ℚ≥0) = ∑ J ∈ s, α J * (g J p : ℚ≥0) := by
    intro g hg
    suffices h : ∀ n : ℕ, ∀ f : P → ℕ,
        (Finset.univ.filter (fun p => f p ≠ 0)).card = n →
        pn.IsPosSemiflow f → Function.support f ⊆ I →
        ∃ (s : Finset (Set P)) (α : Set P → ℚ≥0),
          (↑s : Set (Set P)) ⊆ M ∧
          ∀ p : P, (f p : ℚ≥0) = ∑ J ∈ s, α J * (g J p : ℚ≥0) by
      intro f hf hfI
      exact h _ f rfl hf hfI
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro f hcard hf hfI
      by_cases hf0 : f = 0
      · subst hf0
        exact ⟨∅, fun _ => 0, by simp, fun p => by simp⟩
      · let C : Finset (Finset P) :=
          Finset.univ.filter fun S : Finset P =>
            S.Nonempty ∧ (↑S : Set P) ⊆ Function.support f ∧
              ∃ h', pn.IsPosSemiflow h' ∧ Function.support h' = (↑S : Set P)
        have hf_fin : (Finset.univ.filter (fun p => f p ≠ 0)) ∈ C := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, f, hf, ?_⟩
          · by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            apply hf0; funext p; by_contra hp
            have : p ∈ Finset.univ.filter (fun p => f p ≠ 0) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
            rw [hemp] at this; exact Finset.notMem_empty p this
          · intro p hp
            exact (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
          · ext p; simp
        rcases Finset.exists_min_image C Finset.card ⟨_, hf_fin⟩ with ⟨S₀, hS₀_mem, hS₀_min⟩
        have hS₀_prop := (Finset.mem_filter.mp hS₀_mem).2
        let J : Set P := (↑S₀ : Set P)
        have hJ_min : pn.IsMinimalSupport J := by
          rw [pn.isMinimalSupport_iff]
          refine ⟨hS₀_prop.2.2, Finset.coe_nonempty.mpr hS₀_prop.1,
            fun h' hh' hh'0 hstrict => ?_⟩
          let Sh' : Finset P := Finset.univ.filter (fun p => h' p ≠ 0)
          have hSh'_coe : (↑Sh' : Set P) = Function.support h' := by ext p; simp [Sh']
          have hSh'_ne : Sh'.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            apply hh'0; funext p; by_contra hp
            have : p ∈ Sh' := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
            rw [hemp] at this; exact Finset.notMem_empty p this
          have hSh'_mem : Sh' ∈ C :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSh'_ne,
              hSh'_coe.symm ▸ hstrict.subset.trans hS₀_prop.2.1, h', hh', hSh'_coe.symm⟩
          have hcard_le : S₀.card ≤ Sh'.card := hS₀_min Sh' hSh'_mem
          have hcard_lt : Sh'.card < S₀.card :=
            Finset.card_lt_card (Finset.coe_ssubset.mp (hSh'_coe.symm ▸ hstrict))
          omega
        have hJ_M : J ∈ M := ⟨hJ_min, hS₀_prop.2.1.trans hfI⟩
        have hgJ := hg J hJ_M
        have hgJ_ne0 : g J ≠ 0 := by
          intro h0
          rcases hS₀_prop.1 with ⟨p, hp⟩
          have hpJ : p ∈ J := Finset.mem_coe.mpr hp
          rw [← hgJ.2, h0, Function.support_zero] at hpJ
          exact hpJ
        rcases exists_reduced_posSemiflow hf hgJ.1 (hgJ.2.symm ▸ hS₀_prop.2.1) hgJ_ne0 with
          ⟨p₁, hgp₁, hfp₁, hh_sf, hle, hh_supp, hhp₁⟩
        let hrem : P → ℕ := fun p => g J p₁ * f p - f p₁ * g J p
        have hrem_card_lt : (Finset.univ.filter (fun p => hrem p ≠ 0)).card < n := by
          rw [← hcard]
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
          · intro p hp
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hh_supp (Finset.mem_filter.mp hp).2⟩
          · refine ⟨p₁, Finset.mem_filter.mpr ⟨Finset.mem_univ p₁, hfp₁⟩, ?_⟩
            simp [hrem, hhp₁]
        rcases ih _ hrem_card_lt hrem rfl hh_sf (hh_supp.trans hfI) with
          ⟨s₁, α₁, hs₁M, hsum₁⟩
        let c : ℚ≥0 := (g J p₁ : ℚ≥0)
        have hc_ne : c ≠ 0 := Nat.cast_ne_zero.mpr hgp₁
        let s : Finset (Set P) := insert J s₁
        let α : Set P → ℚ≥0 := fun K =>
          (if K = J then (f p₁ : ℚ≥0) / c else 0) + (if K ∈ s₁ then α₁ K / c else 0)
        refine ⟨s, α, ?_, fun p => ?_⟩
        · rw [Finset.coe_insert]
          exact Set.insert_subset hJ_M hs₁M
        · have h1 : ∑ K ∈ s, (if K = J then (f p₁ : ℚ≥0) / c else 0) * (g K p : ℚ≥0) =
              ((f p₁ : ℚ≥0) / c) * (g J p : ℚ≥0) := by
            simp [s, Finset.sum_ite_eq']
          have h2 : ∑ K ∈ s, (if K ∈ s₁ then α₁ K / c else 0) * (g K p : ℚ≥0) =
              (∑ K ∈ s₁, α₁ K * (g K p : ℚ≥0)) / c := by
            have hfilt : s.filter (· ∈ s₁) = s₁ := by
              ext K; simp [s]
            calc
              ∑ K ∈ s, (if K ∈ s₁ then α₁ K / c else 0) * (g K p : ℚ≥0)
                  = ∑ K ∈ s, if K ∈ s₁ then (α₁ K / c) * (g K p : ℚ≥0) else 0 := by
                    refine Finset.sum_congr rfl fun K _ => ?_
                    split_ifs <;> simp
              _ = ∑ K ∈ s₁, (α₁ K / c) * (g K p : ℚ≥0) := by
                    rw [← Finset.sum_filter, hfilt]
              _ = (∑ K ∈ s₁, α₁ K * (g K p : ℚ≥0)) / c := by
                    rw [Finset.sum_div]
                    refine Finset.sum_congr rfl fun K _ => by rw [div_mul_eq_mul_div]
          have hrem_eq : (hrem p : ℚ≥0) + (f p₁ : ℚ≥0) * (g J p : ℚ≥0) =
              c * (f p : ℚ≥0) := by
            have hnat : hrem p + f p₁ * g J p = g J p₁ * f p := Nat.sub_add_cancel (hle p)
            change (hrem p : ℚ≥0) + (f p₁ : ℚ≥0) * (g J p : ℚ≥0) = (g J p₁ : ℚ≥0) * (f p : ℚ≥0)
            exact_mod_cast hnat
          have hf_eq : (f p : ℚ≥0) =
              ((f p₁ : ℚ≥0) / c) * (g J p : ℚ≥0) + (hrem p : ℚ≥0) / c := by
            apply mul_left_cancel₀ hc_ne
            rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hc_ne, mul_div_cancel₀ _ hc_ne,
              add_comm, hrem_eq]
          calc
            (f p : ℚ≥0) = ((f p₁ : ℚ≥0) / c) * (g J p : ℚ≥0) + (hrem p : ℚ≥0) / c := hf_eq
            _ = ((f p₁ : ℚ≥0) / c) * (g J p : ℚ≥0) +
                  (∑ K ∈ s₁, α₁ K * (g K p : ℚ≥0)) / c := by rw [hsum₁ p]
            _ = ∑ K ∈ s, (if K = J then (f p₁ : ℚ≥0) / c else 0) * (g K p : ℚ≥0) +
                  ∑ K ∈ s, (if K ∈ s₁ then α₁ K / c else 0) * (g K p : ℚ≥0) := by
                rw [h1, h2]
            _ = ∑ K ∈ s, α K * (g K p : ℚ≥0) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun K _ => (add_mul _ _ _).symm
  have hcover : I = ⋃ J ∈ M, J := by
    ext p
    constructor
    · intro hp
      rcases hI with ⟨f₀, hf₀, hf₀s⟩
      have hchoose : ∀ J : Set P, ∃ gJ : P → ℕ,
          J ∈ M → pn.IsPosSemiflow gJ ∧ Function.support gJ = J := by
        intro J
        by_cases hJM : J ∈ M
        · rcases ((pn.isMinimalSupport_iff J).mp hJM.1).1 with ⟨gJ, hgJ, hgJs⟩
          exact ⟨gJ, fun _ => ⟨hgJ, hgJs⟩⟩
        · exact ⟨0, fun h => False.elim (hJM h)⟩
      choose g hg using hchoose
      rcases hdecomp g hg f₀ hf₀ (by rw [hf₀s]) with ⟨s, α, hsM, hsum⟩
      have hfp₀ : (f₀ p : ℚ≥0) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Function.mem_support.mp (hf₀s.symm ▸ hp))
      rw [hsum p] at hfp₀
      have hex : ∃ J ∈ s, α J * (g J p : ℚ≥0) ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hfp₀ (Finset.sum_eq_zero hall)
      rcases hex with ⟨J, hJs, hne⟩
      have hgJp : g J p ≠ 0 := by
        intro h0; exact hne (by simp [h0])
      have hJM : J ∈ M := hsM hJs
      exact Set.mem_biUnion hJM ((hg J hJM).2 ▸ Function.mem_support.mpr hgJp)
    · intro hp
      rcases Set.mem_iUnion₂.mp hp with ⟨J, hJM, hpJ⟩
      exact hJM.2 hpJ
  exact ⟨hMfin, hcover, hdecomp⟩

end MinimalSupportAndRatDecomp

/-! ### Corollary 1 and Theorem 4: Three Extremums `ι`, `μ`, `ρ` (`main.tex:404-409, 595-695`) -/

section ThreeExtremums

variable {P : Type u} {T : Type v} [Fintype P]

private theorem exists_min_generatingSet_isLeast {pn : PetriNet P T} {E : Finset (P → ℕ)}
    (hE : pn.IsGeneratingSetOver ℚ≥0 (E : Set (P → ℕ))) {p : P} (q₀ : P → ℕ)
    (hp : p ∈ pn.maxSemiflowSupport) :
    ∃ e₀ ∈ E, e₀ p ≠ 0 ∧
      IsLeast (pn.semiflowRatios p q₀) (semiflowRatio e₀ q₀ p) ∧
      IsLeast { r : ℚ | ∃ e ∈ E, e p ≠ 0 ∧ r = semiflowRatio e q₀ p }
        (semiflowRatio e₀ q₀ p) := by
  rw [pn.isGeneratingSetOver_iff] at hE
  rw [pn.mem_maxSemiflowSupport_iff] at hp
  rcases hp with ⟨f₀, hf₀, hf₀p⟩
  rcases hE.2 f₀ hf₀ with ⟨s₀, α₀, hs₀E, hsum₀⟩
  let Ep : Finset (P → ℕ) := E.filter (fun e => e p ≠ 0)
  have hne : Ep.Nonempty := by
    have hfp0 : (f₀ p : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hf₀p
    rw [hsum₀ p] at hfp0
    have hex : ∃ e ∈ s₀, α₀ e * (e p : ℚ≥0) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hfp0 (Finset.sum_eq_zero hall)
    rcases hex with ⟨e, hes, hne'⟩
    have hep : e p ≠ 0 := fun h0 => hne' (by simp [h0])
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (hs₀E hes), hep⟩⟩
  rcases Finset.exists_min_image Ep (fun e => semiflowRatio e q₀ p) hne with
    ⟨e₀, he₀_filt, he₀_min⟩
  rcases Finset.mem_filter.mp he₀_filt with ⟨he₀E, he₀p⟩
  let m : ℚ := semiflowRatio e₀ q₀ p
  have hle_all : ∀ r ∈ pn.semiflowRatios p q₀, m ≤ r := by
    intro r hr
    rw [pn.mem_semiflowRatios_iff] at hr
    rcases hr with ⟨f, hf, hfp, rfl⟩
    rcases hE.2 f hf with ⟨s, α, hsE, hsum⟩
    have hterm_le : ∀ e ∈ s, m * (e p : ℚ) ≤ ((dotProduct e q₀ : ℕ) : ℚ) := by
      intro e hes
      by_cases hep : e p = 0
      · simp [hep]
      · have he_filt : e ∈ Ep :=
          Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (hsE hes), hep⟩
        have hm_le : m ≤ semiflowRatio e q₀ p := he₀_min e he_filt
        have hep_pos : (0 : ℚ) < (e p : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hep)
        exact (le_div_iff₀ hep_pos).mp hm_le
    have hsum_q : ∀ x : P, (f x : ℚ) = ∑ e ∈ s, (α e : ℚ) * (e x : ℚ) := by
      intro x
      have hx := congrArg (NNRat.castHom ℚ) (hsum x)
      simpa only [map_sum, map_mul, map_natCast, NNRat.coe_castHom] using hx
    have hdot_eq : ((dotProduct f q₀ : ℕ) : ℚ) =
        ∑ e ∈ s, (α e : ℚ) * ((dotProduct e q₀ : ℕ) : ℚ) := by
      simp only [dotProduct, Nat.cast_sum, Nat.cast_mul]
      calc
        ∑ x : P, (f x : ℚ) * (q₀ x : ℚ)
            = ∑ x : P, (∑ e ∈ s, (α e : ℚ) * (e x : ℚ)) * (q₀ x : ℚ) := by
              refine Finset.sum_congr rfl fun x _ => by rw [hsum_q x]
        _ = ∑ x : P, ∑ e ∈ s, (α e : ℚ) * ((e x : ℚ) * (q₀ x : ℚ)) := by
              refine Finset.sum_congr rfl fun x _ => by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun e _ => by ring
        _ = ∑ e ∈ s, ∑ x : P, (α e : ℚ) * ((e x : ℚ) * (q₀ x : ℚ)) := Finset.sum_comm
        _ = ∑ e ∈ s, (α e : ℚ) * ∑ x : P, (e x : ℚ) * (q₀ x : ℚ) := by
              refine Finset.sum_congr rfl fun e _ => (Finset.mul_sum _ _ _).symm
    have hmul_le : m * (f p : ℚ) ≤ ((dotProduct f q₀ : ℕ) : ℚ) := by
      rw [hsum_q p, hdot_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun e hes => ?_
      have hα0 : (0 : ℚ) ≤ (α e : ℚ) := NNRat.cast_nonneg (α e)
      have := mul_le_mul_of_nonneg_left (hterm_le e hes) hα0
      linarith
    have hfp_pos : (0 : ℚ) < (f p : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hfp)
    exact (le_div_iff₀ hfp_pos).mpr hmul_le
  refine ⟨e₀, he₀E, he₀p, ?_, ?_⟩
  · refine ⟨?_, hle_all⟩
    rw [pn.mem_semiflowRatios_iff]
    exact ⟨e₀, hE.1 e₀ (Finset.mem_coe.mpr he₀E), he₀p, rfl⟩
  · refine ⟨⟨e₀, he₀E, he₀p, rfl⟩, ?_⟩
    rintro r ⟨e, heE, hep, rfl⟩
    exact he₀_min e (Finset.mem_filter.mpr ⟨heE, hep⟩)

/-- Existence of the minimum semiflow ratio `μ(p, q₀)` for any place `p ∈ ρ`
(`main.tex:408,604`). -/
theorem PetriNet.exists_least_semiflowRatio (pn : PetriNet P T) (p : P) (q₀ : P → ℕ)
    (hp : p ∈ pn.maxSemiflowSupport) :
    ∃ m : ℚ, IsLeast (pn.semiflowRatios p q₀) m := by
  rcases gordan_lemma pn with ⟨G, hG⟩
  rcases exists_min_generatingSet_isLeast (isGeneratingSetOver_nnrat_of_nat hG) q₀ hp with
    ⟨e₀, _, _, hleast, _⟩
  exact ⟨semiflowRatio e₀ q₀ p, hleast⟩

/-- Extremum `μ(p, q₀) = min { (fᵀ q₀) / f(p) | f ∈ ℱ⁺, f(p) ≠ 0 }` (`main.tex:408,604`). -/
noncomputable def PetriNet.minSemiflowBound (pn : PetriNet P T) (p : P) (q₀ : P → ℕ)
    (hp : p ∈ pn.maxSemiflowSupport) : ℚ :=
  Classical.choose (pn.exists_least_semiflowRatio p q₀ hp)

/-- `PetriNet.minSemiflowBound` is the exact least element of `pn.semiflowRatios p q₀`. -/
theorem PetriNet.minSemiflowBound_isLeast (pn : PetriNet P T) (p : P) (q₀ : P → ℕ)
    (hp : p ∈ pn.maxSemiflowSupport) :
    IsLeast (pn.semiflowRatios p q₀) (pn.minSemiflowBound p q₀ hp) :=
  Classical.choose_spec (pn.exists_least_semiflowRatio p q₀ hp)

/-- Corollary `\label{prop: bound-for-support}` (`main.tex:404-409`):
for any place `p` belonging to the support of at least one positive semiflow and every reachable
marking `q ∈ RS(PN, {q₀})`, `q(p) ≤ μ(p, q₀)`. -/
theorem marking_le_minSemiflowBound {pn : PetriNet P T} {p : P} {q₀ : P → ℕ}
    (hp : p ∈ pn.maxSemiflowSupport) {q : P → ℕ} (hq : q ∈ ReachabilitySet pn.toLTS {q₀}) :
    (q p : ℚ) ≤ pn.minSemiflowBound p q₀ hp := by
  have hmem := (pn.minSemiflowBound_isLeast p q₀ hp).1
  rw [pn.mem_semiflowRatios_iff] at hmem
  rcases hmem with ⟨f, hf, hfp, heq⟩
  rw [heq]
  exact subSemiflow_place_bound_rat hf.isSubSemiflow hfp hq

/-- Theorem `\label{th: bounds}` (`main.tex:610-616`), item 1:
for any finite generating set `E` of `ℱ⁺` over `ℚ` (and hence also over `ℚ≥0` or `ℕ`),
`ι = ⋂_{f ∈ ℱ⁺} HS(f, q₀) = ⋂_{e ∈ E} HS(e, q₀)`. -/
theorem semiflowIntersection_eq_biInter_generatingSet {pn : PetriNet P T} {E : Finset (P → ℕ)}
    (hE : pn.IsGeneratingSetOver ℚ (E : Set (P → ℕ))) (q₀ : P → ℕ) :
    pn.semiflowIntersection q₀ =
      ⋂ e ∈ (E : Set (P → ℕ)), semiflowHomeSpace (fun p => (e p : ℚ)) q₀ := by
  rw [pn.isGeneratingSetOver_iff] at hE
  ext q
  simp only [pn.mem_semiflowIntersection_iff, Set.mem_iInter, mem_semiflowHomeSpace_nat_iff]
  constructor
  · intro hall e heE
    exact hall e (hE.1 e heE)
  · intro hall f hf
    rcases hE.2 f hf with ⟨s, α, hsE, hsum⟩
    have hq_rat : ((dotProduct f q : ℕ) : ℚ) = ((dotProduct f q₀ : ℕ) : ℚ) := by
      simp only [dotProduct, Nat.cast_sum, Nat.cast_mul]
      calc
        ∑ p : P, (f p : ℚ) * (q p : ℚ)
            = ∑ p : P, (∑ e ∈ s, α e * (e p : ℚ)) * (q p : ℚ) := by
              refine Finset.sum_congr rfl fun p _ => by rw [hsum p]
        _ = ∑ p : P, ∑ e ∈ s, α e * ((e p : ℚ) * (q p : ℚ)) := by
              refine Finset.sum_congr rfl fun p _ => by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun e _ => by ring
        _ = ∑ e ∈ s, ∑ p : P, α e * ((e p : ℚ) * (q p : ℚ)) := Finset.sum_comm
        _ = ∑ e ∈ s, α e * ∑ p : P, (e p : ℚ) * (q p : ℚ) := by
              refine Finset.sum_congr rfl fun e _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ e ∈ s, α e * ∑ p : P, (e p : ℚ) * (q₀ p : ℚ) := by
              refine Finset.sum_congr rfl fun e hes => ?_
              have heq := hall e (hsE hes)
              have heq_rat : ∑ p : P, (e p : ℚ) * (q p : ℚ) =
                  ∑ p : P, (e p : ℚ) * (q₀ p : ℚ) := by
                simp only [dotProduct] at heq
                exact_mod_cast heq
              rw [heq_rat]
        _ = ∑ e ∈ s, ∑ p : P, α e * ((e p : ℚ) * (q₀ p : ℚ)) := by
              refine Finset.sum_congr rfl fun e _ => Finset.mul_sum _ _ _
        _ = ∑ p : P, ∑ e ∈ s, α e * ((e p : ℚ) * (q₀ p : ℚ)) := Finset.sum_comm
        _ = ∑ p : P, (∑ e ∈ s, α e * (e p : ℚ)) * (q₀ p : ℚ) := by
              refine Finset.sum_congr rfl fun p _ => by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun e _ => by ring
        _ = ∑ p : P, (f p : ℚ) * (q₀ p : ℚ) := by
              refine Finset.sum_congr rfl fun p _ => by rw [hsum p]
    exact_mod_cast hq_rat

/-- Theorem `\label{th: bounds}` (`main.tex:617-620`), item 2 (`IsLeast` form):
for any finite generating set `E` of `ℱ⁺` over `ℚ≥0` (and hence also over `ℕ`) and `p ∈ ρ`,
`μ(p, q₀)` is the minimum of `(eᵀ q₀) / e(p)` over `{e ∈ E | e(p) ≠ 0}`. -/
theorem minSemiflowBound_isLeast_generatingSet {pn : PetriNet P T} {E : Finset (P → ℕ)}
    (hE : pn.IsGeneratingSetOver ℚ≥0 (E : Set (P → ℕ))) {p : P} (q₀ : P → ℕ)
    (hp : p ∈ pn.maxSemiflowSupport) :
    IsLeast { r : ℚ | ∃ e ∈ E, e p ≠ 0 ∧ r = semiflowRatio e q₀ p }
      (pn.minSemiflowBound p q₀ hp) := by
  rcases exists_min_generatingSet_isLeast hE q₀ hp with ⟨e₀, _, _, hleast_all, hleast_E⟩
  have heq : pn.minSemiflowBound p q₀ hp = semiflowRatio e₀ q₀ p :=
    (pn.minSemiflowBound_isLeast p q₀ hp).unique hleast_all
  rw [heq]
  exact hleast_E

/-- Finite set of semiflow bound ratios `{ (eᵀ q₀) / e(p) | e ∈ E, e(p) ≠ 0 }` for a finite
family `E` of positive semiflows. -/
def genSetSemiflowRatios (E : Finset (P → ℕ)) (p : P) (q₀ : P → ℕ) : Finset ℚ :=
  (E.filter (fun e => e p ≠ 0)).image (fun e => semiflowRatio e q₀ p)

/-- Membership characterization for `genSetSemiflowRatios`. -/
theorem mem_genSetSemiflowRatios_iff {E : Finset (P → ℕ)} {p : P} {q₀ : P → ℕ} {r : ℚ} :
    r ∈ genSetSemiflowRatios E p q₀ ↔ ∃ e ∈ E, e p ≠ 0 ∧ semiflowRatio e q₀ p = r := by
  simp only [genSetSemiflowRatios, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e, ⟨heE, hep⟩, hr⟩
    exact ⟨e, heE, hep, hr⟩
  · rintro ⟨e, heE, hep, hr⟩
    exact ⟨e, ⟨heE, hep⟩, hr⟩

/-- Theorem `\label{th: bounds}` (`main.tex:617-620`), item 2 (`Finset.min'` + reachability bound):
for any finite generating set `E` of `ℱ⁺` over `ℚ≥0` (and hence also over `ℕ`) and any `p ∈ ρ`,
`μ(p, q₀) = min { (eᵀ q₀) / e(p) | e ∈ E, e(p) ≠ 0 }` and `q(p) ≤ μ(p, q₀)` for all reachable
`q ∈ RS(PN, {q₀})`. -/
theorem minSemiflowBound_eq_finsetMin_generatingSet {pn : PetriNet P T} {E : Finset (P → ℕ)}
    (hE : pn.IsGeneratingSetOver ℚ≥0 (E : Set (P → ℕ))) {p : P} (q₀ : P → ℕ)
    (hp : p ∈ pn.maxSemiflowSupport) :
    ∃ hne : (genSetSemiflowRatios E p q₀).Nonempty,
      pn.minSemiflowBound p q₀ hp = (genSetSemiflowRatios E p q₀).min' hne ∧
      ∀ q ∈ ReachabilitySet pn.toLTS {q₀}, (q p : ℚ) ≤ pn.minSemiflowBound p q₀ hp := by
  have hleast := minSemiflowBound_isLeast_generatingSet hE q₀ hp
  rcases hleast.1 with ⟨e₀, he₀E, he₀p, he₀_eq⟩
  have hne : (genSetSemiflowRatios E p q₀).Nonempty :=
    ⟨semiflowRatio e₀ q₀ p, mem_genSetSemiflowRatios_iff.mpr ⟨e₀, he₀E, he₀p, rfl⟩⟩
  refine ⟨hne, ?_, fun q hq => marking_le_minSemiflowBound hp hq⟩
  apply le_antisymm
  · have hmem := Finset.min'_mem (genSetSemiflowRatios E p q₀) hne
    rcases mem_genSetSemiflowRatios_iff.mp hmem with ⟨e, heE, hep, he_eq⟩
    exact hleast.2 ⟨e, heE, hep, he_eq.symm⟩
  · rw [he₀_eq]
    exact Finset.min'_le (genSetSemiflowRatios E p q₀) _
      (mem_genSetSemiflowRatios_iff.mpr ⟨e₀, he₀E, he₀p, rfl⟩)

/-- Theorem `\label{th: bounds}` (`main.tex:621-624`), item 3:
for any finite generating set `E` of `ℱ⁺` over `ℚ` (and hence also over `ℚ≥0` or `ℕ`),
`ρ = ⋃_{f ∈ ℱ⁺} ‖f‖ = ⋃_{e ∈ E} ‖e‖`. -/
theorem maxSemiflowSupport_eq_biUnion_generatingSet {pn : PetriNet P T} {E : Finset (P → ℕ)}
    (hE : pn.IsGeneratingSetOver ℚ (E : Set (P → ℕ))) :
    pn.maxSemiflowSupport = ⋃ e ∈ (E : Set (P → ℕ)), Function.support e := by
  classical
  rw [pn.isGeneratingSetOver_iff] at hE
  ext p
  simp only [pn.mem_maxSemiflowSupport_iff, Set.mem_iUnion, Function.mem_support, exists_prop]
  constructor
  · rintro ⟨f, hf, hfp⟩
    rcases hE.2 f hf with ⟨s, α, hsE, hsum⟩
    have hfp_pos : (0 : ℚ) < (f p : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hfp)
    have hsplit : (f p : ℚ) +
        ∑ e ∈ s.filter (fun e => α e < 0), (-α e) * (e p : ℚ) =
        ∑ e ∈ s.filter (fun e => 0 < α e), α e * (e p : ℚ) := by
      have hsum_p := hsum p
      have hpart : ∑ e ∈ s, α e * (e p : ℚ) =
          ∑ e ∈ s.filter (fun e => 0 < α e), α e * (e p : ℚ) +
            ∑ e ∈ s.filter (fun e => α e < 0), α e * (e p : ℚ) := by
        have h1 : s.filter (fun e => 0 < α e) ∪ s.filter (fun e => α e < 0) =
            s.filter (fun e => α e ≠ 0) := by
          ext e; simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨he, hpos⟩ | ⟨he, hneg⟩) <;> exact ⟨he, by linarith⟩
          · rintro ⟨he, hne⟩
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact Or.inr ⟨he, hlt⟩
            · exact Or.inl ⟨he, hgt⟩
        rw [← Finset.sum_union]
        · rw [h1]
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun e hes hnot => ?_
          simp only [Finset.mem_filter, hes, true_and, not_not] at hnot
          simp [hnot]
        · rw [Finset.disjoint_filter]
          intro e _ h1 h2; linarith
      have hneg_eq : ∑ e ∈ s.filter (fun e => α e < 0), (-α e) * (e p : ℚ) =
          -(∑ e ∈ s.filter (fun e => α e < 0), α e * (e p : ℚ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun e _ => by ring
      linarith
    have hneg_nonneg : 0 ≤ ∑ e ∈ s.filter (fun e => α e < 0), (-α e) * (e p : ℚ) :=
      Finset.sum_nonneg fun e he => by
        have hneg : α e < 0 := (Finset.mem_filter.mp he).2
        exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have hrhs_pos : 0 < ∑ e ∈ s.filter (fun e => 0 < α e), α e * (e p : ℚ) := by linarith
    have hex : ∃ e ∈ s.filter (fun e => 0 < α e), 0 < α e * (e p : ℚ) := by
      by_contra hall
      push Not at hall
      have : ∑ e ∈ s.filter (fun e => 0 < α e), α e * (e p : ℚ) ≤ 0 :=
        Finset.sum_nonpos hall
      linarith
    rcases hex with ⟨e, he_filt, he_pos⟩
    have heE : e ∈ (E : Set (P → ℕ)) := hsE (Finset.mem_filter.mp he_filt).1
    have hep : e p ≠ 0 := by
      intro h0; simp [h0] at he_pos
    exact ⟨e, heE, hep⟩
  · rintro ⟨e, heE, hep⟩
    exact ⟨e, hE.1 e heE, hep⟩

/-- Theorem `\label{th: bounds}` (`main.tex:623`), sum-support form:
for any finite generating set `E` of `ℱ⁺` over `ℚ`, `ρ = ‖∑_{e ∈ E} e‖`. -/
theorem maxSemiflowSupport_eq_support_sum_generatingSet {pn : PetriNet P T} {E : Finset (P → ℕ)}
    (hE : pn.IsGeneratingSetOver ℚ (E : Set (P → ℕ))) :
    pn.maxSemiflowSupport = Function.support (∑ e ∈ E, e) := by
  rw [maxSemiflowSupport_eq_biUnion_generatingSet hE, support_finset_sum_nat]

/-- `ρ` is the greatest support among all positive semiflows in `ℱ⁺` (`main.tex:605,694`). -/
theorem maxSemiflowSupport_isGreatest (pn : PetriNet P T) :
    IsGreatest { I : Set P | ∃ f, pn.IsPosSemiflow f ∧ Function.support f = I }
      pn.maxSemiflowSupport := by
  rcases gordan_lemma pn with ⟨G, hG⟩
  have hG_rat := isGeneratingSetOver_rat_of_nat hG
  refine ⟨?_, ?_⟩
  · refine ⟨∑ e ∈ G, e, ?_, (maxSemiflowSupport_eq_support_sum_generatingSet hG_rat).symm⟩
    exact pn.isPosSemiflow_sum G id fun e he => (pn.isGeneratingSetOver_iff ℕ _).mp hG |>.1 e he
  · rintro I ⟨f, hf, rfl⟩ p hp
    exact (pn.mem_maxSemiflowSupport_iff).mpr ⟨f, hf, hp⟩

end ThreeExtremums

end Papers.arxiv_2403_11779
