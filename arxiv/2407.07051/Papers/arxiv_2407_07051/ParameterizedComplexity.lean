module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051v3,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.TreewidthDPAlg
public import PaperLib.Combinatorics.GraphMinor.Contraction
public import CslibFrontier.Computability.Complexity.Parameterized
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Computable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OLoops
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parameterized Counting Complexity Framework & Canonical Problems

This module establishes the strongly uniform parameterized counting complexity framework of
Section 2.2 and Appendix A.3:

* `IsCountingFPT`: strongly uniform fixed-parameter tractability (`f(κ x) · (|enc x| + 1)^c`
  multi-tape Turing machine time/space with computable `f : ℕ → ℕ`), bridging to
  `Cslib.Complexity.ComputableInFPTTime`.
* `ParsimoniousParamReducible` and `ParamTuringReducible`: strongly uniform parsimonious and
  non-adaptive batch FPT Turing reductions, closed under composition and preserving `IsCountingFPT`.
* Canonical counting problems: `parCliqueCount`, `parModCliqueCount`, `SharpW1Hard`, `ModW1Hard`,
  `parIndSub`, `parModIndSub`, `EncSimpleGraph`, `parColSub`, `parModColSub`, `IsRECGraphClass`,
  and `HasUnboundedTreewidth`.
-/

public section

namespace Papers.arxiv_2407_07051

open Cslib.Complexity Turing.MultiTapeTM SimpleGraph Finset
open scoped BigOperators

/-! ### Strongly Uniform Parameterized Counting Complexity -/

section ParameterizedFramework

/-- A counting/function problem `P : α → β` with encoding `encIn`, output encoding `encOut`, and
parameterization `κ : α → ℕ` is *strongly uniform fixed-parameter tractable* (`IsCountingFPT`) if
there exist a computable function `f : ℕ → ℕ` and a constant `c : ℕ` such that a native multi-tape
Turing machine computes `P` in time and space `O(f (κ x) · (|encIn x| + 1)^c)`. -/
@[expose] def IsCountingFPT {α β : Type} (P : α →
  β) (encIn : α ↪ List Bool) (encOut : β ↪ List Bool)
    (κ : α → ℕ) : Prop :=
  ∃ (f : ℕ → ℕ) (c : ℕ),
    IsComputable f encNat encNat ∧
    ComputableInO P encIn encOut
      (fun x => f (κ x) * ((encIn x).length + 1) ^ c)
      (fun x => f (κ x) * ((encIn x).length + 1) ^ c)

/-- Every strongly uniform `IsCountingFPT` function is `Cslib.Complexity.ComputableInFPTTime`. -/
theorem IsCountingFPT.computableInFPTTime {α β : Type} {P : α → β} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {κ : α → ℕ} (h : IsCountingFPT P encIn encOut κ) :
    Cslib.Complexity.ComputableInFPTTime P encIn encOut κ := by
  obtain ⟨_, _, _, hO⟩ := h
  exact hO.computableInFPTTime

/-- Any polynomial-time computable function is `IsCountingFPT` for every parameterization. -/
theorem IsCountingFPT.of_polyTime {α β : Type} {f : α → β} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} (hf : ComputableInPolyTime f encIn encOut) (κ : α → ℕ) :
    IsCountingFPT f encIn encOut κ := by
  obtain ⟨d, _, hd⟩ := hf.exists_degree
  refine ⟨fun _ => 1, d, isComputable_of_computable_enc
    (computable_encNat.comp (Computable.const 1)), ?_⟩
  exact hd.inO.mono_le (fun _ => (one_mul _).ge) (fun _ => (one_mul _).ge)

/-- Prefix sum of a computable `ℕ → ℕ` function is computable. -/
theorem isComputable_prefixSum {f : ℕ → ℕ} (hf : IsComputable f encNat encNat) :
    IsComputable (fun k => ∑ j ∈ Finset.range (k + 1), f j) encNat encNat := by
  have hf_c : Computable f :=
    hf.computable computable_encNat primrec_bitsToNat.to_comp bitsToNat_bits
  have hrec : Computable (fun k : ℕ =>
      Nat.rec (motive := fun _ => ℕ) (f 0) (fun y ih => ih + f (y + 1)) k) :=
    Computable.nat_rec Computable.id (Computable.const (f 0))
      (Primrec.nat_add.to_comp.comp
        (Computable.snd.comp Computable.snd)
        (hf_c.comp (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd)))).to₂
  have heq (k : ℕ) : Nat.rec (motive := fun _ => ℕ) (f 0) (fun y ih => ih + f (y + 1)) k =
      ∑ j ∈ Finset.range (k + 1), f j := by
    induction k with
    | zero => simp
    | succ m ih =>
      change Nat.rec (motive := fun _ => ℕ) (f 0) (fun y ih => ih + f (y + 1)) m + f (m + 1) = _
      rw [ih, ← Finset.sum_range_succ]
  exact isComputable_of_computable_enc (computable_encNat.comp (hrec.of_eq heq))

private theorem primrec_pow_const (c : ℕ) : Primrec (fun n : ℕ => n ^ c) := by
  induction c with
  | zero => exact (Primrec.const 1).of_eq fun _ => by simp
  | succ k ih => exact (Primrec.nat_mul.comp ih Primrec.id).of_eq fun n => (pow_succ n k).symm

/-- Composition of computable `ℕ → ℕ` functions is computable. -/
theorem isComputable_comp_nat {f g : ℕ → ℕ} (hf : IsComputable f encNat encNat)
    (hg : IsComputable g encNat encNat) :
    IsComputable (f ∘ g) encNat encNat :=
  hf.comp hg

private theorem le_sum_range_succ_nat {f : ℕ → ℕ} {i k : ℕ} (h : i ≤ k) :
    f i ≤ ∑ j ∈ Finset.range (k + 1), f j :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

private theorem comp_fpt_arith {L F₁ c₁ l n F₂ F₂' c₂ : ℕ}
    (hn : n ≤ l * (F₁ * (L + 1) ^ c₁ + 1)) (hF : F₂ ≤ F₂') :
    F₁ * (L + 1) ^ c₁ + F₂ * (n + 1) ^ c₂ ≤
      (F₁ + F₂' * ((l + 1) * (F₁ + 1)) ^ c₂) * (L + 1) ^ (c₁ + c₁ * c₂) := by
  have hP : 1 ≤ (L + 1) ^ c₁ := Nat.one_le_pow _ _ (Nat.succ_pos L)
  have hQ : 1 ≤ ((L + 1) ^ c₁) ^ c₂ := Nat.one_le_pow _ _ hP
  have hn' : n + 1 ≤ (l + 1) * (F₁ + 1) * (L + 1) ^ c₁ := by
    have h1 := Nat.mul_le_mul_left l hP
    nlinarith only [hn, h1, hP]
  have h₁ : (n + 1) ^ c₂ ≤ ((l + 1) * (F₁ + 1)) ^ c₂ * ((L + 1) ^ c₁) ^ c₂ := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left hn' c₂
  have h₂ := Nat.mul_le_mul hF h₁
  have h₃ := Nat.mul_le_mul_left (F₂' * ((l + 1) * (F₁ + 1)) ^ c₂ * ((L + 1) ^ c₁) ^ c₂) hP
  have h₄ := Nat.mul_le_mul_left (F₁ * (L + 1) ^ c₁) hQ
  rw [Nat.pow_add, Nat.pow_mul]
  calc F₁ * (L + 1) ^ c₁ + F₂ * (n + 1) ^ c₂
      ≤ F₁ * (L + 1) ^ c₁ * ((L + 1) ^ c₁) ^ c₂ +
        F₂' * ((l + 1) * (F₁ + 1)) ^ c₂ * ((L + 1) ^ c₁) ^ c₂ * (L + 1) ^ c₁ := by
        rw [Nat.mul_one] at h₃ h₄
        rw [← Nat.mul_assoc] at h₂
        omega
    _ = _ := by ring

/-- Strongly uniform `IsCountingFPT` is closed under composition along a computable parameter
bound `κ₂ (f a) ≤ g (κ₁ a)`. -/
theorem IsCountingFPT.comp {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {κA : α → ℕ} {κB : β → ℕ} {f : α → β} {g : β → γ} {h : ℕ → ℕ}
    (hg : IsCountingFPT g encB encC κB) (hf : IsCountingFPT f encA encB κA)
    (hh : IsComputable h encNat encNat) (hκ : ∀ a, κB (f a) ≤ h (κA a)) :
    IsCountingFPT (g ∘ f) encA encC κA := by
  obtain ⟨F₂, c₂, hF₂, hgO⟩ := hg
  obtain ⟨F₁, c₁, hF₁, hfO⟩ := hf
  obtain ⟨l, hl⟩ := hfO.length_le
  let F₂' : ℕ → ℕ := fun k => ∑ j ∈ Finset.range (h k + 1), F₂ j
  let Fnew : ℕ → ℕ := fun k => F₁ k + F₂' k * ((l + 1) * (F₁ k + 1)) ^ c₂
  have hF₂'_c : IsComputable F₂' encNat encNat :=
    isComputable_comp_nat (isComputable_prefixSum hF₂) hh
  have hFnew_c : IsComputable Fnew encNat encNat := by
    have h1 : Computable F₁ :=
      hF₁.computable computable_encNat primrec_bitsToNat.to_comp bitsToNat_bits
    have h2 : Computable F₂' :=
      hF₂'_c.computable computable_encNat primrec_bitsToNat.to_comp bitsToNat_bits
    have hcomb : Primrec fun p : ℕ × ℕ => p.1 + p.2 * ((l + 1) * (p.1 + 1)) ^ c₂ :=
      Primrec.nat_add.comp Primrec.fst
        (Primrec.nat_mul.comp Primrec.snd
          ((primrec_pow_const c₂).comp
            (Primrec.nat_mul.comp (Primrec.const (l + 1)) (Primrec.succ.comp Primrec.fst))))
    exact isComputable_of_computable_enc
      (computable_encNat.comp ((hcomb.to_comp.comp (Computable.pair h1 h2)).of_eq fun _ => rfl))
  refine ⟨Fnew, c₁ + c₁ * c₂, hFnew_c, (hgO.comp hfO).mono_le (fun a => ?_) (fun a => ?_)⟩
  all_goals
    exact comp_fpt_arith (hl a) (le_sum_range_succ_nat (hκ a))

/-- Pairing two `IsCountingFPT` functions on the same input is `IsCountingFPT`. -/
theorem IsCountingFPT.prod {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {κ : α → ℕ} {f : α → β} {g : α → γ}
    (hf : IsCountingFPT f encA encB κ) (hg : IsCountingFPT g encA encC κ) :
    IsCountingFPT (fun a => (f a, g a)) encA (encPair encB encC) κ := by
  obtain ⟨F₁, c₁, hF₁, hfO⟩ := hf
  obtain ⟨F₂, c₂, hF₂, hgO⟩ := hg
  let F : ℕ → ℕ := fun k => F₁ k + F₂ k
  have hF_c : IsComputable F encNat encNat := by
    have h1 : Computable F₁ :=
      hF₁.computable computable_encNat primrec_bitsToNat.to_comp bitsToNat_bits
    have h2 : Computable F₂ :=
      hF₂.computable computable_encNat primrec_bitsToNat.to_comp bitsToNat_bits
    have hadd : Primrec fun p : ℕ × ℕ => p.1 + p.2 :=
      Primrec.nat_add.comp Primrec.fst Primrec.snd
    exact isComputable_of_computable_enc
      (computable_encNat.comp ((hadd.to_comp.comp (Computable.pair h1 h2)).of_eq fun _ => rfl))
  refine ⟨F, max c₁ c₂, hF_c, (hfO.prod hgO).mono_le (fun a => ?_) (fun a => ?_)⟩
  all_goals
    have hpos : 0 < (encA a).length + 1 := Nat.succ_pos _
    have h1 := Nat.mul_le_mul_left (F₁ (κ a)) (Nat.pow_le_pow_right hpos (le_max_left c₁ c₂))
    have h2 := Nat.mul_le_mul_left (F₂ (κ a)) (Nat.pow_le_pow_right hpos (le_max_right c₁ c₂))
    dsimp only [F]
    rw [Nat.add_mul]
    omega

/-- Any `IsComputable` function of the parameter `κ x` (where `κ` is poly-time computable from
`encIn`) is `IsCountingFPT`. -/
theorem IsCountingFPT.of_computable_on_param {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {κ : α → ℕ} {h : ℕ → β}
    (hκ : ComputableInPolyTime κ encIn encNat) (hh : IsComputable h encNat encOut) :
    IsCountingFPT (fun x => h (κ x)) encIn encOut κ := by
  obtain ⟨T, hT_c, hO⟩ := IsComputable.exists_computable_bound hh
  obtain ⟨d, _, hd⟩ := hκ.exists_degree
  refine ⟨fun k => T k + 1, d, ?_, (hO.comp hd.inO).mono_le (fun x => ?_) (fun x => ?_)⟩
  · have hc := hT_c.computable computable_encNat primrec_bitsToNat.to_comp bitsToNat_bits
    exact isComputable_of_computable_enc
      (computable_encNat.comp (Primrec.succ.to_comp.comp hc))
  all_goals
    have hpos : 1 ≤ ((encIn x).length + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hTle : T (κ x) ≤ T (κ x) * ((encIn x).length + 1) ^ d := Nat.le_mul_of_pos_right _ hpos
    dsimp only [Function.comp_apply]
    rw [Nat.add_mul, one_mul]
    omega

/-- Equality-preserving encoding transport for `IsCountingFPT`. -/
theorem IsCountingFPT.of_eq {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {κ : α → ℕ} {f g : α → β} (hf : IsCountingFPT f encIn encOut κ) (h : ∀ x, f x = g x) :
    IsCountingFPT g encIn encOut κ := by
  obtain ⟨F, c, hF, hO⟩ := hf
  exact ⟨F, c, hF, hO.of_enc_eq fun x => congrArg encOut (h x).symm⟩

/-- Strongly uniform **parsimonious parameterized reduction** from `(P₁, κ₁)` to `(P₂, κ₂)`:
an `IsCountingFPT` map `red : α₁ → α₂` with computable parameter bound `κ₂ (red x) ≤ g (κ₁ x)`
and exact value preservation `P₁ x = P₂ (red x)`. -/
@[expose] def ParsimoniousParamReducible {α₁ α₂ β : Type} (P₁ : α₁ → β) (P₂ : α₂ → β)
    (enc₁ : α₁ ↪ List Bool) (enc₂ : α₂ ↪ List Bool) (κ₁ : α₁ → ℕ) (κ₂ : α₂ → ℕ) : Prop :=
  ∃ (red : α₁ → α₂) (g : ℕ → ℕ),
    IsCountingFPT red enc₁ enc₂ κ₁ ∧
    IsComputable g encNat encNat ∧
    (∀ x, κ₂ (red x) ≤ g (κ₁ x)) ∧
    ∀ x, P₁ x = P₂ (red x)

theorem ParsimoniousParamReducible.refl {α β : Type} (P : α → β) (enc : α ↪ List Bool)
    (κ : α → ℕ) : ParsimoniousParamReducible P P enc enc κ κ :=
  ⟨id, id, IsCountingFPT.of_polyTime ComputableInPolyTime.id' κ,
    ComputableInPolyTime.id'.isComputable, fun _ => le_rfl, fun _ => rfl⟩

theorem ParsimoniousParamReducible.trans {α₁ α₂ α₃ β : Type}
    {P₁ : α₁ → β} {P₂ : α₂ → β} {P₃ : α₃ → β}
    {enc₁ : α₁ ↪ List Bool} {enc₂ : α₂ ↪ List Bool} {enc₃ : α₃ ↪ List Bool}
    {κ₁ : α₁ → ℕ} {κ₂ : α₂ → ℕ} {κ₃ : α₃ → ℕ}
    (h₁₂ : ParsimoniousParamReducible P₁ P₂ enc₁ enc₂ κ₁ κ₂)
    (h₂₃ : ParsimoniousParamReducible P₂ P₃ enc₂ enc₃ κ₂ κ₃) :
    ParsimoniousParamReducible P₁ P₃ enc₁ enc₃ κ₁ κ₃ := by
  obtain ⟨r₁, g₁, hr₁, hg₁, hκ₁, heq₁⟩ := h₁₂
  obtain ⟨r₂, g₂, hr₂, hg₂, hκ₂, heq₂⟩ := h₂₃
  refine ⟨r₂ ∘ r₁, fun k => ∑ j ∈ Finset.range (g₁ k + 1), g₂ j,
    hr₂.comp hr₁ hg₁ hκ₁, isComputable_comp_nat (isComputable_prefixSum hg₂) hg₁,
    fun x => (hκ₂ (r₁ x)).trans (le_sum_range_succ_nat (hκ₁ x)),
    fun x => (heq₁ x).trans (heq₂ (r₁ x))⟩

theorem ParsimoniousParamReducible.isCountingFPT {α₁ α₂ β : Type}
    {P₁ : α₁ → β} {P₂ : α₂ → β} {enc₁ : α₁ ↪ List Bool} {enc₂ : α₂ ↪ List Bool}
    {encB : β ↪ List Bool} {κ₁ : α₁ → ℕ} {κ₂ : α₂ → ℕ}
    (hred : ParsimoniousParamReducible P₁ P₂ enc₁ enc₂ κ₁ κ₂)
    (hP₂ : IsCountingFPT P₂ enc₂ encB κ₂) :
    IsCountingFPT P₁ enc₁ encB κ₁ := by
  obtain ⟨r, g, hr, hg, hκ, heq⟩ := hred
  exact (hP₂.comp hr hg hκ).of_eq fun x => (heq x).symm

theorem ParsimoniousParamReducible.map_output {α₁ α₂ β γ : Type}
    {P₁ : α₁ → β} {P₂ : α₂ → β} {enc₁ : α₁ ↪ List Bool} {enc₂ : α₂ ↪ List Bool}
    {κ₁ : α₁ → ℕ} {κ₂ : α₂ → ℕ} (hred : ParsimoniousParamReducible P₁ P₂ enc₁ enc₂ κ₁ κ₂)
    (φ : β → γ) :
    ParsimoniousParamReducible (fun x => φ (P₁ x)) (fun y => φ (P₂ y)) enc₁ enc₂ κ₁ κ₂ := by
  obtain ⟨r, g, hr, hg, hκ, heq⟩ := hred
  exact ⟨r, g, hr, hg, hκ, fun x => congrArg φ (heq x)⟩

/-- Strongly uniform **parameterized Turing reduction** (batch oracle model) from `(P₁, κ₁)` to
`(P₂, κ₂)`: on input `x`, an `IsCountingFPT` algorithm produces a list of oracle queries
`queries x` all satisfying `κ₂ y ≤ g (κ₁ x)` for a computable `g`, and an `IsCountingFPT`
post-processor combines `(x, (queries x).map P₂)` to yield `P₁ x`. -/
@[expose] def ParamTuringReducible {α₁ α₂ β₁ β₂ : Type} (P₁ : α₁ → β₁) (P₂ : α₂ → β₂)
    (enc₁ : α₁ ↪ List Bool) (enc₂ : α₂ ↪ List Bool)
    (encB₁ : β₁ ↪ List Bool) (encB₂ : β₂ ↪ List Bool) (κ₁ : α₁ → ℕ) (κ₂ : α₂ → ℕ) : Prop :=
  ∃ (queries : α₁ → List α₂) (combine : α₁ × List β₂ → β₁) (g : ℕ → ℕ),
    IsCountingFPT queries enc₁ (encList enc₂) κ₁ ∧
    IsCountingFPT combine (encPair enc₁ (encList encB₂)) encB₁ (fun p => κ₁ p.1) ∧
    IsComputable g encNat encNat ∧
    (∀ x, ∀ y ∈ queries x, κ₂ y ≤ g (κ₁ x)) ∧
    ∀ x, combine (x, (queries x).map P₂) = P₁ x

/-- Every parsimonious parameterized reduction is a parameterized Turing reduction. -/
theorem ParamTuringReducible.of_parsimonious {α₁ α₂ β : Type} [Inhabited β]
    {P₁ : α₁ → β} {P₂ : α₂ → β} {enc₁ : α₁ ↪ List Bool} {enc₂ : α₂ ↪ List Bool}
    {encB : β ↪ List Bool} {κ₁ : α₁ → ℕ} {κ₂ : α₂ → ℕ}
    (hred : ParsimoniousParamReducible P₁ P₂ enc₁ enc₂ κ₁ κ₂) :
    ParamTuringReducible P₁ P₂ enc₁ enc₂ encB encB κ₁ κ₂ := by
  obtain ⟨r, g, hr, hg, hκ, heq⟩ := hred
  have hsingle : ComputableInPolyTime (fun y : α₂ => [y]) enc₂ (encList enc₂) :=
    (ComputableInPolyTime.cons enc₂).comp (.prod .id' (.const []))
  have hq : IsCountingFPT (fun x => [r x]) enc₁ (encList enc₂) κ₁ :=
    (IsCountingFPT.of_polyTime hsingle κ₂).comp hr hg hκ
  have hcomb : IsCountingFPT (fun p : α₁ × List β => p.2.headD default)
      (encPair enc₁ (encList encB)) encB (fun p => κ₁ p.1) :=
    IsCountingFPT.of_polyTime ((ComputableInPolyTime.headD (encA := encB) default).comp
      (ComputableInPolyTime.snd enc₁ (encList encB))) _
  refine ⟨fun x => [r x], fun p => p.2.headD default, g, hq, hcomb, hg, ?_, ?_⟩
  · intro x y hy; simp only [List.mem_singleton] at hy; subst hy; exact hκ x
  · intro x; simp [heq x]

/-- Composing a parsimonious parameterized reduction on the left with a parameterized Turing
reduction yields a parameterized Turing reduction. -/
theorem ParamTuringReducible.trans_parsimonious_left {α₀ α₁ α₂ β₁ β₂ : Type}
    {P₀ : α₀ → β₁} {P₁ : α₁ → β₁} {P₂ : α₂ → β₂}
    {enc₀ : α₀ ↪ List Bool} {enc₁ : α₁ ↪ List Bool} {enc₂ : α₂ ↪ List Bool}
    {encB₁ : β₁ ↪ List Bool} {encB₂ : β₂ ↪ List Bool}
    {κ₀ : α₀ → ℕ} {κ₁ : α₁ → ℕ} {κ₂ : α₂ → ℕ}
    (h₀₁ : ParsimoniousParamReducible P₀ P₁ enc₀ enc₁ κ₀ κ₁)
    (h₁₂ : ParamTuringReducible P₁ P₂ enc₁ enc₂ encB₁ encB₂ κ₁ κ₂) :
    ParamTuringReducible P₀ P₂ enc₀ enc₂ encB₁ encB₂ κ₀ κ₂ := by
  obtain ⟨r, g₁, hr, hg₁, hκ₁, heq₁⟩ := h₀₁
  obtain ⟨qs, comb, g₂, hqs, hcomb, hg₂, hκ₂, heq₂⟩ := h₁₂
  have hpair : IsCountingFPT (fun p : α₀ × List β₂ => (r p.1, p.2))
      (encPair enc₀ (encList encB₂)) (encPair enc₁ (encList encB₂)) (fun p => κ₀ p.1) := by
    have hfst : IsCountingFPT (fun p : α₀ × List β₂ => r p.1)
        (encPair enc₀ (encList encB₂)) enc₁ (fun p => κ₀ p.1) :=
      hr.comp (IsCountingFPT.of_polyTime (ComputableInPolyTime.fst enc₀ (encList encB₂))
        (fun p => κ₀ p.1)) ComputableInPolyTime.id'.isComputable (fun _ => le_rfl)
    have hsnd : IsCountingFPT (fun p : α₀ × List β₂ => p.2)
        (encPair enc₀ (encList encB₂)) (encList encB₂) (fun p => κ₀ p.1) :=
      IsCountingFPT.of_polyTime (ComputableInPolyTime.snd enc₀ (encList encB₂)) _
    exact hfst.prod hsnd
  refine ⟨qs ∘ r, fun p => comb (r p.1, p.2), fun k => ∑ j ∈ Finset.range (g₁ k + 1), g₂ j,
    hqs.comp hr hg₁ hκ₁, hcomb.comp hpair hg₁ (fun p => hκ₁ p.1),
    isComputable_comp_nat (isComputable_prefixSum hg₂) hg₁, ?_, ?_⟩
  · intro x y hy
    exact (hκ₂ (r x) y hy).trans (le_sum_range_succ_nat (hκ₁ x))
  · intro x
    simpa [Function.comp_apply, heq₁ x] using heq₂ (r x)

private theorem length_encList_reverse {α : Type} (enc : α ↪ List Bool) (l : List α) :
    (encList enc l.reverse).length = (encList enc l).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, encList_append, encList_cons, encList_cons, encList_nil,
      List.append_nil, List.length_append, List.length_append, ih, Nat.add_comm]

private theorem map_fpt_arith {L c₁ c₂ lq lp F₁ F₂' qsLen qEncLen : ℕ}
    (hqs_le : qsLen ≤ qEncLen) (hq_le : qEncLen ≤ lq * (F₁ * (L + 1) ^ c₁ + 1)) :
    let Qlen := lq * (F₁ * (L + 1) ^ c₁ + 1)
    let ElemB := lp * (F₂' * (Qlen + 1) ^ c₂ + 1)
    let AccB := Qlen * (2 * ElemB + 1)
    let StepB := 2 * (2 * 0 + 1 + AccB) + 1 + Qlen + F₂' * (Qlen + 1) ^ c₂
    let cF := c₁ * (c₂ + 2) + 2
    let M1 := (lq + 1) * (F₁ + 1)
    let M2 := (lp + 1) * (F₂' + 1) * (M1 + 1) ^ c₂
    let Ff := 20 * (M1 + 1) * ((M1 + 1) * (M2 + 1) + 4) + 20
    (L + F₁ * (L + 1) ^ c₁ + L + (qsLen + 1) * (StepB + AccB + 0 + qEncLen) ≤
        Ff * (L + 1) ^ cF) ∧
    (L + F₁ * (L + 1) ^ c₁ + L + StepB + AccB + 0 + qEncLen ≤ Ff * (L + 1) ^ cF) := by
  intro Qlen ElemB AccB StepB cF M1 M2 Ff
  set P1 := (L + 1) ^ c₁
  set P2 := (L + 1) ^ (c₁ * c₂)
  set Pmid := (L + 1) ^ (c₁ * (c₂ + 1))
  set PcF := (L + 1) ^ cF
  set a := M1 + 1
  set b := M2 + 1
  have hP1 : 1 ≤ P1 := Nat.one_le_pow _ _ (Nat.succ_pos L)
  have hP2 : 1 ≤ P2 := Nat.one_le_pow _ _ (Nat.succ_pos L)
  have hPmid : 1 ≤ Pmid := Nat.one_le_pow _ _ (Nat.succ_pos L)
  have hPcF : 1 ≤ PcF := Nat.one_le_pow _ _ (Nat.succ_pos L)
  have hLle : L ≤ PcF :=
    (Nat.le_succ L).trans (Nat.le_self_pow (by dsimp only [cF]; omega) _)
  have hP1_Pmid : P1 ≤ Pmid := Nat.pow_le_pow_right (Nat.succ_pos L) (by nlinarith)
  have hP2_Pmid : P2 ≤ Pmid := Nat.pow_le_pow_right (Nat.succ_pos L) (by nlinarith)
  have hP1_PcF : P1 ≤ PcF := Nat.pow_le_pow_right (Nat.succ_pos L) (by dsimp only [cF]; nlinarith)
  have hPmid_PcF : Pmid ≤ PcF :=
    Nat.pow_le_pow_right (Nat.succ_pos L) (by dsimp only [cF]; nlinarith)
  have hP1P2 : P1 * P2 = Pmid := by
    dsimp only [P1, P2, Pmid]; rw [← pow_add]; congr 1; ring
  have hP1Pmid : P1 * Pmid ≤ PcF := by
    dsimp only [P1, Pmid, PcF, cF]; rw [← pow_add]
    exact Nat.pow_le_pow_right (Nat.succ_pos L) (by nlinarith)
  have ha : 1 ≤ a := Nat.succ_pos _
  have hb : 1 ≤ b := Nat.succ_pos _
  have hQ1 : Qlen + 1 ≤ a * P1 := by
    dsimp only [Qlen, a, M1]
    change lq * (F₁ * P1 + 1) + 1 ≤ ((lq + 1) * (F₁ + 1) + 1) * P1
    have h1 : lq + 1 ≤ (lq + 1) * P1 := Nat.le_mul_of_pos_right (lq + 1) hP1
    nlinarith only [hP1, h1]
  have hQpow : (Qlen + 1) ^ c₂ ≤ a ^ c₂ * P2 := by
    dsimp only [P2]; rw [pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left hQ1 c₂
  have hE1 : ElemB + 1 ≤ b * P2 := by
    have hpow_a : 1 ≤ a ^ c₂ := Nat.one_le_pow _ _ ha
    have hE_le : ElemB ≤ M2 * P2 := by
      dsimp only [ElemB, M2]
      have h1 : F₂' * (Qlen + 1) ^ c₂ ≤ F₂' * a ^ c₂ * P2 := by
        have h := Nat.mul_le_mul_left F₂' hQpow
        rwa [← Nat.mul_assoc] at h
      have h2 : 1 ≤ a ^ c₂ * P2 := Nat.mul_pos hpow_a hP2
      have h3 : F₂' * (Qlen + 1) ^ c₂ + 1 ≤ (F₂' + 1) * a ^ c₂ * P2 := by
        have : (F₂' + 1) * a ^ c₂ * P2 = F₂' * a ^ c₂ * P2 + a ^ c₂ * P2 := by ring
        omega
      calc lp * (F₂' * (Qlen + 1) ^ c₂ + 1)
          ≤ lp * ((F₂' + 1) * a ^ c₂ * P2) := Nat.mul_le_mul_left lp h3
        _ ≤ (lp + 1) * ((F₂' + 1) * a ^ c₂ * P2) := Nat.mul_le_mul_right _ (Nat.le_succ lp)
        _ = (lp + 1) * (F₂' + 1) * a ^ c₂ * P2 := by ring
    dsimp only [b]; rw [Nat.add_mul, one_mul]; omega
  have hA1 : AccB ≤ 2 * a * b * Pmid := by
    have h1 : Qlen ≤ a * P1 := by omega
    have h2 : 2 * ElemB + 1 ≤ 2 * b * P2 := by
      have : 1 ≤ b * P2 := Nat.mul_pos hb hP2
      have : 2 * ElemB + 2 ≤ 2 * (b * P2) := by omega
      have hring : 2 * (b * P2) = 2 * b * P2 := by ring
      omega
    calc AccB = Qlen * (2 * ElemB + 1) := rfl
      _ ≤ (a * P1) * (2 * b * P2) := Nat.mul_le_mul h1 h2
      _ = 2 * a * b * (P1 * P2) := by ring
      _ = 2 * a * b * Pmid := by rw [hP1P2]
  have hQmid : Qlen ≤ a * b * Pmid := by
    have h1 : Qlen ≤ a * P1 := by omega
    have h2 : a * P1 ≤ a * Pmid := Nat.mul_le_mul_left a hP1_Pmid
    have h3 : a * Pmid ≤ a * b * Pmid :=
      Nat.mul_le_mul_right Pmid (Nat.le_mul_of_pos_right a hb)
    omega
  have hF2mid : F₂' * (Qlen + 1) ^ c₂ ≤ a * b * Pmid := by
    have h1 : F₂' * (Qlen + 1) ^ c₂ ≤ M2 * P2 := by
      have h := Nat.mul_le_mul_left F₂' hQpow
      have hF : F₂' ≤ (lp + 1) * (F₂' + 1) := by nlinarith
      calc F₂' * (Qlen + 1) ^ c₂
          ≤ F₂' * (a ^ c₂ * P2) := h
        _ = (F₂' * a ^ c₂) * P2 := by ring
        _ ≤ ((lp + 1) * (F₂' + 1) * a ^ c₂) * P2 :=
            Nat.mul_le_mul_right P2 (Nat.mul_le_mul_right _ hF)
    have h2 : M2 * P2 ≤ b * Pmid := Nat.mul_le_mul (Nat.le_succ M2) hP2_Pmid
    have h3 : b * Pmid ≤ a * b * Pmid :=
      Nat.mul_le_mul_right Pmid (Nat.le_mul_of_pos_left b ha)
    omega
  have hS1 : StepB ≤ 6 * a * b * Pmid + 8 := by
    dsimp only [StepB]
    have h4 : 2 * (2 * a * b * Pmid) + a * b * Pmid + a * b * Pmid = 6 * a * b * Pmid := by ring
    omega
  have hq_le' : qEncLen ≤ Qlen := hq_le
  have hqs1 : qsLen + 1 ≤ a * P1 := by omega
  have hF1le : F₁ * P1 ≤ a * PcF := by
    have h1 : F₁ ≤ a := by dsimp only [a, M1]; nlinarith
    exact Nat.mul_le_mul h1 hP1_PcF
  have hqEnc_mid : qEncLen ≤ a * b * Pmid := hq_le'.trans hQmid
  have hqEnc_PcF : qEncLen ≤ a * b * PcF :=
    hqEnc_mid.trans (Nat.mul_le_mul_left (a * b) hPmid_PcF)
  have hsum_mid : StepB + AccB + 0 + qEncLen ≤ (9 * a * b + 8) * Pmid := by
    have h8 : 8 ≤ 8 * Pmid := Nat.le_mul_of_pos_right 8 hPmid
    have hring : 6 * a * b * Pmid + 2 * a * b * Pmid + a * b * Pmid + 8 * Pmid =
        (9 * a * b + 8) * Pmid := by ring
    omega
  have hbig : (qsLen + 1) * (StepB + AccB + 0 + qEncLen) ≤ a * (9 * a * b + 8) * PcF := by
    calc (qsLen + 1) * (StepB + AccB + 0 + qEncLen)
        ≤ (a * P1) * ((9 * a * b + 8) * Pmid) := Nat.mul_le_mul hqs1 hsum_mid
      _ = a * (9 * a * b + 8) * (P1 * Pmid) := by ring
      _ ≤ a * (9 * a * b + 8) * PcF := Nat.mul_le_mul_left _ hP1Pmid
  have hstep_cF : StepB + AccB + 0 + qEncLen ≤ (9 * a * b + 8) * PcF :=
    hsum_mid.trans (Nat.mul_le_mul_left _ hPmid_PcF)
  have hcoeff1 : 2 + a + a * (9 * a * b + 8) ≤ Ff := by
    dsimp only [Ff]
    change 2 + a + a * (9 * a * b + 8) ≤ 20 * a * (a * b + 4) + 20
    have hl : 2 + a + a * (9 * a * b + 8) = 2 + 9 * a + 9 * (a * a * b) := by ring
    have hr : 20 * a * (a * b + 4) + 20 = 20 + 80 * a + 20 * (a * a * b) := by ring
    omega
  have hcoeff2 : 2 + a + (9 * a * b + 8) ≤ Ff := by
    dsimp only [Ff]
    change 2 + a + (9 * a * b + 8) ≤ 20 * a * (a * b + 4) + 20
    have h9 : 9 * (a * b) ≤ 9 * (a * (a * b)) :=
      Nat.mul_le_mul_left 9 (Nat.le_mul_of_pos_left (a * b) ha)
    have hl : 2 + a + (9 * a * b + 8) = 10 + a + 9 * (a * b) := by ring
    have hr : 20 * a * (a * b + 4) + 20 = 20 + 80 * a + 20 * (a * (a * b)) := by ring
    omega
  constructor
  · have h1 : L + F₁ * P1 + L + (qsLen + 1) * (StepB + AccB + 0 + qEncLen) ≤
        (2 + a + a * (9 * a * b + 8)) * PcF := by
      have hring : (2 + a + a * (9 * a * b + 8)) * PcF =
          PcF + a * PcF + PcF + a * (9 * a * b + 8) * PcF := by ring
      omega
    exact h1.trans (Nat.mul_le_mul_right PcF hcoeff1)
  · have h1 : L + F₁ * P1 + L + StepB + AccB + 0 + qEncLen ≤
        (2 + a + (9 * a * b + 8)) * PcF := by
      have hring : (2 + a + (9 * a * b + 8)) * PcF =
          PcF + a * PcF + PcF + (9 * a * b + 8) * PcF := by ring
      omega
    exact h1.trans (Nat.mul_le_mul_right PcF hcoeff2)

private theorem map_isCountingFPT_of_isCountingFPT {α₁ α₂ β₂ : Type}
    {enc₁ : α₁ ↪ List Bool} {enc₂ : α₂ ↪ List Bool} {encB₂ : β₂ ↪ List Bool}
    {κ₁ : α₁ → ℕ} {κ₂ : α₂ → ℕ} {qs : α₁ → List α₂} {P₂ : α₂ → β₂} {g : ℕ → ℕ}
    (hqs : IsCountingFPT qs enc₁ (encList enc₂) κ₁)
    (hP₂ : IsCountingFPT P₂ enc₂ encB₂ κ₂)
    (hg : IsComputable g encNat encNat)
    (hκ : ∀ x, ∀ y ∈ qs x, κ₂ y ≤ g (κ₁ x)) :
    IsCountingFPT (fun x => (qs x).map P₂) enc₁ (encList encB₂) κ₁ := by
  obtain ⟨F₁, c₁, hF₁, hqsO⟩ := hqs
  obtain ⟨F₂, c₂, hF₂, hP₂O⟩ := hP₂
  obtain ⟨lq, hlq⟩ := hqsO.length_le
  obtain ⟨lp, hlp⟩ := hP₂O.length_le
  let F₂' : ℕ → ℕ := fun k => ∑ j ∈ Finset.range (g k + 1), F₂ j
  have hF₂'_c : IsComputable F₂' encNat encNat :=
    isComputable_comp_nat (isComputable_prefixSum hF₂) hg
  have hstep_o : ComputableInO (fun p : List β₂ × α₂ => P₂ p.2 :: p.1)
      (encPair (encList encB₂) enc₂) (encList encB₂)
      (fun p => (encPair (encList encB₂) enc₂ p).length +
        F₂ (κ₂ p.2) * ((enc₂ p.2).length + 1) ^ c₂)
      (fun p => (encPair (encList encB₂) enc₂ p).length +
        F₂ (κ₂ p.2) * ((enc₂ p.2).length + 1) ^ c₂) := by
    have h1 := ComputableInO.fst (encList encB₂) enc₂
    have h2 := hP₂O.comp (ComputableInO.snd (encList encB₂) enc₂)
    have hpair := h2.prod h1
    have hcons : ComputableInO (fun q : β₂ × List β₂ => q.1 :: q.2)
        (encPair encB₂ (encList encB₂)) (encList encB₂)
        (fun q => (encPair encB₂ (encList encB₂) q).length)
        (fun q => (encPair encB₂ (encList encB₂) q).length) :=
      (ComputableInO.id' (encMid := encPair encB₂ (encList encB₂))).of_enc_eq fun q => by
        simp [encList_cons, encPair_apply]
    refine (hcons.comp_linear hpair).mono 4 (fun p => ?_) (fun p => ?_)
    all_goals omega
  let step : Unit → List β₂ → α₂ → List β₂ := fun _ acc y => P₂ y :: acc
  have hstep_w : ComputableInO (fun p : (Unit × List β₂) × α₂ => step p.1.1 p.1.2 p.2)
      (encPair (encPair encUnit (encList encB₂)) enc₂) (encList encB₂)
      (fun p => (encPair (encPair encUnit (encList encB₂)) enc₂ p).length +
        F₂ (κ₂ p.2) * ((enc₂ p.2).length + 1) ^ c₂)
      (fun p => (encPair (encPair encUnit (encList encB₂)) enc₂ p).length +
        F₂ (κ₂ p.2) * ((enc₂ p.2).length + 1) ^ c₂) := by
    have hdrop : ComputableInO (fun p : (Unit × List β₂) × α₂ => (p.1.2, p.2))
        (encPair (encPair encUnit (encList encB₂)) enc₂) (encPair (encList encB₂) enc₂)
        (fun p => (encPair (encPair encUnit (encList encB₂)) enc₂ p).length)
        (fun p => (encPair (encPair encUnit (encList encB₂)) enc₂ p).length) :=
      (((ComputableInO.snd encUnit (encList encB₂)).comp_linear
          (ComputableInO.fst (encPair encUnit (encList encB₂)) enc₂)).prod
        (ComputableInO.snd (encPair encUnit (encList encB₂)) enc₂)).mono 3
        (fun _ => by omega) (fun _ => by omega)
    refine ((hstep_o.comp hdrop).mono 4 (fun p => ?_) (fun p => ?_)).of_enc_eq fun _ => rfl
    all_goals
      have hlen : (encPair (encList encB₂) enc₂ (p.1.2, p.2)).length ≤
          (encPair (encPair encUnit (encList encB₂)) enc₂ p).length := by
        simp only [length_encPair]; omega
      dsimp only [Function.comp_apply]; omega
  -- Bound intermediate list lengths and step costs
  let Qlen (x : α₁) : ℕ := lq * (F₁ (κ₁ x) * ((enc₁ x).length + 1) ^ c₁ + 1)
  have hQlen_ge (x : α₁) : (encList enc₂ (qs x)).length ≤ Qlen x := hlq x
  let ElemB (x : α₁) : ℕ := lp * (F₂' (κ₁ x) * (Qlen x + 1) ^ c₂ + 1)
  let AccB (x : α₁) : ℕ := Qlen x * (2 * ElemB x + 1)
  have hacc_bound (x : α₁) (i : ℕ) (hi : i ≤ (qs x).length) :
      (encList encB₂ (((qs x).take i).foldl (step ()) [])).length ≤ AccB x := by
    have htake : (((qs x).take i).foldl (step ()) []) = (((qs x).take i).map P₂).reverse := by
      have hgen : ∀ (l : List α₂) (acc : List β₂),
          l.foldl (fun a y => P₂ y :: a) acc = (l.map P₂).reverse ++ acc := by
        intro l
        induction l with
        | nil => intro acc; simp
        | cons y l ih => intro acc; simp [List.foldl_cons, ih]
      rw [show step () = fun (a : List β₂) (y : α₂) => P₂ y :: a from rfl, hgen, List.append_nil]
    rw [htake, length_encList_reverse]
    have hsub : ∀ l : List α₂, (∀ y ∈ l, y ∈ qs x) →
        (encList encB₂ (l.map P₂)).length ≤ l.length * (2 * ElemB x + 1) := by
      intro l hl
      induction l with
      | nil => simp [encList_nil]
      | cons y l ih =>
        have hy : y ∈ qs x := hl y List.mem_cons_self
        have hy_len : (enc₂ y).length ≤ Qlen x :=
          (length_le_encList_of_mem enc₂ hy).trans (hQlen_ge x)
        have hF2 : F₂ (κ₂ y) ≤ F₂' (κ₁ x) := le_sum_range_succ_nat (hκ x y hy)
        have hpy : (encB₂ (P₂ y)).length ≤ ElemB x := by
          refine (hlp y).trans ?_
          have hpow := Nat.pow_le_pow_left (Nat.add_le_add_right hy_len 1) c₂
          have hm := Nat.mul_le_mul hF2 hpow
          exact Nat.mul_le_mul_left lp (Nat.add_le_add_right hm 1)
        rw [List.map_cons, encList_cons, List.length_append, length_frame, List.length_cons]
        have hih := ih fun z hz => hl z (List.mem_cons_of_mem y hz)
        rw [Nat.add_mul, one_mul]; omega
    have h1 := hsub ((qs x).take i) (fun y hy => List.mem_of_mem_take hy)
    have hlen_take : ((qs x).take i).length ≤ Qlen x :=
      ((List.length_take_le' i (qs x)).trans (length_le_length_encList enc₂ (qs x))).trans
        (hQlen_ge x)
    exact h1.trans (Nat.mul_le_mul_right _ hlen_take)
  let StepB (x : α₁) : ℕ := 2 * (2 * (encUnit ()).length + 1 + AccB x) + 1 + Qlen x +
    F₂' (κ₁ x) * (Qlen x + 1) ^ c₂
  have hfold := ComputableInO.foldlWith
    (encIn := enc₁) (encP := encUnit) (encB := encList encB₂)
    (encA := enc₂) (encL := encList enc₂) (step := step)
    (ComputableInO.const ()) hqsO (ComputableInO.const ([] : List β₂)) hstep_w
    (R := StepB) (Q := StepB) (B := AccB)
    (fun x i hi => by
      have hacc := hacc_bound x i hi.le
      have hy_mem : (qs x)[i] ∈ qs x := List.getElem_mem hi
      have hy_len : (enc₂ (qs x)[i]).length ≤ Qlen x :=
        (length_le_encList_of_mem enc₂ hy_mem).trans (hQlen_ge x)
      have hF2 : F₂ (κ₂ (qs x)[i]) ≤ F₂' (κ₁ x) := le_sum_range_succ_nat (hκ x _ hy_mem)
      have hpow := Nat.pow_le_pow_left (Nat.add_le_add_right hy_len 1) c₂
      have hm := Nat.mul_le_mul hF2 hpow
      rw [length_encPair, length_encPair]; dsimp only [StepB]; omega)
    (fun x i hi => by
      have hacc := hacc_bound x i hi.le
      have hy_mem : (qs x)[i] ∈ qs x := List.getElem_mem hi
      have hy_len : (enc₂ (qs x)[i]).length ≤ Qlen x :=
        (length_le_encList_of_mem enc₂ hy_mem).trans (hQlen_ge x)
      have hF2 : F₂ (κ₂ (qs x)[i]) ≤ F₂' (κ₁ x) := le_sum_range_succ_nat (hκ x _ hy_mem)
      have hpow := Nat.pow_le_pow_left (Nat.add_le_add_right hy_len 1) c₂
      have hm := Nat.mul_le_mul hF2 hpow
      rw [length_encPair, length_encPair]; dsimp only [StepB]; omega)
    hacc_bound
  have hfold_rev_eq (x : α₁) : (qs x).foldl (step ()) [] = ((qs x).map P₂).reverse := by
    have hgen : ∀ (l : List α₂) (acc : List β₂),
        l.foldl (fun a y => P₂ y :: a) acc = (l.map P₂).reverse ++ acc := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons y l ih => intro acc; simp [List.foldl_cons, ih]
    rw [show step () = fun (a : List β₂) (y : α₂) => P₂ y :: a from rfl, hgen, List.append_nil]
  -- Bound the fold's time/space by an explicit computable `F_fold (κ₁ x) * (|enc₁ x| + 1) ^ c_fold`
  let cF : ℕ := c₁ * (c₂ + 2) + 2
  let M1 (k : ℕ) : ℕ := (lq + 1) * (F₁ k + 1)
  let M2 (k : ℕ) : ℕ := (lp + 1) * (F₂' k + 1) * (M1 k + 1) ^ c₂
  let Ff (k : ℕ) : ℕ := 20 * (M1 k + 1) * ((M1 k + 1) * (M2 k + 1) + 4) + 20
  have hFf_c : IsComputable Ff encNat encNat := by
    have h1 : Computable F₁ :=
      hF₁.computable computable_encNat primrec_bitsToNat.to_comp bitsToNat_bits
    have h2 : Computable F₂' :=
      hF₂'_c.computable computable_encNat primrec_bitsToNat.to_comp bitsToNat_bits
    have hm1 : Primrec fun p : ℕ × ℕ => (lq + 1) * (p.1 + 1) :=
      Primrec.nat_mul.comp (Primrec.const (lq + 1)) (Primrec.succ.comp Primrec.fst)
    have hm2 : Primrec fun p : ℕ × ℕ => (lp + 1) * (p.2 + 1) * ((lq + 1) * (p.1 + 1) + 1) ^ c₂ :=
      Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (Primrec.const (lp + 1)) (Primrec.succ.comp Primrec.snd))
        ((primrec_pow_const c₂).comp (Primrec.succ.comp hm1))
    have hff : Primrec fun p : ℕ × ℕ =>
        20 * ((lq + 1) * (p.1 + 1) + 1) *
          (((lq + 1) * (p.1 + 1) + 1) *
            ((lp + 1) * (p.2 + 1) * ((lq + 1) * (p.1 + 1) + 1) ^ c₂ + 1) + 4) + 20 :=
      Primrec.nat_add.comp
        (Primrec.nat_mul.comp
          (Primrec.nat_mul.comp (Primrec.const 20) (Primrec.succ.comp hm1))
          (Primrec.nat_add.comp
            (Primrec.nat_mul.comp (Primrec.succ.comp hm1) (Primrec.succ.comp hm2))
            (Primrec.const 4)))
        (Primrec.const 20)
    exact isComputable_of_computable_enc
      (computable_encNat.comp ((hff.to_comp.comp (Computable.pair h1 h2)).of_eq fun _ => rfl))
  have hfold_fpt : IsCountingFPT (fun x => ((qs x).map P₂).reverse) enc₁ (encList encB₂) κ₁ := by
    refine ⟨Ff, cF, hFf_c, (hfold.mono_le (fun x => ?_) (fun x => ?_)).of_enc_eq fun x =>
      congrArg (encList encB₂) (hfold_rev_eq x).symm⟩
    · exact (map_fpt_arith (length_le_length_encList enc₂ (qs x)) (hlq x)).1
    · exact (map_fpt_arith (length_le_length_encList enc₂ (qs x)) (hlq x)).2
  have hrev_fpt := (IsCountingFPT.of_polyTime (ComputableInPolyTime.listReverse encB₂)
    (fun _ => 0)).comp hfold_fpt (isComputable_of_computable_enc
      (computable_encNat.comp (Computable.const 0))) (fun _ => le_rfl)
  exact hrev_fpt.of_eq fun x => List.reverse_reverse _

/-- `IsCountingFPT` is closed under strongly uniform parameterized Turing reductions. -/
theorem ParamTuringReducible.isCountingFPT {α₁ α₂ β₁ β₂ : Type}
    {P₁ : α₁ → β₁} {P₂ : α₂ → β₂}
    {enc₁ : α₁ ↪ List Bool} {enc₂ : α₂ ↪ List Bool}
    {encB₁ : β₁ ↪ List Bool} {encB₂ : β₂ ↪ List Bool}
    {κ₁ : α₁ → ℕ} {κ₂ : α₂ → ℕ}
    (hred : ParamTuringReducible P₁ P₂ enc₁ enc₂ encB₁ encB₂ κ₁ κ₂)
    (hP₂ : IsCountingFPT P₂ enc₂ encB₂ κ₂) :
    IsCountingFPT P₁ enc₁ encB₁ κ₁ := by
  obtain ⟨qs, comb, g, hqs, hcomb, hg, hκ, heq⟩ := hred
  have hmap := map_isCountingFPT_of_isCountingFPT hqs hP₂ hg hκ
  have hpair := (IsCountingFPT.of_polyTime ComputableInPolyTime.id' κ₁).prod hmap
  exact (hcomb.comp hpair ComputableInPolyTime.id'.isComputable (fun _ => le_rfl)).of_eq heq

end ParameterizedFramework

/-! ### Canonical Parameterized Counting Problems -/

section CanonicalProblems

/-- The canonical `#W[1]`-complete problem `#ParClique`: on input `(k, G)`, count the `k`-cliques
of `G.induced`. Parameterized by `k = Prod.fst`. -/
noncomputable def parCliqueCount (p : ℕ × Cslib.Complexity.Graph) : ℕ := by
  classical
  exact (p.2.induced.cliqueFinset p.1).card

theorem parCliqueCount_eq (p : ℕ × Cslib.Complexity.Graph) :
    parCliqueCount p = by classical exact (p.2.induced.cliqueFinset p.1).card := by rfl

/-- The canonical `Mod_p W[1]`-complete problem `#_p ParClique`: count `k`-cliques modulo `p`. -/
noncomputable def parModCliqueCount (p : ℕ) (x : ℕ × Cslib.Complexity.Graph) : ZMod p :=
  (parCliqueCount x : ZMod p)

theorem parModCliqueCount_eq (p : ℕ) (x : ℕ × Cslib.Complexity.Graph) :
    parModCliqueCount p x = (parCliqueCount x : ZMod p) := by rfl

/-- A parameterized counting problem `(P, κ)` is `#W[1]`-hard if `#ParClique` reduces to `(P, κ)`
by a strongly uniform parameterized Turing reduction. -/
@[expose] def SharpW1Hard {α β : Type} (P : α → β) (encIn : α ↪ List Bool) (encOut : β ↪ List Bool)
    (κ : α → ℕ) : Prop :=
  ParamTuringReducible (fun x => (parCliqueCount x : ℚ)) P
    (encPair encNat encGraph) encIn encRat encOut Prod.fst κ

/-- A parameterized counting problem `(P, κ)` is `Mod_p W[1]`-hard if `#_p ParClique` reduces to
`(P, κ)` by a strongly uniform parameterized Turing reduction. -/
@[expose] def ModW1Hard (p : ℕ) [NeZero p] {α β : Type} (P : α → β) (encIn : α ↪ List Bool)
    (encOut : β ↪ List Bool) (κ : α → ℕ) : Prop :=
  ParamTuringReducible (parModCliqueCount p) P
    (encPair encNat encGraph) encIn (encZMod p) encOut Prod.fst κ

/-- Parameterized induced subgraph counting problem `#ParIndSub(Φ)` over `ℚ` (Section 2.2): on
input `(k, G)` parameterized by `k`, output `#IndSub(Φ^{(k)} → G)`. -/
noncomputable def parIndSub (Φ : GraphInvariant ℚ) (x : ℕ × Cslib.Complexity.Graph) : ℚ :=
  (Φ.slice x.1).indSubCount x.2.induced

theorem parIndSub_eq (Φ : GraphInvariant ℚ) (x : ℕ × Cslib.Complexity.Graph) :
    parIndSub Φ x = (Φ.slice x.1).indSubCount x.2.induced := by rfl

/-- Parameterized modular induced subgraph counting problem `#_p ParIndSub(Φ)` over `ZMod p`. -/
noncomputable def parModIndSub (p : ℕ) (Φ : GraphInvariant (ZMod p))
    (x : ℕ × Cslib.Complexity.Graph) : ZMod p :=
  (Φ.slice x.1).indSubCount x.2.induced

theorem parModIndSub_eq (p : ℕ) (Φ : GraphInvariant (ZMod p))
    (x : ℕ × Cslib.Complexity.Graph) :
    parModIndSub p Φ x = (Φ.slice x.1).indSubCount x.2.induced := by rfl

/-- An encoded finite simple graph `(k, edges)` representing a `SimpleGraph (Fin k)`. -/
abbrev EncSimpleGraph : Type := ℕ × List (ℕ × ℕ)

/-- Binary encoding of `EncSimpleGraph`. -/
abbrev encSimpleGraph : EncSimpleGraph ↪ List Bool :=
  encPair encNat (encList (encPair encNat encNat))

/-- The canonical `SimpleGraph (Fin F.1)` decoded from `F : EncSimpleGraph`. -/
def EncSimpleGraph.toSimpleGraph (F : EncSimpleGraph) : SimpleGraph (Fin F.1) where
  Adj u v := EncColoredGraph.memEdgeList F.2 u.1 v.1 = true
  symm := ⟨fun u v h => by
    rw [EncColoredGraph.memEdgeList_eq_true_iff] at h ⊢
    exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h => by
    rw [EncColoredGraph.memEdgeList_eq_true_iff] at h
    exact h.1 rfl⟩

instance EncSimpleGraph.instDecidableRelAdj (F : EncSimpleGraph) :
    DecidableRel F.toSimpleGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (EncColoredGraph.memEdgeList F.2 u.1 v.1 = true))

@[simp] theorem EncSimpleGraph.toSimpleGraph_adj (F : EncSimpleGraph) (u v : Fin F.1) :
    F.toSimpleGraph.Adj u v ↔ EncColoredGraph.memEdgeList F.2 u.1 v.1 = true := by rfl

/-- Subtype of instances `(H, G)` for `#ParColSub(ℋ)` with `H ∈ ℋ`. -/
abbrev ColSubInst (ℋ : Set EncSimpleGraph) : Type :=
  {p : EncSimpleGraph × EncColoredGraph // p.1 ∈ ℋ}

/-- Binary encoding of `ColSubInst ℋ`. -/
def encColSubInst (ℋ : Set EncSimpleGraph) : ColSubInst ℋ ↪ List Bool :=
  ⟨fun p => encPair encSimpleGraph encColoredGraph p.1,
   fun _ _ h => Subtype.ext ((encPair encSimpleGraph encColoredGraph).injective h)⟩

theorem encColSubInst_apply (ℋ : Set EncSimpleGraph) (p : ColSubInst ℋ) :
    encColSubInst ℋ p = encPair encSimpleGraph encColoredGraph p.1 := by rfl

/-- Parameter `|V(H)|` of a `ColSubInst ℋ` instance. -/
@[expose] def colSubParam {ℋ : Set EncSimpleGraph} (p : ColSubInst ℋ) : ℕ := p.1.1.1

theorem colSubParam_apply {ℋ : Set EncSimpleGraph} (p : ColSubInst ℋ) :
    colSubParam p = p.1.1.1 := by
  rfl

/-- Parameterized colorful subgraph counting problem `#ParColSub(ℋ)` (Appendix A.3): given
`H ∈ ℋ` and a vertex-colored graph `G`, output `#Sub(H^{can} → G)`. -/
noncomputable def parColSub (ℋ : Set EncSimpleGraph) (p : ColSubInst ℋ) : ℕ :=
  EncColoredGraph.encColSubCount p.1.1.toSimpleGraph p.1.2

theorem parColSub_eq (ℋ : Set EncSimpleGraph) (p : ColSubInst ℋ) :
    parColSub ℋ p = EncColoredGraph.encColSubCount p.1.1.toSimpleGraph p.1.2 := by rfl

/-- Parameterized modular colorful subgraph counting problem `#_p ParColSub(ℋ)`. -/
noncomputable def parModColSub (p : ℕ) (ℋ : Set EncSimpleGraph)
    (x : ColSubInst ℋ) : ZMod p :=
  (parColSub ℋ x : ZMod p)

theorem parModColSub_eq (p : ℕ) (ℋ : Set EncSimpleGraph) (x : ColSubInst ℋ) :
    parModColSub p ℋ x = (parColSub ℋ x : ZMod p) := by rfl

/-- A class `ℋ : Set EncSimpleGraph` is recursively enumerable as a sequence `(H_t)_{t ≥ 0}` if
there is a computable enumeration `enum : ℕ → EncSimpleGraph` with range `ℋ`. -/
@[expose] def IsRECGraphClass (ℋ : Set EncSimpleGraph) : Prop :=
  ∃ enum : ℕ → EncSimpleGraph, IsComputable enum encNat encSimpleGraph ∧ Set.range enum = ℋ

/-- A class `ℋ : Set EncSimpleGraph` has unbounded treewidth if for every `w : ℕ` there exists
`H ∈ ℋ` with `w ≤ H.toSimpleGraph.treewidth`. -/
@[expose] def HasUnboundedTreewidth (ℋ : Set EncSimpleGraph) : Prop :=
  ∀ w : ℕ, ∃ H ∈ ℋ, w ≤ H.toSimpleGraph.treewidth

end CanonicalProblems

end Papers.arxiv_2407_07051
