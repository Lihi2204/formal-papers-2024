module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gastón De Boni Rovella, Meryem Benammar,
   Tarik Benaddi, Hugo Meric, "Scalable Syndrome-based Neural Decoders for Bit-Interleaved Coded
   Modulations", arXiv:2403.02850 (v1), https://arxiv.org/abs/2403.02850. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Positivity

/-!
# Core Definitions: Complex Constellations and Bit-LLR Hard/Reliability Decomposition

This module formalizes the foundational constellation and bit-LLR decomposition primitives for
De Boni Rovella et al. (`arXiv:2403.02850v1`) strictly inside
`namespace Papers.«arxiv-2403.02850»`:

1. `ConstellationLabeling`: balanced $2^m$-ary complex constellations $\mathcal{X} \subset
   \mathbb{C}$ ($m \ge 1$) with injective $m$-bit labelings, induced subconstellations
   $\mathcal{X}_c^s$, modulation equivalence `ConstellationLabeling.modulate`, and the concrete
   BPSK witness `bpskConstellation`.
2. `llrHardDecision`, `llrReliability`, `reconstructLLR`, and vector counterparts
   `vecHardDecision`, `vecReliability`, `reconstructVecLLR` decomposing bit Log-Likelihood Ratios
   into binary hard decisions $L^b = \mathbb{1}(L < 0)$ and reliabilities $|L|$, together with
   measurability lemmas.

## Main declarations

- `Papers.«arxiv-2403.02850».ConstellationLabeling`
- `Papers.«arxiv-2403.02850».ConstellationLabeling.subconstellation`
- `Papers.«arxiv-2403.02850».ConstellationLabeling.modulate`
- `Papers.«arxiv-2403.02850».bpskConstellation`
- `Papers.«arxiv-2403.02850».llrHardDecision`, `llrReliability`, `reconstructLLR`
- `Papers.«arxiv-2403.02850».vecHardDecision`, `vecReliability`, `reconstructVecLLR`

## Source correspondence

From `ICMLCN_v2.tex` (`arXiv:2403.02850v1`):
- Section II-A (`\label{sec:system_model}`): `ConstellationLabeling`, `modulate`,
  `subconstellation`.
- Section II-B (`\label{sec:preliminary}`): `llrHardDecision`, `llrReliability`,
  `reconstructLLR`, `vecHardDecision`, `vecReliability`.
-/

@[expose] public section

namespace Papers.arxiv_2403_02850

/-! ### 1. Complex Constellation Labelings and Subconstellations -/

/-- A $2^m$-ary complex constellation $\mathcal{X} \subset \mathbb{C}$ of modulation order
$m \ge 1$ equipped with an injective binary bit-labeling map `label : ℂ → Fin m → ZMod 2` on
`points`. Injectivity on a set of cardinality $2^m$ forces `label` to map `points` bijectively
onto `Fin m → ZMod 2`, so every subconstellation $\mathcal{X}_c^s$ has cardinality $2^{m-1}$. -/
structure ConstellationLabeling (m : ℕ) where
  /-- Positivity of the modulation order $m \ge 1$. -/
  m_pos : 0 < m
  /-- The finite set $\mathcal{X} \subset \mathbb{C}$ of constellation symbols. -/
  points : Finset ℂ
  /-- The constellation has cardinality $|\mathcal{X}| = 2^m$. -/
  card_points : points.card = 2 ^ m
  /-- The binary bit-labeling map assigning $m$ bits in `ZMod 2` to each symbol. -/
  label : ℂ → Fin m → ZMod 2
  /-- Distinct constellation points carry distinct $m$-bit labels. -/
  label_injOn : Set.InjOn label points

section Constellation

variable {m : ℕ}

/-- The subconstellation $\mathcal{X}_c^s = \{x \in \mathcal{X} : \mathrm{label}(x)_s = c\}$ of
constellation symbols whose $s$-th bit equals $c$. -/
def ConstellationLabeling.subconstellation (C : ConstellationLabeling m)
    (s : Fin m) (c : ZMod 2) : Finset ℂ :=
  by classical exact C.points.filter (fun x ↦ C.label x s = c)

/-- Definitional expansion of `ConstellationLabeling.subconstellation`. -/
theorem subconstellation_def (C : ConstellationLabeling m) (s : Fin m) (c : ZMod 2) :
    C.subconstellation s c = by classical exact C.points.filter (fun x ↦ C.label x s = c) := rfl

@[simp, grind =]
theorem mem_subconstellation_iff (C : ConstellationLabeling m) (s : Fin m) (c : ZMod 2)
    (x : ℂ) :
    x ∈ C.subconstellation s c ↔ x ∈ C.points ∧ C.label x s = c := by
  classical
  exact Finset.mem_filter

/-- Every subconstellation $\mathcal{X}_c^s$ is a subset of the full constellation $\mathcal{X}$.
-/
theorem subconstellation_subset_points (C : ConstellationLabeling m) (s : Fin m) (c : ZMod 2) :
    C.subconstellation s c ⊆ C.points := by
  classical
  exact Finset.filter_subset _ _

/-- Because `label` is injective on `points` and `points.card = 2 ^ m = Fintype.card
(Fin m → ZMod 2)`, `label` maps `points` onto all of `Fin m → ZMod 2`. -/
theorem image_label_eq_univ (C : ConstellationLabeling m) :
    by classical exact C.points.image C.label = Finset.univ := by
  classical
  refine Finset.eq_univ_of_card _ ?_
  rw [Finset.card_image_of_injOn C.label_injOn, C.card_points]
  simp [Fintype.card_pi, ZMod.card]

private lemma card_filter_bit_eq (m : ℕ) (hm : 0 < m) (s : Fin m) (c : ZMod 2) :
    (Finset.univ.filter (fun u : Fin m → ZMod 2 ↦ u s = c)).card = 2 ^ (m - 1) := by
  classical
  let flip : (Fin m → ZMod 2) → (Fin m → ZMod 2) := fun u j ↦ if j = s then u j + 1 else u j
  have hflip_inv : Function.Involutive flip := fun u ↦ by
    ext j
    simp only [flip]
    split_ifs with h
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [add_assoc, h11, add_zero]
    · rfl
  let S0 := Finset.univ.filter (fun u : Fin m → ZMod 2 ↦ u s = 0)
  let S1 := Finset.univ.filter (fun u : Fin m → ZMod 2 ↦ u s = 1)
  have him : S0.image flip = S1 := by
    ext u
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S0, S1]
    constructor
    · rintro ⟨v, hv, rfl⟩
      simp [flip, hv]
    · intro hu
      refine ⟨flip u, ?_, hflip_inv u⟩
      simp only [flip, ↓reduceIte, hu]
      decide
  have hcard_eq : S0.card = S1.card := by
    rw [← him, Finset.card_image_of_injective _ hflip_inv.injective]
  have hunion : S0 ∪ S1 = Finset.univ := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S0, S1]
    rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (u s) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr h1
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro u h0 h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S0, S1] at h0 h1
    exact zero_ne_one (h0.symm.trans h1)
  have hsum : S0.card + S1.card = 2 ^ m := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    simp [Fintype.card_pi, ZMod.card]
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rcases Nat.exists_eq_add_of_le hm with ⟨d, rfl⟩
    simp [pow_add]
  have hS0 : S0.card = 2 ^ (m - 1) := by omega
  have hS1 : S1.card = 2 ^ (m - 1) := by omega
  rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) c with rfl | rfl
  · exact hS0
  · exact hS1

/-- The cardinality of each subconstellation $\mathcal{X}_c^s$ is $2^{m-1}$. -/
@[simp, grind =]
theorem card_subconstellation (C : ConstellationLabeling m) (s : Fin m) (c : ZMod 2) :
    (C.subconstellation s c).card = 2 ^ (m - 1) := by
  classical
  have him : (C.subconstellation s c).image C.label =
      Finset.univ.filter (fun u : Fin m → ZMod 2 ↦ u s = c) := by
    ext u
    simp only [Finset.mem_image, mem_subconstellation_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, ⟨_, hxs⟩, rfl⟩
      exact hxs
    · intro hu
      have hmem : u ∈ C.points.image C.label := by
        rw [image_label_eq_univ C]; exact Finset.mem_univ u
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hmem
      exact ⟨x, ⟨hx, hu⟩, rfl⟩
  have hinj : Set.InjOn C.label (C.subconstellation s c) :=
    C.label_injOn.mono (subconstellation_subset_points C s c)
  rw [← Finset.card_image_of_injOn hinj, him]
  exact card_filter_bit_eq m C.m_pos s c

/-- Every subconstellation $\mathcal{X}_c^s$ has strictly positive cardinality. -/
theorem card_subconstellation_pos (C : ConstellationLabeling m) (s : Fin m) (c : ZMod 2) :
    0 < (C.subconstellation s c).card := by
  rw [card_subconstellation]; positivity

/-- Every subconstellation $\mathcal{X}_c^s$ is nonempty. -/
theorem subconstellation_nonempty (C : ConstellationLabeling m) (s : Fin m) (c : ZMod 2) :
    (C.subconstellation s c).Nonempty :=
  Finset.card_pos.mp (card_subconstellation_pos C s c)

/-- For any bit position $s$, the two subconstellations $\mathcal{X}_0^s$ and $\mathcal{X}_1^s$
have equal cardinality $|\mathcal{X}_0^s| = |\mathcal{X}_1^s|$. -/
theorem card_subconstellation_zero_eq_one (C : ConstellationLabeling m) (s : Fin m) :
    (C.subconstellation s 0).card = (C.subconstellation s 1).card := by
  simp only [card_subconstellation]

/-- For any bit position $s$, the subconstellations $\mathcal{X}_0^s$ and $\mathcal{X}_1^s$ are
disjoint. -/
theorem subconstellation_disjoint (C : ConstellationLabeling m) (s : Fin m) :
    Disjoint (C.subconstellation s 0) (C.subconstellation s 1) := by
  rw [Finset.disjoint_left]
  intro x hx0 hx1
  rw [mem_subconstellation_iff] at hx0 hx1
  exact zero_ne_one (hx0.2.symm.trans hx1.2)

/-- For any bit position $s$, the subconstellations $\mathcal{X}_0^s$ and $\mathcal{X}_1^s$
partition the full constellation $\mathcal{X}$. -/
theorem subconstellation_union_eq_points (C : ConstellationLabeling m) (s : Fin m) :
    C.subconstellation s 0 ∪ C.subconstellation s 1 = C.points := by
  ext x
  simp only [Finset.mem_union, mem_subconstellation_iff]
  constructor
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  · intro hx
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (C.label x s) with h0 | h1
    · exact Or.inl ⟨hx, h0⟩
    · exact Or.inr ⟨hx, h1⟩

/-- Every $m$-bit word $u \in (\mathbb{Z}/2\mathbb{Z})^m$ has a unique constellation symbol
$x \in \mathcal{X}$ with `C.label x = u`. -/
theorem ConstellationLabeling.existsUnique_point_with_label (C : ConstellationLabeling m)
    (u : Fin m → ZMod 2) :
    ∃! x : ℂ, x ∈ C.points ∧ C.label x = u := by
  classical
  have hmem : u ∈ C.points.image C.label := by
    rw [image_label_eq_univ C]; exact Finset.mem_univ u
  obtain ⟨x, hx, hxu⟩ := Finset.mem_image.mp hmem
  exact ⟨x, ⟨hx, hxu⟩, fun y ⟨hy, hyu⟩ ↦ C.label_injOn hy hx (hyu.trans hxu.symm)⟩

/-- The modulation map `(Fin m → ZMod 2) → ℂ` assigning to each $m$-bit block its unique
constellation symbol in `C.points`. -/
noncomputable def ConstellationLabeling.modulate (C : ConstellationLabeling m)
    (u : Fin m → ZMod 2) : ℂ :=
  (C.existsUnique_point_with_label u).choose

/-- Every modulated symbol lies in the constellation `C.points`. -/
@[simp]
theorem ConstellationLabeling.modulate_mem (C : ConstellationLabeling m) (u : Fin m → ZMod 2) :
    C.modulate u ∈ C.points :=
  (C.existsUnique_point_with_label u).choose_spec.1.1

/-- Labeling the modulated symbol `C.modulate u` recovers `u`. -/
@[simp, grind =]
theorem ConstellationLabeling.label_modulate (C : ConstellationLabeling m) (u : Fin m → ZMod 2) :
    C.label (C.modulate u) = u :=
  (C.existsUnique_point_with_label u).choose_spec.1.2

/-- Modulating the label of any constellation symbol $x \in \mathcal{X}$ recovers $x$. -/
@[simp]
theorem ConstellationLabeling.modulate_label (C : ConstellationLabeling m) {x : ℂ}
    (hx : x ∈ C.points) :
    C.modulate (C.label x) = x :=
  C.label_injOn (C.modulate_mem _) hx (C.label_modulate _)

/-- The modulator `C.modulate` is injective on `Fin m → ZMod 2`. -/
theorem modulate_injective (C : ConstellationLabeling m) : Function.Injective C.modulate := by
  intro u₁ u₂ h
  have h' := congrArg C.label h
  simpa using h'

/-- For every bit position $s$ and bit value $c$, `C.modulate u ∈ C.subconstellation s c`
if and only if `u s = c`. -/
theorem modulate_mem_subconstellation_iff (C : ConstellationLabeling m) (s : Fin m)
    (c : ZMod 2) (u : Fin m → ZMod 2) :
    C.modulate u ∈ C.subconstellation s c ↔ u s = c := by
  simp [mem_subconstellation_iff]

private lemma one_ne_neg_one_complex : (1 : ℂ) ≠ -1 := by
  intro h
  have hre : (1 : ℂ).re = (-1 : ℂ).re := congrArg Complex.re h
  norm_num at hre

private lemma bpsk_filter_zero :
    ({1, -1} : Finset ℂ).filter (fun x : ℂ ↦ (if x = 1 then (0 : ZMod 2) else 1) = 0) = {1} := by
  ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨h, hx⟩ ↦ h.elim id fun h' ↦ ?_, fun h ↦ by subst h; simp⟩
  exfalso; simp [h', one_ne_neg_one_complex.symm] at hx

private lemma bpsk_filter_one :
    ({1, -1} : Finset ℂ).filter (fun x : ℂ ↦ (if x = 1 then (0 : ZMod 2) else 1) = 1) = {-1} := by
  ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨h, hx⟩ ↦ h.elim (fun h' ↦ ?_) id, fun h ↦ ?_⟩
  · exfalso; simp [h'] at hx
  · subst h; simp [one_ne_neg_one_complex.symm]

/-- Concrete Binary Phase-Shift Keying (BPSK) constellation $\mathcal{X} = \{1, -1\} \subset
\mathbb{C}$ of order $m = 1$, mapping $+1 \mapsto 0$ and $-1 \mapsto 1$. -/
noncomputable def bpskConstellation : ConstellationLabeling 1 where
  m_pos := Nat.one_pos
  points := {1, -1}
  card_points := by rw [Finset.card_pair one_ne_neg_one_complex]; rfl
  label := fun x _ ↦ if x = 1 then 0 else 1
  label_injOn := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    have h0 := congrFun hxy 0
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · simp only [↓reduceIte, one_ne_neg_one_complex.symm] at h0
      exact absurd h0 zero_ne_one
    · simp only [one_ne_neg_one_complex.symm, ↓reduceIte] at h0
      exact absurd h0.symm zero_ne_one
    · rfl

/-- The $c = 0$ subconstellation of `bpskConstellation` is $\{1\}$. -/
@[simp, grind =]
theorem bpskConstellation_subconstellation_zero (s : Fin 1) :
    bpskConstellation.subconstellation s 0 = {1} := bpsk_filter_zero

/-- The $c = 1$ subconstellation of `bpskConstellation` is $\{-1\}$. -/
@[simp, grind =]
theorem bpskConstellation_subconstellation_one (s : Fin 1) :
    bpskConstellation.subconstellation s 1 = {-1} := bpsk_filter_one

end Constellation

/-! ### 2. Hard Decision $L^b \triangleq \mathbb{1}(L < 0)$ and Reliability $|L|$ Decomposition -/

section HardDecision

variable {n : ℕ}

/-- The binary hard decision $L^b \triangleq \mathbb{1}(L < 0) \in \mathbb{Z}/2\mathbb{Z}$
associated with a real value $l \in \mathbb{R}$, returning $1$ when $l < 0$ and $0$ when
$l \ge 0$. -/
noncomputable def llrHardDecision (l : ℝ) : ZMod 2 :=
  if l < 0 then 1 else 0

@[grind =]
theorem llrHardDecision_def (l : ℝ) : llrHardDecision l = if l < 0 then 1 else 0 := rfl

/-- The reliability measure $|l| \ge 0$ associated with a real bit-LLR $l \in \mathbb{R}$. -/
def llrReliability (l : ℝ) : ℝ := |l|

@[grind =]
theorem llrReliability_def (l : ℝ) : llrReliability l = |l| := rfl

/-- The LLR reliability $|l|$ is always nonnegative. -/
theorem llrReliability_nonneg (l : ℝ) : 0 ≤ llrReliability l := abs_nonneg l

/-- The binary hard decision `llrHardDecision` is measurable. -/
@[fun_prop]
theorem measurable_llrHardDecision : Measurable llrHardDecision := by
  unfold llrHardDecision
  exact Measurable.ite measurableSet_Iio measurable_const measurable_const

/-- The reliability function `llrReliability` is measurable. -/
@[fun_prop]
theorem measurable_llrReliability : Measurable llrReliability := by
  unfold llrReliability
  exact continuous_abs.measurable

/-- The binary hard decision equals $1 \in \mathbb{Z}/2\mathbb{Z}$ if and only if $l < 0$. -/
@[simp, grind =]
theorem llrHardDecision_eq_one_iff (l : ℝ) : llrHardDecision l = 1 ↔ l < 0 := by
  rw [llrHardDecision_def]; split_ifs with h <;> simp [h]

/-- The binary hard decision equals $0 \in \mathbb{Z}/2\mathbb{Z}$ if and only if $0 \le l$. -/
@[simp, grind =]
theorem llrHardDecision_eq_zero_iff (l : ℝ) : llrHardDecision l = 0 ↔ 0 ≤ l := by
  rw [llrHardDecision_def]
  split_ifs with h
  · simp [not_le.mpr h]
  · simp [not_lt.mp h]

/-- For nonzero real values $l \neq 0$, negating $l$ flips its binary hard decision by
$1 \in \mathbb{Z}/2\mathbb{Z}$. -/
theorem llrHardDecision_neg_of_ne_zero {l : ℝ} (hl : l ≠ 0) :
    llrHardDecision (-l) = llrHardDecision l + 1 := by
  rcases lt_trichotomy l 0 with hlt | rfl | hgt
  · have hpos : ¬(-l < 0) := by linarith
    simp [llrHardDecision_def, hlt, hpos]
    rfl
  · exact absurd rfl hl
  · have hneg : -l < 0 := by linarith
    have hnlt : ¬(l < 0) := by linarith
    simp [llrHardDecision_def, hneg, hnlt]

/-- Reconstruction of a real bit-LLR $l \in \mathbb{R}$ from its binary hard decision
$b \in \mathbb{Z}/2\mathbb{Z}$ and reliability $r \in \mathbb{R}$. -/
def reconstructLLR (b : ZMod 2) (r : ℝ) : ℝ :=
  if b = 1 then -r else r

@[grind =]
theorem reconstructLLR_def (b : ZMod 2) (r : ℝ) :
    reconstructLLR b r = if b = 1 then -r else r := rfl

/-- Reconstruction from `(b, r)` is jointly measurable. -/
@[fun_prop]
theorem measurable_reconstructLLR :
    Measurable (fun p : ZMod 2 × ℝ ↦ reconstructLLR p.1 p.2) := by
  unfold reconstructLLR
  exact Measurable.ite (measurable_fst (measurableSet_singleton (1 : ZMod 2)))
    measurable_snd.neg measurable_snd

/-- Every real bit-LLR $l \in \mathbb{R}$ is uniquely and losslessly reconstructed from its binary
hard decision $l^b = \mathbb{1}(l < 0)$ and reliability $|l|$. -/
@[simp, grind =]
theorem reconstructLLR_llrHardDecision_llrReliability (l : ℝ) :
    reconstructLLR (llrHardDecision l) (llrReliability l) = l := by
  rw [reconstructLLR_def, llrHardDecision_def, llrReliability_def]
  by_cases h : l < 0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (not_lt.mp h)]

/-- The pair `(llrHardDecision l, llrReliability l)` uniquely determines `l : ℝ`. -/
theorem llrHardDecision_llrReliability_injective {l₁ l₂ : ℝ}
    (hb : llrHardDecision l₁ = llrHardDecision l₂)
    (hr : llrReliability l₁ = llrReliability l₂) :
    l₁ = l₂ := by
  calc
    l₁ = reconstructLLR (llrHardDecision l₁) (llrReliability l₁) :=
      (reconstructLLR_llrHardDecision_llrReliability l₁).symm
    _ = reconstructLLR (llrHardDecision l₂) (llrReliability l₂) := by rw [hb, hr]
    _ = l₂ := reconstructLLR_llrHardDecision_llrReliability l₂

/-- Coordinatewise binary hard-decision vector $\boldsymbol{l}^b \in (\mathbb{Z}/2\mathbb{Z})^n$
of an LLR vector $\boldsymbol{l} \in \mathbb{R}^n$. -/
noncomputable def vecHardDecision (l : Fin n → ℝ) : Fin n → ZMod 2 :=
  fun i ↦ llrHardDecision (l i)

@[simp, grind =]
theorem vecHardDecision_apply (l : Fin n → ℝ) (i : Fin n) :
    vecHardDecision l i = llrHardDecision (l i) := rfl

/-- Coordinatewise hard decision `vecHardDecision` is measurable. -/
@[fun_prop]
theorem measurable_vecHardDecision : Measurable (vecHardDecision (n := n)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_llrHardDecision.comp (measurable_pi_apply i)

/-- Coordinatewise reliability vector $|\boldsymbol{l}| \in \mathbb{R}^n$ of an LLR vector
$\boldsymbol{l} \in \mathbb{R}^n$. -/
def vecReliability (l : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ llrReliability (l i)

@[simp, grind =]
theorem vecReliability_apply (l : Fin n → ℝ) (i : Fin n) :
    vecReliability l i = llrReliability (l i) := rfl

/-- Coordinatewise reliability `vecReliability` is measurable. -/
@[fun_prop]
theorem measurable_vecReliability : Measurable (vecReliability (n := n)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_llrReliability.comp (measurable_pi_apply i)

/-- Coordinatewise reconstruction of an LLR vector $\boldsymbol{l} \in \mathbb{R}^n$ from its
hard-decision vector $\boldsymbol{b}$ and reliability vector $\boldsymbol{r}$. -/
def reconstructVecLLR (b : Fin n → ZMod 2) (r : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ reconstructLLR (b i) (r i)

@[simp, grind =]
theorem reconstructVecLLR_apply (b : Fin n → ZMod 2) (r : Fin n → ℝ) (i : Fin n) :
    reconstructVecLLR b r i = reconstructLLR (b i) (r i) := rfl

/-- Coordinatewise reconstruction `reconstructVecLLR` is jointly measurable. -/
@[fun_prop]
theorem measurable_reconstructVecLLR :
    Measurable (fun p : (Fin n → ZMod 2) × (Fin n → ℝ) ↦ reconstructVecLLR p.1 p.2) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have h0 : Measurable fun p : (Fin n → ZMod 2) × (Fin n → ℝ) ↦ p.1 i :=
    (measurable_pi_apply i).comp measurable_fst
  have h1 : Measurable fun p : (Fin n → ZMod 2) × (Fin n → ℝ) ↦ p.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  exact measurable_reconstructLLR.comp (h0.prodMk h1)

/-- Coordinatewise reconstruction recovers any LLR vector $\boldsymbol{l} \in \mathbb{R}^n$ from
$(\boldsymbol{l}^b, |\boldsymbol{l}|)$. -/
@[simp, grind =]
theorem reconstructVecLLR_vecHardDecision_vecReliability (l : Fin n → ℝ) :
    reconstructVecLLR (vecHardDecision l) (vecReliability l) = l :=
  funext fun i ↦ reconstructLLR_llrHardDecision_llrReliability (l i)

/-- The pair `(vecHardDecision l, vecReliability l)` uniquely determines `l : Fin n → ℝ`. -/
theorem vecHardDecision_vecReliability_injective {l₁ l₂ : Fin n → ℝ}
    (hb : vecHardDecision l₁ = vecHardDecision l₂)
    (hr : vecReliability l₁ = vecReliability l₂) :
    l₁ = l₂ := by
  calc
    l₁ = reconstructVecLLR (vecHardDecision l₁) (vecReliability l₁) :=
      (reconstructVecLLR_vecHardDecision_vecReliability l₁).symm
    _ = reconstructVecLLR (vecHardDecision l₂) (vecReliability l₂) := by rw [hb, hr]
    _ = l₂ := reconstructVecLLR_vecHardDecision_vecReliability l₂

end HardDecision

end Papers.arxiv_2403_02850
