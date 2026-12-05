module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Goh, "The Overlap Gap Property limits
   limit swapping in the QAOA", arXiv:2404.06087, https://arxiv.org/abs/2404.06087, DOI:
   https://doi.org/10.2478/qic-2025-0018. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06087.QAOA

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heisenberg Light-Cone Locality Proof for QAOA

Proves that depth-`p` QAOA for Max-`q`-XORSAT (`qaoaMaxQXorsatAlg`) satisfies Definition 2.4
(`IsPLocal p`, `main.tex:223-231`):
1. Local distribution determination on `⋃_{v ∈ L} B_G(v, p)` for every `L ⊆ Fin n`.
2. Local statistical independence of `A(G)_v` from `(A(G)_{v'})_{v' ∉ B_G(v, 2p)}`.

## Main results

- `qaoaMaxQXorsatAlg_isPLocal`: depth-`p` QAOA on Max-`q`-XORSAT is a `p`-local algorithm.
-/

public section

namespace Papers.arxiv_2404_06087

open Finset Complex Cslib.Quantum TauCeti
open scoped BigOperators ENNReal

private def overrideOn {n : ℕ} (S : Finset (Fin n)) (z : SpinString n)
    (w : {v : Fin n // v ∈ S} → Bool) : SpinString n :=
  fun v ↦ if hv : v ∈ S then w ⟨v, hv⟩ else z v

private lemma overrideOn_eq_of_notMem {n : ℕ} {S : Finset (Fin n)} {z : SpinString n}
    {w : {v : Fin n // v ∈ S} → Bool} {v : Fin n} (hv : v ∉ S) :
    overrideOn S z w v = z v := by
  simp [overrideOn, hv]

private lemma overrideOn_restrictSpin {n : ℕ} (S : Finset (Fin n)) (z : SpinString n) :
    overrideOn S z (restrictSpin S z) = z := by
  ext v
  by_cases hv : v ∈ S <;> simp [overrideOn, restrictSpin_apply, hv]

private lemma flipBit_overrideOn_of_notMem {n : ℕ} {S : Finset (Fin n)} {j : Fin n} (hj : j ∉ S)
    (z : SpinString n) (w : {v : Fin n // v ∈ S} → Bool) :
    flipBit j (overrideOn S z w) = overrideOn S (flipBit j z) w := by
  ext v
  by_cases hvj : v = j
  · subst hvj; simp [flipBit_apply, overrideOn, hj]
  · by_cases hvS : v ∈ S <;> simp [flipBit_apply, overrideOn, hvj, hvS]

private lemma restrictSpin_flipBit_of_notMem {n : ℕ} {S : Finset (Fin n)} {j : Fin n} (hj : j ∉ S)
    (z : SpinString n) :
    restrictSpin S (flipBit j z) = restrictSpin S z := by
  ext ⟨v, hv⟩
  have hvj : v ≠ j := fun h ↦ hj (h ▸ hv)
  simp [restrictSpin_apply, flipBit_apply, hvj]

private noncomputable def opOfKernel {n : ℕ} (S : Finset (Fin n))
    (K : ({v : Fin n // v ∈ S} → Bool) → ({v : Fin n // v ∈ S} → Bool) → ℂ)
    (ψ : Qubits n) : Qubits n :=
  WithLp.toLp 2 (fun z ↦
    ∑ w : {v : Fin n // v ∈ S} → Bool, K (restrictSpin S z) w * ψ.ofLp (overrideOn S z w))

private lemma opOfKernel_apply {n : ℕ} (S : Finset (Fin n))
    (K : ({v : Fin n // v ∈ S} → Bool) → ({v : Fin n // v ∈ S} → Bool) → ℂ)
    (ψ : Qubits n) (z : SpinString n) :
    (opOfKernel S K ψ).ofLp z =
      ∑ w : {v : Fin n // v ∈ S} → Bool, K (restrictSpin S z) w * ψ.ofLp (overrideOn S z w) := rfl

private noncomputable def opExpect {n : ℕ} (ψ : Qubits n) (S : Finset (Fin n))
    (K : ({v : Fin n // v ∈ S} → Bool) → ({v : Fin n // v ∈ S} → Bool) → ℂ) : ℂ :=
  ∑ z : SpinString n, star (ψ.ofLp z) * (opOfKernel S K ψ).ofLp z

private lemma opExpect_eq_of_eq {n : ℕ} (ψ : Qubits n) {S₁ S₂ : Finset (Fin n)} (h : S₁ = S₂)
    (K : ({v : Fin n // v ∈ S₁} → Bool) → ({v : Fin n // v ∈ S₁} → Bool) → ℂ) :
    opExpect ψ S₁ K = opExpect ψ S₂ (h ▸ K) := by
  subst h; rfl

private noncomputable def liftKernel {n : ℕ} {S T : Finset (Fin n)} (hST : S ⊆ T)
    (K : ({v : Fin n // v ∈ S} → Bool) → ({v : Fin n // v ∈ S} → Bool) → ℂ) :
    ({v : Fin n // v ∈ T} → Bool) → ({v : Fin n // v ∈ T} → Bool) → ℂ :=
  by classical
    exact fun a b ↦
      if ∀ u : {v : Fin n // v ∈ T}, u.1 ∉ S → a u = b u then
        K (fun u ↦ a ⟨u.1, hST u.2⟩) (fun u ↦ b ⟨u.1, hST u.2⟩)
      else 0

private lemma opOfKernel_liftKernel {n : ℕ} {S T : Finset (Fin n)} (hST : S ⊆ T)
    (K : ({v : Fin n // v ∈ S} → Bool) → ({v : Fin n // v ∈ S} → Bool) → ℂ)
    (ψ : Qubits n) :
    opOfKernel T (liftKernel hST K) ψ = opOfKernel S K ψ := by
  classical
  ext z
  simp only [opOfKernel_apply, liftKernel]
  have hsum :
      ∑ w : {v : Fin n // v ∈ T} → Bool,
        (if ∀ u : {v : Fin n // v ∈ T}, u.1 ∉ S → restrictSpin T z u = w u then
          K (fun u ↦ restrictSpin T z ⟨u.1, hST u.2⟩) (fun u ↦ w ⟨u.1, hST u.2⟩) else 0) *
          ψ.ofLp (overrideOn T z w) =
      ∑ w ∈ Finset.univ.filter
        (fun w : {v : Fin n // v ∈ T} → Bool ↦
          ∀ u : {v : Fin n // v ∈ T}, u.1 ∉ S → restrictSpin T z u = w u),
        K (restrictSpin S z) (fun u ↦ w ⟨u.1, hST u.2⟩) * ψ.ofLp (overrideOn T z w) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs
    · rfl
    · simp
  rw [hsum]
  refine Finset.sum_bij (fun w _ u ↦ w ⟨u.1, hST u.2⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro w₁ hw₁ w₂ hw₂ heq
    have h₁ := (Finset.mem_filter.mp hw₁).2
    have h₂ := (Finset.mem_filter.mp hw₂).2
    ext ⟨v, hv⟩
    by_cases hvS : v ∈ S
    · exact congrFun heq ⟨v, hvS⟩
    · rw [← h₁ ⟨v, hv⟩ hvS, ← h₂ ⟨v, hv⟩ hvS]
  · intro w _
    refine ⟨fun u ↦ if hu : u.1 ∈ S then w ⟨u.1, hu⟩ else z u.1, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro u hu
      simp [restrictSpin_apply, hu]
    · ext ⟨v, hv⟩
      simp [hv]
  · intro w hw
    have hw' := (Finset.mem_filter.mp hw).2
    congr 1
    apply congrArg ψ.ofLp
    ext v
    by_cases hvS : v ∈ S
    · simp [overrideOn, hvS, hST hvS]
    · by_cases hvT : v ∈ T
      · simp only [overrideOn, hvT, hvS, ↓reduceDIte]
        exact (hw' ⟨v, hvT⟩ hvS).symm
      · simp [overrideOn, hvT, hvS]

private noncomputable def conjMixerKernel {n : ℕ} (S : Finset (Fin n)) {j : Fin n} (hj : j ∈ S)
    (β : ℝ) (K : ({v : Fin n // v ∈ S} → Bool) → ({v : Fin n // v ∈ S} → Bool) → ℂ) :
    ({v : Fin n // v ∈ S} → Bool) → ({v : Fin n // v ∈ S} → Bool) → ℂ :=
  fun a b ↦
    let flipA := Function.update a ⟨j, hj⟩ (!a ⟨j, hj⟩)
    let flipB := Function.update b ⟨j, hj⟩ (!b ⟨j, hj⟩)
    let c : ℂ := Real.cos β
    let s : ℂ := Real.sin β
    c * c * K a b - Complex.I * c * s * K a flipB +
      Complex.I * s * c * K flipA b + s * s * K flipA flipB

private lemma restrictSpin_flipBit_mem {n : ℕ} {S : Finset (Fin n)} {j : Fin n} (hj : j ∈ S)
    (z : SpinString n) :
    restrictSpin S (flipBit j z) =
      Function.update (restrictSpin S z) ⟨j, hj⟩ (!(restrictSpin S z ⟨j, hj⟩)) := by
  ext ⟨v, hv⟩
  by_cases hvj : v = j
  · subst hvj; simp [restrictSpin_apply, flipBit_apply]
  · have hne : (⟨v, hv⟩ : {v : Fin n // v ∈ S}) ≠ ⟨j, hj⟩ := fun h ↦ hvj (congrArg Subtype.val h)
    simp [restrictSpin_apply, flipBit_apply, hvj, hne]

private lemma flipBit_overrideOn_mem {n : ℕ} {S : Finset (Fin n)} {j : Fin n} (hj : j ∈ S)
    (z : SpinString n) (w : {v : Fin n // v ∈ S} → Bool) :
    flipBit j (overrideOn S z w) =
      overrideOn S z (Function.update w ⟨j, hj⟩ (!w ⟨j, hj⟩)) := by
  ext v
  by_cases hvj : v = j
  · subst hvj; simp [flipBit_apply, overrideOn, hj]
  · by_cases hvS : v ∈ S
    · have hne : (⟨v, hvS⟩ : {v : Fin n // v ∈ S}) ≠ ⟨j, hj⟩ :=
        fun h ↦ hvj (congrArg Subtype.val h)
      simp [flipBit_apply, overrideOn, hvj, hvS, hne]
    · simp [flipBit_apply, overrideOn, hvj, hvS]

private lemma singleQubitMixer_comm_opOfKernel_notMem {n : ℕ} {S : Finset (Fin n)} {j : Fin n}
    (hj : j ∉ S) (β : ℝ)
    (K : ({v : Fin n // v ∈ S} → Bool) → ({v : Fin n // v ∈ S} → Bool) → ℂ) (ψ : Qubits n) :
    opOfKernel S K (singleQubitMixer j β ψ) = singleQubitMixer j β (opOfKernel S K ψ) := by
  ext z
  simp only [opOfKernel_apply, singleQubitMixer_apply, restrictSpin_flipBit_of_notMem hj,
    flipBit_overrideOn_of_notMem hj, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  ring

private lemma conj_singleQubitMixer_notMem {n : ℕ} {S : Finset (Fin n)} {j : Fin n} (hj : j ∉ S)
    (β : ℝ) (K : ({v : Fin n // v ∈ S} → Bool) → ({v : Fin n // v ∈ S} → Bool) → ℂ)
    (ψ : Qubits n) :
    singleQubitMixer j (-β) (opOfKernel S K (singleQubitMixer j β ψ)) = opOfKernel S K ψ := by
  rw [singleQubitMixer_comm_opOfKernel_notMem hj, singleQubitMixer_neg_self]

private lemma conj_singleQubitMixer_mem {n : ℕ} {S : Finset (Fin n)} {j : Fin n} (hj : j ∈ S)
    (β : ℝ) (K : ({v : Fin n // v ∈ S} → Bool) → ({v : Fin n // v ∈ S} → Bool) → ℂ)
    (ψ : Qubits n) :
    singleQubitMixer j (-β) (opOfKernel S K (singleQubitMixer j β ψ)) =
      opOfKernel S (conjMixerKernel S hj β K) ψ := by
  let flipS : ({v : Fin n // v ∈ S} → Bool) ≃ ({v : Fin n // v ∈ S} → Bool) :=
    { toFun := fun w ↦ Function.update w ⟨j, hj⟩ (!w ⟨j, hj⟩)
      invFun := fun w ↦ Function.update w ⟨j, hj⟩ (!w ⟨j, hj⟩)
      left_inv := fun w ↦ by
        ext ⟨v, hv⟩
        by_cases h : (⟨v, hv⟩ : {v : Fin n // v ∈ S}) = ⟨j, hj⟩
        · rw [h]; simp
        · simp [h]
      right_inv := fun w ↦ by
        ext ⟨v, hv⟩
        by_cases h : (⟨v, hv⟩ : {v : Fin n // v ∈ S}) = ⟨j, hj⟩
        · rw [h]; simp
        · simp [h] }
  ext z
  simp only [singleQubitMixer_apply, Real.cos_neg, Real.sin_neg, opOfKernel_apply,
    restrictSpin_flipBit_mem hj, flipBit_overrideOn_mem hj, conjMixerKernel]
  have hreidx : ∀ (a : {v : Fin n // v ∈ S} → Bool),
      ∑ w : {v : Fin n // v ∈ S} → Bool,
        K a w * ψ.ofLp (overrideOn S z (flipS w)) =
      ∑ w : {v : Fin n // v ∈ S} → Bool,
        K a (flipS w) * ψ.ofLp (overrideOn S z w) := fun a ↦
    Fintype.sum_equiv flipS _ _ (fun w ↦ by simp [flipS])
  have hsplit : ∀ (a : {v : Fin n // v ∈ S} → Bool),
      ∑ w : {v : Fin n // v ∈ S} → Bool,
        K a w * ((Real.cos β : ℂ) * ψ.ofLp (overrideOn S z w) -
          Complex.I * (Real.sin β : ℂ) * ψ.ofLp (overrideOn S z (flipS w))) =
      (Real.cos β : ℂ) * (∑ w, K a w * ψ.ofLp (overrideOn S z w)) -
        Complex.I * (Real.sin β : ℂ) *
          (∑ w, K a (flipS w) * ψ.ofLp (overrideOn S z w)) := by
    intro a
    rw [← hreidx a]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun w _ ↦ by ring
  have h1 := hsplit (restrictSpin S z)
  have h2 := hsplit (flipS (restrictSpin S z))
  have hov : ∀ x : {v : Fin n // v ∈ S} → Bool,
      overrideOn S (flipBit j z) x = overrideOn S z x := by
    intro x
    ext v
    by_cases hv : v ∈ S
    · simp [overrideOn, hv]
    · have hvj : v ≠ j := fun h ↦ hv (h ▸ hj)
      simp [overrideOn, flipBit_apply, hv, hvj]
  simp only [flipS, Equiv.coe_fn_mk] at h1 h2
  simp_rw [hov]
  rw [h1, h2]
  simp only [Complex.ofReal_neg, mul_neg, neg_mul, mul_sub, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  linear_combination -(Real.sin β : ℂ) * (Real.sin β : ℂ) *
    K (Function.update (restrictSpin S z) ⟨j, hj⟩ (!restrictSpin S z ⟨j, hj⟩))
      (Function.update w ⟨j, hj⟩ (!w ⟨j, hj⟩)) *
    ψ.ofLp (overrideOn S z w) * Complex.I_sq

private lemma singleQubitMixer_adjoint_sum {n : ℕ} (j : Fin n) (β : ℝ) (u v : Qubits n) :
    ∑ z : SpinString n, star ((singleQubitMixer j β u).ofLp z) * v.ofLp z =
      ∑ z : SpinString n, star (u.ofLp z) * (singleQubitMixer j (-β) v).ofLp z := by
  have hflip :
      ∑ z : SpinString n, star (u.ofLp (flipBit j z)) * v.ofLp z =
        ∑ z : SpinString n, star (u.ofLp z) * v.ofLp (flipBit j z) :=
    Fintype.sum_equiv (flipBitEquiv j) _ _ (fun z ↦ by simp [flipBitEquiv_apply])
  have hlhs :
      ∑ z : SpinString n, star ((singleQubitMixer j β u).ofLp z) * v.ofLp z =
      (Real.cos β : ℂ) * (∑ z, star (u.ofLp z) * v.ofLp z) +
        Complex.I * (Real.sin β : ℂ) * (∑ z, star (u.ofLp (flipBit j z)) * v.ofLp z) := by
    simp only [singleQubitMixer_apply, map_sub, map_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I, neg_mul, sub_neg_eq_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun z _ ↦ by ring
  have hrhs :
      ∑ z : SpinString n, star (u.ofLp z) * (singleQubitMixer j (-β) v).ofLp z =
      (Real.cos β : ℂ) * (∑ z, star (u.ofLp z) * v.ofLp z) +
        Complex.I * (Real.sin β : ℂ) * (∑ z, star (u.ofLp z) * v.ofLp (flipBit j z)) := by
    simp only [singleQubitMixer_apply, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg,
      neg_mul, sub_neg_eq_add, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun z _ ↦ by ring
  rw [hlhs, hrhs, hflip]

private noncomputable def conjMixerListKernel {n : ℕ} (S : Finset (Fin n)) (β : ℝ) :
    List (Fin n) →
      (({v : Fin n // v ∈ S} → Bool) → ({v : Fin n // v ∈ S} → Bool) → ℂ) →
      ({v : Fin n // v ∈ S} → Bool) → ({v : Fin n // v ∈ S} → Bool) → ℂ
  | [], K => K
  | j :: js, K =>
    by classical
      exact conjMixerListKernel S β js
        (if hj : j ∈ S then conjMixerKernel S hj β K else K)

private lemma opExpect_mixerList_eq {n : ℕ} (l : List (Fin n)) (β : ℝ)
    (S : Finset (Fin n))
    (K : ({v : Fin n // v ∈ S} → Bool) → ({v : Fin n // v ∈ S} → Bool) → ℂ)
    (ψ : Qubits n) :
    opExpect (mixerList l β ψ) S K = opExpect ψ S (conjMixerListKernel S β l K) := by
  induction l generalizing K with
  | nil => simp only [mixerList_nil, conjMixerListKernel]
  | cons j js ih =>
    simp only [mixerList_cons, conjMixerListKernel]
    have hstep :
        opExpect (singleQubitMixer j β (mixerList js β ψ)) S K =
          opExpect (mixerList js β ψ) S
            (by classical exact if hj : j ∈ S then conjMixerKernel S hj β K else K) := by
      rw [opExpect, singleQubitMixer_adjoint_sum]
      classical
      split_ifs with hj
      · rw [conj_singleQubitMixer_mem hj β K]; rfl
      · rw [conj_singleQubitMixer_notMem hj β K]; rfl
    exact hstep.trans (ih _)

private noncomputable def expandOne {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (S : Finset (Fin n)) : Finset (Fin n) :=
  by classical exact S ∪ (H.edges.filter (fun e ↦ ¬Disjoint e S)).biUnion id

private lemma subset_expandOne {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (S : Finset (Fin n)) : S ⊆ expandOne H S := by
  classical exact Finset.subset_union_left

private lemma edge_subset_expandOne {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (S : Finset (Fin n)) {e : Finset (Fin n)} (he : e ∈ H.edges) (hnd : ¬Disjoint e S) :
    e ⊆ expandOne H S := by
  classical
  intro v hv
  simp only [expandOne, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, id_eq]
  exact Or.inr ⟨e, ⟨he, hnd⟩, hv⟩

private noncomputable def expandSteps {n q : ℕ} (H : UniformHypergraph q (Fin n)) :
    ℕ → Finset (Fin n) → Finset (Fin n)
  | 0, S => S
  | k + 1, S => expandOne H (expandSteps H k S)

private lemma expandSteps_shift {n q : ℕ} (H : UniformHypergraph q (Fin n)) (k : ℕ)
    (S : Finset (Fin n)) :
    expandSteps H k (expandOne H S) = expandSteps H (k + 1) S := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [expandSteps, ih]

private lemma subset_expandSteps {n q : ℕ} (H : UniformHypergraph q (Fin n)) (k : ℕ)
    (S : Finset (Fin n)) : S ⊆ expandSteps H k S := by
  induction k with
  | zero => exact Finset.Subset.refl _
  | succ k ih => exact ih.trans (subset_expandOne H _)

private lemma expandSteps_subset_ballVerts {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (L : Finset (Fin n)) (k : ℕ) :
    expandSteps H k L ⊆ L.biUnion (fun v ↦ pBallVerts H v k) := by
  induction k with
  | zero =>
    intro v hv
    exact Finset.mem_biUnion.mpr ⟨v, hv, self_mem_pBallVerts H v 0⟩
  | succ k ih =>
    classical
    intro w hw
    simp only [expandSteps, expandOne, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
      id_eq] at hw
    rcases hw with hwS | ⟨e, ⟨he, hnd⟩, hwe⟩
    · have hmem := ih hwS
      rw [Finset.mem_biUnion] at hmem ⊢
      obtain ⟨v, hvL, hvk⟩ := hmem
      exact ⟨v, hvL, pBallVerts_mono H v (Nat.le_succ k) hvk⟩
    · rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨u, hue, huS⟩ := hnd
      have huB := ih huS
      rw [Finset.mem_biUnion] at huB ⊢
      obtain ⟨v, hvL, huv⟩ := huB
      refine ⟨v, hvL, ?_⟩
      rw [mem_pBallVerts_iff] at huv ⊢
      have hstep : hypergraphDist H u w ≤ 1 := hypergraphDist_le_one_of_mem_edge he hue hwe
      have hadd : hypergraphDist H v u + hypergraphDist H u w ≤ (k : ℕ∞) + 1 :=
        add_le_add huv hstep
      exact (hypergraphDist_triangle H v u w).trans (by simpa [Nat.cast_add] using hadd)

private noncomputable def phaseFactor {n q : ℕ} (G : SignedHypergraph n q) (γ : ℝ)
    (T : Finset (Fin n)) (E : Finset (Finset (Fin n)))
    (a b : {v : Fin n // v ∈ T} → Bool) : ℂ :=
  by classical
    exact ∏ e ∈ E,
      Complex.exp (Complex.I * ((γ * ((1 + spinSign (G.weights e) *
        ∏ v ∈ e, spinSign (if hv : v ∈ T then a ⟨v, hv⟩ else false)) / 2) : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((γ * ((1 + spinSign (G.weights e) *
        ∏ v ∈ e, spinSign (if hv : v ∈ T then b ⟨v, hv⟩ else false)) / 2) : ℝ) : ℂ))

private noncomputable def phaseConjKernel {n q : ℕ} (G : SignedHypergraph n q) (γ : ℝ)
    (S : Finset (Fin n))
    (K : ({v : Fin n // v ∈ S} → Bool) → ({v : Fin n // v ∈ S} → Bool) → ℂ) :
    ({v : Fin n // v ∈ expandOne G.graph S} → Bool) →
      ({v : Fin n // v ∈ expandOne G.graph S} → Bool) → ℂ :=
  by classical
    exact fun a b ↦
      liftKernel (subset_expandOne G.graph S) K a b *
        phaseFactor G γ (expandOne G.graph S) (G.graph.edges.filter (fun e ↦ ¬Disjoint e S)) a b

private lemma opExpect_phaseSeparator_maxQXorsat {n q : ℕ} (G G₂ : SignedHypergraph n q)
    (S : Finset (Fin n)) (γ : ℝ)
    (hG₂ : ∀ e, ¬Disjoint e S → (e ∈ G₂.graph.edges ↔ e ∈ G.graph.edges) ∧
      (e ∈ G.graph.edges → G₂.weights e = G.weights e))
    (K : ({v : Fin n // v ∈ S} → Bool) → ({v : Fin n // v ∈ S} → Bool) → ℂ) (ψ : Qubits n) :
    opExpect (phaseSeparator (maxQXorsatCost G₂.graph G₂.weights) γ ψ) S K =
      opExpect ψ (expandOne G.graph S) (phaseConjKernel G γ S K) := by
  classical
  set T := expandOne G.graph S
  set E_touch := G.graph.edges.filter (fun e ↦ ¬Disjoint e S)
  set K0 := liftKernel (subset_expandOne G.graph S) K
  have htouch_eq : G₂.graph.edges.filter (fun e ↦ ¬Disjoint e S) = E_touch := by
    ext e
    simp only [E_touch, Finset.mem_filter]
    exact ⟨fun ⟨he, hnd⟩ ↦ ⟨(hG₂ e hnd).1.mp he, hnd⟩,
      fun ⟨he, hnd⟩ ↦ ⟨(hG₂ e hnd).1.mpr he, hnd⟩⟩
  have hlift : opExpect (phaseSeparator (maxQXorsatCost G₂.graph G₂.weights) γ ψ) S K =
      opExpect (phaseSeparator (maxQXorsatCost G₂.graph G₂.weights) γ ψ) T K0 := by
    simp only [opExpect, K0, opOfKernel_liftKernel]
  rw [hlift]
  simp only [opExpect, opOfKernel_apply, phaseSeparator_apply, phaseConjKernel, phaseFactor]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hK0 : K0 (restrictSpin T z) w = 0
  · change star _ * (K0 (restrictSpin T z) w * _) =
      star _ * (K0 (restrictSpin T z) w * _ * _)
    rw [hK0]; simp
  · have hsplit : ∀ (u : SpinString n),
        maxQXorsatCost G₂.graph G₂.weights u =
          (∑ e ∈ E_touch, (1 + spinSign (G₂.weights e) * clauseParity e u) / 2) +
          (∑ e ∈ G₂.graph.edges.filter (fun e ↦ Disjoint e S),
            (1 + spinSign (G₂.weights e) * clauseParity e u) / 2) := by
      intro u
      rw [maxQXorsatCost_eq_sum, ← htouch_eq]
      have hpart := (Finset.sum_filter_add_sum_filter_not G₂.graph.edges
        (fun e ↦ ¬Disjoint e S)
        (fun e ↦ (1 + spinSign (G₂.weights e) * clauseParity e u) / 2)).symm
      simpa using hpart
    have hdisj_agree :
        ∑ e ∈ G₂.graph.edges.filter (fun e ↦ Disjoint e S),
          (1 + spinSign (G₂.weights e) * clauseParity e (overrideOn T z w)) / 2 =
        ∑ e ∈ G₂.graph.edges.filter (fun e ↦ Disjoint e S),
          (1 + spinSign (G₂.weights e) * clauseParity e z) / 2 := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hdisj : Disjoint e S := (Finset.mem_filter.mp he).2
      congr 2; congr 1
      rw [clauseParity_eq_prod, clauseParity_eq_prod]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hvS : v ∉ S := Finset.disjoint_left.mp hdisj hv
      by_cases hvT : v ∈ T
      · have hcond : ∀ u : {v : Fin n // v ∈ T}, u.1 ∉ S → restrictSpin T z u = w u := by
          by_contra hc
          exact hK0 (by simp only [K0, liftKernel, T] at hc ⊢; simp only [hc, ↓reduceIte])
        congr 1
        simp only [overrideOn, hvT, ↓reduceDIte]
        exact (hcond ⟨v, hvT⟩ hvS).symm
      · rw [overrideOn_eq_of_notMem hvT]
    have hstar_exp : ∀ r : ℝ,
        star (Complex.exp (-Complex.I * (r : ℂ))) = Complex.exp (Complex.I * (r : ℂ)) := by
      intro r
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1; simp [Complex.conj_I, Complex.conj_ofReal]
    have hcancel : ∀ r : ℝ,
        Complex.exp (Complex.I * (r : ℂ)) * Complex.exp (-Complex.I * (r : ℂ)) = 1 := by
      intro r
      rw [← Complex.exp_add]
      have h0 : Complex.I * (r : ℂ) + -Complex.I * (r : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero]
    have htouch_z :
        Complex.exp (Complex.I *
          ((γ * ∑ e ∈ E_touch, (1 + spinSign (G₂.weights e) * clauseParity e z) / 2 : ℝ) : ℂ)) =
        ∏ e ∈ E_touch, Complex.exp (Complex.I *
          ((γ * ((1 + spinSign (G.weights e) *
            ∏ v ∈ e, spinSign (if hv : v ∈ T then restrictSpin T z ⟨v, hv⟩ else false)) / 2)
            : ℝ) : ℂ)) := by
      rw [Finset.mul_sum, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
      refine Finset.prod_congr rfl fun e he ↦ ?_
      have heG : e ∈ G.graph.edges := (Finset.mem_filter.mp he).1
      have hnd : ¬Disjoint e S := (Finset.mem_filter.mp he).2
      have heT : e ⊆ T := edge_subset_expandOne G.graph S heG hnd
      rw [(hG₂ e hnd).2 heG, clauseParity_eq_prod]
      have hprod : ∏ v ∈ e, spinSign (z v) =
          ∏ v ∈ e, spinSign (if hv : v ∈ T then restrictSpin T z ⟨v, hv⟩ else false) :=
        Finset.prod_congr rfl fun v hv ↦ by simp [heT hv, restrictSpin_apply]
      rw [hprod]
    have htouch_w :
        Complex.exp (-Complex.I *
          ((γ * ∑ e ∈ E_touch,
            (1 + spinSign (G₂.weights e) * clauseParity e (overrideOn T z w)) / 2 : ℝ) : ℂ)) =
        ∏ e ∈ E_touch, Complex.exp (-Complex.I *
          ((γ * ((1 + spinSign (G.weights e) *
            ∏ v ∈ e, spinSign (if hv : v ∈ T then w ⟨v, hv⟩ else false)) / 2) : ℝ) : ℂ)) := by
      rw [Finset.mul_sum, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
      refine Finset.prod_congr rfl fun e he ↦ ?_
      have heG : e ∈ G.graph.edges := (Finset.mem_filter.mp he).1
      have hnd : ¬Disjoint e S := (Finset.mem_filter.mp he).2
      have heT : e ⊆ T := edge_subset_expandOne G.graph S heG hnd
      rw [(hG₂ e hnd).2 heG, clauseParity_eq_prod]
      have hprod : ∏ v ∈ e, spinSign (overrideOn T z w v) =
          ∏ v ∈ e, spinSign (if hv : v ∈ T then w ⟨v, hv⟩ else false) :=
        Finset.prod_congr rfl fun v hv ↦ by simp [heT hv, overrideOn]
      rw [hprod]
    set D := ∑ e ∈ G₂.graph.edges.filter (fun e ↦ Disjoint e S),
      (1 + spinSign (G₂.weights e) * clauseParity e z) / 2
    set Tz := ∑ e ∈ E_touch, (1 + spinSign (G₂.weights e) * clauseParity e z) / 2
    set Tw := ∑ e ∈ E_touch,
      (1 + spinSign (G₂.weights e) * clauseParity e (overrideOn T z w)) / 2
    rw [star_mul, hstar_exp, hsplit z, hsplit (overrideOn T z w), hdisj_agree]
    have hexp1 :
        Complex.exp (Complex.I * ((γ * (Tz + D) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((γ * Tz : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((γ * D : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp2 :
        Complex.exp (-Complex.I * ((γ * (Tw + D) : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * ((γ * Tw : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((γ * D : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp1, hexp2, Finset.prod_mul_distrib, ← htouch_z, ← htouch_w]
    have hc := hcancel (γ * D)
    linear_combination (star (ψ.ofLp z) * K0 (restrictSpin T z) w * ψ.ofLp (overrideOn T z w) *
      Complex.exp (Complex.I * ((γ * Tz : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((γ * Tw : ℝ) : ℂ))) * hc

private lemma exists_kernel_qaoa_pullback {n q p : ℕ} (G : SignedHypergraph n q)
    (γ β : Fin p → ℝ) (S : Finset (Fin n))
    (K : ({v : Fin n // v ∈ S} → Bool) → ({v : Fin n // v ∈ S} → Bool) → ℂ) :
    ∃ K' : ({v : Fin n // v ∈ expandSteps G.graph p S} → Bool) →
        ({v : Fin n // v ∈ expandSteps G.graph p S} → Bool) → ℂ,
      ∀ (G₂ : SignedHypergraph n q),
        (∀ k < p, ∀ e, ¬Disjoint e (expandSteps G.graph k S) →
          (e ∈ G₂.graph.edges ↔ e ∈ G.graph.edges) ∧
            (e ∈ G.graph.edges → G₂.weights e = G.weights e)) →
        opExpect (qaoaState (maxQXorsatCost G₂.graph G₂.weights) γ β) S K =
          opExpect (plusState n) (expandSteps G.graph p S) K' := by
  induction p generalizing S with
  | zero => exact ⟨K, fun _ _ ↦ by rw [qaoaState_zero]; rfl⟩
  | succ p ih =>
    let K_mix := conjMixerListKernel S (β (Fin.last p)) (List.finRange n) K
    let K_ph := phaseConjKernel G (γ (Fin.last p)) S K_mix
    obtain ⟨K_fin, hK_fin⟩ :=
      ih (fun i ↦ γ i.castSucc) (fun i ↦ β i.castSucc) (expandOne G.graph S) K_ph
    have hT := expandSteps_shift G.graph p S
    refine ⟨hT ▸ K_fin, fun G₂ hG₂ ↦ ?_⟩
    have hmix_eq :
        opExpect (qaoaState (maxQXorsatCost G₂.graph G₂.weights) γ β) S K =
          opExpect (phaseSeparator (maxQXorsatCost G₂.graph G₂.weights) (γ (Fin.last p))
            (qaoaState (maxQXorsatCost G₂.graph G₂.weights)
              (fun i ↦ γ i.castSucc) (fun i ↦ β i.castSucc))) S K_mix := by
      rw [qaoaState_succ, mixerUnitary_eq_mixerList]
      exact opExpect_mixerList_eq (List.finRange n) (β (Fin.last p)) S K _
    rw [hmix_eq, opExpect_phaseSeparator_maxQXorsat G G₂ S (γ (Fin.last p))
      (fun e hnd ↦ hG₂ 0 (Nat.succ_pos p) e hnd)]
    have hrec := hK_fin G₂ (fun k hk e hnd ↦ by
      rw [expandSteps_shift G.graph k S] at hnd
      exact hG₂ (k + 1) (Nat.succ_lt_succ hk) e hnd)
    rw [hrec, opExpect_eq_of_eq (plusState n) hT K_fin]

private lemma opExpect_plusState {n : ℕ} (S : Finset (Fin n))
    (K : ({v : Fin n // v ∈ S} → Bool) → ({v : Fin n // v ∈ S} → Bool) → ℂ) :
    opExpect (plusState n) S K =
      (((2 : ℝ) ^ S.card)⁻¹ : ℂ) * ∑ a, ∑ b, K a b := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hnorm : star ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ)) *
      ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ)) = (((2 : ℝ) ^ n)⁻¹ : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, inv_pow,
      Real.sq_sqrt hpos.le]
    push_cast; rfl
  simp only [opExpect, opOfKernel_apply, plusState_apply]
  have h1 :
      ∑ z : SpinString n,
        star ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ)) *
          ∑ w : {v : Fin n // v ∈ S} → Bool,
            K (restrictSpin S z) w * ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ)) =
      (((2 : ℝ) ^ n)⁻¹ : ℂ) *
        ∑ z : SpinString n, ∑ w : {v : Fin n // v ∈ S} → Bool, K (restrictSpin S z) w := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    calc star ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ)) *
            (K (restrictSpin S z) w * ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ)))
        = (star ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ)) *
            ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ))) * K (restrictSpin S z) w := by ring
      _ = (((2 : ℝ) ^ n)⁻¹ : ℂ) * K (restrictSpin S z) w := by rw [hnorm]
  rw [h1]
  let eSplit : SpinString n ≃
      ({v : Fin n // v ∈ S} → Bool) × ({v : Fin n // v ∉ S} → Bool) :=
    { toFun := fun z ↦ (restrictSpin S z, fun u ↦ z u.1)
      invFun := fun p v ↦ if hv : v ∈ S then p.1 ⟨v, hv⟩ else p.2 ⟨v, hv⟩
      left_inv := fun z ↦ by ext v; by_cases hv : v ∈ S <;> simp [restrictSpin_apply, hv]
      right_inv := fun ⟨a, b⟩ ↦ by
        ext ⟨v, hv⟩
        · simp [restrictSpin_apply, hv]
        · simp [hv] }
  have hsum_split :
      ∑ z : SpinString n, ∑ w : {v : Fin n // v ∈ S} → Bool, K (restrictSpin S z) w =
        (Fintype.card ({v : Fin n // v ∉ S} → Bool) : ℂ) * ∑ a, ∑ b, K a b := by
    have heq :
        ∑ z : SpinString n, ∑ w : {v : Fin n // v ∈ S} → Bool, K (restrictSpin S z) w =
          ∑ p : ({v : Fin n // v ∈ S} → Bool) × ({v : Fin n // v ∉ S} → Bool),
            ∑ w, K p.1 w :=
      Fintype.sum_equiv eSplit _ _ (fun _ ↦ rfl)
    rw [heq, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  rw [hsum_split, ← mul_assoc]
  congr 1
  have hcard_compl : Fintype.card ({v : Fin n // v ∉ S} → Bool) = 2 ^ (n - S.card) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_coe]
  rw [hcard_compl]
  have hle : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
  have hpow : (2 : ℂ) ^ n = (2 : ℂ) ^ (n - S.card) * (2 : ℂ) ^ S.card := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have h2S : (2 : ℂ) ^ S.card ≠ 0 := pow_ne_zero S.card (by norm_num)
  push_cast
  field_simp
  exact hpow.symm

private def projKernel {n : ℕ} (L : Finset (Fin n)) (x : {v : Fin n // v ∈ L} → Bool) :
    ({v : Fin n // v ∈ L} → Bool) → ({v : Fin n // v ∈ L} → Bool) → ℂ :=
  by classical exact fun a b ↦ if a = x ∧ b = x then 1 else 0

private lemma opExpect_projKernel {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1)
    (L : Finset (Fin n)) (x : {v : Fin n // v ∈ L} → Bool) :
    opExpect ψ L (projKernel L x) =
      (((Cslib.Quantum.measure ψ hψ).map (restrictSpin L) x).toReal : ℂ) := by
  classical
  have hlhs : opExpect ψ L (projKernel L x) =
      ∑ z ∈ Finset.univ.filter (fun z : SpinString n ↦ restrictSpin L z = x),
        ((‖ψ.ofLp z‖ ^ 2 : ℝ) : ℂ) := by
    simp only [opExpect, opOfKernel_apply, projKernel]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : restrictSpin L z = x
    · simp only [hz, true_and, ↓reduceIte]
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte, one_mul]
        rw [← hz, overrideOn_restrictSpin, Complex.star_def, Complex.conj_mul']
        push_cast; rfl
      · intro b _ hbx; simp [hbx]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    · simp [hz]
  rw [hlhs]
  have hrhs :
      ((Cslib.Quantum.measure ψ hψ).map (restrictSpin L) x).toReal =
        ∑ z ∈ Finset.univ.filter (fun z : SpinString n ↦ restrictSpin L z = x),
          ‖ψ.ofLp z‖ ^ 2 := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ by
      split_ifs
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top)]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases h : restrictSpin L z = x
    · simp [h, Cslib.Quantum.measure_apply]
    · have h' : x ≠ restrictSpin L z := fun hc ↦ h hc.symm
      simp [h, h']
  rw [hrhs, Complex.ofReal_sum]

private noncomputable def tensorKernel {n : ℕ} {S₁ S₂ : Finset (Fin n)} (hdisj : Disjoint S₁ S₂)
    (K₁ : ({v : Fin n // v ∈ S₁} → Bool) → ({v : Fin n // v ∈ S₁} → Bool) → ℂ)
    (K₂ : ({v : Fin n // v ∈ S₂} → Bool) → ({v : Fin n // v ∈ S₂} → Bool) → ℂ) :
    ({v : Fin n // v ∈ S₁ ∪ S₂} → Bool) → ({v : Fin n // v ∈ S₁ ∪ S₂} → Bool) → ℂ :=
  let _ := hdisj
  fun a b ↦
    K₁ (fun u ↦ a ⟨u.1, Finset.mem_union_left S₂ u.2⟩)
       (fun u ↦ b ⟨u.1, Finset.mem_union_left S₂ u.2⟩) *
    K₂ (fun u ↦ a ⟨u.1, Finset.mem_union_right S₁ u.2⟩)
       (fun u ↦ b ⟨u.1, Finset.mem_union_right S₁ u.2⟩)

private def unionSplitEquiv {n : ℕ} {S₁ S₂ : Finset (Fin n)} (hdisj : Disjoint S₁ S₂) :
    ({v : Fin n // v ∈ S₁ ∪ S₂} → Bool) ≃
      ({v : Fin n // v ∈ S₁} → Bool) × ({v : Fin n // v ∈ S₂} → Bool) where
  toFun a := (fun u ↦ a ⟨u.1, Finset.mem_union_left S₂ u.2⟩,
    fun u ↦ a ⟨u.1, Finset.mem_union_right S₁ u.2⟩)
  invFun p u := by
    classical
    exact if hu : u.1 ∈ S₁ then p.1 ⟨u.1, hu⟩
      else p.2 ⟨u.1, (Finset.mem_union.mp u.2).resolve_left hu⟩
  left_inv a := by
    classical
    ext ⟨v, hv⟩
    by_cases hv₁ : v ∈ S₁ <;> simp [hv₁]
  right_inv p := by
    classical
    ext ⟨v, hv⟩
    · simp [hv]
    · have hv₁ : v ∉ S₁ := Finset.disjoint_right.mp hdisj hv
      simp [hv₁]

private lemma opExpect_plusState_tensorKernel {n : ℕ} {S₁ S₂ : Finset (Fin n)}
    (hdisj : Disjoint S₁ S₂)
    (K₁ : ({v : Fin n // v ∈ S₁} → Bool) → ({v : Fin n // v ∈ S₁} → Bool) → ℂ)
    (K₂ : ({v : Fin n // v ∈ S₂} → Bool) → ({v : Fin n // v ∈ S₂} → Bool) → ℂ) :
    opExpect (plusState n) (S₁ ∪ S₂) (tensorKernel hdisj K₁ K₂) =
      opExpect (plusState n) S₁ K₁ * opExpect (plusState n) S₂ K₂ := by
  rw [opExpect_plusState, opExpect_plusState, opExpect_plusState]
  let eU := unionSplitEquiv hdisj
  have hsum :
      ∑ a : {v : Fin n // v ∈ S₁ ∪ S₂} → Bool,
        ∑ b : {v : Fin n // v ∈ S₁ ∪ S₂} → Bool, tensorKernel hdisj K₁ K₂ a b =
      (∑ a₁, ∑ b₁, K₁ a₁ b₁) * (∑ a₂, ∑ b₂, K₂ a₂ b₂) := by
    have heq :
        ∑ a : {v : Fin n // v ∈ S₁ ∪ S₂} → Bool,
          ∑ b : {v : Fin n // v ∈ S₁ ∪ S₂} → Bool, tensorKernel hdisj K₁ K₂ a b =
        ∑ pa : ({v : Fin n // v ∈ S₁} → Bool) × ({v : Fin n // v ∈ S₂} → Bool),
          ∑ pb : ({v : Fin n // v ∈ S₁} → Bool) × ({v : Fin n // v ∈ S₂} → Bool),
            K₁ pa.1 pb.1 * K₂ pa.2 pb.2 :=
      Fintype.sum_equiv eU _ _ (fun a ↦ Fintype.sum_equiv eU _ _ (fun _ ↦ rfl))
    rw [heq]
    simp only [Fintype.sum_prod_type]
    calc ∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, K₁ a₁ b₁ * K₂ a₂ b₂
        = ∑ a₁, ∑ b₁, ∑ a₂, ∑ b₂, K₁ a₁ b₁ * K₂ a₂ b₂ :=
          Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_comm
      _ = ∑ a₁, ∑ b₁, K₁ a₁ b₁ * ∑ a₂, ∑ b₂, K₂ a₂ b₂ := by
          refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
          simp only [Finset.mul_sum]
      _ = (∑ a₁, ∑ b₁, K₁ a₁ b₁) * (∑ a₂, ∑ b₂, K₂ a₂ b₂) := by
          simp only [Finset.sum_mul]
  rw [hsum, Finset.card_union_of_disjoint hdisj, pow_add, mul_inv]
  push_cast
  ring

private lemma opOfKernel_tensorKernel {n : ℕ} {S₁ S₂ : Finset (Fin n)} (hdisj : Disjoint S₁ S₂)
    (K₁ : ({v : Fin n // v ∈ S₁} → Bool) → ({v : Fin n // v ∈ S₁} → Bool) → ℂ)
    (K₂ : ({v : Fin n // v ∈ S₂} → Bool) → ({v : Fin n // v ∈ S₂} → Bool) → ℂ)
    (ψ : Qubits n) :
    opOfKernel (S₁ ∪ S₂) (tensorKernel hdisj K₁ K₂) ψ =
      opOfKernel S₁ K₁ (opOfKernel S₂ K₂ ψ) := by
  let eU := unionSplitEquiv hdisj
  ext z
  simp only [opOfKernel_apply, tensorKernel]
  rw [Fintype.sum_equiv eU _ (fun p ↦
      K₁ (restrictSpin S₁ z) p.1 * K₂ (restrictSpin S₂ z) p.2 *
        ψ.ofLp (overrideOn S₂ (overrideOn S₁ z p.1) p.2)) (fun w ↦ by
      congr 1
      apply congrArg ψ.ofLp
      ext v
      classical
      by_cases hv₁ : v ∈ S₁
      · have hv₂ : v ∉ S₂ := Finset.disjoint_left.mp hdisj hv₁
        simp [overrideOn, eU, unionSplitEquiv, hv₁, hv₂, Finset.mem_union_left S₂ hv₁]
      · by_cases hv₂ : v ∈ S₂
        · simp [overrideOn, eU, unionSplitEquiv, hv₂, Finset.mem_union_right S₁ hv₂]
        · have hvU : v ∉ S₁ ∪ S₂ := by simp [hv₁, hv₂]
          simp [overrideOn, hv₁, hv₂, hvU])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w₂ _ ↦ ?_
  have hres : restrictSpin S₂ (overrideOn S₁ z w₁) = restrictSpin S₂ z := by
    ext ⟨v, hv₂⟩
    have hv₁ : v ∉ S₁ := Finset.disjoint_right.mp hdisj hv₂
    simp [restrictSpin_apply, overrideOn, hv₁]
  rw [hres, mul_assoc]

private lemma opExpect_mixerList_tensor {n : ℕ} (l : List (Fin n)) (β : ℝ)
    {S₁ S₂ : Finset (Fin n)} (h0 : Disjoint S₁ S₂)
    (A₁ : ({v : Fin n // v ∈ S₁} → Bool) → ({v : Fin n // v ∈ S₁} → Bool) → ℂ)
    (A₂ : ({v : Fin n // v ∈ S₂} → Bool) → ({v : Fin n // v ∈ S₂} → Bool) → ℂ)
    (φ : Qubits n) :
    opExpect (mixerList l β φ) (S₁ ∪ S₂) (tensorKernel h0 A₁ A₂) =
      opExpect φ (S₁ ∪ S₂)
        (tensorKernel h0 (conjMixerListKernel S₁ β l A₁) (conjMixerListKernel S₂ β l A₂)) := by
  induction l generalizing A₁ A₂ with
  | nil => simp only [mixerList_nil, conjMixerListKernel]
  | cons j js ihl =>
    simp only [mixerList_cons, conjMixerListKernel]
    have hstep :
        opExpect (singleQubitMixer j β (mixerList js β φ)) (S₁ ∪ S₂) (tensorKernel h0 A₁ A₂) =
          opExpect (mixerList js β φ) (S₁ ∪ S₂) (tensorKernel h0
            (by classical exact if hj : j ∈ S₁ then conjMixerKernel S₁ hj β A₁ else A₁)
            (by classical exact if hj : j ∈ S₂ then conjMixerKernel S₂ hj β A₂ else A₂)) := by
      rw [opExpect, singleQubitMixer_adjoint_sum, opOfKernel_tensorKernel, opExpect,
        opOfKernel_tensorKernel]
      classical
      by_cases hj₁ : j ∈ S₁
      · have hj₂ : j ∉ S₂ := Finset.disjoint_left.mp h0 hj₁
        simp only [hj₁, hj₂, ↓reduceDIte]
        rw [singleQubitMixer_comm_opOfKernel_notMem hj₂, conj_singleQubitMixer_mem hj₁]
      · by_cases hj₂ : j ∈ S₂
        · simp only [hj₁, hj₂, ↓reduceDIte]
          rw [← singleQubitMixer_comm_opOfKernel_notMem hj₁, conj_singleQubitMixer_mem hj₂]
        · simp only [hj₁, hj₂, ↓reduceDIte]
          rw [singleQubitMixer_comm_opOfKernel_notMem hj₂, conj_singleQubitMixer_notMem hj₁]
    exact hstep.trans (ihl _ _)

private lemma opExpect_qaoa_disjoint_factor {n q p : ℕ} (G : SignedHypergraph n q)
    (γ β : Fin p → ℝ) {S₁ S₂ : Finset (Fin n)}
    (hdisj : Disjoint (expandSteps G.graph p S₁) (expandSteps G.graph p S₂))
    (K₁ : ({v : Fin n // v ∈ S₁} → Bool) → ({v : Fin n // v ∈ S₁} → Bool) → ℂ)
    (K₂ : ({v : Fin n // v ∈ S₂} → Bool) → ({v : Fin n // v ∈ S₂} → Bool) → ℂ) :
    have h0 : Disjoint S₁ S₂ :=
      hdisj.mono (subset_expandSteps G.graph p S₁) (subset_expandSteps G.graph p S₂)
    opExpect (qaoaState (maxQXorsatCost G.graph G.weights) γ β) (S₁ ∪ S₂)
      (tensorKernel h0 K₁ K₂) =
    opExpect (qaoaState (maxQXorsatCost G.graph G.weights) γ β) S₁ K₁ *
      opExpect (qaoaState (maxQXorsatCost G.graph G.weights) γ β) S₂ K₂ := by
  induction p generalizing S₁ S₂ with
  | zero =>
    intro h0
    rw [qaoaState_zero]
    exact opExpect_plusState_tensorKernel h0 K₁ K₂
  | succ p ih =>
    intro h0
    classical
    have hdisj1 : Disjoint (expandOne G.graph S₁) (expandOne G.graph S₂) :=
      hdisj.mono
        (expandSteps_shift G.graph p S₁ ▸ subset_expandSteps G.graph p (expandOne G.graph S₁))
        (expandSteps_shift G.graph p S₂ ▸ subset_expandSteps G.graph p (expandOne G.graph S₂))
    let K₁_mix := conjMixerListKernel S₁ (β (Fin.last p)) (List.finRange n) K₁
    let K₂_mix := conjMixerListKernel S₂ (β (Fin.last p)) (List.finRange n) K₂
    set ψ_prev := qaoaState (maxQXorsatCost G.graph G.weights)
      (fun i ↦ γ i.castSucc) (fun i ↦ β i.castSucc)
    have hid : ∀ e, ¬Disjoint e S₁ → (e ∈ G.graph.edges ↔ e ∈ G.graph.edges) ∧
        (e ∈ G.graph.edges → G.weights e = G.weights e) := fun _ _ ↦ ⟨Iff.rfl, fun _ ↦ rfl⟩
    rw [qaoaState_succ, mixerUnitary_eq_mixerList,
      opExpect_mixerList_tensor (List.finRange n) (β (Fin.last p)) h0 K₁ K₂,
      opExpect_mixerList_eq (List.finRange n) (β (Fin.last p)) S₁ K₁,
      opExpect_mixerList_eq (List.finRange n) (β (Fin.last p)) S₂ K₂,
      opExpect_phaseSeparator_maxQXorsat G G (S₁ ∪ S₂) (γ (Fin.last p))
        (fun _ _ ↦ ⟨Iff.rfl, fun _ ↦ rfl⟩),
      opExpect_phaseSeparator_maxQXorsat G G S₁ (γ (Fin.last p)) hid,
      opExpect_phaseSeparator_maxQXorsat G G S₂ (γ (Fin.last p))
        (fun _ _ ↦ ⟨Iff.rfl, fun _ ↦ rfl⟩)]
    set T₁ := expandOne G.graph S₁
    set T₂ := expandOne G.graph S₂
    set E₁ := G.graph.edges.filter (fun e ↦ ¬Disjoint e S₁)
    set E₂ := G.graph.edges.filter (fun e ↦ ¬Disjoint e S₂)
    have hE_disj : Disjoint E₁ E₂ := by
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      have heG := (Finset.mem_filter.mp he₁).1
      have hnd₁ := (Finset.mem_filter.mp he₁).2
      have hnd₂ := (Finset.mem_filter.mp he₂).2
      obtain ⟨v, hve, _⟩ := Finset.not_disjoint_iff.mp hnd₁
      exact Finset.disjoint_left.mp hdisj1
        (edge_subset_expandOne G.graph S₁ heG hnd₁ hve)
        (edge_subset_expandOne G.graph S₂ heG hnd₂ hve)
    have hexp_union : expandOne G.graph (S₁ ∪ S₂) = T₁ ∪ T₂ := by
      ext v
      simp only [T₁, T₂, expandOne, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
        id_eq, Finset.disjoint_union_right, not_and_or]
      constructor
      · rintro ((h | h) | ⟨a, ⟨ha, h1 | h2⟩, hva⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Or.inr ⟨a, ⟨ha, h1⟩, hva⟩)
        · exact Or.inr (Or.inr ⟨a, ⟨ha, h2⟩, hva⟩)
      · rintro ((h | ⟨a, ⟨ha, h1⟩, hva⟩) | (h | ⟨a, ⟨ha, h2⟩, hva⟩))
        · exact Or.inl (Or.inl h)
        · exact Or.inr ⟨a, ⟨ha, Or.inl h1⟩, hva⟩
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨a, ⟨ha, Or.inr h2⟩, hva⟩
    have hE_union : G.graph.edges.filter (fun e ↦ ¬Disjoint e (S₁ ∪ S₂)) = E₁ ∪ E₂ := by
      ext e
      simp only [E₁, E₂, Finset.mem_union, Finset.mem_filter, Finset.disjoint_union_right,
        not_and_or]
      tauto
    have hsubU : S₁ ∪ S₂ ⊆ T₁ ∪ T₂ :=
      Finset.union_subset_union (subset_expandOne G.graph S₁) (subset_expandOne G.graph S₂)
    have hker_eq :
        opExpect ψ_prev (expandOne G.graph (S₁ ∪ S₂))
          (phaseConjKernel G (γ (Fin.last p)) (S₁ ∪ S₂) (tensorKernel h0 K₁_mix K₂_mix)) =
        opExpect ψ_prev (T₁ ∪ T₂)
          (tensorKernel hdisj1
            (phaseConjKernel G (γ (Fin.last p)) S₁ K₁_mix)
            (phaseConjKernel G (γ (Fin.last p)) S₂ K₂_mix)) := by
      have htr :
          opExpect ψ_prev (expandOne G.graph (S₁ ∪ S₂))
            (phaseConjKernel G (γ (Fin.last p)) (S₁ ∪ S₂) (tensorKernel h0 K₁_mix K₂_mix)) =
          opExpect ψ_prev (T₁ ∪ T₂) (fun a b ↦
            liftKernel hsubU (tensorKernel h0 K₁_mix K₂_mix) a b *
              phaseFactor G (γ (Fin.last p)) (T₁ ∪ T₂) (E₁ ∪ E₂) a b) := by
        rw [opExpect_eq_of_eq ψ_prev hexp_union]
        congr 1
        have hstep : ∀ (U : Finset (Fin n)) (hU : U = T₁ ∪ T₂) (EU : Finset (Finset (Fin n)))
            (hEU : EU = E₁ ∪ E₂) (hsub : S₁ ∪ S₂ ⊆ U),
            (hU ▸ (fun a b ↦ liftKernel hsub (tensorKernel h0 K₁_mix K₂_mix) a b *
              phaseFactor G (γ (Fin.last p)) U EU a b)) =
            (fun a b ↦ liftKernel hsubU (tensorKernel h0 K₁_mix K₂_mix) a b *
              phaseFactor G (γ (Fin.last p)) (T₁ ∪ T₂) (E₁ ∪ E₂) a b) := by
          intro U hU EU hEU hsub; subst hU; subst hEU; rfl
        exact hstep (expandOne G.graph (S₁ ∪ S₂)) hexp_union
          (G.graph.edges.filter (fun e ↦ ¬Disjoint e (S₁ ∪ S₂))) hE_union
          (subset_expandOne G.graph (S₁ ∪ S₂))
      rw [htr]
      congr 1
      ext a b
      simp only [tensorKernel, phaseConjKernel, liftKernel, phaseFactor]
      have hcond_iff :
          (∀ u : {v : Fin n // v ∈ T₁ ∪ T₂}, u.1 ∉ S₁ ∪ S₂ → a u = b u) ↔
            (∀ u : {v : Fin n // v ∈ T₁}, u.1 ∉ S₁ →
              a ⟨u.1, Finset.mem_union_left T₂ u.2⟩ = b ⟨u.1, Finset.mem_union_left T₂ u.2⟩) ∧
            (∀ u : {v : Fin n // v ∈ T₂}, u.1 ∉ S₂ →
              a ⟨u.1, Finset.mem_union_right T₁ u.2⟩ = b ⟨u.1, Finset.mem_union_right T₁ u.2⟩) := by
        constructor
        · intro h
          refine ⟨fun u hu₁ ↦ h ⟨u.1, Finset.mem_union_left T₂ u.2⟩ ?_,
            fun u hu₂ ↦ h ⟨u.1, Finset.mem_union_right T₁ u.2⟩ ?_⟩
          · simp only [Finset.mem_union, not_or]
            exact ⟨hu₁, fun h2 ↦ Finset.disjoint_left.mp hdisj1 u.2
              (subset_expandOne G.graph S₂ h2)⟩
          · simp only [Finset.mem_union, not_or]
            exact ⟨fun h1 ↦ Finset.disjoint_right.mp hdisj1 u.2
              (subset_expandOne G.graph S₁ h1), hu₂⟩
        · rintro ⟨h₁, h₂⟩ ⟨v, hv⟩ hvS
          simp only [Finset.mem_union, not_or] at hvS
          rcases Finset.mem_union.mp hv with hv₁ | hv₂
          · exact h₁ ⟨v, hv₁⟩ hvS.1
          · exact h₂ ⟨v, hv₂⟩ hvS.2
      rw [Finset.prod_union hE_disj]
      have hpf1 :
          ∏ e ∈ E₁,
            Complex.exp (Complex.I * ((γ (Fin.last p) * ((1 + spinSign (G.weights e) *
              ∏ v ∈ e, spinSign (if hv : v ∈ T₁ ∪ T₂ then a ⟨v, hv⟩ else false)) / 2) : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((γ (Fin.last p) * ((1 + spinSign (G.weights e) *
              ∏ v ∈ e, spinSign (if hv : v ∈ T₁ ∪ T₂ then b ⟨v, hv⟩ else false)) / 2) : ℝ) : ℂ)) =
          ∏ e ∈ E₁,
            Complex.exp (Complex.I * ((γ (Fin.last p) * ((1 + spinSign (G.weights e) *
              ∏ v ∈ e, spinSign (if hv : v ∈ T₁ then a ⟨v, Finset.mem_union_left T₂ hv⟩ else false))
                / 2) : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((γ (Fin.last p) * ((1 + spinSign (G.weights e) *
              ∏ v ∈ e, spinSign (if hv : v ∈ T₁ then b ⟨v, Finset.mem_union_left T₂ hv⟩ else false))
                / 2) : ℝ) : ℂ)) := by
        refine Finset.prod_congr rfl fun e he ↦ ?_
        have heT₁ : e ⊆ T₁ := edge_subset_expandOne G.graph S₁
          (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
        have hpa : ∏ v ∈ e, spinSign (if hv : v ∈ T₁ ∪ T₂ then a ⟨v, hv⟩ else false) =
            ∏ v ∈ e, spinSign (if hv : v ∈ T₁ then a ⟨v, Finset.mem_union_left T₂ hv⟩ else false) :=
          Finset.prod_congr rfl fun v hv ↦ by simp [heT₁ hv, Finset.mem_union_left T₂ (heT₁ hv)]
        have hpb : ∏ v ∈ e, spinSign (if hv : v ∈ T₁ ∪ T₂ then b ⟨v, hv⟩ else false) =
            ∏ v ∈ e, spinSign (if hv : v ∈ T₁ then b ⟨v, Finset.mem_union_left T₂ hv⟩ else false) :=
          Finset.prod_congr rfl fun v hv ↦ by simp [heT₁ hv, Finset.mem_union_left T₂ (heT₁ hv)]
        rw [hpa, hpb]
      have hpf2 :
          ∏ e ∈ E₂,
            Complex.exp (Complex.I * ((γ (Fin.last p) * ((1 + spinSign (G.weights e) *
              ∏ v ∈ e, spinSign (if hv : v ∈ T₁ ∪ T₂ then a ⟨v, hv⟩ else false)) / 2) : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((γ (Fin.last p) * ((1 + spinSign (G.weights e) *
              ∏ v ∈ e, spinSign (if hv : v ∈ T₁ ∪ T₂ then b ⟨v, hv⟩ else false)) / 2) : ℝ) : ℂ)) =
          ∏ e ∈ E₂,
            Complex.exp (Complex.I * ((γ (Fin.last p) * ((1 + spinSign (G.weights e) *
              ∏ v ∈ e, spinSign (if hv : v ∈ T₂ then a ⟨v, Finset.mem_union_right T₁ hv⟩
                else false)) / 2) : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((γ (Fin.last p) * ((1 + spinSign (G.weights e) *
              ∏ v ∈ e, spinSign (if hv : v ∈ T₂ then b ⟨v, Finset.mem_union_right T₁ hv⟩
                else false)) / 2) : ℝ) : ℂ)) := by
        refine Finset.prod_congr rfl fun e he ↦ ?_
        have heT₂ : e ⊆ T₂ := edge_subset_expandOne G.graph S₂
          (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
        have hpa : ∏ v ∈ e, spinSign (if hv : v ∈ T₁ ∪ T₂ then a ⟨v, hv⟩ else false) =
            ∏ v ∈ e, spinSign (if hv : v ∈ T₂ then a ⟨v, Finset.mem_union_right T₁ hv⟩
              else false) :=
          Finset.prod_congr rfl fun v hv ↦ by simp [heT₂ hv, Finset.mem_union_right T₁ (heT₂ hv)]
        have hpb : ∏ v ∈ e, spinSign (if hv : v ∈ T₁ ∪ T₂ then b ⟨v, hv⟩ else false) =
            ∏ v ∈ e, spinSign (if hv : v ∈ T₂ then b ⟨v, Finset.mem_union_right T₁ hv⟩
              else false) :=
          Finset.prod_congr rfl fun v hv ↦ by simp [heT₂ hv, Finset.mem_union_right T₁ (heT₂ hv)]
        rw [hpa, hpb]
      rw [hpf1, hpf2]
      let P12 : Prop := ∀ u : {v : Fin n // v ∈ T₁ ∪ T₂}, u.1 ∉ S₁ ∪ S₂ → a u = b u
      let P1 : Prop := ∀ u : {v : Fin n // v ∈ T₁}, u.1 ∉ S₁ →
        a ⟨u.1, Finset.mem_union_left T₂ u.2⟩ = b ⟨u.1, Finset.mem_union_left T₂ u.2⟩
      let P2 : Prop := ∀ u : {v : Fin n // v ∈ T₂}, u.1 ∉ S₂ →
        a ⟨u.1, Finset.mem_union_right T₁ u.2⟩ = b ⟨u.1, Finset.mem_union_right T₁ u.2⟩
      have hc : P12 ↔ P1 ∧ P2 := hcond_iff
      by_cases h1 : P1 <;> by_cases h2 : P2
      · have h12 : P12 := hc.mpr ⟨h1, h2⟩
        change (if P12 then _ else 0) * _ =
          ((if P1 then _ else 0) * _) * ((if P2 then _ else 0) * _)
        simp only [h1, h2, h12, ↓reduceIte]
        ring
      · have hn12 : ¬P12 := fun h ↦ h2 (hc.mp h).2
        change (if P12 then _ else 0) * _ =
          ((if P1 then _ else 0) * _) * ((if P2 then _ else 0) * _)
        simp only [h2, hn12, ↓reduceIte, zero_mul, mul_zero]
      · have hn12 : ¬P12 := fun h ↦ h1 (hc.mp h).1
        change (if P12 then _ else 0) * _ =
          ((if P1 then _ else 0) * _) * ((if P2 then _ else 0) * _)
        simp only [h1, hn12, ↓reduceIte, zero_mul]
      · have hn12 : ¬P12 := fun h ↦ h1 (hc.mp h).1
        change (if P12 then _ else 0) * _ =
          ((if P1 then _ else 0) * _) * ((if P2 then _ else 0) * _)
        simp only [h1, hn12, ↓reduceIte, zero_mul]
    rw [hker_eq]
    have hdisj_rec : Disjoint (expandSteps G.graph p T₁) (expandSteps G.graph p T₂) := by
      rw [expandSteps_shift G.graph p S₁, expandSteps_shift G.graph p S₂]
      exact hdisj
    exact ih (fun i ↦ γ i.castSucc) (fun i ↦ β i.castSucc) hdisj_rec _ _

/-- **QAOA is a `p`-local algorithm** (`main.tex:231`): depth-`p` QAOA for Max-`q`-XORSAT
satisfies both conditions of Definition 2.4 (`IsPLocal p`). -/
theorem qaoaMaxQXorsatAlg_isPLocal {n q p : ℕ} (γ β : Fin p → ℝ) :
    IsPLocal p (qaoaMaxQXorsatAlg (n := n) (q := q) γ β) where
  local_dist_det := by
    intro G L
    ext x
    classical
    have htoReal :
        ((qaoaMaxQXorsatAlg γ β G).map (restrictSpin L) x).toReal =
        ((qaoaMaxQXorsatAlg γ β (G.ballSubgraph L p)).map (restrictSpin L) x).toReal := by
      have hC :
          (((qaoaMaxQXorsatAlg γ β G).map (restrictSpin L) x).toReal : ℂ) =
          (((qaoaMaxQXorsatAlg γ β (G.ballSubgraph L p)).map (restrictSpin L) x).toReal : ℂ) := by
        rw [qaoaMaxQXorsatAlg_eq, qaoaPMF_eq_measure, ← opExpect_projKernel, qaoaMaxQXorsatAlg_eq,
          qaoaPMF_eq_measure, ← opExpect_projKernel]
        obtain ⟨K', hK'⟩ := exists_kernel_qaoa_pullback G γ β L (projKernel L x)
        have hG1 := hK' G (fun _ _ _ _ ↦ ⟨Iff.rfl, fun _ ↦ rfl⟩)
        let G' := G.ballSubgraph L p
        have hG2 := hK' G' (fun k hk e hnd ↦ by
          have hsub := expandSteps_subset_ballVerts G.graph L k
          have hmem_iff : e ∈ G'.graph.edges ↔ e ∈ G.graph.edges := by
            constructor
            · intro he'
              obtain ⟨v, _, hv⟩ := (G.mem_ballSubgraph_edges_iff L p e).mp he'
              exact ((mem_pBallInducedEdges_iff G.graph v p e).mp hv).1
            · intro heG
              obtain ⟨u, hue, huS⟩ := Finset.not_disjoint_iff.mp hnd
              obtain ⟨v, hvL, huv⟩ := Finset.mem_biUnion.mp (hsub huS)
              rw [mem_pBallVerts_iff] at huv
              have hlt : hypergraphDist G.graph v u < (p : ℕ∞) :=
                lt_of_le_of_lt huv (Nat.cast_lt.mpr hk)
              exact (G.mem_ballSubgraph_edges_iff L p e).mpr
                ⟨v, hvL, mem_pBallInducedEdges_of_dist_lt G.graph v p heG hue hlt⟩
          exact ⟨hmem_iff, fun heG ↦ G.ballSubgraph_weights_of_mem L p (hmem_iff.mpr heG)⟩)
        rw [hG1, ← hG2]
      exact_mod_cast hC
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp htoReal
  local_indep := by
    intro G v b y
    classical
    let S₁ : Finset (Fin n) := {v}
    let S₂ : Finset (Fin n) :=
      Finset.univ.filter (fun u : Fin n ↦ u ∉ pBallVerts G.graph v (2 * p))
    have hdisj : Disjoint (expandSteps G.graph p S₁) (expandSteps G.graph p S₂) := by
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      obtain ⟨v₁, hv₁, hdv₁⟩ :=
        Finset.mem_biUnion.mp (expandSteps_subset_ballVerts G.graph S₁ p hw₁)
      obtain ⟨v₂, hv₂, hdv₂⟩ :=
        Finset.mem_biUnion.mp (expandSteps_subset_ballVerts G.graph S₂ p hw₂)
      have hv₁eq : v₁ = v := Finset.mem_singleton.mp hv₁
      subst hv₁eq
      have hv₂not := (Finset.mem_filter.mp hv₂).2
      rw [mem_pBallVerts_iff] at hdv₁ hdv₂ hv₂not
      apply hv₂not
      have htri := hypergraphDist_triangle G.graph v₁ w v₂
      rw [hypergraphDist_comm G.graph w v₂] at htri
      have h2p : ((2 * p : ℕ) : ℕ∞) = (p : ℕ∞) + (p : ℕ∞) := by rw [two_mul, Nat.cast_add]
      rw [h2p]
      exact htri.trans (add_le_add hdv₁ hdv₂)
    let x₁ : {u : Fin n // u ∈ S₁} → Bool := fun _ ↦ b
    let x₂ : {u : Fin n // u ∈ S₂} → Bool := fun u ↦ y ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
    have hfac := opExpect_qaoa_disjoint_factor G γ β hdisj (projKernel S₁ x₁) (projKernel S₂ x₂)
    have h0 : Disjoint S₁ S₂ :=
      hdisj.mono (subset_expandSteps G.graph p S₁) (subset_expandSteps G.graph p S₂)
    have htoReal :
        ((qaoaMaxQXorsatAlg γ β G).map
          (fun z ↦ (z v, fun u : {u : Fin n // u ∉ pBallVerts G.graph v (2 * p)} ↦ z u.1))
          (b, y)).toReal =
        ((qaoaMaxQXorsatAlg γ β G).map (fun z ↦ z v) b).toReal *
          ((qaoaMaxQXorsatAlg γ β G).map
            (fun z (u : {u : Fin n // u ∉ pBallVerts G.graph v (2 * p)}) ↦ z u.1) y).toReal := by
      have hC :
          (((qaoaMaxQXorsatAlg γ β G).map
            (fun z ↦ (z v, fun u : {u : Fin n // u ∉ pBallVerts G.graph v (2 * p)} ↦ z u.1))
            (b, y)).toReal : ℂ) =
          (((qaoaMaxQXorsatAlg γ β G).map (fun z ↦ z v) b).toReal : ℂ) *
            (((qaoaMaxQXorsatAlg γ β G).map
              (fun z (u : {u : Fin n // u ∉ pBallVerts G.graph v (2 * p)}) ↦ z u.1) y).toReal
              : ℂ) := by
        let ψ := qaoaState (maxQXorsatCost G.graph G.weights) γ β
        have hψ : ‖ψ‖ = 1 := norm_qaoaState _ γ β
        have heq1 :
            (((qaoaMaxQXorsatAlg γ β G).map (fun z ↦ z v) b).toReal : ℂ) =
              opExpect ψ S₁ (projKernel S₁ x₁) := by
          rw [opExpect_projKernel ψ hψ S₁ x₁]
          congr 2
          rw [qaoaMaxQXorsatAlg_eq, qaoaPMF_eq_measure, PMF.map_apply, PMF.map_apply]
          refine tsum_congr fun z ↦ ?_
          have hiff : b = z v ↔ x₁ = restrictSpin S₁ z := by
            constructor
            · intro h; ext ⟨u, hu⟩
              have huv : u = v := Finset.mem_singleton.mp hu
              subst huv; exact h
            · intro h; exact congrFun h ⟨v, Finset.mem_singleton_self v⟩
          by_cases h : b = z v
          · simp [h, hiff.mp h, ψ]
          · have h' : ¬(x₁ = restrictSpin S₁ z) := fun hc ↦ h (hiff.mpr hc)
            simp [h, h']
        have heq2 :
            (((qaoaMaxQXorsatAlg γ β G).map
              (fun z (u : {u : Fin n // u ∉ pBallVerts G.graph v (2 * p)}) ↦ z u.1) y).toReal
              : ℂ) = opExpect ψ S₂ (projKernel S₂ x₂) := by
          rw [opExpect_projKernel ψ hψ S₂ x₂]
          congr 2
          rw [qaoaMaxQXorsatAlg_eq, qaoaPMF_eq_measure, PMF.map_apply, PMF.map_apply]
          refine tsum_congr fun z ↦ ?_
          have hiff : (y = fun u ↦ z u.1) ↔ x₂ = restrictSpin S₂ z := by
            constructor
            · intro h; ext ⟨u, hu⟩; exact congrFun h ⟨u, (Finset.mem_filter.mp hu).2⟩
            · intro h; ext ⟨u, hu⟩
              exact congrFun h ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
          by_cases h : y = fun u ↦ z u.1
          · simp [h, hiff.mp h, ψ]
          · have h' : ¬(x₂ = restrictSpin S₂ z) := fun hc ↦ h (hiff.mpr hc)
            simp [h, h']
        let x12 : {u : Fin n // u ∈ S₁ ∪ S₂} → Bool := (unionSplitEquiv h0).symm (x₁, x₂)
        have hker12 : tensorKernel h0 (projKernel S₁ x₁) (projKernel S₂ x₂) =
            projKernel (S₁ ∪ S₂) x12 := by
          ext a b'
          simp only [tensorKernel, projKernel]
          have hiff :
              ((unionSplitEquiv h0 a).1 = x₁ ∧ (unionSplitEquiv h0 b').1 = x₁) ∧
              ((unionSplitEquiv h0 a).2 = x₂ ∧ (unionSplitEquiv h0 b').2 = x₂) ↔
              a = x12 ∧ b' = x12 := by
            simp only [x12, Equiv.eq_symm_apply, Prod.ext_iff]
            tauto
          change (if (unionSplitEquiv h0 a).1 = x₁ ∧ (unionSplitEquiv h0 b').1 = x₁ then (1 : ℂ)
              else 0) *
            (if (unionSplitEquiv h0 a).2 = x₂ ∧ (unionSplitEquiv h0 b').2 = x₂ then 1 else 0) =
            if a = x12 ∧ b' = x12 then 1 else 0
          split_ifs <;> first | (simp; done) | (exfalso; grind)
        have heq12 :
            (((qaoaMaxQXorsatAlg γ β G).map
              (fun z ↦ (z v, fun u : {u : Fin n // u ∉ pBallVerts G.graph v (2 * p)} ↦ z u.1))
              (b, y)).toReal : ℂ) =
              opExpect ψ (S₁ ∪ S₂) (tensorKernel h0 (projKernel S₁ x₁) (projKernel S₂ x₂)) := by
          rw [hker12, opExpect_projKernel ψ hψ (S₁ ∪ S₂) x12]
          congr 2
          rw [qaoaMaxQXorsatAlg_eq, qaoaPMF_eq_measure, PMF.map_apply, PMF.map_apply]
          refine tsum_congr fun z ↦ ?_
          have hiff :
              ((b, y) = (z v, fun u : {u : Fin n // u ∉ pBallVerts G.graph v (2 * p)} ↦ z u.1)) ↔
                x12 = restrictSpin (S₁ ∪ S₂) z := by
            rw [show (x12 = restrictSpin (S₁ ∪ S₂) z) ↔
                (x₁, x₂) = unionSplitEquiv h0 (restrictSpin (S₁ ∪ S₂) z) by
              simp [x12, Equiv.symm_apply_eq]]
            simp only [Prod.ext_iff, unionSplitEquiv, Equiv.coe_fn_mk]
            constructor
            · rintro ⟨hb, hy⟩
              refine ⟨?_, ?_⟩
              · ext ⟨u, hu⟩
                have huv : u = v := Finset.mem_singleton.mp hu
                subst huv
                exact hb
              · ext ⟨u, hu⟩
                exact congrFun hy ⟨u, (Finset.mem_filter.mp hu).2⟩
            · rintro ⟨h1, h2⟩
              refine ⟨congrFun h1 ⟨v, Finset.mem_singleton_self v⟩, ?_⟩
              ext ⟨u, hu⟩
              exact congrFun h2 ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
          by_cases h : (b, y) = (z v, fun u ↦ z u.1)
          · simp [h, hiff.mp h, ψ]
          · have h' : ¬(x12 = restrictSpin (S₁ ∪ S₂) z) := fun hc ↦ h (hiff.mpr hc)
            simp [h, h']
        rw [heq12, heq1, heq2]
        exact hfac
      exact_mod_cast hC
    have hneR : (qaoaMaxQXorsatAlg γ β G).map (fun z ↦ z v) b *
        (qaoaMaxQXorsatAlg γ β G).map
          (fun z (u : {u : Fin n // u ∉ pBallVerts G.graph v (2 * p)}) ↦ z u.1) y ≠ ⊤ :=
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
    rw [← ENNReal.toReal_mul] at htoReal
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) hneR).mp htoReal

end Papers.arxiv_2404_06087
