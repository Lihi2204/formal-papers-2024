module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Mui, "Coalescence Probabilities of
   Cycle Products", arXiv:2409.01415, https://arxiv.org/abs/2409.01415. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2409_01415.Defs
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Setoid.Partition

/-!
# Setup and Double-Counting Reduction for Coalescence Probabilities

This module formalizes Section 2 of Holden Mui,
*Coalescence Probabilities of Cycle Products* (`arXiv:2409.01415`):

- `natCard_setoid_quotient_eq_stirlingSecond` and `claim_partitionsum`: connects Stirling numbers
  of the second kind $S(b, t)$ to equivalence relations on `Fin b` with $t$ equivalence classes and
  proves $\sum_{t=1}^b (-1)^{t-1} (t-1)! S(b, t) = \delta_{b,1}$.
- `claim_cycleparity`: parity congruence $c(\sigma \tau) \equiv n \pmod 2$ for $n$-cycles
  $\sigma, \tau$.
- `singleCycleSingleSubsetCount` and `coalescenceProb_eq_single_cycle_sum`: relabeling symmetry
  expressing `coalescenceProb n k` via pairs $(\sigma, A)$ where $\sigma$ is an $n$-cycle and $A$
  is a $k$-subset contained in a single cycle of $\sigma \tau$.
- `lemma_coalescence`: the double-counting and polynomial-evaluation identity expressing
  `coalescenceProb n k` as an alternating sum over $t$-colored $k$-subsets of $r$-colored
  $n$-cycles.

## Main declarations

- `Papers.arxiv_2409_01415.natCard_setoid_quotient_eq_stirlingSecond`: equivalence relations on
  `Fin b` with $t$ classes are counted by `Nat.stirlingSecond b t`.
- `Papers.arxiv_2409_01415.claim_partitionsum`: alternating factorial-Stirling identity.
- `Papers.arxiv_2409_01415.claim_cycleparity`: cycle-count parity of a product of two $n$-cycles.
- `Papers.arxiv_2409_01415.singleCycleSingleSubsetCount`,
  `Papers.arxiv_2409_01415.coalescenceProb_eq_single_cycle_sum`: relabeling symmetry reduction to
  single-cycle $k$-subsets of $\sigma \tau$.
- `Papers.arxiv_2409_01415.lemma_coalescence`: colored-subset double-counting formula for
  coalescence probabilities.

## Source correspondence

- `main.tex`:
  - `\label{claim:partitionsum}`: `natCard_setoid_quotient_eq_stirlingSecond`, `claim_partitionsum`.
  - `\label{claim:cycleparity}`: `claim_cycleparity`.
  - `\label{lemma:coalescence}`: `singleCycleSingleSubsetCount`,
    `coalescenceProb_eq_single_cycle_sum`, `lemma_coalescence`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_01415

open Equiv Equiv.Perm Finset Polynomial

section PartitionSum

private noncomputable def finpartitionOfSetoid {b : ℕ} (r : Setoid (Fin b)) :
    Finpartition (Finset.univ : Finset (Fin b)) := by
  classical
  exact Finpartition.ofSetoid r

private def setoidOfFinpartition {b : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin b))) : Setoid (Fin b) where
  r x y := P.part x = P.part y
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

private lemma mem_part_finpartitionOfSetoid {b : ℕ} (r : Setoid (Fin b)) (a y : Fin b) :
    y ∈ (finpartitionOfSetoid r).part a ↔ r.r a y := by
  classical
  have heq : (finpartitionOfSetoid r).part a = (Finpartition.ofSetoid r).part a := by congr 1
  rw [heq, Finpartition.mem_part_ofSetoid_iff_rel]

private lemma part_finpartitionOfSetoid_setoidOfFinpartition {b : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin b))) (a : Fin b) :
    (finpartitionOfSetoid (setoidOfFinpartition P)).part a = P.part a := by
  ext y
  rw [mem_part_finpartitionOfSetoid]
  exact ⟨fun h ↦ h.symm ▸ P.mem_part (Finset.mem_univ y),
    fun hy ↦ (P.part_eq_of_mem (P.part_mem.2 (Finset.mem_univ a)) hy).symm⟩

private noncomputable def setoidEquivFinpartition (b : ℕ) :
    Setoid (Fin b) ≃ Finpartition (Finset.univ : Finset (Fin b)) where
  toFun := finpartitionOfSetoid
  invFun := setoidOfFinpartition
  left_inv r := by
    ext x y
    change (finpartitionOfSetoid r).part x = (finpartitionOfSetoid r).part y ↔ r.r x y
    refine ⟨fun h ↦ (mem_part_finpartitionOfSetoid r x y).mp
        (h ▸ (finpartitionOfSetoid r).mem_part (Finset.mem_univ y)), fun hxy ↦ ?_⟩
    ext z; rw [mem_part_finpartitionOfSetoid, mem_part_finpartitionOfSetoid]
    exact ⟨fun hxz ↦ r.trans (r.symm hxy) hxz, fun hyz ↦ r.trans hxy hyz⟩
  right_inv P := by
    ext B
    refine ⟨fun hB ↦ ?_, fun hB ↦ ?_⟩
    · obtain ⟨a, ha⟩ := (finpartitionOfSetoid _).nonempty_of_mem_parts hB
      rw [← (finpartitionOfSetoid _).part_eq_of_mem hB ha,
        part_finpartitionOfSetoid_setoidOfFinpartition]
      exact P.part_mem.2 (Finset.mem_univ a)
    · obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts hB
      rw [← P.part_eq_of_mem hB ha, ← part_finpartitionOfSetoid_setoidOfFinpartition]
      exact (finpartitionOfSetoid _).part_mem.2 (Finset.mem_univ a)

private lemma natCard_quotient_eq_card_parts {b : ℕ} (r : Setoid (Fin b)) :
    Nat.card (Quotient r) = (finpartitionOfSetoid r).parts.card := by
  let P := finpartitionOfSetoid r
  have hrel : ∀ x y : Fin b, r x y ↔ P.part x = P.part y := fun x y ↦
    (Setoid.ext_iff.mp ((setoidEquivFinpartition b).left_inv r) x y).symm
  let e : Quotient r ≃ P.parts :=
    Equiv.ofBijective
      (fun q ↦ Quotient.liftOn q
        (fun x ↦ (⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩ : P.parts))
        (fun x y hxy ↦ Subtype.ext ((hrel x y).mp hxy)))
      ⟨fun q₁ q₂ hq ↦ Quotient.inductionOn₂ q₁ q₂ (fun x y hxy ↦
        Quotient.sound ((hrel x y).mpr (Subtype.ext_iff.mp hxy))) hq,
       fun ⟨B, hB⟩ ↦ by
        obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts hB
        exact ⟨Quotient.mk r a, Subtype.ext (P.part_eq_of_mem hB ha)⟩⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The number of equivalence relations on `Fin b` with `t` equivalence classes equals the Stirling
number of the second kind `Nat.stirlingSecond b t`. -/
theorem natCard_setoid_quotient_eq_stirlingSecond (b t : ℕ) :
    Nat.card {r : Setoid (Fin b) // Nat.card (Quotient r) = t} = Nat.stirlingSecond b t := by
  let e : {r : Setoid (Fin b) // Nat.card (Quotient r) = t} ≃
      {P : Finpartition (Finset.univ : Finset (Fin b)) // P.parts.card = t} :=
    Equiv.subtypeEquiv (setoidEquivFinpartition b) fun r ↦ by
      dsimp [setoidEquivFinpartition]; rw [natCard_quotient_eq_card_parts]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finpartition.card_filter_card_parts_eq, Finset.card_univ, Fintype.card_fin]

/-- For any positive integer `b`,
$\sum_{t=1}^{b} (-1)^{t-1} (t-1)!\, S(b, t) = \delta_{b, 1}$. -/
theorem claim_partitionsum {b : ℕ} (hb : 1 ≤ b) :
    ∑ t ∈ Finset.Icc 1 b,
        (-1 : ℤ) ^ (t - 1) * ((t - 1).factorial : ℤ) * (Nat.stirlingSecond b t : ℤ) =
      if b = 1 then 1 else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hb
  have horth := Nat.sum_stirlingSecond_mul_signedStirlingFirst (m + 1) 1
  rw [Finset.sum_range_succ' _ (m + 1), Nat.signedStirlingFirst_zero_succ, mul_zero, add_zero]
    at horth
  have hIcc : Finset.Icc 1 (m + 1) = (Finset.range (m + 1)).image (· + 1) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨ht1, htm⟩ ↦ ⟨t - 1, by omega, by omega⟩, fun ⟨k, hk, hkt⟩ ↦ by omega⟩
  rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h), ← horth]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.signedStirlingFirst_one_right, show k + 1 - 1 = k by omega]; ring

end PartitionSum

section CycleParity

/-- For `1 ≤ n` and any two `n`-cycles `σ, τ : Equiv.Perm (Fin n)`, the cycle count of `σ * τ`
has the same parity as `n`. -/
theorem claim_cycleparity {n : ℕ} (hn : 1 ≤ n) {σ τ : Equiv.Perm (Fin n)}
    (hσ : TauCeti.orbitCount σ = 1) (hτ : TauCeti.orbitCount τ = 1) :
    TauCeti.orbitCount (σ * τ) % 2 = n % 2 := by
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hpos : 0 < TauCeti.orbitCount (σ * τ) := @Equiv.Perm.orbitCount_pos _ _ hne (σ * τ)
  have hs : Equiv.Perm.sign (σ * τ) = 1 := by
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount,
      Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount, Fintype.card_fin, hσ, hτ, ← pow_add,
      ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount, Fintype.card_fin] at hs
  have hs_int : (-1 : ℤ) ^ (n - TauCeti.orbitCount (σ * τ)) = 1 := by
    simpa using congrArg (Units.coeHom ℤ) hs
  obtain ⟨m, hm⟩ := (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℤ) ≠ 1)).mp hs_int
  have hle : TauCeti.orbitCount (σ * τ) ≤ n := by simpa using (σ * τ).orbitCount_le_card
  omega

end CycleParity

section RelabelingSymmetry

/-- The number of pairs `(σ, A)` consisting of an `n`-cycle `σ` and a `k`-element subset `A` of
`Fin n` whose elements all lie in the same cycle of `σ * stdCycle n`. -/
noncomputable def singleCycleSingleSubsetCount (n k : ℕ) : ℕ := by
  classical
  exact ((singleCycles n ×ˢ (Finset.univ : Finset (Fin n)).powersetCard k).filter fun p ↦
    ∀ x ∈ p.2, ∀ y ∈ p.2, (p.1 * stdCycle n).SameCycle x y).card

/-- Definitional expansion of `singleCycleSingleSubsetCount`. -/
theorem singleCycleSingleSubsetCount_def (n k : ℕ) :
    singleCycleSingleSubsetCount n k =
      ((singleCycles n ×ˢ (Finset.univ : Finset (Fin n)).powersetCard k).filter fun p ↦
        ∀ x ∈ p.2, ∀ y ∈ p.2, (p.1 * stdCycle n).SameCycle x y).card := by
  classical
  rfl

private lemma isCycle_and_support_univ_of_orbitCount_eq_one {n : ℕ} (hn : 2 ≤ n)
    {σ : Equiv.Perm (Fin n)} (hσ : TauCeti.orbitCount σ = 1) :
    σ.IsCycle ∧ σ.support = Finset.univ := by
  have hall : ∀ x y : Fin n, σ.SameCycle x y := TauCeti.orbitCount_le_one_iff.mp hσ.le
  have hsupp : σ.support = Finset.univ := by
    ext x; simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]; intro hx
    let y : Fin n := ⟨(x.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hxy : x ≠ y := by
      intro h; have hval : x.1 = (x.1 + 1) % n := congrArg Fin.val h
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt x.2) with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have h1 : x.1 + 1 = n := heq; rw [h1, Nat.mod_self] at hval; omega
    obtain ⟨m, hm⟩ := hall x y
    rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hx m] at hm; exact hxy hm
  refine ⟨⟨⟨0, by omega⟩, ?_, fun y _ ↦ hall _ y⟩, hsupp⟩
  rw [← Equiv.Perm.mem_support, hsupp]; exact Finset.mem_univ _

private lemma exists_conj_eq_stdCycle {n : ℕ} (hn : 1 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ singleCycles n) :
    ∃ g : Equiv.Perm (Fin n), g * σ * g⁻¹ = stdCycle n := by
  rw [mem_singleCycles] at hσ
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact ⟨1, Subsingleton.elim _ _⟩
  · obtain ⟨hcyc_σ, hsupp_σ⟩ := isCycle_and_support_univ_of_orbitCount_eq_one hn2 hσ
    obtain ⟨hcyc_τ, hsupp_τ⟩ :=
      isCycle_and_support_univ_of_orbitCount_eq_one hn2 (orbitCount_stdCycle hn)
    exact isConj_iff.mp (hcyc_σ.isConj hcyc_τ (by rw [hsupp_σ, hsupp_τ]))

private lemma card_conj_eq_stdCycle {n : ℕ} (hn : 1 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ singleCycles n) :
    Fintype.card {g : Equiv.Perm (Fin n) // g * σ * g⁻¹ = stdCycle n} = n := by
  obtain ⟨g₀, hg₀⟩ := exists_conj_eq_stdCycle hn hσ
  have hσ1 : TauCeti.orbitCount σ = 1 := mem_singleCycles.mp hσ
  let x₀ : Fin n := ⟨0, by omega⟩
  have hall : ∀ y : Fin n, σ.SameCycle x₀ y := TauCeti.orbitCount_le_one_iff.mp hσ1.le x₀
  let φ : {g : Equiv.Perm (Fin n) // g * σ * g⁻¹ = stdCycle n} → Fin n :=
    fun g ↦ (g₀⁻¹ * g.1) x₀
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun g₁ g₂ heq ↦ Subtype.ext ?_, fun z ↦ ?_⟩
    · have hcomm : ∀ g : {g : Equiv.Perm (Fin n) // g * σ * g⁻¹ = stdCycle n},
          (g₀⁻¹ * g.1) * σ = σ * (g₀⁻¹ * g.1) := fun g ↦ by
        have hstep : g₀⁻¹ * (g.1 * σ * g.1⁻¹) * g.1 = g₀⁻¹ * (g₀ * σ * g₀⁻¹) * g.1 := by
          congr 2; exact g.2.trans hg₀.symm
        calc g₀⁻¹ * g.1 * σ = g₀⁻¹ * (g.1 * σ * g.1⁻¹) * g.1 := by simp [mul_assoc]
          _ = g₀⁻¹ * (g₀ * σ * g₀⁻¹) * g.1 := hstep
          _ = σ * (g₀⁻¹ * g.1) := by simp [mul_assoc]
      suffices g₀⁻¹ * g₁.1 = g₀⁻¹ * g₂.1 from mul_left_cancel this
      ext y; obtain ⟨m, rfl⟩ := hall y
      have hc₁ := congrArg (fun π : Equiv.Perm (Fin n) ↦ π x₀)
        (Commute.zpow_right (hcomm g₁) m).eq
      have hc₂ := congrArg (fun π : Equiv.Perm (Fin n) ↦ π x₀)
        (Commute.zpow_right (hcomm g₂) m).eq
      have h0 : (g₀⁻¹ * g₁.1) x₀ = (g₀⁻¹ * g₂.1) x₀ := heq
      simp only [Equiv.Perm.mul_apply] at hc₁ hc₂ h0 ⊢
      rw [hc₁, hc₂, h0]
    · obtain ⟨m, hm⟩ := hall z
      refine ⟨⟨g₀ * σ ^ m, ?_⟩, by simpa [φ, mul_assoc] using hm⟩
      have hc := (Commute.self_zpow σ m).eq
      calc g₀ * σ ^ m * σ * (g₀ * σ ^ m)⁻¹
          = g₀ * (σ ^ m * σ) * (σ ^ m)⁻¹ * g₀⁻¹ := by simp [mul_assoc]
        _ = g₀ * (σ * σ ^ m) * (σ ^ m)⁻¹ * g₀⁻¹ := by rw [hc]
        _ = stdCycle n := by simp [mul_assoc, hg₀]
  rw [Fintype.card_of_bijective hφ_bij, Fintype.card_fin]

private lemma card_perm_image_eq {n k : ℕ} (K A : Finset (Fin n)) (hK : K.card = k)
    (hA : A.card = k) :
    Fintype.card {g : Equiv.Perm (Fin n) // K.image g = A} =
      k.factorial * (n - k).factorial := by
  classical
  have hKc : (Kᶜ : Finset (Fin n)).card = n - k := by simp [Finset.card_compl, hK]
  have hAc : (Aᶜ : Finset (Fin n)).card = n - k := by simp [Finset.card_compl, hA]
  let e : {g : Equiv.Perm (Fin n) // K.image g = A} ≃
      (K ≃ A) × ((Kᶜ : Finset (Fin n)) ≃ (Aᶜ : Finset (Fin n))) :=
    { toFun := fun ⟨g₀, hg₀⟩ ↦
        ( { toFun := fun x ↦ ⟨g₀ x.1, by rw [← hg₀]; exact Finset.mem_image_of_mem g₀ x.2⟩
            invFun := fun y ↦ ⟨g₀.symm y.1, by
              have hy : y.1 ∈ K.image g₀ := by rw [hg₀]; exact y.2
              obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
              exact (g₀.symm_apply_eq.mpr hxy.symm) ▸ hx⟩
            left_inv := fun x ↦ Subtype.ext (g₀.symm_apply_apply x.1)
            right_inv := fun y ↦ Subtype.ext (g₀.apply_symm_apply y.1) },
          { toFun := fun x ↦ ⟨g₀ x.1, Finset.mem_compl.mpr fun hmem ↦ by
              have hmem' : g₀ x.1 ∈ K.image g₀ := by rw [hg₀]; exact hmem
              obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hmem'
              exact Finset.mem_compl.mp x.2 ((g₀.injective hzx) ▸ hz)⟩
            invFun := fun y ↦ ⟨g₀.symm y.1, Finset.mem_compl.mpr fun hmem ↦ by
              have hy := Finset.mem_image_of_mem g₀ hmem
              rw [g₀.apply_symm_apply, hg₀] at hy; exact Finset.mem_compl.mp y.2 hy⟩
            left_inv := fun x ↦ Subtype.ext (g₀.symm_apply_apply x.1)
            right_inv := fun y ↦ Subtype.ext (g₀.apply_symm_apply y.1) } )
      invFun := fun p ↦
        ⟨ { toFun := fun x ↦
              if hx : x ∈ K then (p.1 ⟨x, hx⟩).1 else (p.2 ⟨x, Finset.mem_compl.mpr hx⟩).1
            invFun := fun y ↦
              if hy : y ∈ A then (p.1.symm ⟨y, hy⟩).1
              else (p.2.symm ⟨y, Finset.mem_compl.mpr hy⟩).1
            left_inv := fun x ↦ by
              by_cases hx : x ∈ K
              · simp [hx, (p.1 ⟨x, hx⟩).2]
              · simp [hx, Finset.mem_compl.mp (p.2 ⟨x, Finset.mem_compl.mpr hx⟩).2]
            right_inv := fun y ↦ by
              by_cases hy : y ∈ A
              · simp [hy, (p.1.symm ⟨y, hy⟩).2]
              · simp [hy, Finset.mem_compl.mp (p.2.symm ⟨y, Finset.mem_compl.mpr hy⟩).2] },
          by
            ext y; simp only [Finset.mem_image]
            refine ⟨?_, fun hy ↦ ⟨(p.1.symm ⟨y, hy⟩).1, (p.1.symm ⟨y, hy⟩).2, by
              simp [(p.1.symm ⟨y, hy⟩).2]⟩⟩
            rintro ⟨x, hx, rfl⟩; simp [hx, (p.1 ⟨x, hx⟩).2] ⟩
      left_inv := fun _ ↦ Subtype.ext (Equiv.Perm.ext fun x ↦ by dsimp; split_ifs <;> rfl)
      right_inv := fun p ↦ Prod.ext
        (Equiv.ext fun x ↦ Subtype.ext (by simp))
        (Equiv.ext fun x ↦ Subtype.ext (by
          have hx : x.1 ∉ K := Finset.mem_compl.mp x.2; simp [hx])) }
  have e1 : ↥K ≃ ↥A := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hK, hA])
  have e2 : ↥(Kᶜ : Finset (Fin n)) ≃ ↥(Aᶜ : Finset (Fin n)) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hKc, hAc])
  rw [Fintype.card_congr e, Fintype.card_prod,
    Fintype.card_congr (Equiv.equivCongr (Equiv.refl ↥K) e1.symm),
    Fintype.card_congr (Equiv.equivCongr (Equiv.refl ↥(Kᶜ : Finset (Fin n))) e2.symm),
    Fintype.card_perm, Fintype.card_perm, Fintype.card_coe, Fintype.card_coe, hK, hKc]

@[ext]
private structure ConjCycleTriple (n k : ℕ) where
  σ₁ : Equiv.Perm (Fin n)
  σ₂ : Equiv.Perm (Fin n)
  g : Equiv.Perm (Fin n)
  mem_coal : (σ₁, σ₂) ∈ coalescingCyclePairs n k
  conj_eq : g * σ₂ * g⁻¹ = stdCycle n

private noncomputable instance instFintypeConjCycleTriple (n k : ℕ) :
    Fintype (ConjCycleTriple n k) := by
  classical
  exact Fintype.ofInjective (fun t ↦ (t.σ₁, t.σ₂, t.g)) fun _ _ h ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h; obtain ⟨h2, h3⟩ := Prod.mk.inj h2
    exact ConjCycleTriple.ext h1 h2 h3

@[ext]
private structure SingleCycleSubsetPair (n k : ℕ) where
  σ : Equiv.Perm (Fin n)
  A : Finset (Fin n)
  mem_single : σ ∈ singleCycles n
  mem_pow : A ∈ (Finset.univ : Finset (Fin n)).powersetCard k
  same_cycle : ∀ x ∈ A, ∀ y ∈ A, (σ * stdCycle n).SameCycle x y

private noncomputable instance instFintypeSingleCycleSubsetPair (n k : ℕ) :
    Fintype (SingleCycleSubsetPair n k) := by
  classical
  exact Fintype.ofInjective (fun s ↦ (s.σ, s.A)) fun _ _ h ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact SingleCycleSubsetPair.ext h1 h2

/-- Natural-number double-counting bridge between `coalescingCyclePairs n k` and
`singleCycleSingleSubsetCount n k`. -/
theorem card_coalescingCyclePairs_mul_choose {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (coalescingCyclePairs n k).card * Nat.choose n k =
      (n - 1).factorial * singleCycleSingleSubsetCount n k := by
  classical
  have hn : 1 ≤ n := hk.trans hkn
  let K₀ : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ x.1 < k
  have hK₀ : K₀.card = k := by
    have hbij : Finset.univ.image (fun i : Fin k ↦ (⟨i.1, Nat.lt_of_lt_of_le i.2 hkn⟩ : Fin n)) =
        K₀ := by
      ext x; simp only [K₀, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
        Fin.ext_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.2, fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩⟩
    rw [← hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext (Fin.mk.inj h)),
      Finset.card_univ, Fintype.card_fin]
  have hS_card : Fintype.card (SingleCycleSubsetPair n k) = singleCycleSingleSubsetCount n k := by
    let eS : SingleCycleSubsetPair n k ≃
        {p : Equiv.Perm (Fin n) × Finset (Fin n) //
          p ∈ singleCycles n ×ˢ (Finset.univ : Finset (Fin n)).powersetCard k ∧
            ∀ x ∈ p.2, ∀ y ∈ p.2, (p.1 * stdCycle n).SameCycle x y} :=
      { toFun := fun s ↦ ⟨(s.σ, s.A), Finset.mem_product.mpr ⟨s.mem_single, s.mem_pow⟩,
          s.same_cycle⟩
        invFun := fun p ↦ ⟨p.1.1, p.1.2, (Finset.mem_product.mp p.2.1).1,
          (Finset.mem_product.mp p.2.1).2, p.2.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [singleCycleSingleSubsetCount_def, Fintype.card_congr eS, Fintype.card_subtype]
    congr 1; ext p; simp [Finset.mem_filter, Finset.mem_univ]
  have hT1 : Fintype.card (ConjCycleTriple n k) = (coalescingCyclePairs n k).card * n := by
    let proj1 : ConjCycleTriple n k → coalescingCyclePairs n k := fun t ↦ ⟨(t.σ₁, t.σ₂), t.mem_coal⟩
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := proj1) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    have hfib : ∀ p ∈ (Finset.univ : Finset (coalescingCyclePairs n k)),
        #{t : ConjCycleTriple n k | proj1 t = p} = n := fun p _ ↦ by
      have hp2 : p.1.2 ∈ singleCycles n :=
        mem_singleCycles.mpr (mem_coalescingCyclePairs.mp p.2).2.1
      let efib : {t : ConjCycleTriple n k // proj1 t = p} ≃
          {g : Equiv.Perm (Fin n) // g * p.1.2 * g⁻¹ = stdCycle n} :=
        { toFun := fun ⟨t₀, ht₀⟩ ↦ ⟨t₀.g, congrArg Prod.snd (Subtype.ext_iff.mp ht₀) ▸ t₀.conj_eq⟩
          invFun := fun g ↦ ⟨⟨p.1.1, p.1.2, g.1, p.2, g.2⟩, by simp [proj1]⟩
          left_inv := fun ⟨t₀, ht₀⟩ ↦ by
            obtain ⟨hσ₁, hσ₂⟩ := Prod.mk.inj (Subtype.ext_iff.mp ht₀)
            exact Subtype.ext (ConjCycleTriple.ext hσ₁.symm hσ₂.symm rfl)
          right_inv := fun _ ↦ rfl }
      rw [← Fintype.card_subtype, Fintype.card_congr efib, card_conj_eq_stdCycle hn hp2]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul]
  have hT2 : Fintype.card (ConjCycleTriple n k) =
      Fintype.card (SingleCycleSubsetPair n k) * (k.factorial * (n - k).factorial) := by
    let proj2 : ConjCycleTriple n k → SingleCycleSubsetPair n k := fun t ↦
      { σ := t.g * t.σ₁ * t.g⁻¹
        A := K₀.image t.g
        mem_single := by
          rw [mem_singleCycles, TauCeti.orbitCount_conj,
            (mem_coalescingCyclePairs.mp t.mem_coal).1]
        mem_pow := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [Finset.card_image_of_injective _ t.g.injective, hK₀]⟩
        same_cycle := fun a ha b hb ↦ by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
          have hsc := (mem_coalescingCyclePairs.mp t.mem_coal).2.2 x y
            (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
          have hprod : t.g * t.σ₁ * t.g⁻¹ * stdCycle n = t.g * (t.σ₁ * t.σ₂) * t.g⁻¹ := by
            calc t.g * t.σ₁ * t.g⁻¹ * stdCycle n
                = t.g * t.σ₁ * t.g⁻¹ * (t.g * t.σ₂ * t.g⁻¹) := by rw [t.conj_eq]
              _ = t.g * (t.σ₁ * t.σ₂) * t.g⁻¹ := by group
          rw [hprod]; exact hsc.conj }
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := proj2) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    have hfib : ∀ s ∈ (Finset.univ : Finset (SingleCycleSubsetPair n k)),
        #{t : ConjCycleTriple n k | proj2 t = s} = k.factorial * (n - k).factorial := fun s _ ↦ by
      let efib : {t : ConjCycleTriple n k // proj2 t = s} ≃
          {g : Equiv.Perm (Fin n) // K₀.image g = s.A} :=
        { toFun := fun ⟨t₀, ht₀⟩ ↦ ⟨t₀.g, congrArg SingleCycleSubsetPair.A ht₀⟩
          invFun := fun ⟨g₀, hg₀⟩ ↦
            ⟨ { σ₁ := g₀⁻¹ * s.σ * g₀, σ₂ := g₀⁻¹ * stdCycle n * g₀, g := g₀
                mem_coal := mem_coalescingCyclePairs.mpr ⟨by
                    rw [show g₀⁻¹ * s.σ * g₀ = g₀⁻¹ * s.σ * (g₀⁻¹)⁻¹ by simp,
                      TauCeti.orbitCount_conj, mem_singleCycles.mp s.mem_single],
                  by
                    rw [show g₀⁻¹ * stdCycle n * g₀ = g₀⁻¹ * stdCycle n * (g₀⁻¹)⁻¹ by simp,
                      TauCeti.orbitCount_conj, orbitCount_stdCycle hn],
                  fun x y hx hy ↦ by
                    have hgx : g₀ x ∈ s.A := hg₀ ▸
                      Finset.mem_image_of_mem g₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
                    have hgy : g₀ y ∈ s.A := hg₀ ▸
                      Finset.mem_image_of_mem g₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
                    have hsc := s.same_cycle (g₀ x) hgx (g₀ y) hgy
                    rw [show g₀⁻¹ * s.σ * g₀ * (g₀⁻¹ * stdCycle n * g₀) =
                        g₀⁻¹ * (s.σ * stdCycle n) * (g₀⁻¹)⁻¹ by simp [mul_assoc]]
                    simpa using hsc.conj (g := g₀⁻¹)⟩
                conj_eq := by simp [mul_assoc] },
              SingleCycleSubsetPair.ext (by simp [proj2, mul_assoc]) hg₀⟩
          left_inv := fun ⟨t₀, ht₀⟩ ↦ by
            have hσ₁ := congrArg SingleCycleSubsetPair.σ ht₀
            have hσ₂ := t₀.conj_eq
            refine Subtype.ext (ConjCycleTriple.ext ?_ ?_ rfl)
            · calc t₀.g⁻¹ * s.σ * t₀.g = t₀.g⁻¹ * (t₀.g * t₀.σ₁ * t₀.g⁻¹) * t₀.g := by rw [← hσ₁]
                _ = t₀.σ₁ := by simp [mul_assoc]
            · calc t₀.g⁻¹ * stdCycle n * t₀.g
                  = t₀.g⁻¹ * (t₀.g * t₀.σ₂ * t₀.g⁻¹) * t₀.g := by rw [← hσ₂]
                _ = t₀.σ₂ := by simp [mul_assoc]
          right_inv := fun _ ↦ rfl }
      rw [← Fintype.card_subtype, Fintype.card_congr efib,
        card_perm_image_eq K₀ s.A hK₀ (Finset.mem_powersetCard.mp s.mem_pow).2]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [hS_card] at hT2
  have hmul : (coalescingCyclePairs n k).card * n * Nat.choose n k =
      singleCycleSingleSubsetCount n k * (Nat.choose n k * k.factorial * (n - k).factorial) := by
    calc (coalescingCyclePairs n k).card * n * Nat.choose n k
        = Fintype.card (ConjCycleTriple n k) * Nat.choose n k := by rw [hT1]
      _ = singleCycleSingleSubsetCount n k * (k.factorial * (n - k).factorial) *
            Nat.choose n k := by rw [hT2]
      _ = singleCycleSingleSubsetCount n k *
            (Nat.choose n k * k.factorial * (n - k).factorial) := by ring
  rw [Nat.choose_mul_factorial_mul_factorial hkn, ← Nat.mul_factorial_pred (by omega : n ≠ 0)]
    at hmul
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) (by linarith)

/-- Relabeling symmetry reduction expressing `coalescenceProb n k` in terms of pairs `(σ, A)`
where `σ` is an `n`-cycle and `A` is a `k`-subset contained in a single cycle of `σ * stdCycle n`.
-/
theorem coalescenceProb_eq_single_cycle_sum {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    coalescenceProb n k =
      (singleCycleSingleSubsetCount n k : ℚ) /
        (((n - 1).factorial : ℚ) * (Nat.choose n k : ℚ)) := by
  have hfact_ne : ((n - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hchoose_ne : (Nat.choose n k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  rw [coalescenceProb_def,
    div_eq_div_iff (pow_ne_zero 2 hfact_ne) (mul_ne_zero hfact_ne hchoose_ne)]
  have hnat : ((coalescingCyclePairs n k).card : ℚ) * (Nat.choose n k : ℚ) =
      ((n - 1).factorial : ℚ) * (singleCycleSingleSubsetCount n k : ℚ) := by
    exact_mod_cast card_coalescingCyclePairs_mul_choose hk hkn
  calc ((coalescingCyclePairs n k).card : ℚ) * (((n - 1).factorial : ℚ) * (Nat.choose n k : ℚ))
      = (((coalescingCyclePairs n k).card : ℚ) * (Nat.choose n k : ℚ)) *
          ((n - 1).factorial : ℚ) := by ring
    _ = (((n - 1).factorial : ℚ) * (singleCycleSingleSubsetCount n k : ℚ)) *
          ((n - 1).factorial : ℚ) := by rw [hnat]
    _ = (singleCycleSingleSubsetCount n k : ℚ) * ((n - 1).factorial : ℚ) ^ 2 := by ring

end RelabelingSymmetry

section CoalescenceLemma

/-- The number of `k`-element subsets `A` of `Fin n` that intersect `b` distinct cycles of
`σ * stdCycle n` ("$b$-cycle $k$-subsets of $\sigma\tau$"). -/
noncomputable def bCycleSubsetCount (n k : ℕ) (σ : Equiv.Perm (Fin n)) (b : ℕ) : ℕ := by
  classical
  exact (((Finset.univ : Finset (Fin n)).powersetCard k).filter fun A ↦
    (A.image (Quotient.mk (Equiv.Perm.SameCycle.setoid (σ * stdCycle n)))).card = b).card

private lemma bCycleSubsetCount_one_sum {n k : ℕ} (hk : 1 ≤ k) :
    ∑ σ ∈ singleCycles n, bCycleSubsetCount n k σ 1 = singleCycleSingleSubsetCount n k := by
  classical
  rw [singleCycleSingleSubsetCount_def, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [bCycleSubsetCount, Finset.card_filter]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hA_card : A.card = k := (Finset.mem_powersetCard.mp hA).2
  have hiff : (A.image (Quotient.mk (Equiv.Perm.SameCycle.setoid (σ * stdCycle n)))).card = 1 ↔
      ∀ x ∈ A, ∀ y ∈ A, (σ * stdCycle n).SameCycle x y := by
    rw [Finset.card_eq_one]
    refine ⟨?_, fun hall ↦ ?_⟩
    · rintro ⟨q, hq⟩ x hx y hy
      exact Quotient.exact ((Finset.mem_singleton.mp (hq ▸ Finset.mem_image_of_mem _ hx)).trans
        (Finset.mem_singleton.mp (hq ▸ Finset.mem_image_of_mem _ hy)).symm)
    · obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      refine ⟨Quotient.mk _ x₀, Finset.ext fun q ↦ ?_⟩
      simp only [Finset.mem_image, Finset.mem_singleton]
      exact ⟨fun ⟨x, hx, hxq⟩ ↦ hxq ▸ Quotient.sound (hall x hx x₀ hx₀),
        fun hq ↦ ⟨x₀, hx₀, hq.symm⟩⟩
  by_cases h1 : (A.image (Quotient.mk (Equiv.Perm.SameCycle.setoid (σ * stdCycle n)))).card = 1
  · have h2 : ∀ x ∈ A, ∀ y ∈ A, (σ * stdCycle n).SameCycle x y := hiff.mp h1
    simp only [h1, ↓reduceIte]
    exact (ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn).symm
  · have h2 : ¬∀ x ∈ A, ∀ y ∈ A, (σ * stdCycle n).SameCycle x y := mt hiff.mpr h1
    simp only [h1, ↓reduceIte]
    exact (ite_eq_right_iff.mpr fun hp ↦ absurd hp h2).symm

@[ext]
private structure ColoredCycleColoring (n q k t : ℕ) where
  perm : Equiv.Perm (Fin n)
  color : Fin n → Fin q
  subset : Finset (Fin n)
  mem_single : perm ∈ singleCycles n
  monochromatic_mul : ∀ x : Fin n, color ((perm * stdCycle n) x) = color x
  mem_pow : subset ∈ (Finset.univ : Finset (Fin n)).powersetCard k
  card_image_color : (subset.image color).card = t

private noncomputable instance instFintypeColoredCycleColoring (n q k t : ℕ) :
    Fintype (ColoredCycleColoring n q k t) := by
  classical
  exact Fintype.ofInjective (fun x ↦ (x.perm, x.color, x.subset)) fun _ _ h ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h; obtain ⟨h2, h3⟩ := Prod.mk.inj h2
    exact ColoredCycleColoring.ext h1 h2 h3

private lemma orderIsoOfFin_congr {α : Type*} [LinearOrder α] {t : ℕ} {S₁ S₂ : Finset α}
    (h1 : S₁.card = t) (h2 : S₂.card = t) (hS : S₁ = S₂) (x : S₁) (y : S₂)
    (hxy : (x : α) = (y : α)) :
    (S₁.orderIsoOfFin h1).symm x = (S₂.orderIsoOfFin h2).symm y := by
  subst hS; congr 1; exact Subtype.ext hxy

private lemma card_coloredCycleColorings_way1 {n q k t : ℕ} (hk : 1 ≤ k) (ht1 : 1 ≤ t)
    (htk : t ≤ k) :
    Fintype.card (ColoredCycleColoring n q k t) =
      ∑ σ ∈ singleCycles n, ∑ b ∈ Finset.Icc t k,
        bCycleSubsetCount n k σ b * Nat.stirlingSecond b t * q.descFactorial t *
          q ^ (TauCeti.orbitCount (σ * stdCycle n) - b) := by
  classical
  let P₀ := singleCycles n ×ˢ (Finset.univ : Finset (Fin n)).powersetCard k
  let proj : ColoredCycleColoring n q k t → Equiv.Perm (Fin n) × Finset (Fin n) :=
    fun x ↦ (x.perm, x.subset)
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := proj) (t := P₀)
    (fun x _ ↦ Finset.mem_product.mpr ⟨x.mem_single, x.mem_pow⟩), Finset.sum_product]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  let π := σ * stdCycle n
  let Q := Quotient (Equiv.Perm.SameCycle.setoid π)
  have hQ_card : Fintype.card Q = TauCeti.orbitCount π := by
    rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
  have hfib : ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      #{x : ColoredCycleColoring n q k t | proj x = (σ, A)} =
        if (A.image (Quotient.mk (Equiv.Perm.SameCycle.setoid π))).card ∈ Finset.Icc t k then
          Nat.stirlingSecond
            (A.image (Quotient.mk (Equiv.Perm.SameCycle.setoid π))).card t * q.descFactorial t *
            q ^ (TauCeti.orbitCount π -
              (A.image (Quotient.mk (Equiv.Perm.SameCycle.setoid π))).card)
        else 0 := by
    intro A hA
    let B : Finset Q := A.image (Quotient.mk _)
    have hB_le_k : B.card ≤ k := Finset.card_image_le.trans (Finset.mem_powersetCard.mp hA).2.le
    have hmono_iff : ∀ c : Fin n → Fin q,
        (∀ x : Fin n, c (π x) = c x) ↔ ∀ x y : Fin n, π.SameCycle x y → c x = c y := by
      intro c; refine ⟨fun hc x y hxy ↦ ?_, fun h x ↦ h (π x) x ⟨-1, by simp⟩⟩
      obtain ⟨m, rfl⟩ := hxy; induction m using Int.induction_on with
      | zero => rfl
      | succ m ih => rw [add_comm (m : ℤ) 1, zpow_one_add, mul_apply, hc, ih]
      | pred m ih =>
        have hstep := hc ((π ^ (-(m : ℤ) - 1)) x)
        have hexp : 1 + (-(m : ℤ) - 1) = -(m : ℤ) := by ring
        rw [← mul_apply, ← zpow_one_add, hexp] at hstep; exact ih.trans hstep
    let efib : {x : ColoredCycleColoring n q k t // proj x = (σ, A)} ≃
        {f : B → Fin q // (Finset.univ.image f).card = t} × ((Bᶜ : Finset Q) → Fin q) :=
      { toFun := fun ⟨x₀, hx₀⟩ ↦
          have h1eq : x₀.perm = σ := (Prod.mk.inj hx₀).1
          have hAeq : x₀.subset = A := (Prod.mk.inj hx₀).2
          let cQ : Q → Fin q := Quotient.lift x₀.color
            ((hmono_iff x₀.color).mp fun i ↦ by
              dsimp only [π]; rw [← h1eq]; exact x₀.monochromatic_mul i)
          have himg : Finset.univ.image (fun b : B ↦ cQ b.1) = A.image x₀.color := by
            ext col; simp only [B, cQ, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
            exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hcol⟩ ↦ ⟨a, ha, hcol⟩,
              fun ⟨a, ha, hcol⟩ ↦ ⟨Quotient.mk _ a, ⟨a, ha, rfl⟩, hcol⟩⟩
          (⟨fun b ↦ cQ b.1, by rw [himg, ← hAeq]; exact x₀.card_image_color⟩, fun b ↦ cQ b.1)
        invFun := fun p ↦
          let cQ : Q → Fin q := fun q ↦
            if hq : q ∈ B then p.1.1 ⟨q, hq⟩ else p.2 ⟨q, Finset.mem_compl.mpr hq⟩
          let c : Fin n → Fin q := fun i ↦ cQ (Quotient.mk _ i)
          have himg : A.image c = Finset.univ.image p.1.1 := by
            ext col; simp only [c, cQ, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
            refine ⟨fun ⟨a, ha, hcol⟩ ↦ ?_, fun ⟨q₀, hq₀, hcol⟩ ↦ ?_⟩
            · have hm : Quotient.mk (Equiv.Perm.SameCycle.setoid π) a ∈ B :=
                Finset.mem_image_of_mem _ ha
              simp only [hm, ↓reduceDIte] at hcol; exact ⟨Quotient.mk _ a, hm, hcol⟩
            · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq₀
              exact ⟨a, ha, by simp [hq₀, hcol]⟩
          ⟨⟨σ, c, A, ‹_›, (hmono_iff c).mpr fun x y hxy ↦ by
              dsimp only [c]; rw [Quotient.sound (s := Equiv.Perm.SameCycle.setoid π) hxy],
            hA, (congrArg Finset.card himg).trans p.1.2⟩, rfl⟩
        left_inv := fun ⟨x₀, hx₀⟩ ↦ by
          obtain ⟨h1eq, hAeq⟩ := Prod.mk.inj hx₀
          refine Subtype.ext (ColoredCycleColoring.ext h1eq.symm (funext fun i ↦ ?_) hAeq.symm)
          dsimp only; by_cases hq : Quotient.mk (Equiv.Perm.SameCycle.setoid π) i ∈ B <;> simp [hq]
        right_inv := fun p ↦ Prod.ext
          (Subtype.ext (funext fun ⟨q, hq⟩ ↦ by
            induction q using Quotient.ind with
            | _ i => simp [hq]))
          (funext fun ⟨q, hq⟩ ↦ by
            have hnot : q ∉ B := Finset.mem_compl.mp hq
            induction q using Quotient.ind with
            | _ i => simp [hnot]) }
    rw [← Fintype.card_subtype, Fintype.card_congr efib, Fintype.card_prod]
    change Fintype.card _ * Fintype.card _ =
      if B.card ∈ Finset.Icc t k then
        B.card.stirlingSecond t * q.descFactorial t * q ^ (TauCeti.orbitCount π - B.card)
      else 0
    by_cases htb : t ≤ B.card
    · have hmem : B.card ∈ Finset.Icc t k := Finset.mem_Icc.mpr ⟨htb, hB_le_k⟩
      simp only [hmem, ↓reduceIte]
      let eB : {f : B → Fin q // (Finset.univ.image f).card = t} ≃
          {s : B → Fin t // Function.Surjective s} × {R : Finset (Fin q) // R.card = t} :=
        { toFun := fun f ↦
            let R := Finset.univ.image f.1; let eR : Fin t ≃o R := R.orderIsoOfFin f.2
            (⟨fun b ↦ eR.symm ⟨f.1 b, Finset.mem_image_of_mem f.1 (Finset.mem_univ b)⟩, fun j ↦ by
              obtain ⟨b, -, hb⟩ := Finset.mem_image.mp (eR j).2
              exact ⟨b, eR.symm_apply_eq.mpr (Subtype.ext hb)⟩⟩, ⟨R, f.2⟩)
          invFun := fun p ↦
            let eR : Fin t ≃o p.2.1 := p.2.1.orderIsoOfFin p.2.2
            ⟨fun b ↦ (eR (p.1.1 b)).1, by
              have himg : Finset.univ.image (fun b : B ↦ (eR (p.1.1 b)).1) = p.2.1 := by
                ext col; simp only [Finset.mem_image, Finset.mem_univ, true_and]
                refine ⟨by rintro ⟨b, rfl⟩; exact (eR (p.1.1 b)).2, fun hcol ↦ ?_⟩
                obtain ⟨b, hb⟩ := p.1.2 (eR.symm ⟨col, hcol⟩); exact ⟨b, by simp [hb]⟩
              rw [himg, p.2.2]⟩
          left_inv := fun ⟨_, _⟩ ↦
            Subtype.ext (funext fun _ ↦ congrArg Subtype.val (OrderIso.apply_symm_apply _ _))
          right_inv := fun ⟨⟨s, hs⟩, ⟨R, hR⟩⟩ ↦ by
            let eR := R.orderIsoOfFin hR
            have himg : Finset.univ.image (fun b : B ↦ (eR (s b)).1) = R := by
              ext col; simp only [Finset.mem_image, Finset.mem_univ, true_and]
              refine ⟨by rintro ⟨b, rfl⟩; exact (eR (s b)).2, fun hcol ↦ ?_⟩
              obtain ⟨b, hb⟩ := hs (eR.symm ⟨col, hcol⟩); exact ⟨b, by simp [hb]⟩
            refine Prod.ext (Subtype.ext (funext fun b ↦ ?_)) (Subtype.ext himg)
            exact (orderIsoOfFin_congr _ hR himg _ (eR (s b)) rfl).trans
              (eR.symm_apply_apply (s b)) }
      have hcard_eB : Fintype.card {f : B → Fin q // (Finset.univ.image f).card = t} =
          t.factorial * Nat.stirlingSecond B.card t * q.choose t := by
        have hpow : (Finset.univ.filter fun R : Finset (Fin q) ↦ R.card = t) =
            (Finset.univ : Finset (Fin q)).powersetCard t := by ext; simp
        rw [Fintype.card_congr eB, Fintype.card_prod, Fintype.card_surjective, Fintype.card_fin,
          Fintype.card_coe, Fintype.card_subtype, hpow, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin]
      rw [hcard_eB, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Finset.card_compl,
        hQ_card, Nat.descFactorial_eq_factorial_mul_choose]
      ring
    · have hnotMem : B.card ∉ Finset.Icc t k := fun hm ↦ htb (Finset.mem_Icc.mp hm).1
      simp only [hnotMem, ↓reduceIte]
      have hemp : IsEmpty {f : B → Fin q // (Finset.univ.image f).card = t} :=
        ⟨fun f ↦ by
          have hle : (Finset.univ.image f.1).card ≤ B.card :=
            Finset.card_image_le.trans (by simp)
          omega⟩
      rw [Fintype.card_eq_zero_iff.mpr hemp, zero_mul]
  rw [Finset.sum_congr rfl fun A hA ↦ hfib A hA]
  have hmaps : ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (A.image (Quotient.mk (Equiv.Perm.SameCycle.setoid π))).card ∈ Finset.Icc 1 k := fun A hA ↦ by
    have hA_card : A.card = k := (Finset.mem_powersetCard.mp hA).2
    rw [Finset.mem_Icc]
    exact ⟨Finset.card_pos.mpr ((Finset.card_pos.mp (by omega : 0 < A.card)).image _),
      Finset.card_image_le.trans hA_card.le⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hIcc_split : Finset.Icc 1 k = Finset.Ico 1 t ∪ Finset.Icc t k := by
    ext b; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hIcc_split, Finset.sum_union (Finset.disjoint_left.mpr fun b hb1 hb2 ↦ by
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hb1 hb2; omega)]
  have hlow : ∑ b ∈ Finset.Ico 1 t,
      ∑ A ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun A ↦
        (A.image (Quotient.mk (Equiv.Perm.SameCycle.setoid π))).card = b),
        (if (A.image (Quotient.mk (Equiv.Perm.SameCycle.setoid π))).card ∈ Finset.Icc t k then
          Nat.stirlingSecond (A.image (Quotient.mk (Equiv.Perm.SameCycle.setoid π))).card t *
            q.descFactorial t *
            q ^ (TauCeti.orbitCount π -
              (A.image (Quotient.mk (Equiv.Perm.SameCycle.setoid π))).card)
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun b hb ↦ Finset.sum_eq_zero fun A hA ↦ ?_
    have hbeq := (Finset.mem_filter.mp hA).2
    have hnot : b ∉ Finset.Icc t k := by simp only [Finset.mem_Ico, Finset.mem_Icc] at hb ⊢; omega
    simp [hbeq, hnot]
  rw [hlow, zero_add]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hconst : ∀ A ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun A ↦
      (A.image (Quotient.mk (Equiv.Perm.SameCycle.setoid π))).card = b),
      (if (A.image (Quotient.mk (Equiv.Perm.SameCycle.setoid π))).card ∈ Finset.Icc t k then
        Nat.stirlingSecond (A.image (Quotient.mk (Equiv.Perm.SameCycle.setoid π))).card t *
          q.descFactorial t *
          q ^ (TauCeti.orbitCount π -
            (A.image (Quotient.mk (Equiv.Perm.SameCycle.setoid π))).card)
      else 0) =
        Nat.stirlingSecond b t * q.descFactorial t * q ^ (TauCeti.orbitCount π - b) :=
    fun A hA ↦ by rw [(Finset.mem_filter.mp hA).2]; simp only [hb, ↓reduceIte]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, bCycleSubsetCount]
  ring

private lemma card_coloredCycleColorings_way2 {n q k t : ℕ} (ht1 : 1 ≤ t) :
    Fintype.card (ColoredCycleColoring n q k t) =
      ∑ r ∈ Finset.Icc 1 n, q.choose r * Fintype.card (ColoredCycleSubset n r k t) := by
  classical
  let proj : ColoredCycleColoring n q k t → Finset (Fin q) := fun x ↦ Finset.univ.image x.color
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
    (f := proj) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  have hzero : ∀ R ∈ (Finset.univ : Finset (Finset (Fin q))),
      R.card ∉ Finset.Icc 1 n → #{x : ColoredCycleColoring n q k t | proj x = R} = 0 := by
    intro R _ hnot; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; rintro x _ rfl
    have h1 : 1 ≤ (proj x).card := ht1.trans (x.card_image_color.symm.trans_le
      (Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ _))))
    have h2 : (proj x).card ≤ n := Finset.card_image_le.trans (by simp)
    exact hnot (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun R : Finset (Fin q) ↦
      R.card ∈ Finset.Icc 1 n)) (fun R hR hnot ↦ hzero R hR (by simpa using hnot)),
    ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 n)
      (fun R hR ↦ (Finset.mem_filter.mp hR).2)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hfib : ∀ R ∈ ((Finset.univ : Finset (Finset (Fin q))).filter fun R ↦
      R.card ∈ Finset.Icc 1 n).filter (fun R ↦ R.card = r),
      #{x : ColoredCycleColoring n q k t | proj x = R} =
        Fintype.card (ColoredCycleSubset n r k t) := by
    intro R hR
    let eR : Fin r ≃o R := R.orderIsoOfFin (Finset.mem_filter.mp hR).2
    let efib : {x : ColoredCycleColoring n q k t // proj x = R} ≃ ColoredCycleSubset n r k t :=
      { toFun := fun ⟨x₀, hx₀⟩ ↦
          have hproj : Finset.univ.image x₀.color = R := hx₀
          let c' : Fin n → Fin r := fun i ↦ eR.symm ⟨x₀.color i, by
            rw [← hproj]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
          have hsurj : Function.Surjective c' := fun j ↦ by
            have hjR : (eR j).1 ∈ Finset.univ.image x₀.color := by rw [hproj]; exact (eR j).2
            obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hjR
            exact ⟨i, eR.symm_apply_eq.mpr (Subtype.ext hi)⟩
          have himg : (x₀.subset.image c').card = t := by
            have hinj : Set.InjOn (fun j : Fin r ↦ (eR j).1) (x₀.subset.image c') :=
              fun a _ b _ hab ↦ eR.injective (Subtype.ext hab)
            have hfun : ((fun j : Fin r ↦ (eR j).1) ∘ c') = x₀.color :=
              funext fun i ↦ by simp [c']
            exact (Finset.card_image_of_injOn hinj).symm.trans
              (by rw [Finset.image_image, hfun]; exact x₀.card_image_color)
          ⟨⟨x₀.perm, c', mem_singleCycles.mp x₀.mem_single, hsurj,
            fun i ↦ congrArg (fun col : R ↦ eR.symm col)
              (Subtype.ext (x₀.monochromatic_mul i))⟩, x₀.subset,
            (Finset.mem_powersetCard.mp x₀.mem_pow).2, himg⟩
        invFun := fun S ↦
          let c : Fin n → Fin q := fun i ↦ (eR (S.cycle.color i)).1
          have hproj : Finset.univ.image c = R := by
            ext col; simp only [c, Finset.mem_image, Finset.mem_univ, true_and]
            refine ⟨by rintro ⟨i, rfl⟩; exact (eR (S.cycle.color i)).2, fun hcol ↦ ?_⟩
            obtain ⟨i, hi⟩ := S.cycle.surjective_color (eR.symm ⟨col, hcol⟩)
            exact ⟨i, by simp [hi]⟩
          have himg : (S.subset.image c).card = t := by
            have hinj : Set.InjOn (fun j : Fin r ↦ (eR j).1) (S.subset.image S.cycle.color) :=
              fun a _ b _ hab ↦ eR.injective (Subtype.ext hab)
            have h1 : (S.subset.image S.cycle.color).card = (S.subset.image c).card := by
              rw [← Finset.card_image_of_injOn hinj, Finset.image_image]; rfl
            exact h1.symm.trans S.card_image_color
          ⟨⟨S.cycle.perm, c, S.subset, mem_singleCycles.mpr S.cycle.isSingleCycle,
            fun i ↦ congrArg (fun j : Fin r ↦ (eR j).1) (S.cycle.monochromatic_mul i),
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.card_subset⟩, himg⟩, hproj⟩
        left_inv := fun _ ↦ Subtype.ext (ColoredCycleColoring.ext rfl (funext fun _ ↦ by simp) rfl)
        right_inv := fun _ ↦ ColoredCycleSubset.ext (ColoredCycle.ext rfl
          (funext fun _ ↦ by simp)) rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr efib]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]; congr 1
  have hfilt : ((Finset.univ : Finset (Finset (Fin q))).filter fun R ↦
      R.card ∈ Finset.Icc 1 n).filter (fun R ↦ R.card = r) =
      (Finset.univ : Finset (Fin q)).powersetCard r := by
    ext R; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hr, h⟩⟩
  rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private noncomputable def setupWay1Poly (n k t : ℕ) : ℚ[X] :=
  ∑ σ ∈ singleCycles n, ∑ b ∈ Finset.Icc t k,
    C (((bCycleSubsetCount n k σ b * Nat.stirlingSecond b t : ℕ) : ℚ)) *
      (Polynomial.X : ℚ[X]) ^ (TauCeti.orbitCount (σ * stdCycle n) - b)

private noncomputable def setupWay2Poly (n k t : ℕ) : ℚ[X] :=
  ∑ r ∈ Finset.Icc 1 n,
    C ((Fintype.card (ColoredCycleSubset n r k t) : ℚ) / (r.factorial : ℚ)) *
      (descPochhammer ℚ (r - t)).comp (Polynomial.X - (t : ℚ[X]))

private lemma card_coloredCycleSubset_eq_zero_of_lt {n r k t : ℕ} (hrt : r < t) :
    Fintype.card (ColoredCycleSubset n r k t) = 0 := by
  rw [Fintype.card_eq_zero_iff]; refine ⟨fun S ↦ ?_⟩
  have hle : (S.subset.image S.cycle.color).card ≤ r :=
    (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
  have hcard := S.card_image_color; omega

private lemma setupWay1Poly_eq_setupWay2Poly {n k t : ℕ} (hk : 1 ≤ k) (ht1 : 1 ≤ t)
    (htk : t ≤ k) :
    setupWay1Poly n k t = setupWay2Poly n k t := by
  refine Polynomial.eq_of_infinite_eval_eq (setupWay1Poly n k t) (setupWay2Poly n k t)
    (Set.Infinite.mono ?_ (Set.infinite_range_of_injective (f := fun m : ℕ ↦ ((t + m : ℕ) : ℚ))
      fun a b hab ↦ Nat.add_left_cancel (Nat.cast_injective hab)))
  rintro _ ⟨m, rfl⟩; let q := t + m
  have htq : (t : ℚ) ≤ (q : ℚ) := by exact_mod_cast Nat.le_add_right t m
  have hq_pos : 0 < (descPochhammer ℚ t).eval (q : ℚ) := descPochhammer_pos (by linarith)
  refine mul_left_cancel₀ hq_pos.ne' ?_
  have hw1 : (descPochhammer ℚ t).eval (q : ℚ) * (setupWay1Poly n k t).eval (q : ℚ) =
      (Fintype.card (ColoredCycleColoring n q k t) : ℚ) := by
    rw [card_coloredCycleColorings_way1 hk ht1 htk]
    simp only [setupWay1Poly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.mul_sum,
      descPochhammer_eval_eq_descFactorial]
    push_cast; clear_value q
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hw2 : (descPochhammer ℚ t).eval (q : ℚ) * (setupWay2Poly n k t).eval (q : ℚ) =
      (Fintype.card (ColoredCycleColoring n q k t) : ℚ) := by
    rw [card_coloredCycleColorings_way2 ht1]
    simp only [setupWay2Poly, eval_finsetSum, eval_mul, eval_C, Finset.mul_sum]; push_cast
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases htr : t ≤ r
    · have hmul : (descPochhammer ℚ t).eval (q : ℚ) *
          ((descPochhammer ℚ (r - t)).comp (Polynomial.X - (t : ℚ[X]))).eval (q : ℚ) =
            (descPochhammer ℚ r).eval (q : ℚ) := by
        have hp := congrArg (Polynomial.eval (q : ℚ)) (descPochhammer_mul ℚ t (r - t))
        rw [Nat.add_sub_of_le htr] at hp; simpa using hp
      have hfact : (descPochhammer ℚ r).eval (q : ℚ) = (r.factorial : ℚ) * (q.choose r : ℚ) := by
        rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
        push_cast; ring
      have hrfact_ne : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      calc (descPochhammer ℚ t).eval (q : ℚ) *
            ((Fintype.card (ColoredCycleSubset n r k t) : ℚ) / (r.factorial : ℚ) *
              ((descPochhammer ℚ (r - t)).comp (Polynomial.X - (t : ℚ[X]))).eval (q : ℚ))
          = ((descPochhammer ℚ t).eval (q : ℚ) *
              ((descPochhammer ℚ (r - t)).comp (Polynomial.X - (t : ℚ[X]))).eval (q : ℚ)) /
              (r.factorial : ℚ) * (Fintype.card (ColoredCycleSubset n r k t) : ℚ) := by ring
        _ = (q.choose r : ℚ) * (Fintype.card (ColoredCycleSubset n r k t) : ℚ) := by
            rw [hmul, hfact, mul_div_cancel_left₀ _ hrfact_ne]
    · simp [card_coloredCycleSubset_eq_zero_of_lt (by omega : r < t)]
  exact hw1.trans hw2.symm

/-- For positive integers `k ≤ n`, the coalescence probability that `1, 2, ..., k` lie in the
same cycle of a product of two uniform random `n`-cycles equals the alternating colored-subset sum
of `\label{lemma:coalescence}`. -/
theorem lemma_coalescence {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    coalescenceProb n k =
      (-1 : ℚ) ^ n / (((n - 1).factorial : ℚ) * (Nat.choose n k : ℚ)) *
        ∑ t ∈ Finset.Icc 1 k, (1 / (t : ℚ)) *
          ∑ r ∈ Finset.Icc 1 n,
            (-1 : ℚ) ^ r * (Fintype.card (ColoredCycleSubset n r k t) : ℚ) := by
  have hn : 1 ≤ n := hk.trans hkn
  have heval_eq :
      ∑ t ∈ Finset.Icc 1 k,
          (-1 : ℚ) ^ (t - 1) * ((t - 1).factorial : ℚ) * (-1 : ℚ) ^ (1 - (n : ℤ)) *
            (setupWay1Poly n k t).eval (-1 : ℚ) =
        ∑ t ∈ Finset.Icc 1 k,
          (-1 : ℚ) ^ (t - 1) * ((t - 1).factorial : ℚ) * (-1 : ℚ) ^ (1 - (n : ℤ)) *
            (setupWay2Poly n k t).eval (-1 : ℚ) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    obtain ⟨ht1, htk⟩ := Finset.mem_Icc.mp ht
    rw [setupWay1Poly_eq_setupWay2Poly hk ht1 htk]
  have hway1 :
      ∑ t ∈ Finset.Icc 1 k,
          (-1 : ℚ) ^ (t - 1) * ((t - 1).factorial : ℚ) * (-1 : ℚ) ^ (1 - (n : ℤ)) *
            (setupWay1Poly n k t).eval (-1 : ℚ) =
        (singleCycleSingleSubsetCount n k : ℚ) := by
    simp only [setupWay1Poly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum1 : (∑ σ ∈ singleCycles n, (bCycleSubsetCount n k σ 1 : ℚ)) =
        (singleCycleSingleSubsetCount n k : ℚ) := by exact_mod_cast bCycleSubsetCount_one_sum hk
    refine (Finset.sum_congr rfl fun σ hσ ↦ ?_).trans hsum1
    let f : ℕ → ℕ → ℚ := fun t b ↦
      (-1 : ℚ) ^ (t - 1) * ((t - 1).factorial : ℚ) * (-1 : ℚ) ^ (1 - (n : ℤ)) *
        (((bCycleSubsetCount n k σ b * Nat.stirlingSecond b t : ℕ) : ℚ) *
          (-1 : ℚ) ^ (TauCeti.orbitCount (σ * stdCycle n) - b))
    have hswap : ∑ t ∈ Finset.Icc 1 k, ∑ b ∈ Finset.Icc t k, f t b =
        ∑ b ∈ Finset.Icc 1 k, ∑ t ∈ Finset.Icc 1 b, f t b := by
      calc ∑ t ∈ Finset.Icc 1 k, ∑ b ∈ Finset.Icc t k, f t b
          = ∑ t ∈ Finset.Icc 1 k, ∑ b ∈ Finset.Icc 1 k, if t ≤ b then f t b else 0 :=
              Finset.sum_congr rfl fun t ht ↦ by
                rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
                ext b; simp only [Finset.mem_Icc, Finset.mem_filter]
                have := (Finset.mem_Icc.mp ht).1; omega
        _ = ∑ b ∈ Finset.Icc 1 k, ∑ t ∈ Finset.Icc 1 k, if t ≤ b then f t b else 0 :=
              Finset.sum_comm
        _ = ∑ b ∈ Finset.Icc 1 k, ∑ t ∈ Finset.Icc 1 b, f t b :=
              Finset.sum_congr rfl fun b hb ↦ by
                rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
                ext t; simp only [Finset.mem_Icc, Finset.mem_filter]
                have := (Finset.mem_Icc.mp hb).2; omega
    rw [hswap]
    have hinner : ∀ b ∈ Finset.Icc 1 k,
        ∑ t ∈ Finset.Icc 1 b, f t b = if b = 1 then (bCycleSubsetCount n k σ 1 : ℚ) else 0 := by
      intro b hb; have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
      have hfactor : ∀ t ∈ Finset.Icc 1 b,
          f t b = ((bCycleSubsetCount n k σ b : ℚ) * (-1 : ℚ) ^ (1 - (n : ℤ)) *
            (-1 : ℚ) ^ (TauCeti.orbitCount (σ * stdCycle n) - b)) *
              (((-1 : ℤ) ^ (t - 1) * ((t - 1).factorial : ℤ) *
                (Nat.stirlingSecond b t : ℤ) : ℤ) : ℚ) := fun t _ ↦ by
        simp only [f, Nat.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
          Int.cast_natCast]; ring
      rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, ← Int.cast_sum, claim_partitionsum hb1]
      split_ifs with hb_eq1
      · subst hb_eq1; simp only [Int.cast_one, mul_one]
        by_cases hcnt : bCycleSubsetCount n k σ 1 = 0
        · simp [hcnt]
        · classical
          obtain ⟨A, hA⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcnt)
          have horb1 := (Finset.mem_filter.mp hA).2
          have horb_pos : 1 ≤ TauCeti.orbitCount (σ * stdCycle n) := by
            rw [← horb1, TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
            exact Finset.card_le_univ _
          have hpar := claim_cycleparity hn (mem_singleCycles.mp hσ) (orbitCount_stdCycle hn)
          have heven :
              Even (((TauCeti.orbitCount (σ * stdCycle n) - 1 : ℕ) : ℤ) + (1 - (n : ℤ))) := by
            rw [Nat.cast_sub horb_pos]
            refine ⟨((TauCeti.orbitCount (σ * stdCycle n) : ℤ) - (n : ℤ)) / 2, by omega⟩
          have hpow1 : (-1 : ℚ) ^ (1 - (n : ℤ)) *
              (-1 : ℚ) ^ (TauCeti.orbitCount (σ * stdCycle n) - 1) = 1 := by
            rw [← zpow_natCast (-1 : ℚ), ← zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), add_comm]
            exact heven.neg_one_zpow
          calc (bCycleSubsetCount n k σ 1 : ℚ) * (-1 : ℚ) ^ (1 - (n : ℤ)) *
                (-1 : ℚ) ^ (TauCeti.orbitCount (σ * stdCycle n) - 1)
              = (bCycleSubsetCount n k σ 1 : ℚ) * ((-1 : ℚ) ^ (1 - (n : ℤ)) *
                  (-1 : ℚ) ^ (TauCeti.orbitCount (σ * stdCycle n) - 1)) := by ring
            _ = (bCycleSubsetCount n k σ 1 : ℚ) := by rw [hpow1, mul_one]
      · simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    simp only [Finset.mem_Icc, le_rfl, hk, and_self, ↓reduceIte]
  have hway2 :
      ∑ t ∈ Finset.Icc 1 k,
          (-1 : ℚ) ^ (t - 1) * ((t - 1).factorial : ℚ) * (-1 : ℚ) ^ (1 - (n : ℤ)) *
            (setupWay2Poly n k t).eval (-1 : ℚ) =
        (-1 : ℚ) ^ n * ∑ t ∈ Finset.Icc 1 k, (1 / (t : ℚ)) *
          ∑ r ∈ Finset.Icc 1 n,
            (-1 : ℚ) ^ r * (Fintype.card (ColoredCycleSubset n r k t) : ℚ) := by
    simp only [setupWay2Poly, eval_finsetSum, eval_mul, eval_C]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    obtain ⟨ht1, _⟩ := Finset.mem_Icc.mp ht
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases htr : t ≤ r
    · have heval_comp :
          ((descPochhammer ℚ (r - t)).comp (Polynomial.X - (t : ℚ[X]))).eval (-1 : ℚ) =
            (-1 : ℚ) ^ (r - t) * (ascPochhammer ℚ (r - t)).eval ((t + 1 : ℕ) : ℚ) := by
        simp only [eval_comp, eval_sub, eval_X, eval_natCast]
        have hneg : (-1 : ℚ) - (t : ℚ) = -((t + 1 : ℕ) : ℚ) := by push_cast; ring
        have hasc_neg := ascPochhammer_eval_neg_eq_descPochhammer ℚ (-((t + 1 : ℕ) : ℚ)) (r - t)
        rw [neg_neg] at hasc_neg
        rw [hneg, hasc_neg, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
          one_mul]
      have hasc : (t.factorial : ℚ) * (ascPochhammer ℚ (r - t)).eval ((t + 1 : ℕ) : ℚ) =
          (r.factorial : ℚ) := by
        have h := factorial_mul_ascPochhammer ℚ t (r - t)
        rw [Nat.add_sub_of_le htr] at h; push_cast at h ⊢; exact h
      have htfact_ne : (t.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
      have hrfact_ne : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have ht_ne : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have htfact_rec : ((t - 1).factorial : ℚ) / (t.factorial : ℚ) = 1 / (t : ℚ) := by
        have hrec : (t.factorial : ℚ) = (t : ℚ) * ((t - 1).factorial : ℚ) := by
          exact_mod_cast (Nat.mul_factorial_pred (by omega : t ≠ 0)).symm
        rw [hrec, div_eq_div_iff (mul_ne_zero ht_ne (Nat.cast_ne_zero.mpr
          (Nat.factorial_ne_zero (t - 1)))) ht_ne]; ring
      have hratio : ((t - 1).factorial : ℚ) *
          ((r.factorial : ℚ)⁻¹ * (ascPochhammer ℚ (r - t)).eval ((t + 1 : ℕ) : ℚ)) =
          1 / (t : ℚ) := by
        have h1 : (ascPochhammer ℚ (r - t)).eval ((t + 1 : ℕ) : ℚ) =
            (r.factorial : ℚ) / (t.factorial : ℚ) := by
          rw [eq_div_iff htfact_ne, mul_comm]; exact hasc
        rw [h1, div_eq_mul_inv]
        calc ((t - 1).factorial : ℚ) * ((r.factorial : ℚ)⁻¹ * ((r.factorial : ℚ) *
              (t.factorial : ℚ)⁻¹))
            = ((r.factorial : ℚ) * (r.factorial : ℚ)⁻¹) *
                (((t - 1).factorial : ℚ) / (t.factorial : ℚ)) := by rw [div_eq_mul_inv]; ring
          _ = 1 / (t : ℚ) := by rw [mul_inv_cancel₀ hrfact_ne, one_mul, htfact_rec]
      have hsign : (-1 : ℚ) ^ (t - 1) * (-1 : ℚ) ^ (1 - (n : ℤ)) * (-1 : ℚ) ^ (r - t) =
          (-1 : ℚ) ^ n * (-1 : ℚ) ^ r := by
        have h1 : (-1 : ℚ) ^ (t - 1) * (-1 : ℚ) ^ (1 - (n : ℤ)) * (-1 : ℚ) ^ (r - t) =
            (-1 : ℚ) ^ (((t - 1 : ℕ) : ℤ) + (1 - (n : ℤ)) + ((r - t : ℕ) : ℤ)) := by
          rw [← zpow_natCast (-1 : ℚ) (t - 1), ← zpow_natCast (-1 : ℚ) (r - t),
            ← zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0) ((t - 1 : ℕ) : ℤ) (1 - (n : ℤ)),
            ← zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0)
              (((t - 1 : ℕ) : ℤ) + (1 - (n : ℤ))) ((r - t : ℕ) : ℤ)]
        have h2 : (-1 : ℚ) ^ n * (-1 : ℚ) ^ r = (-1 : ℚ) ^ ((n : ℤ) + (r : ℤ)) := by
          rw [← zpow_natCast (-1 : ℚ) n, ← zpow_natCast (-1 : ℚ) r,
            ← zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0) (n : ℤ) (r : ℤ)]
        have hexp : ((t - 1 : ℕ) : ℤ) + (1 - (n : ℤ)) + ((r - t : ℕ) : ℤ) =
            ((n : ℤ) + (r : ℤ)) + (-(n : ℤ) + -(n : ℤ)) := by
          rw [Nat.cast_sub ht1, Nat.cast_sub htr]; ring
        rw [h1, h2, hexp, zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0) ((n : ℤ) + (r : ℤ))
          (-(n : ℤ) + -(n : ℤ)), Even.neg_one_zpow ⟨-(n : ℤ), rfl⟩, mul_one]
      rw [heval_comp, div_eq_mul_inv]
      calc (-1 : ℚ) ^ (t - 1) * ((t - 1).factorial : ℚ) * (-1 : ℚ) ^ (1 - (n : ℤ)) *
            ((Fintype.card (ColoredCycleSubset n r k t) : ℚ) * (r.factorial : ℚ)⁻¹ *
              ((-1 : ℚ) ^ (r - t) * (ascPochhammer ℚ (r - t)).eval ((t + 1 : ℕ) : ℚ)))
          = ((-1 : ℚ) ^ (t - 1) * (-1 : ℚ) ^ (1 - (n : ℤ)) * (-1 : ℚ) ^ (r - t)) *
              (((t - 1).factorial : ℚ) *
                ((r.factorial : ℚ)⁻¹ * (ascPochhammer ℚ (r - t)).eval ((t + 1 : ℕ) : ℚ))) *
              (Fintype.card (ColoredCycleSubset n r k t) : ℚ) := by ring
        _ = (-1 : ℚ) ^ n * (1 / (t : ℚ) * ((-1 : ℚ) ^ r *
              (Fintype.card (ColoredCycleSubset n r k t) : ℚ))) := by
            rw [hsign, hratio]; ring
    · simp [card_coloredCycleSubset_eq_zero_of_lt (by omega : r < t)]
  rw [coalescenceProb_eq_single_cycle_sum hk hkn, ← hway1, heval_eq, hway2]; ring

end CoalescenceLemma

end Papers.arxiv_2409_01415
