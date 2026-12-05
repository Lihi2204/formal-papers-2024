module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiqin Xie, Qiqing Xia, Ke Wang, Yanjun Li,
   Li Yang, "A Quantum Automatic Tool for Finding Impossible Differentials", arXiv:2407.10056,
   https://arxiv.org/abs/2407.10056. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10056.Defs
import Papers.arxiv_2407_10056.SimonFindStruct
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness and Completeness of Algorithms `FindImpoDiff` and `FindImpoDiff2`

This module formalizes Section 3.2 (Algorithm `FindImpoDiff`, Theorem 3, completeness, and
reduced linear system) and Section 4.1 (truncated differentials, Algorithm `FindImpoDiff2`,
repaired Theorem 4, and completeness) of `arXiv:2407.10056` (`main.tex:263-366`,
`main.tex:401-405`, `main.tex:419-514`).

## Main results

* `findStructTheta_keyedPermInvAsFun`: exact invariance `θ(P⁻¹) = θ(P)` for every keyed
  permutation family `P`.
* `isImpoDiff_of_probOneDiff`, `mem_linearStructureSpace_zero_key_iff`,
  `reduced_linear_system_equiv`: miss-in-the-middle soundness (`main.tex:271-278`), linear
  structure equivalence (`main.tex:299-305`), and the `2n`-unknown reduction (`main.tex:401-405`).
* `theorem_3_findImpoDiff_split`, `theorem_3_findImpoDiff_split_general`,
  `theorem_3_findImpoDiff_all_splits`, `findImpoDiff_all_complete`: Theorem 3 (`main.tex:359-361`)
  and completeness (`main.tex:365`).
* `truncatedContradict_iff_disjoint`, `truncatedDiffProb_eq_one_iff`,
  `isImpoDiff_of_probOneTruncatedDiff`, `isImpoDiff_of_component_probOneDiff`: truncated
  differential characterization and miss-in-the-middle soundness (`main.tex:424-445`).
* `theorem_4_findImpoDiff2_iter`, `theorem_4_findImpoDiff2_all`, `findImpoDiff2_all_complete`:
  repaired Theorem 4 under the symmetric component parameter `cipherBarThetaSym`
  (`main.tex:510-511`) and completeness (`main.tex:444`, `main.tex:549`).
-/

public section

namespace Papers.arxiv_2407_10056

open Finset Cslib Cslib.BitString Cslib.Probability

/-! ### Private Probability Union-Bound Helpers -/

private theorem toOuterMeasure_map_toReal_general {α β : Type*}
    (μ : PMF α) (f : α → β) (S : Set β) :
    ((μ.map f).toOuterMeasure S).toReal = (μ.toOuterMeasure (f ⁻¹' S)).toReal := by
  classical
  congr 1
  rw [PMF.toOuterMeasure_eq_tsum_mul_indicator, PMF.toOuterMeasure_eq_tsum_mul_indicator]
  simp_rw [PMF.map_apply]
  calc ∑' b, (∑' a, if b = f a then μ a else 0) * S.indicator 1 b
      = ∑' b, ∑' a, (if b = f a then μ a else 0) * S.indicator 1 b := by
          refine tsum_congr fun b => (ENNReal.tsum_mul_right ..).symm
    _ = ∑' a, ∑' b, (if b = f a then μ a else 0) * S.indicator 1 b := tsum_comm
    _ = ∑' a, μ a * (f ⁻¹' S).indicator 1 a := by
          refine tsum_congr fun a => ?_
          rw [tsum_eq_single (f a)]
          · simp only [↓reduceIte, Set.indicator_apply, Set.mem_preimage, Pi.one_apply]
          · intro b hb; simp [hb]

private theorem toOuterMeasure_toReal_mono {α : Type*} (μ : PMF α) {S T : Set α} (h : S ⊆ T) :
    (μ.toOuterMeasure S).toReal ≤ (μ.toOuterMeasure T).toReal :=
  ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top μ T) (μ.toOuterMeasure.mono h)

private theorem toOuterMeasure_bind_map_ge_one_sub {α β γ : Type*}
    (μ₁ : PMF α) (μ₂ : PMF β) (f : α → β → γ)
    (A : Set α) (B : Set β) (C : Set γ)
    (hABC : ∀ a ∈ A, ∀ b ∈ B, f a b ∈ C) :
    1 - ((μ₁.toOuterMeasure Aᶜ).toReal + (μ₂.toOuterMeasure Bᶜ).toReal) ≤
      ((μ₁.bind fun a => μ₂.map fun b => f a b).toOuterMeasure C).toReal := by
  have hcompl := PMF.toOuterMeasure_toReal_add_compl (μ₁.bind fun a => μ₂.map fun b => f a b) C
  suffices hbad :
      ((μ₁.bind fun a => μ₂.map fun b => f a b).toOuterMeasure Cᶜ).toReal ≤
        (μ₁.toOuterMeasure Aᶜ).toReal + (μ₂.toOuterMeasure Bᶜ).toReal by
    linarith
  let joint : PMF (α × β) := μ₁.bind fun a => μ₂.map fun b => (a, b)
  have hmap : (μ₁.bind fun a => μ₂.map fun b => f a b) = joint.map (fun p => f p.1 p.2) := by
    simp only [joint, PMF.map_bind, PMF.map_comp]
    rfl
  rw [hmap, toOuterMeasure_map_toReal_general]
  let E : Bool → Set (α × β) := fun b =>
    if b then {p : α × β | p.1 ∈ Aᶜ} else {p : α × β | p.2 ∈ Bᶜ}
  have hsub : ((fun p : α × β => f p.1 p.2) ⁻¹' Cᶜ) ⊆ ⋃ b ∈ (univ : Finset Bool), E b := by
    intro ⟨a, b⟩ h
    simp only [Set.mem_preimage, Set.mem_compl_iff] at h
    by_cases ha : a ∈ A
    · by_cases hb : b ∈ B
      · exact absurd (hABC a ha b hb) h
      · exact Set.mem_biUnion (mem_univ false) hb
    · exact Set.mem_biUnion (mem_univ true) ha
  have hmono := toOuterMeasure_toReal_mono joint hsub
  have hunion := PMF.toOuterMeasure_toReal_biUnion_finset_le joint (univ : Finset Bool) E
  have hsum :
      ∑ b ∈ (univ : Finset Bool), (joint.toOuterMeasure (E b)).toReal =
        (joint.toOuterMeasure {p : α × β | p.1 ∈ Aᶜ}).toReal +
          (joint.toOuterMeasure {p : α × β | p.2 ∈ Bᶜ}).toReal := by
    simp [E]
  have hfst : (joint.toOuterMeasure {p : α × β | p.1 ∈ Aᶜ}).toReal =
      (μ₁.toOuterMeasure Aᶜ).toReal := by
    have hmfst : joint.map Prod.fst = μ₁ := PMF.map_fst_bind_pair μ₁ (fun _ => μ₂)
    rw [← hmfst, toOuterMeasure_map_toReal_general]
    rfl
  have hsnd : (joint.toOuterMeasure {p : α × β | p.2 ∈ Bᶜ}).toReal =
      (μ₂.toOuterMeasure Bᶜ).toReal := by
    have hmsnd : joint.map Prod.snd = μ₂ := by
      simp only [joint, PMF.map_bind, PMF.map_comp]
      change μ₁.bind (fun _ => μ₂.map id) = μ₂
      rw [PMF.map_id, PMF.bind_const]
    rw [← hmsnd, toOuterMeasure_map_toReal_general]
    rfl
  linarith

private theorem toOuterMeasure_pi_forall_ge_one_sub {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Finite (α i)] (p : ∀ i, PMF (α i)) (C : ∀ i, Set (α i)) :
    1 - ∑ i : ι, ((p i).toOuterMeasure (C i)ᶜ).toReal ≤
      ((PMF.pi p).toOuterMeasure {v : ∀ i, α i | ∀ i, v i ∈ C i}).toReal := by
  classical
  have hcompl := PMF.toOuterMeasure_toReal_add_compl (PMF.pi p)
    {v : ∀ i, α i | ∀ i, v i ∈ C i}
  suffices hbad :
      ((PMF.pi p).toOuterMeasure {v : ∀ i, α i | ∀ i, v i ∈ C i}ᶜ).toReal ≤
        ∑ i : ι, ((p i).toOuterMeasure (C i)ᶜ).toReal by
    linarith
  have hsub : {v : ∀ i, α i | ∀ i, v i ∈ C i}ᶜ ⊆
      ⋃ i ∈ (univ : Finset ι), {v : ∀ i, α i | v i ∈ (C i)ᶜ} := by
    intro v hv
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hv
    push Not at hv
    obtain ⟨i, hi⟩ := hv
    exact Set.mem_biUnion (mem_univ i) hi
  have hle1 := toOuterMeasure_toReal_mono (PMF.pi p) hsub
  have hle2 := PMF.toOuterMeasure_toReal_biUnion_finset_le (PMF.pi p) (univ : Finset ι)
    (fun i => {v : ∀ j, α j | v i ∈ (C i)ᶜ})
  have hterm : ∀ i : ι,
      ((PMF.pi p).toOuterMeasure {v : ∀ j, α j | v i ∈ (C i)ᶜ}).toReal =
        ((p i).toOuterMeasure (C i)ᶜ).toReal := by
    intro i
    have hm : (PMF.pi p).map (fun v => v i) = p i := PMF.pi_map_eval p i
    rw [← hm, toOuterMeasure_map_toReal_general]
    rfl
  calc ((PMF.pi p).toOuterMeasure {v : ∀ i, α i | ∀ i, v i ∈ C i}ᶜ).toReal
      ≤ ∑ i ∈ univ, ((PMF.pi p).toOuterMeasure {v : ∀ j, α j | v i ∈ (C i)ᶜ}).toReal :=
        hle1.trans hle2
    _ = ∑ i : ι, ((p i).toOuterMeasure (C i)ᶜ).toReal :=
        sum_congr rfl fun i _ => hterm i

private theorem toOuterMeasure_piFin_forall_ge_one_sub {k : ℕ} {α : Type*}
    (p : Fin k → PMF α) (C : Fin k → Set α) :
    1 - ∑ i : Fin k, ((p i).toOuterMeasure (C i)ᶜ).toReal ≤
      ((PMF.piFin p).toOuterMeasure {v : Fin k → α | ∀ i, v i ∈ C i}).toReal := by
  have hcompl := PMF.toOuterMeasure_toReal_add_compl (PMF.piFin p)
    {v : Fin k → α | ∀ i, v i ∈ C i}
  suffices hbad :
      ((PMF.piFin p).toOuterMeasure {v : Fin k → α | ∀ i, v i ∈ C i}ᶜ).toReal ≤
        ∑ i : Fin k, ((p i).toOuterMeasure (C i)ᶜ).toReal by
    linarith
  have hsub : {v : Fin k → α | ∀ i, v i ∈ C i}ᶜ ⊆
      ⋃ i ∈ (univ : Finset (Fin k)), {v : Fin k → α | v i ∈ (C i)ᶜ} := by
    intro v hv
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hv
    push Not at hv
    obtain ⟨i, hi⟩ := hv
    exact Set.mem_biUnion (mem_univ i) hi
  have hle1 := toOuterMeasure_toReal_mono (PMF.piFin p) hsub
  have hle2 := PMF.toOuterMeasure_toReal_biUnion_finset_le (PMF.piFin p) (univ : Finset (Fin k))
    (fun i => {v : Fin k → α | v i ∈ (C i)ᶜ})
  have hterm : ∀ i : Fin k,
      ((PMF.piFin p).toOuterMeasure {v : Fin k → α | v i ∈ (C i)ᶜ}).toReal =
        ((p i).toOuterMeasure (C i)ᶜ).toReal := by
    intro i
    have hm : (PMF.piFin p).map (fun v => v i) = p i := PMF.piFin_map_eval p i
    rw [← hm, toOuterMeasure_map_toReal_general]
    rfl
  calc ((PMF.piFin p).toOuterMeasure {v : Fin k → α | ∀ i, v i ∈ C i}ᶜ).toReal
      ≤ ∑ i ∈ univ, ((PMF.piFin p).toOuterMeasure {v : Fin k → α | v i ∈ (C i)ᶜ}).toReal :=
        hle1.trans hle2
    _ = ∑ i : Fin k, ((p i).toOuterMeasure (C i)ᶜ).toReal :=
        sum_congr rfl fun i _ => hterm i

/-! ### Exact `θ`-Invariance Under Keyed-Permutation Inversion -/

/-- Exact match-probability symmetry between a keyed permutation `P` and its inverse `P⁻¹`:
`Pr_{k, y}[P_k⁻¹(y) ⊕ P_{k ⊕ a₁}⁻¹(y ⊕ b) = a₂] = Pr_{k, x}[P_k(x) ⊕ P_{k ⊕ a₁}(x ⊕ a₂) = b]`. -/
theorem matchProb_keyedPermInvAsFun {m n : ℕ}
    (P : BitString m → Equiv.Perm (BitString n))
    (a₁ : BitString m) (a₂ b : BitString n) :
    matchProb (keyedPermInvAsFun P) (Fin.append a₁ b) a₂ =
      matchProb (keyedPermAsFun P) (Fin.append a₁ a₂) b := by
  rw [matchProb_eq_card_div, matchProb_eq_card_div]
  congr 1
  congr 1
  let e : Equiv.Perm (BitString (m + n)) :=
    { toFun := fun z => Fin.append (fstBits z) (P (fstBits z) (sndBits z))
      invFun := fun w => Fin.append (fstBits w) ((P (fstBits w)).symm (sndBits w))
      left_inv := fun z => by simp [append_fstBits_sndBits]
      right_inv := fun w => by simp [append_fstBits_sndBits] }
  have hbij : ∀ z : BitString (m + n),
      (keyedPermInvAsFun P (e z) + keyedPermInvAsFun P (e z + Fin.append a₁ b) = a₂) ↔
        (keyedPermAsFun P z + keyedPermAsFun P (z + Fin.append a₁ a₂) = b) := by
    intro z
    set k := fstBits z
    set x := sndBits z
    have hz : z = Fin.append k x := (append_fstBits_sndBits z).symm
    have hadd1 : z + Fin.append a₁ a₂ = Fin.append (k + a₁) (x + a₂) := by
      rw [hz]
      ext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp [Fin.append_left, Fin.append_right]
    have hadd2 : e z + Fin.append a₁ b = Fin.append (k + a₁) (P k x + b) := by
      change Fin.append k (P k x) + Fin.append a₁ b = Fin.append (k + a₁) (P k x + b)
      ext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp [Fin.append_left, Fin.append_right]
    have hez : e z = Fin.append k (P k x) := rfl
    rw [hadd2, hez, hadd1, keyedPermInvAsFun_append, keyedPermInvAsFun_append,
      Equiv.symm_apply_apply]
    have hzk : keyedPermAsFun P z = P k x := by rw [hz, keyedPermAsFun_append]
    rw [hzk, keyedPermAsFun_append]
    constructor
    · intro h
      have h1 : (P (k + a₁)).symm (P k x + b) = x + a₂ := by
        calc (P (k + a₁)).symm (P k x + b)
            = x + (x + (P (k + a₁)).symm (P k x + b)) := (BitString.add_cancel_left _ _).symm
          _ = x + a₂ := by rw [h]
      have h2 : P (k + a₁) (x + a₂) = P k x + b := by
        rw [← h1, Equiv.apply_symm_apply]
      rw [h2, BitString.add_cancel_left]
    · intro h
      have h1 : P (k + a₁) (x + a₂) = P k x + b := by
        calc P (k + a₁) (x + a₂)
            = P k x + (P k x + P (k + a₁) (x + a₂)) := (BitString.add_cancel_left _ _).symm
          _ = P k x + b := by rw [h]
      have h2 : (P (k + a₁)).symm (P k x + b) = x + a₂ := by
        rw [← h1, Equiv.symm_apply_apply]
      rw [h2, BitString.add_cancel_left]
  symm
  refine Finset.card_nbij' (fun z => e z) (fun w => e.symm w) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hz ⊢
    exact (hbij z).mpr hz
  · intro w hw
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hw ⊢
    exact (hbij (e.symm w)).mp (by simpa using hw)
  · intro z _; exact e.left_inv z
  · intro w _; exact e.right_inv w

/-- Linear structure spaces of `P` and `P⁻¹` correspond bijectively via
`(a₁, a₂; b) ↔ (a₁, b; a₂)`. -/
theorem mem_linearStructureSpace_keyedPermInv_iff {m n : ℕ}
    (P : BitString m → Equiv.Perm (BitString n))
    (a₁ : BitString m) (a₂ b : BitString n) :
    (Fin.append a₁ b, a₂) ∈ linearStructureSpace (keyedPermInvAsFun P) ↔
      (Fin.append a₁ a₂, b) ∈ linearStructureSpace (keyedPermAsFun P) := by
  rw [← matchProb_eq_one_iff, ← matchProb_eq_one_iff, matchProb_keyedPermInvAsFun]

/-- **Exact `θ`-invariance under inversion**: for every keyed permutation family
`P : BitString m → Equiv.Perm (BitString n)`, `θ(P⁻¹) = θ(P)`. -/
theorem findStructTheta_keyedPermInvAsFun {m n : ℕ}
    (P : BitString m → Equiv.Perm (BitString n)) :
    findStructTheta (keyedPermInvAsFun P) = findStructTheta (keyedPermAsFun P) := by
  refine le_antisymm ?_ ?_
  · rw [findStructTheta_le_iff _ (findStructTheta_nonneg _)]
    intro ⟨u, a₂⟩ hnot
    have hu : u = Fin.append (fstBits u) (sndBits u) := (append_fstBits_sndBits u).symm
    rw [hu] at hnot ⊢
    rw [matchProb_keyedPermInvAsFun]
    have hnot' : (Fin.append (fstBits u) a₂, sndBits u) ∉
        linearStructureSpace (keyedPermAsFun P) := by
      rwa [← mem_linearStructureSpace_keyedPermInv_iff]
    exact matchProb_le_findStructTheta (keyedPermAsFun P) hnot'
  · rw [findStructTheta_le_iff _ (findStructTheta_nonneg _)]
    intro ⟨u, b⟩ hnot
    have hu : u = Fin.append (fstBits u) (sndBits u) := (append_fstBits_sndBits u).symm
    rw [hu] at hnot ⊢
    rw [← matchProb_keyedPermInvAsFun]
    have hnot' : (Fin.append (fstBits u) b, sndBits u) ∉
        linearStructureSpace (keyedPermInvAsFun P) := by
      rwa [mem_linearStructureSpace_keyedPermInv_iff]
    exact matchProb_le_findStructTheta (keyedPermInvAsFun P) hnot'

/-- For an iterated block cipher `E`, `cipherSplitTheta E.toRoundBlockCipher ≤ e₀` whenever
`cipherTheta E ≤ e₀` (since both `r₁` and `r - r₁` range over `1, …, r - 1`). -/
theorem cipherSplitTheta_toRoundBlockCipher_le {m n r : ℕ}
    (E : IteratedBlockCipher m n r) {e₀ : ℝ} (he₀ : cipherTheta E ≤ e₀) :
    cipherSplitTheta E.toRoundBlockCipher ≤ e₀ := by
  rw [cipherSplitTheta_le_iff _ ((cipherTheta_nonneg E).trans he₀)]
  intro j
  constructor
  · have hpref :
        keyedPermAsFun (E.toRoundBlockCipher.prefixPerm (splitIndex j) (splitIndex_le j)) =
          keyedPermAsFun (E.reducedPerm (splitIndex j)) := by
      funext z
      have hz : z = Fin.append (fstBits z) (sndBits z) := (append_fstBits_sndBits z).symm
      rw [hz, keyedPermAsFun_append, keyedPermAsFun_append, E.prefixPerm_eq_reducedPerm]
    rw [hpref]
    exact (findStructTheta_le_cipherTheta E j).trans he₀
  · have hr2_lt : r - splitIndex j - 1 < r - 1 := by
      have := splitIndex_pos j; have := splitIndex_lt j; omega
    let j' : Fin (r - 1) := ⟨r - splitIndex j - 1, hr2_lt⟩
    have hidx : splitIndex j' = r - splitIndex j := by
      simp only [j', splitIndex_eq]
      have := splitIndex_lt j
      omega
    have hsuff : keyedPermAsFun (E.toRoundBlockCipher.suffixPerm (splitIndex j)) =
        keyedPermAsFun (E.reducedPerm (splitIndex j')) := by
      funext z
      have hz : z = Fin.append (fstBits z) (sndBits z) := (append_fstBits_sndBits z).symm
      rw [hz, keyedPermAsFun_append, keyedPermAsFun_append,
        E.suffixPerm_eq_reducedPerm (splitIndex_le j), hidx]
    rw [hsuff]
    exact (findStructTheta_le_cipherTheta E j').trans he₀

/-! ### Section 3.2: Probability-1 Differentials, Miss-in-the-Middle, and Theorem 3 -/

/-- `((0^m, Δx), Δy)` is a linear structure duad of `P : 𝔽₂^m × 𝔽₂^n → 𝔽₂^n` iff `(Δx, Δy)` is a
probability-1 differential of `P` (`main.tex:299-305`). -/
theorem mem_linearStructureSpace_zero_key_iff {m n : ℕ}
    (P : BitString m → Equiv.Perm (BitString n)) (Δx Δy : BitString n) :
    (Fin.append (0 : BitString m) Δx, Δy) ∈ linearStructureSpace (keyedPermAsFun P) ↔
      IsProbOneDiff (fun k x => P k x) Δx Δy := by
  rw [mem_linearStructureSpace_iff, isProbOneDiff_iff]
  constructor
  · intro h k x
    have hkx := h (Fin.append k x)
    have hadd : Fin.append k x + Fin.append (0 : BitString m) Δx = Fin.append k (x + Δx) := by
      ext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp [Fin.append_left, Fin.append_right]
    rw [hadd, keyedPermAsFun_append, keyedPermAsFun_append] at hkx
    exact hkx
  · intro h z
    have hz : z = Fin.append (fstBits z) (sndBits z) := (append_fstBits_sndBits z).symm
    have hadd : z + Fin.append (0 : BitString m) Δx = Fin.append (fstBits z) (sndBits z + Δx) := by
      nth_rw 1 [hz]
      ext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp [Fin.append_left, Fin.append_right]
    have hzk : keyedPermAsFun P z = P (fstBits z) (sndBits z) := by
      nth_rw 1 [hz]
      rw [keyedPermAsFun_append]
    rw [hadd, keyedPermAsFun_append, hzk]
    exact h (fstBits z) (sndBits z)

/-- Same zero-key equivalence for the inverse keyed permutation `P⁻¹`. -/
theorem mem_linearStructureSpace_inv_zero_key_iff {m n : ℕ}
    (P : BitString m → Equiv.Perm (BitString n)) (Δx Δy : BitString n) :
    (Fin.append (0 : BitString m) Δx, Δy) ∈ linearStructureSpace (keyedPermInvAsFun P) ↔
      IsProbOneDiff (fun k x => (P k).symm x) Δx Δy := by
  rw [keyedPermInvAsFun_eq]
  exact mem_linearStructureSpace_zero_key_iff (fun k => (P k).symm) Δx Δy

/-- Equivalence between solving Eq. (7) with `k = 0^m` in `m + 2n` unknowns and solving the
reduced `2n`-unknown linear system (`main.tex:401-405`). -/
theorem reduced_linear_system_equiv {m n d k : ℕ}
    (γs : Fin k → BitString (m + n) × BitString d) (Δx : BitString n) (Δy : BitString d) :
    (Fin.append (0 : BitString m) Δx, Δy) ∈ pairOrthogonalSubgroup γs ↔
      ∀ j : Fin k, pairDot (sndBits (γs j).1, (γs j).2) (Δx, Δy) = false := by
  rw [mem_pairOrthogonalSubgroup_iff]
  refine forall_congr' fun j => ?_
  rw [pairDot_apply, pairDot_apply]
  have h1 : (γs j).1 ⬝ᵥ Fin.append (0 : BitString m) Δx = sndBits (γs j).1 ⬝ᵥ Δx := by
    have hsplit : (γs j).1 = Fin.append (fstBits (γs j).1) (sndBits (γs j).1) :=
      (append_fstBits_sndBits _).symm
    nth_rw 1 [hsplit]
    rw [append_dotProduct_append, pairDot_apply, dotProduct_zero, zero_add]
  rw [h1]

/-- **Miss-in-the-middle soundness** (`main.tex:271-278`):
if `(Δx₁, Δy₁)` is a probability-1 differential of `E⁽ʳ¹⁾`, `(Δx₂, Δy₂)` is a probability-1
differential of `(E⁽ʳ²⁾)⁻¹`, and `Δy₁ ≠ Δy₂`, then `(Δx₁, Δx₂)` is an impossible differential
of `E⁽ʳ⁾ = E⁽ʳ²⁾ ∘ E⁽ʳ¹⁾`. -/
theorem isImpoDiff_of_probOneDiff {m n r : ℕ} (E : RoundBlockCipher m n r)
    {r₁ : ℕ} (hr₁ : r₁ ≤ r) {Δx₁ Δy₁ Δx₂ Δy₂ : BitString n}
    (h1 : IsProbOneDiff (fun k x => E.prefixPerm r₁ hr₁ k x) Δx₁ Δy₁)
    (h2 : IsProbOneDiff (fun k x => (E.suffixPerm r₁ k).symm x) Δx₂ Δy₂)
    (hne : Δy₁ ≠ Δy₂) :
    IsImpoDiff (fun k x => E.fullPerm k x) Δx₁ Δx₂ := by
  rw [isImpoDiff_iff]
  intro k x heq
  apply hne
  set y := E.fullPerm k x
  have hfull1 : E.fullPerm k (x + Δx₁) = y + Δx₂ := by
    have hcomm : E.fullPerm k x + E.fullPerm k (x + Δx₁) = Δx₂ := by
      simpa only [add_comm Δx₁ x] using heq
    calc E.fullPerm k (x + Δx₁)
        = y + (y + E.fullPerm k (x + Δx₁)) := (BitString.add_cancel_left _ _).symm
      _ = y + Δx₂ := by rw [hcomm]
  have hmid1 : (E.suffixPerm r₁ k).symm (y + Δx₂) = E.prefixPerm r₁ hr₁ k (x + Δx₁) := by
    rw [← hfull1, E.fullPerm_apply hr₁ k (x + Δx₁), Equiv.symm_apply_apply]
  have hmid0 : (E.suffixPerm r₁ k).symm y = E.prefixPerm r₁ hr₁ k x := by
    change (E.suffixPerm r₁ k).symm (E.fullPerm k x) = _
    rw [E.fullPerm_apply hr₁ k x, Equiv.symm_apply_apply]
  have h1' := (isProbOneDiff_iff _ _ _).mp h1 k x
  have h2' := (isProbOneDiff_iff _ _ _).mp h2 k y
  rw [← h1', ← h2', hmid1, hmid0]

/-- When both `FindStruct` calls at split `j` return the exact linear structure spaces, every
pair output at split `j` is an impossible differential of `E⁽ʳ⁾`. -/
theorem missInTheMiddlePairs_subset_isImpoDiff {m n r : ℕ} (E : RoundBlockCipher m n r)
    (j : Fin (r - 1)) :
    ∀ p ∈ missInTheMiddlePairs
      (linearStructureSpace (keyedPermAsFun (E.prefixPerm (splitIndex j) (splitIndex_le j))))
      (linearStructureSpace (keyedPermInvAsFun (E.suffixPerm (splitIndex j)))),
      IsImpoDiff (fun k x => E.fullPerm k x) p.1 p.2 := by
  rintro ⟨Δx₁, Δx₂⟩ hp
  rw [mem_missInTheMiddlePairs_iff] at hp
  obtain ⟨_, _, Δy₁, Δy₂, h1, h2, hne⟩ := hp
  rw [mem_linearStructureSpace_zero_key_iff] at h1
  rw [mem_linearStructureSpace_inv_zero_key_iff] at h2
  exact isImpoDiff_of_probOneDiff E (splitIndex_le j) h1 h2 hne

/-- **Theorem 3 (general round-dependent cipher, per-split)** (`main.tex:359-361`):
for any `RoundBlockCipher m n r` with `Θ_split(E) ≤ e₀` and any split `1 ≤ r₁ ≤ r - 1`,
every pair `(Δx₁, Δx₂)` output at split `r₁` by Algorithm `FindImpoDiff` is an impossible
differential of `E⁽ʳ⁾` with probability at least `1 - 2 * (2 * ((1 + e₀) / 2)^c)^{2n + m}`. -/
theorem theorem_3_findImpoDiff_split_general {m n r : ℕ} (E : RoundBlockCipher m n r)
    (e₀ : ℝ) (he₀ : cipherSplitTheta E ≤ e₀) (c : ℕ) (j : Fin (r - 1)) :
    1 - 2 * (2 * ((1 + e₀) / 2) ^ c) ^ (2 * n + m) ≤
      ((findImpoDiffSplitDist E c j).toOuterMeasure
        {S | ∀ p ∈ S, IsImpoDiff (fun k x => E.fullPerm k x) p.1 p.2}).toReal := by
  let F₁ := keyedPermAsFun (E.prefixPerm (splitIndex j) (splitIndex_le j))
  let F₂ := keyedPermInvAsFun (E.suffixPerm (splitIndex j))
  have hθ₁ : findStructTheta F₁ ≤ e₀ :=
    (prefix_theta_le_cipherSplitTheta E j).trans he₀
  have hθ₂ : findStructTheta F₂ ≤ e₀ := by
    have hs := (suffix_theta_le_cipherSplitTheta E j).trans he₀
    rwa [← findStructTheta_keyedPermInvAsFun] at hs
  have h1 := theorem_2_findStruct_prob F₁ e₀ hθ₁ c
  have h2 := theorem_2_findStruct_prob F₂ e₀ hθ₂ c
  have hdim : m + n + n = 2 * n + m := by omega
  rw [hdim] at h1 h2
  have hc1 := PMF.toOuterMeasure_toReal_add_compl (findStructOutputDist F₁ c)
    {L | L = linearStructureSpace F₁}
  have hc2 := PMF.toOuterMeasure_toReal_add_compl (findStructOutputDist F₂ c)
    {L | L = linearStructureSpace F₂}
  have hbad1 : ((findStructOutputDist F₁ c).toOuterMeasure
      {L | L = linearStructureSpace F₁}ᶜ).toReal ≤ (2 * ((1 + e₀) / 2) ^ c) ^ (2 * n + m) := by
    linarith
  have hbad2 : ((findStructOutputDist F₂ c).toOuterMeasure
      {L | L = linearStructureSpace F₂}ᶜ).toReal ≤ (2 * ((1 + e₀) / 2) ^ c) ^ (2 * n + m) := by
    linarith
  rw [findImpoDiffSplitDist_eq]
  have hbind := toOuterMeasure_bind_map_ge_one_sub
    (findStructOutputDist F₁ c) (findStructOutputDist F₂ c) missInTheMiddlePairs
    {L | L = linearStructureSpace F₁} {L | L = linearStructureSpace F₂}
    {S | ∀ p ∈ S, IsImpoDiff (fun k x => E.fullPerm k x) p.1 p.2}
    (fun L₁ hL₁ L₂ hL₂ => by
      simp only [Set.mem_ofPred_eq] at hL₁ hL₂ ⊢
      subst hL₁; subst hL₂
      exact missInTheMiddlePairs_subset_isImpoDiff E j)
  linarith

/-- **Theorem 3 (iterated cipher, per-split — exact paper statement)** (`main.tex:359-361`):
if an iterated `r`-round block cipher `E⁽ʳ⁾` with key length `m` and block size `n` satisfies
`Θ(E⁽ʳ⁾) ≤ e₀`, then at each split `1 ≤ r₁ ≤ r - 1` of Algorithm `FindImpoDiff` with parameter
`c`, every output pair `(Δx₁, Δx₂)` is an impossible differential of `E⁽ʳ⁾` with probability at
least `1 - 2 * (2 * ((1 + e₀) / 2)^c)^{2n + m}`. -/
theorem theorem_3_findImpoDiff_split {m n r : ℕ} (E : IteratedBlockCipher m n r)
    (e₀ : ℝ) (he₀ : cipherTheta E ≤ e₀) (c : ℕ) (j : Fin (r - 1)) :
    1 - 2 * (2 * ((1 + e₀) / 2) ^ c) ^ (2 * n + m) ≤
      ((findImpoDiffSplitDist E.toRoundBlockCipher c j).toOuterMeasure
        {S | ∀ p ∈ S, IsImpoDiff (fun k x => E.toRoundBlockCipher.fullPerm k x) p.1 p.2}).toReal :=
  theorem_3_findImpoDiff_split_general E.toRoundBlockCipher e₀
    (cipherSplitTheta_toRoundBlockCipher_le E he₀) c j

/-- **Theorem 3 (all-splits simultaneous union bound, general cipher)** (`main.tex:359-361`):
simultaneously over all `r - 1` splits `r₁ = 1, …, r - 1`, every pair output by Algorithm
`FindImpoDiff` is an impossible differential of `E⁽ʳ⁾` with probability at least
`1 - 2 * (r - 1) * (2 * ((1 + e₀) / 2)^c)^{2n + m}`. -/
theorem theorem_3_findImpoDiff_all_splits_general {m n r : ℕ} (E : RoundBlockCipher m n r)
    (e₀ : ℝ) (he₀ : cipherSplitTheta E ≤ e₀) (c : ℕ) :
    1 - 2 * ((r - 1 : ℕ) : ℝ) * (2 * ((1 + e₀) / 2) ^ c) ^ (2 * n + m) ≤
      ((findImpoDiffAllDist E c).toOuterMeasure
        {S | ∀ p ∈ S, IsImpoDiff (fun k x => E.fullPerm k x) p.1 p.2}).toReal := by
  let Good : Set (Set (BitString n × BitString n)) :=
    {S | ∀ p ∈ S, IsImpoDiff (fun k x => E.fullPerm k x) p.1 p.2}
  rw [findImpoDiffAllDist_eq, toOuterMeasure_map_toReal_general]
  have hpre :
      {v : Fin (r - 1) → Set (BitString n × BitString n) | ∀ j, v j ∈ Good} ⊆
        (fun outs => ⋃ j : Fin (r - 1), outs j) ⁻¹' Good := by
    intro v hv p hp
    simp only [Set.mem_iUnion] at hp
    obtain ⟨j, hj⟩ := hp
    exact hv j p hj
  have hmono := toOuterMeasure_toReal_mono (PMF.piFin fun j => findImpoDiffSplitDist E c j) hpre
  have hpi := toOuterMeasure_piFin_forall_ge_one_sub
    (fun j : Fin (r - 1) => findImpoDiffSplitDist E c j) (fun _ => Good)
  have hterm : ∀ j : Fin (r - 1),
      ((findImpoDiffSplitDist E c j).toOuterMeasure Goodᶜ).toReal ≤
        2 * (2 * ((1 + e₀) / 2) ^ c) ^ (2 * n + m) := by
    intro j
    have hj := theorem_3_findImpoDiff_split_general E e₀ he₀ c j
    have hc := PMF.toOuterMeasure_toReal_add_compl (findImpoDiffSplitDist E c j) Good
    linarith
  have hsum :
      ∑ j : Fin (r - 1), ((findImpoDiffSplitDist E c j).toOuterMeasure Goodᶜ).toReal ≤
        2 * ((r - 1 : ℕ) : ℝ) * (2 * ((1 + e₀) / 2) ^ c) ^ (2 * n + m) := by
    calc ∑ j : Fin (r - 1), ((findImpoDiffSplitDist E c j).toOuterMeasure Goodᶜ).toReal
        ≤ ∑ _j : Fin (r - 1), (2 * (2 * ((1 + e₀) / 2) ^ c) ^ (2 * n + m)) :=
          sum_le_sum fun j _ => hterm j
      _ = ((r - 1 : ℕ) : ℝ) * (2 * (2 * ((1 + e₀) / 2) ^ c) ^ (2 * n + m)) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 2 * ((r - 1 : ℕ) : ℝ) * (2 * ((1 + e₀) / 2) ^ c) ^ (2 * n + m) := by ring
  linarith

/-- **Theorem 3 (all-splits simultaneous union bound, iterated cipher)** (`main.tex:359-361`). -/
theorem theorem_3_findImpoDiff_all_splits {m n r : ℕ} (E : IteratedBlockCipher m n r)
    (e₀ : ℝ) (he₀ : cipherTheta E ≤ e₀) (c : ℕ) :
    1 - 2 * ((r - 1 : ℕ) : ℝ) * (2 * ((1 + e₀) / 2) ^ c) ^ (2 * n + m) ≤
      ((findImpoDiffAllDist E.toRoundBlockCipher c).toOuterMeasure
        {S | ∀ p ∈ S, IsImpoDiff (fun k x => E.toRoundBlockCipher.fullPerm k x) p.1 p.2}).toReal :=
  theorem_3_findImpoDiff_all_splits_general E.toRoundBlockCipher e₀
    (cipherSplitTheta_toRoundBlockCipher_le E he₀) c

/-- **Unconditional completeness of Algorithm `FindImpoDiff`** (`main.tex:365`):
regardless of `Θ(E⁽ʳ⁾)`, every impossible differential `(Δx₁, Δx₂)` (`Δx₁, Δx₂ ≠ 0`) linked by
probability-1 differentials of `E⁽ʳ¹⁾` and `(E⁽ʳ²⁾)⁻¹` at split `j` is always output. -/
theorem findImpoDiff_split_complete {m n r : ℕ} (E : RoundBlockCipher m n r)
    (c : ℕ) (j : Fin (r - 1)) {Δx₁ Δy₁ Δx₂ Δy₂ : BitString n}
    (hx₁ : Δx₁ ≠ 0) (hx₂ : Δx₂ ≠ 0) (hy : Δy₁ ≠ Δy₂)
    (h1 : IsProbOneDiff (fun k x => E.prefixPerm (splitIndex j) (splitIndex_le j) k x) Δx₁ Δy₁)
    (h2 : IsProbOneDiff (fun k x => (E.suffixPerm (splitIndex j) k).symm x) Δx₂ Δy₂)
    {S : Set (BitString n × BitString n)} (hS : S ∈ (findImpoDiffSplitDist E c j).support) :
    (Δx₁, Δx₂) ∈ S := by
  rw [findImpoDiffSplitDist_eq, PMF.mem_support_bind_iff] at hS
  obtain ⟨L₁, hL₁, hS⟩ := hS
  rw [PMF.mem_support_map_iff] at hS
  obtain ⟨L₂, hL₂, rfl⟩ := hS
  have hsub1 := theorem_2_findStruct_subset _ c hL₁
  have hsub2 := theorem_2_findStruct_subset _ c hL₂
  rw [mem_missInTheMiddlePairs_iff]
  exact ⟨hx₁, hx₂, Δy₁, Δy₂, hsub1 ((mem_linearStructureSpace_zero_key_iff _ _ _).mpr h1),
    hsub2 ((mem_linearStructureSpace_inv_zero_key_iff _ _ _).mpr h2), hy⟩

/-- Unconditional completeness for the full output set of Algorithm `FindImpoDiff`
(`main.tex:365`). -/
theorem findImpoDiff_all_complete {m n r : ℕ} (E : RoundBlockCipher m n r)
    (c : ℕ) (j : Fin (r - 1)) {Δx₁ Δy₁ Δx₂ Δy₂ : BitString n}
    (hx₁ : Δx₁ ≠ 0) (hx₂ : Δx₂ ≠ 0) (hy : Δy₁ ≠ Δy₂)
    (h1 : IsProbOneDiff (fun k x => E.prefixPerm (splitIndex j) (splitIndex_le j) k x) Δx₁ Δy₁)
    (h2 : IsProbOneDiff (fun k x => (E.suffixPerm (splitIndex j) k).symm x) Δx₂ Δy₂)
    {S : Set (BitString n × BitString n)} (hS : S ∈ (findImpoDiffAllDist E c).support) :
    (Δx₁, Δx₂) ∈ S := by
  rw [findImpoDiffAllDist_eq, PMF.mem_support_map_iff] at hS
  obtain ⟨outs, houts, rfl⟩ := hS
  have hj : outs j ∈ (findImpoDiffSplitDist E c j).support :=
    (PMF.mem_support_piFin_iff _ outs).mp houts j
  exact Set.mem_iUnion.mpr ⟨j, findImpoDiff_split_complete E c j hx₁ hx₂ hy h1 h2 hj⟩

/-! ### Section 4.1: Truncated Differentials, `FindImpoDiff2`, and Repaired Theorem 4 -/

/-- Two truncated differences contradict iff their full-difference sets `Ω_α, Ω_{α'}` are disjoint
(`main.tex:431`). -/
theorem truncatedContradict_iff_disjoint {n : ℕ} (α α' : TruncatedDiff n) :
    TruncatedContradict α α' ↔ Disjoint (truncatedSet α) (truncatedSet α') := by
  rw [truncatedContradict_iff, Finset.disjoint_left]
  constructor
  · rintro ⟨i, b₁, b₂, h1, h2, hne⟩ Δx hΔ1 hΔ2
    rw [mem_truncatedSet_iff] at hΔ1 hΔ2
    have e1 : Δx i = b₁ := hΔ1 i b₁ h1
    have e2 : Δx i = b₂ := hΔ2 i b₂ h2
    exact hne (e1.symm.trans e2)
  · intro hdisj
    by_contra hno
    push Not at hno
    let Δx : BitString n := fun i =>
      match α i, α' i with
      | some b, _ => b
      | none, some b => b
      | none, none => false
    have h1 : Δx ∈ truncatedSet α := by
      rw [mem_truncatedSet_iff]
      intro i b hb
      simp [Δx, hb]
    have h2 : Δx ∈ truncatedSet α' := by
      rw [mem_truncatedSet_iff]
      intro i b hb
      cases ha : α i with
      | none => simp [Δx, ha, hb]
      | some b₁ =>
        have heq := hno i b₁ b ha hb
        simp [Δx, ha, heq]
    exact hdisj h1 h2

/-- A truncated differential `(α, β)` has conditional probability `1` iff it is a probability-1
truncated differential (`main.tex:433-438`). -/
theorem truncatedDiffProb_eq_one_iff {m n : ℕ}
    (E : BitString m → BitString n → BitString n) (α β : TruncatedDiff n) :
    truncatedDiffProb E α β = 1 ↔ IsProbOneTruncatedDiff E α β := by
  rw [truncatedDiffProb_eq, isProbOneTruncatedDiff_iff]
  have hpos_card : 0 < (truncatedSet α).card := card_pos.mpr (truncatedSet_nonempty α)
  have hcard_prod : (univ ×ˢ univ ×ˢ truncatedSet α :
      Finset (BitString m × BitString n × BitString n)).card =
      2 ^ m * 2 ^ n * (truncatedSet α).card := by
    rw [card_product, card_product, card_univ, card_univ, BitString.card, BitString.card, mul_assoc]
  have hdenom : (0 : ℝ) < ((2 ^ m * 2 ^ n * (truncatedSet α).card : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 ^ m * 2 ^ n * (truncatedSet α).card by positivity)
  rw [div_eq_one_iff_eq (ne_of_gt hdenom)]
  rw [← hcard_prod, Nat.cast_inj]
  have hsub := filter_subset (fun t : BitString m × BitString n × BitString n =>
    (E t.1 (t.2.1 + t.2.2) + E t.1 t.2.1) ∈ truncatedSet β) (univ ×ˢ univ ×ˢ truncatedSet α)
  constructor
  · intro hcard k x Δx hΔx
    have heq : (univ ×ˢ univ ×ˢ truncatedSet α).filter
        (fun t : BitString m × BitString n × BitString n =>
          (E t.1 (t.2.1 + t.2.2) + E t.1 t.2.1) ∈ truncatedSet β) =
        univ ×ˢ univ ×ˢ truncatedSet α := eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    have hmem : (k, x, Δx) ∈ (univ ×ˢ univ ×ˢ truncatedSet α).filter
        (fun t : BitString m × BitString n × BitString n =>
          (E t.1 (t.2.1 + t.2.2) + E t.1 t.2.1) ∈ truncatedSet β) := by
      rw [heq]
      exact mem_product.mpr ⟨mem_univ k, mem_product.mpr ⟨mem_univ x, hΔx⟩⟩
    exact (mem_filter.mp hmem).2
  · intro h
    have heq : (univ ×ˢ univ ×ˢ truncatedSet α).filter
        (fun t : BitString m × BitString n × BitString n =>
          (E t.1 (t.2.1 + t.2.2) + E t.1 t.2.1) ∈ truncatedSet β) =
        univ ×ˢ univ ×ˢ truncatedSet α := by
      ext ⟨k, x, Δx⟩
      simp only [mem_filter, mem_product, mem_univ, true_and, and_iff_left_iff_imp]
      exact h k x Δx
    rw [heq]

/-- **Component-function miss-in-the-middle soundness** (`main.tex:444`):
if `(Δx₁, b₁)` is a probability-1 differential of `E⁽ʳ¹⁾[i]`, `(Δx₂, b₂)` is a probability-1
differential of `(E⁽ʳ²⁾)⁻¹[i]`, and `b₁ ≠ b₂`, then `(Δx₁, Δx₂)` is an impossible differential
of `E⁽ʳ⁾`. -/
theorem isImpoDiff_of_component_probOneDiff {m n r : ℕ} (E : RoundBlockCipher m n r)
    {r₁ : ℕ} (hr₁ : r₁ ≤ r) (i : Fin n) {Δx₁ Δx₂ : BitString n} {b₁ b₂ : BitString 1}
    (h1 : IsProbOneDiff (fun k x => fun _ : Fin 1 => E.prefixPerm r₁ hr₁ k x i) Δx₁ b₁)
    (h2 : IsProbOneDiff (fun k x => fun _ : Fin 1 => (E.suffixPerm r₁ k).symm x i) Δx₂ b₂)
    (hne : b₁ ≠ b₂) :
    IsImpoDiff (fun k x => E.fullPerm k x) Δx₁ Δx₂ := by
  rw [isImpoDiff_iff]
  intro k x heq
  apply hne
  ext u
  set y := E.fullPerm k x
  have hfull1 : E.fullPerm k (x + Δx₁) = y + Δx₂ := by
    have hcomm : E.fullPerm k x + E.fullPerm k (x + Δx₁) = Δx₂ := by
      simpa only [add_comm Δx₁ x] using heq
    calc E.fullPerm k (x + Δx₁)
        = y + (y + E.fullPerm k (x + Δx₁)) := (BitString.add_cancel_left _ _).symm
      _ = y + Δx₂ := by rw [hcomm]
  have hmid1 : (E.suffixPerm r₁ k).symm (y + Δx₂) = E.prefixPerm r₁ hr₁ k (x + Δx₁) := by
    rw [← hfull1, E.fullPerm_apply hr₁ k (x + Δx₁), Equiv.symm_apply_apply]
  have hmid0 : (E.suffixPerm r₁ k).symm y = E.prefixPerm r₁ hr₁ k x := by
    change (E.suffixPerm r₁ k).symm (E.fullPerm k x) = _
    rw [E.fullPerm_apply hr₁ k x, Equiv.symm_apply_apply]
  have h1' := congrFun ((isProbOneDiff_iff _ _ _).mp h1 k x) u
  have h2' := congrFun ((isProbOneDiff_iff _ _ _).mp h2 k y) u
  simp only [Pi.add_apply] at h1' h2'
  rw [← h1', ← h2', hmid1, hmid0]

/-- **Truncated miss-in-the-middle soundness** (`main.tex:444`):
if `(α, β)` is a probability-1 truncated differential of `E⁽ʳ¹⁾`, `(α', β')` is a probability-1
truncated differential of `(E⁽ʳ²⁾)⁻¹`, and `β` contradicts `β'`, then every
`(Δx₁, Δx₂) ∈ Ω_α × Ω_{α'}` is an impossible differential of `E⁽ʳ⁾`. -/
theorem isImpoDiff_of_probOneTruncatedDiff {m n r : ℕ} (E : RoundBlockCipher m n r)
    {r₁ : ℕ} (hr₁ : r₁ ≤ r) {α β α' β' : TruncatedDiff n}
    (h1 : IsProbOneTruncatedDiff (fun k x => E.prefixPerm r₁ hr₁ k x) α β)
    (h2 : IsProbOneTruncatedDiff (fun k x => (E.suffixPerm r₁ k).symm x) α' β')
    (hcontra : TruncatedContradict β β')
    {Δx₁ Δx₂ : BitString n} (hΔx₁ : Δx₁ ∈ truncatedSet α) (hΔx₂ : Δx₂ ∈ truncatedSet α') :
    IsImpoDiff (fun k x => E.fullPerm k x) Δx₁ Δx₂ := by
  obtain ⟨i, b₁, b₂, hb₁, hb₂, hne⟩ := (truncatedContradict_iff β β').mp hcontra
  refine isImpoDiff_of_component_probOneDiff E hr₁ i
    (b₁ := fun _ => b₁) (b₂ := fun _ => b₂) ?_ ?_ (fun heq => hne (congrFun heq 0))
  · rw [isProbOneDiff_iff]
    intro k x
    ext u
    have hmem := (mem_truncatedSet_iff β _).mp
      ((isProbOneTruncatedDiff_iff _ _ _).mp h1 k x Δx₁ hΔx₁)
    exact hmem i b₁ hb₁
  · rw [isProbOneDiff_iff]
    intro k y
    ext u
    have hmem := (mem_truncatedSet_iff β' _).mp
      ((isProbOneTruncatedDiff_iff _ _ _).mp h2 k y Δx₂ hΔx₂)
    exact hmem i b₂ hb₂

/-- Zero-key linear structure equivalence for 1-bit component functions `E[i]`. -/
theorem mem_linearStructureSpace_componentFun_zero_key_iff {m n : ℕ}
    (P : BitString m → Equiv.Perm (BitString n)) (i : Fin n)
    (Δx : BitString n) (b : BitString 1) :
    (Fin.append (0 : BitString m) Δx, b) ∈ linearStructureSpace (componentFun P i) ↔
      IsProbOneDiff (fun k x => fun _ : Fin 1 => P k x i) Δx b := by
  rw [mem_linearStructureSpace_iff, isProbOneDiff_iff]
  constructor
  · intro h k x
    have hkx := h (Fin.append k x)
    have hadd : Fin.append k x + Fin.append (0 : BitString m) Δx = Fin.append k (x + Δx) := by
      ext j
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;>
        simp [Fin.append_left, Fin.append_right]
    ext u
    have hkx' := congrFun hkx u
    rw [hadd] at hkx'
    simpa only [Pi.add_apply, componentFun_append] using hkx'
  · intro h z
    have hz : z = Fin.append (fstBits z) (sndBits z) := (append_fstBits_sndBits z).symm
    have hadd : z + Fin.append (0 : BitString m) Δx = Fin.append (fstBits z) (sndBits z + Δx) := by
      nth_rw 1 [hz]
      ext j
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;>
        simp [Fin.append_left, Fin.append_right]
    ext u
    have h' := congrFun (h (fstBits z) (sndBits z)) u
    have hzk : componentFun P i z u = P (fstBits z) (sndBits z) i := by
      nth_rw 1 [hz]
      rw [componentFun_append]
    simp only [Pi.add_apply] at h' ⊢
    rw [hadd, componentFun_append, hzk]
    exact h'

/-- Zero-key linear structure equivalence for 1-bit inverse component functions `E⁻¹[i]`. -/
theorem mem_linearStructureSpace_componentInvFun_zero_key_iff {m n : ℕ}
    (P : BitString m → Equiv.Perm (BitString n)) (i : Fin n)
    (Δx : BitString n) (b : BitString 1) :
    (Fin.append (0 : BitString m) Δx, b) ∈ linearStructureSpace (componentInvFun P i) ↔
      IsProbOneDiff (fun k x => fun _ : Fin 1 => (P k).symm x i) Δx b := by
  rw [componentInvFun_eq]
  exact mem_linearStructureSpace_componentFun_zero_key_iff (fun k => (P k).symm) i Δx b

/-- When both `FindStruct` calls at iteration `(j, i)` of `FindImpoDiff2` return the exact
component linear structure spaces, every output pair is an impossible differential of `E⁽ʳ⁾`. -/
theorem missInTheMiddlePairs_component_subset_isImpoDiff {m n r : ℕ}
    (E : RoundBlockCipher m n r) (j : Fin (r - 1)) (i : Fin n) :
    ∀ p ∈ missInTheMiddlePairs
      (linearStructureSpace (componentFun (E.prefixPerm (splitIndex j) (splitIndex_le j)) i))
      (linearStructureSpace (componentInvFun (E.suffixPerm (splitIndex j)) i)),
      IsImpoDiff (fun k x => E.fullPerm k x) p.1 p.2 := by
  rintro ⟨Δx₁, Δx₂⟩ hp
  rw [mem_missInTheMiddlePairs_iff] at hp
  obtain ⟨_, _, b₁, b₂, h1, h2, hne⟩ := hp
  rw [mem_linearStructureSpace_componentFun_zero_key_iff] at h1
  rw [mem_linearStructureSpace_componentInvFun_zero_key_iff] at h2
  exact isImpoDiff_of_component_probOneDiff E (splitIndex_le j) i h1 h2 hne

/-- **Repaired Theorem 4 (per-iteration `(r₁, i)` — exact paper bound)** (`main.tex:510-511`):
under the symmetric component parameter `Θ̄_sym(E⁽ʳ⁾) ≤ e₀` (which bounds both `θ(E⁽ʳ¹⁾[i])` and
`θ((E⁽ʳ²⁾)⁻¹[i])`), at each iteration `(r₁, i)` of Algorithm `FindImpoDiff2` with parameter `c`,
every output pair `(Δx₁, Δx₂)` is an impossible differential of `E⁽ʳ⁾` with probability at least
`1 - 2 * (2 * ((1 + e₀) / 2)^c)^{m + n + 1}`. -/
theorem theorem_4_findImpoDiff2_iter {m n r : ℕ} (E : RoundBlockCipher m n r)
    (e₀ : ℝ) (he₀ : cipherBarThetaSym E ≤ e₀) (c : ℕ) (j : Fin (r - 1)) (i : Fin n) :
    1 - 2 * (2 * ((1 + e₀) / 2) ^ c) ^ (m + n + 1) ≤
      ((findImpoDiff2IterDist E c j i).toOuterMeasure
        {S | ∀ p ∈ S, IsImpoDiff (fun k x => E.fullPerm k x) p.1 p.2}).toReal := by
  let F₁ := componentFun (E.prefixPerm (splitIndex j) (splitIndex_le j)) i
  let F₂ := componentInvFun (E.suffixPerm (splitIndex j)) i
  have hθ₁ : findStructTheta F₁ ≤ e₀ :=
    (prefix_comp_theta_le_cipherBarThetaSym E j i).trans he₀
  have hθ₂ : findStructTheta F₂ ≤ e₀ :=
    (suffix_inv_comp_theta_le_cipherBarThetaSym E j i).trans he₀
  have h1 := theorem_2_findStruct_prob F₁ e₀ hθ₁ c
  have h2 := theorem_2_findStruct_prob F₂ e₀ hθ₂ c
  have hc1 := PMF.toOuterMeasure_toReal_add_compl (findStructOutputDist F₁ c)
    {L | L = linearStructureSpace F₁}
  have hc2 := PMF.toOuterMeasure_toReal_add_compl (findStructOutputDist F₂ c)
    {L | L = linearStructureSpace F₂}
  have hbad1 : ((findStructOutputDist F₁ c).toOuterMeasure
      {L | L = linearStructureSpace F₁}ᶜ).toReal ≤ (2 * ((1 + e₀) / 2) ^ c) ^ (m + n + 1) := by
    linarith
  have hbad2 : ((findStructOutputDist F₂ c).toOuterMeasure
      {L | L = linearStructureSpace F₂}ᶜ).toReal ≤ (2 * ((1 + e₀) / 2) ^ c) ^ (m + n + 1) := by
    linarith
  rw [findImpoDiff2IterDist_eq]
  have hbind := toOuterMeasure_bind_map_ge_one_sub
    (findStructOutputDist F₁ c) (findStructOutputDist F₂ c) missInTheMiddlePairs
    {L | L = linearStructureSpace F₁} {L | L = linearStructureSpace F₂}
    {S | ∀ p ∈ S, IsImpoDiff (fun k x => E.fullPerm k x) p.1 p.2}
    (fun L₁ hL₁ L₂ hL₂ => by
      simp only [Set.mem_ofPred_eq] at hL₁ hL₂ ⊢
      subst hL₁; subst hL₂
      exact missInTheMiddlePairs_component_subset_isImpoDiff E j i)
  linarith

/-- **Repaired Theorem 4 (simultaneous over all `(r₁, i)`)** (`main.tex:510-511`):
simultaneously over all `1 ≤ r₁ ≤ r - 1` and `i : Fin n`, every pair output by Algorithm
`FindImpoDiff2` is an impossible differential of `E⁽ʳ⁾` with probability at least
`1 - 2 * n * (r - 1) * (2 * ((1 + e₀) / 2)^c)^{m + n + 1}`. -/
theorem theorem_4_findImpoDiff2_all {m n r : ℕ} (E : RoundBlockCipher m n r)
    (e₀ : ℝ) (he₀ : cipherBarThetaSym E ≤ e₀) (c : ℕ) :
    1 - 2 * ((n * (r - 1) : ℕ) : ℝ) * (2 * ((1 + e₀) / 2) ^ c) ^ (m + n + 1) ≤
      ((findImpoDiff2AllDist E c).toOuterMeasure
        {S | ∀ p ∈ S, IsImpoDiff (fun k x => E.fullPerm k x) p.1 p.2}).toReal := by
  let Good : Set (Set (BitString n × BitString n)) :=
    {S | ∀ p ∈ S, IsImpoDiff (fun k x => E.fullPerm k x) p.1 p.2}
  rw [findImpoDiff2AllDist_eq, toOuterMeasure_map_toReal_general]
  have hpre :
      {v : Fin (r - 1) × Fin n → Set (BitString n × BitString n) | ∀ p, v p ∈ Good} ⊆
        (fun outs => ⋃ p : Fin (r - 1) × Fin n, outs p) ⁻¹' Good := by
    intro v hv x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨p, hp⟩ := hx
    exact hv p x hp
  have hmono := toOuterMeasure_toReal_mono
    (PMF.pi fun p : Fin (r - 1) × Fin n => findImpoDiff2IterDist E c p.1 p.2) hpre
  have hpi := toOuterMeasure_pi_forall_ge_one_sub
    (fun p : Fin (r - 1) × Fin n => findImpoDiff2IterDist E c p.1 p.2) (fun _ => Good)
  have hterm : ∀ p : Fin (r - 1) × Fin n,
      ((findImpoDiff2IterDist E c p.1 p.2).toOuterMeasure Goodᶜ).toReal ≤
        2 * (2 * ((1 + e₀) / 2) ^ c) ^ (m + n + 1) := by
    intro p
    have hp := theorem_4_findImpoDiff2_iter E e₀ he₀ c p.1 p.2
    have hc := PMF.toOuterMeasure_toReal_add_compl (findImpoDiff2IterDist E c p.1 p.2) Good
    linarith
  have hsum :
      ∑ p : Fin (r - 1) × Fin n, ((findImpoDiff2IterDist E c p.1 p.2).toOuterMeasure Goodᶜ).toReal ≤
        2 * ((n * (r - 1) : ℕ) : ℝ) * (2 * ((1 + e₀) / 2) ^ c) ^ (m + n + 1) := by
    calc ∑ p : Fin (r - 1) × Fin n,
            ((findImpoDiff2IterDist E c p.1 p.2).toOuterMeasure Goodᶜ).toReal
        ≤ ∑ _p : Fin (r - 1) × Fin n, (2 * (2 * ((1 + e₀) / 2) ^ c) ^ (m + n + 1)) :=
          sum_le_sum fun p _ => hterm p
      _ = ((Fintype.card (Fin (r - 1) × Fin n) : ℕ) : ℝ) *
            (2 * (2 * ((1 + e₀) / 2) ^ c) ^ (m + n + 1)) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ = 2 * ((n * (r - 1) : ℕ) : ℝ) * (2 * ((1 + e₀) / 2) ^ c) ^ (m + n + 1) := by
          rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm (r - 1) n]
          ring
  linarith

/-- **Unconditional completeness of Algorithm `FindImpoDiff2`** (`main.tex:444`, `main.tex:549`):
every nonzero pair `(Δx₁, Δx₂) ∈ Ω_α × Ω_{α'}` linked by two contradicting probability-1 truncated
differentials `(α, β)` of `E⁽ʳ¹⁾` and `(α', β')` of `(E⁽ʳ²⁾)⁻¹` is always output by
`FindImpoDiff2`. -/
theorem findImpoDiff2_all_complete {m n r : ℕ} (E : RoundBlockCipher m n r)
    (c : ℕ) (j : Fin (r - 1)) {α β α' β' : TruncatedDiff n}
    (h1 : IsProbOneTruncatedDiff (fun k x => E.prefixPerm (splitIndex j) (splitIndex_le j) k x) α β)
    (h2 : IsProbOneTruncatedDiff (fun k x => (E.suffixPerm (splitIndex j) k).symm x) α' β')
    (hcontra : TruncatedContradict β β')
    {Δx₁ Δx₂ : BitString n} (hx₁ : Δx₁ ≠ 0) (hx₂ : Δx₂ ≠ 0)
    (hΔx₁ : Δx₁ ∈ truncatedSet α) (hΔx₂ : Δx₂ ∈ truncatedSet α')
    {S : Set (BitString n × BitString n)} (hS : S ∈ (findImpoDiff2AllDist E c).support) :
    (Δx₁, Δx₂) ∈ S := by
  obtain ⟨i, b₁, b₂, hb₁, hb₂, hne⟩ := (truncatedContradict_iff β β').mp hcontra
  rw [findImpoDiff2AllDist_eq, PMF.mem_support_map_iff] at hS
  obtain ⟨outs, houts, rfl⟩ := hS
  have hji : outs (j, i) ∈ (findImpoDiff2IterDist E c j i).support :=
    (PMF.mem_support_pi_iff _ outs).mp houts (j, i)
  refine Set.mem_iUnion.mpr ⟨(j, i), ?_⟩
  rw [findImpoDiff2IterDist_eq, PMF.mem_support_bind_iff] at hji
  obtain ⟨L₁, hL₁, hji⟩ := hji
  rw [PMF.mem_support_map_iff] at hji
  obtain ⟨L₂, hL₂, hji_eq⟩ := hji
  rw [← hji_eq]
  have hsub1 := theorem_2_findStruct_subset _ c hL₁
  have hsub2 := theorem_2_findStruct_subset _ c hL₂
  have hcomp1 : IsProbOneDiff
      (fun k x => fun _ : Fin 1 => E.prefixPerm (splitIndex j) (splitIndex_le j) k x i)
      Δx₁ (fun _ => b₁) := by
    rw [isProbOneDiff_iff]
    intro k x; ext u
    exact (mem_truncatedSet_iff β _).mp
      ((isProbOneTruncatedDiff_iff _ _ _).mp h1 k x Δx₁ hΔx₁) i b₁ hb₁
  have hcomp2 : IsProbOneDiff
      (fun k x => fun _ : Fin 1 => (E.suffixPerm (splitIndex j) k).symm x i)
      Δx₂ (fun _ => b₂) := by
    rw [isProbOneDiff_iff]
    intro k y; ext u
    exact (mem_truncatedSet_iff β' _).mp
      ((isProbOneTruncatedDiff_iff _ _ _).mp h2 k y Δx₂ hΔx₂) i b₂ hb₂
  rw [mem_missInTheMiddlePairs_iff]
  exact ⟨hx₁, hx₂, (fun _ => b₁), (fun _ => b₂),
    hsub1 ((mem_linearStructureSpace_componentFun_zero_key_iff _ _ _ _).mpr hcomp1),
    hsub2 ((mem_linearStructureSpace_componentInvFun_zero_key_iff _ _ _ _).mpr hcomp2),
    fun heq => hne (congrFun heq 0)⟩

end Papers.arxiv_2407_10056
