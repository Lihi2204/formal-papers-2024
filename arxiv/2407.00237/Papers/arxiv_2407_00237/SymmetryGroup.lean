module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Chauhan, Samir Datta, Chetan Gupta,
   Vimal Raj Sharma, "The Even-Path Problem in Directed Single-Crossing-Minor-Free Graphs",
   arXiv:2407.00237, https://arxiv.org/abs/2407.00237. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00237.WeightedGadgets

import Mathlib.Tactic.FinCases

/-!
# The 96-Element Symmetry & Gauge Group on 3-Terminal Parity Configurations

This module defines the `96`-element symmetry-and-gauge group `Sym96 = S₃ × ℤ₂ × ℤ₂³` acting on
3-terminal parity configurations (`actConfig`) and `ZMod 2`-weighted digraphs (`actArcs`), and
proves equivariance of `IsAlgebraicallyValid`, `closureRepaired`, `parityConfigOf`, and
`TerminalsOnCommonFaceStraight`.

## Main definitions

* `Papers.arxiv_2407_00237.Sym96`: terminal permutation, arc reversal, and `ℤ₂³` terminal gauge.
* `Papers.arxiv_2407_00237.actConfig`: group action on `ParityConfig`.
* `Papers.arxiv_2407_00237.actArcs`: arc reversal and full-vertex gauge shift on weighted arcs.

## Main results

* `Papers.arxiv_2407_00237.actConfig_isAlgebraicallyValid`: `Sym96` preserves algebraic validity.
* `Papers.arxiv_2407_00237.actConfig_closureRepaired`: `Sym96` commutes with `closureRepaired`.
* `Papers.arxiv_2407_00237.parityConfigOf_subdivide_actArcs`: `actArcs` transports the parity
  configuration of `subdivideWeighted` by `actConfig`.
* `Papers.arxiv_2407_00237.terminalsOnCommonFaceStraight_subdivide_actArcs`: `actArcs` preserves
  `TerminalsOnCommonFaceStraight`.
-/

public section

namespace Papers.arxiv_2407_00237

open SimpleGraph

section SymmetryGroup

/-- Element of the 96-element symmetry-and-gauge group `S₃ × ℤ₂ × ℤ₂³` acting on 3-terminal
parity configurations and weighted digraphs. -/
@[ext]
structure Sym96 where
  /-- Permutation of the three terminals `Fin 3`. -/
  perm : Equiv.Perm (Fin 3)
  /-- Whether to reverse all directed arcs. -/
  rev : Bool
  /-- Terminal gauge shifts `g : Fin 3 → ZMod 2` (shifting every `i → j` path by `g i + g j`). -/
  gauge : Fin 3 → ZMod 2

/-- The 6 permutations of `Fin 3` in lexicographic order. -/
@[expose] def permOfNat (k : ℕ) : Equiv.Perm (Fin 3) :=
  match k % 6 with
  | 0 => Equiv.refl (Fin 3)
  | 1 => Equiv.swap 1 2
  | 2 => Equiv.swap 0 1
  | 3 =>
    { toFun := fun i ↦ match i with | 0 => 1 | 1 => 2 | 2 => 0
      invFun := fun i ↦ match i with | 0 => 2 | 1 => 0 | 2 => 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  | 4 =>
    { toFun := fun i ↦ match i with | 0 => 2 | 1 => 0 | 2 => 1
      invFun := fun i ↦ match i with | 0 => 1 | 1 => 2 | 2 => 0
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  | _ => Equiv.swap 0 2

theorem permOfNat_mod (k : ℕ) : permOfNat (k % 6) = permOfNat k := by
  simp [permOfNat]

/-- Decode an index `idx : ℕ` (`< 96`) into a `Sym96` element:
`idx = permIdx * 16 + rev * 8 + g0 * 4 + g1 * 2 + g2`. -/
@[expose] def symOfNat (idx : ℕ) : Sym96 where
  perm := permOfNat (idx / 16)
  rev := ((idx / 8) % 2) == 1
  gauge i :=
    match i with
    | 0 => if (idx / 4) % 2 == 1 then 1 else 0
    | 1 => if (idx / 2) % 2 == 1 then 1 else 0
    | 2 => if idx % 2 == 1 then 1 else 0

theorem symOfNat_perm (idx : ℕ) : (symOfNat idx).perm = permOfNat (idx / 16) := rfl

/-- Group inverse of a `Sym96` element. -/
@[expose] def Sym96.inv (s : Sym96) : Sym96 where
  perm := s.perm.symm
  rev := s.rev
  gauge i := s.gauge (s.perm.symm i)

/-- Action of `s : Sym96` on a `ParityConfig`: relabels terminals by `s.perm`, reverses arcs when
`s.rev = true`, and shifts every `(i, j)` parity by `s.gauge i + s.gauge j`. -/
@[expose] def actConfig (s : Sym96) (P : ParityConfig) : ParityConfig where
  dir i j :=
    let oi := if s.rev then s.perm j else s.perm i
    let oj := if s.rev then s.perm i else s.perm j
    (P.dir oi oj).image (fun p ↦ p + s.gauge i + s.gauge j)
  via i k j :=
    let oi := if s.rev then s.perm j else s.perm i
    let oj := if s.rev then s.perm i else s.perm j
    (P.via oi (s.perm k) oj).image (fun p ↦ p + s.gauge i + s.gauge j)
  dir_diag i := by
    cases h : s.rev <;> simp [P.dir_diag]
  via_non_distinct i k j h := by
    have h' : (if s.rev then s.perm j else s.perm i) = (if s.rev then s.perm i else s.perm j) ∨
        (if s.rev then s.perm j else s.perm i) = s.perm k ∨
        (if s.rev then s.perm i else s.perm j) = s.perm k := by
      cases s.rev <;> rcases h with rfl | rfl | rfl <;> simp
    simp [P.via_non_distinct _ _ _ h']

/-- Membership characterization for `(actConfig s P).dir`. -/
theorem mem_actConfig_dir (s : Sym96) (P : ParityConfig) (i j : Fin 3) (p : ZMod 2) :
    p ∈ (actConfig s P).dir i j ↔
      p + s.gauge i + s.gauge j ∈
        P.dir (if s.rev then s.perm j else s.perm i)
              (if s.rev then s.perm i else s.perm j) := by
  simp only [actConfig, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rwa [zmod2_cancel2]
  · intro hp
    exact ⟨p + s.gauge i + s.gauge j, hp, zmod2_cancel2 p _ _⟩

/-- Membership characterization for `(actConfig s P).via`. -/
theorem mem_actConfig_via (s : Sym96) (P : ParityConfig) (i k j : Fin 3) (p : ZMod 2) :
    p ∈ (actConfig s P).via i k j ↔
      p + s.gauge i + s.gauge j ∈
        P.via (if s.rev then s.perm j else s.perm i) (s.perm k)
              (if s.rev then s.perm i else s.perm j) := by
  simp only [actConfig, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rwa [zmod2_cancel2]
  · intro hp
    exact ⟨p + s.gauge i + s.gauge j, hp, zmod2_cancel2 p _ _⟩

/-- `actConfig s.inv` is the left inverse of `actConfig s`. -/
theorem actConfig_inv_left (s : Sym96) (P : ParityConfig) :
    actConfig s.inv (actConfig s P) = P := by
  ext i j p
  · rw [mem_actConfig_dir, mem_actConfig_dir]
    cases hs : s.rev <;> simp only [Sym96.inv, hs, Bool.false_eq_true, ↓reduceIte,
      Equiv.apply_symm_apply, zmod2_cancel2, zmod2_cancel2_swap]
  · rw [mem_actConfig_via, mem_actConfig_via]
    cases hs : s.rev <;> simp only [Sym96.inv, hs, Bool.false_eq_true, ↓reduceIte,
      Equiv.apply_symm_apply, zmod2_cancel2, zmod2_cancel2_swap]

/-- `actConfig s.inv` is the right inverse of `actConfig s`. -/
theorem actConfig_inv_right (s : Sym96) (P : ParityConfig) :
    actConfig s (actConfig s.inv P) = P := by
  ext i j p
  · rw [mem_actConfig_dir, mem_actConfig_dir]
    cases hs : s.rev <;> simp only [Sym96.inv, hs, Bool.false_eq_true, ↓reduceIte,
      Equiv.symm_apply_apply, zmod2_cancel2, zmod2_cancel2_swap]
  · rw [mem_actConfig_via, mem_actConfig_via]
    cases hs : s.rev <;> simp only [Sym96.inv, hs, Bool.false_eq_true, ↓reduceIte,
      Equiv.symm_apply_apply, zmod2_cancel2, zmod2_cancel2_swap]

/-- Composition of two `Sym96` actions. -/
@[expose] def Sym96.comp (s t : Sym96) : Sym96 where
  perm := s.perm.trans t.perm
  rev := xor s.rev t.rev
  gauge i := s.gauge i + t.gauge (s.perm i)

/-- Associativity/compatibility of `actConfig` with `Sym96.comp`. -/
theorem actConfig_comp (s t : Sym96) (P : ParityConfig) :
    actConfig s (actConfig t P) = actConfig (s.comp t) P := by
  ext i j p
  · rw [mem_actConfig_dir, mem_actConfig_dir, mem_actConfig_dir]
    cases hs : s.rev <;> cases ht : t.rev <;>
      simp [Sym96.comp, hs, ht, add_assoc, add_comm, add_left_comm]
  · rw [mem_actConfig_via, mem_actConfig_via, mem_actConfig_via]
    cases hs : s.rev <;> cases ht : t.rev <;>
      simp [Sym96.comp, hs, ht, add_assoc, add_comm, add_left_comm]

private lemma zmod2_mid_cancel (x y gi gj gk : ZMod 2) :
    (x + gi + gj) + (y + gj + gk) = x + y + gi + gk := by
  revert x y gi gj gk; decide

private lemma zmod2_mid_cancel_swap (x y gi gj gk : ZMod 2) :
    (y + gj + gk) + (x + gi + gj) = x + y + gi + gk := by
  rw [add_comm, zmod2_mid_cancel]

private lemma isBadPair_actConfig_iff (s : Sym96) (P : ParityConfig) (i j k : Fin 3)
    (x y : ZMod 2) :
    IsBadPair (actConfig s P) i j k x y ↔
      (if s.rev then
        IsBadPair P (s.perm k) (s.perm j) (s.perm i)
          (y + s.gauge j + s.gauge k) (x + s.gauge i + s.gauge j)
      else
        IsBadPair P (s.perm i) (s.perm j) (s.perm k)
          (x + s.gauge i + s.gauge j) (y + s.gauge j + s.gauge k)) := by
  cases hs : s.rev
  · simp only [isBadPair_iff, mem_actConfig_dir, mem_actConfig_via, hs, Bool.false_eq_true,
      ↓reduceIte, zmod2_mid_cancel, ne_eq, Equiv.apply_eq_iff_eq]
  · simp only [isBadPair_iff, mem_actConfig_dir, mem_actConfig_via, hs, ↓reduceIte,
      zmod2_mid_cancel_swap, ne_eq, Equiv.apply_eq_iff_eq]
    tauto

/-- `actConfig s` preserves `IsAlgebraicallyValid`. -/
theorem actConfig_isAlgebraicallyValid (s : Sym96) {P : ParityConfig}
    (hP : IsAlgebraicallyValid P) : IsAlgebraicallyValid (actConfig s P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i k j hij hik hjk
    rw [Finset.disjoint_left]
    intro p hpv hpd
    rw [mem_actConfig_via] at hpv
    rw [mem_actConfig_dir] at hpd
    cases hs : s.rev <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hpv hpd
    · exact Finset.disjoint_left.mp
        (hP.1 (s.perm i) (s.perm k) (s.perm j) (s.perm.injective.ne hij)
          (s.perm.injective.ne hik) (s.perm.injective.ne hjk)) hpv hpd
    · exact Finset.disjoint_left.mp
        (hP.1 (s.perm j) (s.perm k) (s.perm i) (s.perm.injective.ne hij.symm)
          (s.perm.injective.ne hjk) (s.perm.injective.ne hik)) hpv hpd
  · intro i k j hij hik hjk p hp
    rw [mem_actConfig_via] at hp
    rw [mem_parityBoxplus]
    cases hs : s.rev <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hp
    · have hbox := hP.2.1 (s.perm i) (s.perm k) (s.perm j) (s.perm.injective.ne hij)
        (s.perm.injective.ne hik) (s.perm.injective.ne hjk) hp
      rw [mem_parityBoxplus] at hbox
      obtain ⟨a, ha, b, hb, hab⟩ := hbox
      refine ⟨a + s.gauge i + s.gauge k, ?_, b + s.gauge k + s.gauge j, ?_, ?_⟩
      · rw [mem_actConfig_dir]
        simp only [hs, Bool.false_eq_true, ↓reduceIte, zmod2_cancel2]; exact ha
      · rw [mem_actConfig_dir]
        simp only [hs, Bool.false_eq_true, ↓reduceIte, zmod2_cancel2]; exact hb
      · rw [zmod2_mid_cancel, hab, zmod2_cancel2]
    · have hbox := hP.2.1 (s.perm j) (s.perm k) (s.perm i) (s.perm.injective.ne hij.symm)
        (s.perm.injective.ne hjk) (s.perm.injective.ne hik) hp
      rw [mem_parityBoxplus] at hbox
      obtain ⟨a, ha, b, hb, hab⟩ := hbox
      refine ⟨b + s.gauge i + s.gauge k, ?_, a + s.gauge k + s.gauge j, ?_, ?_⟩
      · rw [mem_actConfig_dir]; simp only [hs, ↓reduceIte, zmod2_cancel2]; exact hb
      · rw [mem_actConfig_dir]; simp only [hs, ↓reduceIte, zmod2_cancel2]; exact ha
      · rw [zmod2_mid_cancel, add_comm b a, hab, zmod2_cancel2]
  · intro i j k x y hbp
    rw [isBadPair_actConfig_iff] at hbp
    rw [mem_actConfig_dir]
    cases hs : s.rev <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hbp ⊢
    · have h := hP.2.2 _ _ _ _ _ hbp
      rw [zmod2_mid_cancel] at h
      have heq : x + y + 1 + s.gauge i + s.gauge k = x + y + s.gauge i + s.gauge k + 1 := by ring
      rwa [heq]
    · have h := hP.2.2 _ _ _ _ _ hbp
      rw [zmod2_mid_cancel_swap] at h
      have heq : x + y + 1 + s.gauge i + s.gauge k = x + y + s.gauge i + s.gauge k + 1 := by ring
      rwa [heq]

/-- `closureRepaired` commutes with `actConfig s`. -/
theorem actConfig_closureRepaired (s : Sym96) (P : ParityConfig) :
    closureRepaired (actConfig s P) = actConfig s (closureRepaired P) := by
  have hdir : ∀ i k p, p ∈ (closureRepaired (actConfig s P)).dir i k ↔
      p ∈ (actConfig s (closureRepaired P)).dir i k := by
    intro i k p
    rw [mem_actConfig_dir]
    simp only [mem_closureRepaired_dir, mem_badKernel_dir, isBadEntry_iff, mem_actConfig_dir]
    cases hs : s.rev <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · constructor
      · rintro (⟨hp, ⟨j, y, hbp⟩ | ⟨j, y, hbp⟩⟩ | ⟨j, x, y, hbp, rfl⟩)
        · left; refine ⟨hp, Or.inl ⟨s.perm j, y + s.gauge k + s.gauge j, ?_⟩⟩
          rw [isBadPair_actConfig_iff, hs] at hbp; simpa using hbp
        · left; refine ⟨hp, Or.inr ⟨s.perm j, y + s.gauge j + s.gauge i, ?_⟩⟩
          rw [isBadPair_actConfig_iff, hs] at hbp; simpa using hbp
        · right
          rw [isBadPair_actConfig_iff, hs] at hbp
          refine ⟨s.perm j, x + s.gauge i + s.gauge j, y + s.gauge j + s.gauge k,
            by simpa using hbp, ?_⟩
          rw [zmod2_mid_cancel]; ring
      · rintro (⟨hp, ⟨j', y', hbp⟩ | ⟨j', y', hbp⟩⟩ | ⟨j', x', y', hbp, hp⟩)
        · left
          refine ⟨hp, Or.inl ⟨s.perm.symm j', y' + s.gauge k + s.gauge (s.perm.symm j'), ?_⟩⟩
          rw [isBadPair_actConfig_iff, hs]
          simpa [zmod2_cancel2] using hbp
        · left
          refine ⟨hp, Or.inr ⟨s.perm.symm j', y' + s.gauge (s.perm.symm j') + s.gauge i, ?_⟩⟩
          rw [isBadPair_actConfig_iff, hs]
          simpa [zmod2_cancel2] using hbp
        · right
          let j := s.perm.symm j'
          refine ⟨j, x' + s.gauge i + s.gauge j, y' + s.gauge j + s.gauge k, ?_, ?_⟩
          · rw [isBadPair_actConfig_iff, hs]
            simpa [j, zmod2_cancel2] using hbp
          · rw [zmod2_mid_cancel]
            have h1 : x' + y' + s.gauge i + s.gauge k + 1 =
                (x' + y' + 1) + s.gauge i + s.gauge k := by ring
            rw [h1, ← hp, zmod2_cancel2]
    · constructor
      · rintro (⟨hp, ⟨j, y, hbp⟩ | ⟨j, y, hbp⟩⟩ | ⟨j, x, y, hbp, rfl⟩)
        · left; refine ⟨hp, Or.inr ⟨s.perm j, y + s.gauge k + s.gauge j, ?_⟩⟩
          rw [isBadPair_actConfig_iff, hs] at hbp; simpa using hbp
        · left; refine ⟨hp, Or.inl ⟨s.perm j, y + s.gauge j + s.gauge i, ?_⟩⟩
          rw [isBadPair_actConfig_iff, hs] at hbp; simpa using hbp
        · right
          rw [isBadPair_actConfig_iff, hs] at hbp
          refine ⟨s.perm j, y + s.gauge j + s.gauge k, x + s.gauge i + s.gauge j,
            by simpa using hbp, ?_⟩
          rw [zmod2_mid_cancel_swap]; ring
      · rintro (⟨hp, ⟨j', y', hbp⟩ | ⟨j', y', hbp⟩⟩ | ⟨j', x', y', hbp, hp⟩)
        · left
          refine ⟨hp, Or.inr ⟨s.perm.symm j', y' + s.gauge (s.perm.symm j') + s.gauge i, ?_⟩⟩
          rw [isBadPair_actConfig_iff, hs]
          simpa [zmod2_cancel2] using hbp
        · left
          refine ⟨hp, Or.inl ⟨s.perm.symm j', y' + s.gauge k + s.gauge (s.perm.symm j'), ?_⟩⟩
          rw [isBadPair_actConfig_iff, hs]
          simpa [zmod2_cancel2] using hbp
        · right
          let j := s.perm.symm j'
          refine ⟨j, y' + s.gauge i + s.gauge j, x' + s.gauge j + s.gauge k, ?_, ?_⟩
          · rw [isBadPair_actConfig_iff, hs]
            simpa [j, zmod2_cancel2] using hbp
          · rw [zmod2_mid_cancel, add_comm y' x']
            have h1 : x' + y' + s.gauge i + s.gauge k + 1 =
                (x' + y' + 1) + s.gauge i + s.gauge k := by ring
            rw [h1, ← hp, zmod2_cancel2]
  refine ParityConfig.ext ?_ ?_
  · funext i k; ext p; exact hdir i k p
  · funext i j k; ext p
    rw [mem_actConfig_via]
    by_cases hnd : i = k ∨ i = j ∨ k = j
    · have hnd' : (if s.rev then s.perm k else s.perm i) =
          (if s.rev then s.perm i else s.perm k) ∨
          (if s.rev then s.perm k else s.perm i) = s.perm j ∨
          (if s.rev then s.perm i else s.perm k) = s.perm j := by
        cases s.rev <;> rcases hnd with rfl | rfl | rfl <;> simp
      rw [(closureRepaired (actConfig s P)).via_non_distinct i j k (by tauto),
        (closureRepaired P).via_non_distinct _ _ _ (by tauto)]
      simp
    · have hnd' : ¬ ((if s.rev then s.perm k else s.perm i) =
          (if s.rev then s.perm i else s.perm k) ∨
          (if s.rev then s.perm k else s.perm i) = s.perm j ∨
          (if s.rev then s.perm i else s.perm k) = s.perm j) := by
        cases s.rev <;> simp <;> tauto
      have hnotdir : (p ∉ (closureRepaired (actConfig s P)).dir i k) ↔
          (p + s.gauge i + s.gauge k ∉
            (closureRepaired P).dir (if s.rev then s.perm k else s.perm i)
              (if s.rev then s.perm i else s.perm k)) := by
        rw [hdir i k p, mem_actConfig_dir]
      rw [mem_closureRepaired_via, mem_closureRepaired_via]
      simp only [eq_false hnd, eq_false hnd', not_false_eq_true, true_and]
      refine and_congr ?_ hnotdir
      cases hs : s.rev <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · constructor
        · rintro ⟨x, hx, y, hy, hnb, rfl⟩
          have hx' : x + s.gauge i + s.gauge j ∈ (closureRepaired P).dir (s.perm i) (s.perm j) := by
            have := (hdir i j x).mp hx; rw [mem_actConfig_dir] at this; simpa [hs] using this
          have hy' : y + s.gauge j + s.gauge k ∈ (closureRepaired P).dir (s.perm j) (s.perm k) := by
            have := (hdir j k y).mp hy; rw [mem_actConfig_dir] at this; simpa [hs] using this
          refine ⟨x + s.gauge i + s.gauge j, hx', y + s.gauge j + s.gauge k, hy', ?_,
            zmod2_mid_cancel _ _ _ _ _⟩
          intro hbp; apply hnb; rw [isBadPair_actConfig_iff, hs]; simpa using hbp
        · rintro ⟨x', hx', y', hy', hnb, hxy⟩
          refine ⟨x' + s.gauge i + s.gauge j, ?_, y' + s.gauge j + s.gauge k, ?_, ?_, ?_⟩
          · rw [hdir i j, mem_actConfig_dir]
            simpa [hs, zmod2_cancel2] using hx'
          · rw [hdir j k, mem_actConfig_dir]
            simpa [hs, zmod2_cancel2] using hy'
          · intro hbp; apply hnb
            rw [isBadPair_actConfig_iff, hs] at hbp
            simpa [zmod2_cancel2] using hbp
          · rw [zmod2_mid_cancel, hxy, zmod2_cancel2]
      · constructor
        · rintro ⟨x, hx, y, hy, hnb, rfl⟩
          have hx' : x + s.gauge i + s.gauge j ∈ (closureRepaired P).dir (s.perm j) (s.perm i) := by
            have := (hdir i j x).mp hx; rw [mem_actConfig_dir] at this; simpa [hs] using this
          have hy' : y + s.gauge j + s.gauge k ∈ (closureRepaired P).dir (s.perm k) (s.perm j) := by
            have := (hdir j k y).mp hy; rw [mem_actConfig_dir] at this; simpa [hs] using this
          refine ⟨y + s.gauge j + s.gauge k, hy', x + s.gauge i + s.gauge j, hx', ?_,
            zmod2_mid_cancel_swap _ _ _ _ _⟩
          intro hbp; apply hnb; rw [isBadPair_actConfig_iff, hs]; simpa using hbp
        · rintro ⟨x', hx', y', hy', hnb, hxy⟩
          refine ⟨y' + s.gauge i + s.gauge j, ?_, x' + s.gauge j + s.gauge k, ?_, ?_, ?_⟩
          · rw [hdir i j, mem_actConfig_dir]
            simpa [hs, zmod2_cancel2] using hy'
          · rw [hdir j k, mem_actConfig_dir]
            simpa [hs, zmod2_cancel2] using hx'
          · intro hbp; apply hnb
            rw [isBadPair_actConfig_iff, hs] at hbp
            simpa [zmod2_cancel2] using hbp
          · rw [zmod2_mid_cancel, add_comm y' x', hxy, zmod2_cancel2]

/-- Action of a reversal flag `rev` and vertex gauge `fg : Fin n → ZMod 2` on a weighted arc list:
reverses arcs when `rev = true` and replaces each arc weight `w` by `w + fg u + fg v`. -/
@[expose] def actArcs {n : ℕ} (rev : Bool) (fg : Fin n → ZMod 2)
    (arcs : List (Fin n × Fin n × ZMod 2)) : List (Fin n × Fin n × ZMod 2) :=
  arcs.map (fun a ↦
    if rev then (a.2.1, a.1, a.2.2 + fg a.1 + fg a.2.1)
    else (a.1, a.2.1, a.2.2 + fg a.1 + fg a.2.1))

theorem actArcs_eq_map {n : ℕ} (rev : Bool) (fg : Fin n → ZMod 2)
    (arcs : List (Fin n × Fin n × ZMod 2)) :
    actArcs rev fg arcs = arcs.map (fun a ↦
      if rev then (a.2.1, a.1, a.2.2 + fg a.1 + fg a.2.1)
      else (a.1, a.2.1, a.2.2 + fg a.1 + fg a.2.1)) := rfl

private lemma weightedChain_append {n : ℕ} {arcs : List (Fin n × Fin n × ZMod 2)}
    {P₁ P₂ : List (Fin n)} {v : Fin n} {p₁ p₂ : ZMod 2}
    (h1 : WeightedChain arcs P₁ p₁) (h1last : P₁.getLast? = some v)
    (h2 : WeightedChain arcs (v :: P₂) p₂) :
    WeightedChain arcs (P₁ ++ P₂) (p₁ + p₂) := by
  induction h1 with
  | single u =>
    simp only [List.getLast?_singleton, Option.some.injEq] at h1last
    subst h1last
    simpa using h2
  | @cons a b w L p ha hrest ih =>
    have hlast' : (b :: L).getLast? = some v := by simpa using h1last
    have hrec := ih hlast'
    rw [add_assoc]
    simpa [List.cons_append] using WeightedChain.cons ha hrec

private lemma weightedChain_reverse {n : ℕ} {arcs : List (Fin n × Fin n × ZMod 2)}
    {fg : Fin n → ZMod 2} {P : List (Fin n)} {u v : Fin n} {p : ZMod 2}
    (hc : WeightedChain arcs P p) (hhd : P.head? = some u) (hlast : P.getLast? = some v) :
    WeightedChain (actArcs true fg arcs) P.reverse (p + fg u + fg v) := by
  induction hc generalizing u with
  | single a =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhd; subst hlast
    have h0 : (0 : ZMod 2) + fg a + fg a = 0 := by rw [zero_add, zmod2_add_self]
    rw [h0]
    exact WeightedChain.single a
  | @cons a b w L p ha hrest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    have hlast' : (b :: L).getLast? = some v := by simpa using hlast
    have hrec := ih rfl hlast'
    have ha' : (b, a, w + fg a + fg b) ∈ actArcs true fg arcs :=
      List.mem_map.mpr ⟨(a, b, w), ha, rfl⟩
    have hstep : WeightedChain (actArcs true fg arcs) [b, a] (w + fg a + fg b) := by
      simpa using WeightedChain.cons ha' (WeightedChain.single a)
    have hrev_last : (b :: L).reverse.getLast? = some b := by simp
    have hcat := weightedChain_append hrec hrev_last hstep
    have hsum : (p + fg b + fg v) + (w + fg a + fg b) = w + p + fg a + fg v := by
      rw [add_comm (p + fg b + fg v), zmod2_mid_cancel]
    rw [hsum] at hcat
    simpa [List.reverse_cons] using hcat

private lemma weightedChain_gauge {n : ℕ} {arcs : List (Fin n × Fin n × ZMod 2)}
    {fg : Fin n → ZMod 2} {P : List (Fin n)} {u v : Fin n} {p : ZMod 2}
    (hc : WeightedChain arcs P p) (hhd : P.head? = some u) (hlast : P.getLast? = some v) :
    WeightedChain (actArcs false fg arcs) P (p + fg u + fg v) := by
  induction hc generalizing u with
  | single a =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhd; subst hlast
    have h0 : (0 : ZMod 2) + fg a + fg a = 0 := by rw [zero_add, zmod2_add_self]
    rw [h0]
    exact WeightedChain.single a
  | @cons a b w L p ha hrest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    have hlast' : (b :: L).getLast? = some v := by simpa using hlast
    have hrec := ih rfl hlast'
    have ha' : (a, b, w + fg a + fg b) ∈ actArcs false fg arcs :=
      List.mem_map.mpr ⟨(a, b, w), ha, rfl⟩
    rw [← zmod2_mid_cancel w p (fg a) (fg b) (fg v)]
    exact WeightedChain.cons ha' hrec

private lemma actArcs_involutive {n : ℕ} (rev : Bool) (fg : Fin n → ZMod 2)
    (arcs : List (Fin n × Fin n × ZMod 2)) :
    actArcs rev fg (actArcs rev fg arcs) = arcs := by
  simp only [actArcs, List.map_map]
  refine List.map_id'' (fun a ↦ ?_) arcs
  cases rev <;> simp only [Function.comp_apply, Bool.false_eq_true, ↓reduceIte]
  · ext
    · rfl
    · rfl
    · exact zmod2_cancel2 _ _ _
  · ext
    · rfl
    · rfl
    · exact zmod2_cancel2_swap _ _ _

/-- Applying `actArcs s.rev fg` (with `fg` agreeing with `s.gauge` on the permuted terminals)
transforms the parity configuration of `subdivideWeighted arcs` by `actConfig s`. -/
theorem parityConfigOf_subdivide_actArcs {n : ℕ} (hn : 3 ≤ n) (s : Sym96)
    (fg : Fin n → ZMod 2)
    (hfg : ∀ i : Fin 3, fg ⟨(s.perm i).val, lt_of_lt_of_le (s.perm i).isLt hn⟩ = s.gauge i)
    (arcs : List (Fin n × Fin n × ZMod 2)) :
    parityConfigOf (subdivideWeighted (actArcs s.rev fg arcs))
        (fun i ↦ Sum.inl ⟨(s.perm i).val, lt_of_lt_of_le (s.perm i).isLt hn⟩) =
      actConfig s (parityConfigOf (subdivideWeighted arcs)
        (fun i ↦ Sum.inl ⟨i.val, lt_of_lt_of_le i.isLt hn⟩)) := by
  let t0 : Fin 3 → Fin n := fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hn⟩
  let ts : Fin 3 → Fin n := fun i ↦ ⟨(s.perm i).val, lt_of_lt_of_le (s.perm i).isLt hn⟩
  let v0 : Fin 3 → Fin n ⊕ Fin (evenArcs arcs).length := fun i ↦ Sum.inl (t0 i)
  let vs : Fin 3 → Fin n ⊕ Fin (evenArcs (actArcs s.rev fg arcs)).length := fun i ↦ Sum.inl (ts i)
  have hts_inj : Function.Injective vs := fun a b h ↦ by
    have h1 : ts a = ts b := Sum.inl.inj h
    exact s.perm.injective (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h1))
  have ht0_inj : Function.Injective v0 := fun a b h ↦ by
    have h1 : t0 a = t0 b := Sum.inl.inj h
    exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h1)
  change parityConfigOf (subdivideWeighted (actArcs s.rev fg arcs)) vs =
    actConfig s (parityConfigOf (subdivideWeighted arcs) v0)
  have hpath : ∀ (i j : Fin 3) (p : ZMod 2) (avoid need : Option (Fin 3)),
      (∃ Q, (subdivideWeighted (actArcs s.rev fg arcs)).IsDipath (vs i) (vs j) Q ∧
        (∀ x, avoid = some x → vs x ∉ Q) ∧
        (∀ x, need = some x → vs x ∈ Q) ∧
        pathParity Q = p) ↔
      (∃ Q, (subdivideWeighted arcs).IsDipath
          (v0 (if s.rev then s.perm j else s.perm i))
          (v0 (if s.rev then s.perm i else s.perm j)) Q ∧
        (∀ x, avoid = some x → v0 (s.perm x) ∉ Q) ∧
        (∀ x, need = some x → v0 (s.perm x) ∈ Q) ∧
        pathParity Q = p + s.gauge i + s.gauge j) := by
    intro i j p avoid need
    have hL := weightedPath_iff_subdivide_dipath (actArcs s.rev fg arcs) (ts i) (ts j) p
        (avoid.map ts) (need.map ts)
    have hR := weightedPath_iff_subdivide_dipath arcs
        (t0 (if s.rev then s.perm j else s.perm i))
        (t0 (if s.rev then s.perm i else s.perm j))
        (p + s.gauge i + s.gauge j)
        (avoid.map (fun x ↦ t0 (s.perm x)))
        (need.map (fun x ↦ t0 (s.perm x)))
    have hts_eq : ∀ x, t0 (s.perm x) = ts x := fun _ ↦ rfl
    have hfg_i : fg (ts i) = s.gauge i := hfg i
    have hfg_j : fg (ts j) = s.gauge j := hfg j
    have hL' : (∃ Q, (subdivideWeighted (actArcs s.rev fg arcs)).IsDipath (vs i) (vs j) Q ∧
        (∀ x, avoid = some x → vs x ∉ Q) ∧ (∀ x, need = some x → vs x ∈ Q) ∧
        pathParity Q = p) ↔
      (∃ P : List (Fin n), P.Nodup ∧ P.head? = some (ts i) ∧ P.getLast? = some (ts j) ∧
        (∀ x, avoid = some x → ts x ∉ P) ∧ (∀ x, need = some x → ts x ∈ P) ∧
        WeightedChain (actArcs s.rev fg arcs) P p) := by
      constructor
      · rintro ⟨Q, hQ, hav, hne, hpar⟩
        have hQ' : ∃ Q, (subdivideWeighted (actArcs s.rev fg arcs)).IsDipath (Sum.inl (ts i))
            (Sum.inl (ts j)) Q ∧
            (∀ k, avoid.map ts = some k → Sum.inl k ∉ Q) ∧
            (∀ k, need.map ts = some k → Sum.inl k ∈ Q) ∧ pathParity Q = p :=
          ⟨Q, hQ, (fun k hk ↦ by
              rcases Option.map_eq_some_iff.mp hk with ⟨x, hx, rfl⟩; exact hav x hx),
            (fun k hk ↦ by
              rcases Option.map_eq_some_iff.mp hk with ⟨x, hx, rfl⟩; exact hne x hx), hpar⟩
        obtain ⟨P, h1, h2, h3, h4, h5, h6⟩ := hL.mpr hQ'
        exact ⟨P, h1, h2, h3, fun x hx ↦ h4 (ts x) (by simp [hx]),
          fun x hx ↦ h5 (ts x) (by simp [hx]), h6⟩
      · rintro ⟨P, h1, h2, h3, h4, h5, h6⟩
        have hP' : ∃ P, P.Nodup ∧ P.head? = some (ts i) ∧ P.getLast? = some (ts j) ∧
            (∀ k, avoid.map ts = some k → k ∉ P) ∧ (∀ k, need.map ts = some k → k ∈ P) ∧
            WeightedChain (actArcs s.rev fg arcs) P p :=
          ⟨P, h1, h2, h3,
            (fun k hk ↦ by rcases Option.map_eq_some_iff.mp hk with ⟨x, hx, rfl⟩; exact h4 x hx),
            (fun k hk ↦ by rcases Option.map_eq_some_iff.mp hk with ⟨x, hx, rfl⟩; exact h5 x hx),
            h6⟩
        obtain ⟨Q, hQ, hav, hne, hpar⟩ := hL.mp hP'
        exact ⟨Q, hQ, fun x hx ↦ hav (ts x) (by simp [hx]),
          fun x hx ↦ hne (ts x) (by simp [hx]), hpar⟩
    have hR' : (∃ Q, (subdivideWeighted arcs).IsDipath
        (v0 (if s.rev then s.perm j else s.perm i))
        (v0 (if s.rev then s.perm i else s.perm j)) Q ∧
        (∀ x, avoid = some x → v0 (s.perm x) ∉ Q) ∧ (∀ x, need = some x → v0 (s.perm x) ∈ Q) ∧
        pathParity Q = p + s.gauge i + s.gauge j) ↔
      (∃ P : List (Fin n), P.Nodup ∧
        P.head? = some (t0 (if s.rev then s.perm j else s.perm i)) ∧
        P.getLast? = some (t0 (if s.rev then s.perm i else s.perm j)) ∧
        (∀ x, avoid = some x → ts x ∉ P) ∧ (∀ x, need = some x → ts x ∈ P) ∧
        WeightedChain arcs P (p + s.gauge i + s.gauge j)) := by
      constructor
      · rintro ⟨Q, hQ, hav, hne, hpar⟩
        have hQ' : ∃ Q, (subdivideWeighted arcs).IsDipath
            (Sum.inl (t0 (if s.rev then s.perm j else s.perm i)))
            (Sum.inl (t0 (if s.rev then s.perm i else s.perm j))) Q ∧
            (∀ k, avoid.map (fun x ↦ t0 (s.perm x)) = some k → Sum.inl k ∉ Q) ∧
            (∀ k, need.map (fun x ↦ t0 (s.perm x)) = some k → Sum.inl k ∈ Q) ∧
            pathParity Q = p + s.gauge i + s.gauge j :=
          ⟨Q, hQ, (fun k hk ↦ by
              rcases Option.map_eq_some_iff.mp hk with ⟨x, hx, rfl⟩; exact hav x hx),
            (fun k hk ↦ by
              rcases Option.map_eq_some_iff.mp hk with ⟨x, hx, rfl⟩; exact hne x hx), hpar⟩
        obtain ⟨P, h1, h2, h3, h4, h5, h6⟩ := hR.mpr hQ'
        exact ⟨P, h1, h2, h3, fun x hx ↦ h4 (t0 (s.perm x)) (by simp [hx]),
          fun x hx ↦ h5 (t0 (s.perm x)) (by simp [hx]), h6⟩
      · rintro ⟨P, h1, h2, h3, h4, h5, h6⟩
        have hP' : ∃ P, P.Nodup ∧
            P.head? = some (t0 (if s.rev then s.perm j else s.perm i)) ∧
            P.getLast? = some (t0 (if s.rev then s.perm i else s.perm j)) ∧
            (∀ k, avoid.map (fun x ↦ t0 (s.perm x)) = some k → k ∉ P) ∧
            (∀ k, need.map (fun x ↦ t0 (s.perm x)) = some k → k ∈ P) ∧
            WeightedChain arcs P (p + s.gauge i + s.gauge j) :=
          ⟨P, h1, h2, h3,
            (fun k hk ↦ by
              rcases Option.map_eq_some_iff.mp hk with ⟨x, hx, rfl⟩; exact h4 x hx),
            (fun k hk ↦ by
              rcases Option.map_eq_some_iff.mp hk with ⟨x, hx, rfl⟩; exact h5 x hx),
            h6⟩
        obtain ⟨Q, hQ, hav, hne, hpar⟩ := hR.mp hP'
        exact ⟨Q, hQ, fun x hx ↦ hav (t0 (s.perm x)) (by simp [hx]),
          fun x hx ↦ hne (t0 (s.perm x)) (by simp [hx]), hpar⟩
    rw [hL', hR']
    cases hs : s.rev <;> simp only [Bool.false_eq_true, ↓reduceIte, hts_eq]
    · constructor
      · rintro ⟨P, hnd, hhd, hlast, hav, hne, hc⟩
        have hc' := weightedChain_gauge (fg := fg) hc hhd hlast
        rw [actArcs_involutive false fg arcs, hfg_i, hfg_j] at hc'
        exact ⟨P, hnd, hhd, hlast, hav, hne, hc'⟩
      · rintro ⟨P, hnd, hhd, hlast, hav, hne, hc⟩
        have hc' := weightedChain_gauge (fg := fg) hc hhd hlast
        rw [hfg_i, hfg_j, zmod2_cancel2] at hc'
        exact ⟨P, hnd, hhd, hlast, hav, hne, hc'⟩
    · constructor
      · rintro ⟨P, hnd, hhd, hlast, hav, hne, hc⟩
        have hc' := weightedChain_reverse (fg := fg) hc hhd hlast
        rw [actArcs_involutive true fg arcs, hfg_i, hfg_j] at hc'
        exact ⟨P.reverse, List.nodup_reverse.mpr hnd, by simpa using hlast, by simpa using hhd,
          fun k hk hmem ↦ hav k hk (List.mem_reverse.mp hmem),
          fun k hk ↦ List.mem_reverse.mpr (hne k hk), hc'⟩
      · rintro ⟨P, hnd, hhd, hlast, hav, hne, hc⟩
        have hc' := weightedChain_reverse (fg := fg) hc hhd hlast
        rw [hfg_j, hfg_i, zmod2_cancel2_swap] at hc'
        exact ⟨P.reverse, List.nodup_reverse.mpr hnd, by simpa using hlast, by simpa using hhd,
          fun k hk hmem ↦ hav k hk (List.mem_reverse.mp hmem),
          fun k hk ↦ List.mem_reverse.mpr (hne k hk), hc'⟩
  have hthird_perm : ∀ {i j : Fin 3}, i ≠ j →
      thirdFin3 (if s.rev then s.perm j else s.perm i)
        (if s.rev then s.perm i else s.perm j) = s.perm (thirdFin3 i j) := by
    intro i j hij
    have h1 := thirdFin3_ne hij
    have h2 : (if s.rev then s.perm j else s.perm i) ≠ (if s.rev then s.perm i else s.perm j) := by
      cases s.rev <;> simp [s.perm.injective.ne hij, s.perm.injective.ne hij.symm]
    have h4 : s.perm (thirdFin3 i j) ≠ (if s.rev then s.perm j else s.perm i) ∧
        s.perm (thirdFin3 i j) ≠ (if s.rev then s.perm i else s.perm j) := by
      cases s.rev <;> simp [s.perm.injective.ne h1.1, s.perm.injective.ne h1.2]
    generalize (if s.rev then s.perm j else s.perm i) = a at h2 h4 ⊢
    generalize (if s.rev then s.perm i else s.perm j) = b at h2 h4 ⊢
    generalize s.perm (thirdFin3 i j) = c at h4 ⊢
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [thirdFin3_eq_ite]
  have hdir_eq : ∀ i j p,
      p ∈ (parityConfigOf (subdivideWeighted (actArcs s.rev fg arcs)) vs).dir i j ↔
      p ∈ (actConfig s (parityConfigOf (subdivideWeighted arcs) v0)).dir i j := by
    intro i j p
    by_cases hij : i = j
    · subst hij
      simp [(parityConfigOf _ _).dir_diag, (actConfig s _).dir_diag]
    · have hij' : (if s.rev then s.perm j else s.perm i) ≠
          (if s.rev then s.perm i else s.perm j) := by
        cases s.rev <;> simp [s.perm.injective.ne hij, s.perm.injective.ne (Ne.symm hij)]
      rw [mem_parityConfigOf_dir _ _ hij, mem_actConfig_dir, mem_parityConfigOf_dir _ _ hij']
      have hp := hpath i j p (some (thirdFin3 i j)) none
      constructor
      · rintro ⟨_, Q, hQ, hpar⟩
        rw [isDipath_deleteVertex_iff (fun h ↦ (thirdFin3_ne hij).1 (hts_inj h).symm)] at hQ
        obtain ⟨Q', hQ', hQav', _, hQpar'⟩ :=
          hp.mp ⟨Q, hQ.1, (fun x hx ↦ by cases hx; exact hQ.2), (fun _ hx ↦ by cases hx), hpar⟩
        refine ⟨hij', Q', ?_, hQpar'⟩
        rw [isDipath_deleteVertex_iff (fun h ↦ (thirdFin3_ne hij').1 (ht0_inj h).symm)]
        exact ⟨hQ', by rw [hthird_perm hij]; exact hQav' (thirdFin3 i j) rfl⟩
      · rintro ⟨_, Q', hQ', hpar'⟩
        rw [isDipath_deleteVertex_iff (fun h ↦ (thirdFin3_ne hij').1 (ht0_inj h).symm)] at hQ'
        rw [hthird_perm hij] at hQ'
        obtain ⟨Q, hQ, hQav, _, hQpar⟩ :=
          hp.mpr ⟨Q', hQ'.1, (fun x hx ↦ by cases hx; exact hQ'.2),
            (fun _ hx ↦ by cases hx), hpar'⟩
        refine ⟨hij, Q, ?_, hQpar⟩
        rw [isDipath_deleteVertex_iff (fun h ↦ (thirdFin3_ne hij).1 (hts_inj h).symm)]
        exact ⟨hQ, hQav (thirdFin3 i j) rfl⟩
  refine ParityConfig.ext ?_ ?_
  · funext i j; ext p; exact hdir_eq i j p
  · funext i k j; ext p
    by_cases hnd : i = j ∨ i = k ∨ j = k
    · simp [(parityConfigOf _ _).via_non_distinct i k j hnd,
        (actConfig s _).via_non_distinct i k j hnd]
    · push Not at hnd
      obtain ⟨hij, hik, hjk⟩ := hnd
      have hij' : (if s.rev then s.perm j else s.perm i) ≠
          (if s.rev then s.perm i else s.perm j) := by
        cases s.rev <;> simp [s.perm.injective.ne hij, s.perm.injective.ne hij.symm]
      have hik' : (if s.rev then s.perm j else s.perm i) ≠ s.perm k := by
        cases s.rev <;> simp [s.perm.injective.ne hik, s.perm.injective.ne hjk]
      have hjk' : (if s.rev then s.perm i else s.perm j) ≠ s.perm k := by
        cases s.rev <;> simp [s.perm.injective.ne hik, s.perm.injective.ne hjk]
      rw [mem_parityConfigOf_via _ _ hij hik hjk, mem_actConfig_via,
        mem_parityConfigOf_via _ _ hij' hik' hjk']
      have hnodir : (¬ HasDirPath (subdivideWeighted (actArcs s.rev fg arcs)) vs i j p) ↔
          (¬ HasDirPath (subdivideWeighted arcs) v0
            (if s.rev then s.perm j else s.perm i) (if s.rev then s.perm i else s.perm j)
            (p + s.gauge i + s.gauge j)) := by
        rw [← mem_parityConfigOf_dir _ _ hij, hdir_eq i j p, mem_actConfig_dir,
          mem_parityConfigOf_dir _ _ hij']
      refine and_congr ?_ hnodir
      have hp := hpath i j p none (some k)
      constructor
      · rintro ⟨_, _, _, Q, hQ, hkQ, hpar⟩
        obtain ⟨Q', hQ', _, hQne', hQpar'⟩ :=
          hp.mp ⟨Q, hQ, (fun _ hx ↦ by cases hx), (fun x hx ↦ by cases hx; exact hkQ), hpar⟩
        exact ⟨hij', hik', hjk', Q', hQ', hQne' k rfl, hQpar'⟩
      · rintro ⟨_, _, _, Q', hQ', hkQ', hpar'⟩
        obtain ⟨Q, hQ, _, hQne, hQpar⟩ :=
          hp.mpr ⟨Q', hQ', (fun _ hx ↦ by cases hx), (fun x hx ↦ by cases hx; exact hkQ'), hpar'⟩
        exact ⟨hij, hik, hjk, Q, hQ, hQne k rfl, hQpar⟩

/-- `actArcs` preserves `TerminalsOnCommonFaceStraight` for any template-valid arc list. -/
theorem terminalsOnCommonFaceStraight_subdivide_actArcs (T : TemplateId) (s : Sym96)
    (fg : Fin T.n → ZMod 2) (arcs : List (Fin T.n × Fin T.n × ZMod 2))
    (hvalid : ∀ a ∈ arcs, a.1 ≠ a.2.1 ∧
      (addCliqueAndApex T.graph (termFin T 0) (termFin T 1) (termFin T 2)).Adj
        (some a.1) (some a.2.1)) :
    TerminalsOnCommonFaceStraight (underlyingGraph (subdivideWeighted (actArcs s.rev fg arcs)))
      (Sum.inl (termFin T (s.perm 0))) (Sum.inl (termFin T (s.perm 1)))
      (Sum.inl (termFin T (s.perm 2))) := by
  have hvalid' : ∀ a ∈ actArcs s.rev fg arcs, a.1 ≠ a.2.1 ∧
      (addCliqueAndApex T.graph (termFin T 0) (termFin T 1) (termFin T 2)).Adj
        (some a.1) (some a.2.1) := by
    intro a ha
    simp only [actArcs, List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    have hv := hvalid b hb
    cases s.rev
    · exact hv
    · exact ⟨hv.1.symm, hv.2.symm⟩
  exact TerminalsOnCommonFaceStraight.of_perm
    (v := fun i ↦ Sum.inl (termFin T i)) s.perm
    (terminalsOnCommonFaceStraight_subdivideWeighted T _ hvalid')

end SymmetryGroup

end Papers.arxiv_2407_00237
