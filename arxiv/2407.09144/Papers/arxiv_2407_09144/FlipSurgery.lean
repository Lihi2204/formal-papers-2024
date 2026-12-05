module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Vernitski, "Gauss diagrams as cubic
   graphs: The choice of the Hamiltonian cycle matters", arXiv:2407.09144,
   https://arxiv.org/abs/2407.09144. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09144.FlipSigns
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Single-Flip Surgery on Planar Realizable Gauss Diagrams

This module completes the proof of the combinatorial single-flip surgery theorem of Section 4 of
*Gauss diagrams as cubic graphs: The choice of the Hamiltonian cycle matters* (`arXiv:2407.09144`):
when a chord matching `M` on `Fin (2 * n)` has two adjacent interlacing chords `(0, k)` and
`(k - 1, 2 * n - 1)` and is planar realizable, performing a single flip along the two chords
preserves planar realizability (`isRealizableMatching_singleFlipMatching`).

Using `sign_eq_of_isPlanar_hasAdjacentInterlacingChords` from `FlipSigns` (and negating all signs
if necessary), we may assume both adjacent interlacing chords have crossing sign `1`. Conjugating
the face permutation by the half-edge involution reversing the second arc and factoring both face
permutations through a common intermediate permutation `π` via three disjoint transpositions
preserves the face count `n + 2` and hence planarity.

## Main declarations

* `isRealizableMatching_singleFlipMatching`: single-flip surgery preserves planar realizability.
* `isRealizableMatching_singleFlipMatching_iff`: equivalence of planar realizability before and
  after a single flip.

## Source correspondence

* Section 4 (`sec:preserved`), Proof of Theorem (Figures 9–10): local planar surgery preserving
  realizability when the two adjacent interlacing chords have equal crossing orientation.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_09144

open Equiv Equiv.Perm TauCeti

section BigonSwapSurgery

private theorem orbitCount_eq_of_bigon_surgery {α : Type*} [Finite α]
    (f f' : Equiv.Perm α) (a' b' c' d' f1p f1m f2p f2m : α)
    (hpw : ([a', b', c', d', f1p, f1m, f2p, f2m] : List α).Pairwise (· ≠ ·))
    (hf'a : f' a' = f1m) (hf'b : f' b' = f2p) (hf'f1p : f' f1p = f2m) (hf'f2m : f' f2m = f1p)
    (hfa : f a' = f' f1m) (hfb : f b' = f' f2p) (hfc : f c' = f2m) (hfd : f d' = f1p)
    (hff1p : f f1p = f' d') (hff1m : f f1m = f2p) (hff2p : f f2p = f1m) (hff2m : f f2m = f' c')
    (hother : ∀ x, x ≠ a' → x ≠ b' → x ≠ c' → x ≠ d' →
      x ≠ f1p → x ≠ f1m → x ≠ f2p → x ≠ f2m → f x = f' x) :
    orbitCount f' = orbitCount f := by
  classical
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpw
  rcases hpw with
    ⟨⟨hab, hac, had, haf1p, haf1m, haf2p, haf2m⟩,
     ⟨hbc, hbd, hbf1p, hbf1m, hbf2p, hbf2m⟩,
     ⟨hcd, hcf1p, hcf1m, hcf2p, hcf2m⟩,
     ⟨hdf1p, hdf1m, hdf2p, hdf2m⟩,
     ⟨hf1pf1m, hf1pf2p, hf1pf2m⟩,
     ⟨hf1mf2p, hf1mf2m⟩,
     ⟨hf2pf2m, _⟩⟩
  let π := f' * Equiv.swap f1p f2m * Equiv.swap b' f2p * Equiv.swap a' f1m
  have hπ_a : π a' = f' f1m := by
    simp only [π, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbf1m.symm hf1mf2p,
      Equiv.swap_apply_of_ne_of_ne hf1pf1m.symm hf1mf2m]
  have hπ_b : π b' = f' f2p := by
    simp only [π, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hab.symm hbf1m, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hf1pf2p.symm hf2pf2m]
  have hπ_c : π c' = f' c' := by
    simp only [π, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hac.symm hcf1m, Equiv.swap_apply_of_ne_of_ne hbc.symm hcf2p,
      Equiv.swap_apply_of_ne_of_ne hcf1p hcf2m]
  have hπ_d : π d' = f' d' := by
    simp only [π, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne had.symm hdf1m, Equiv.swap_apply_of_ne_of_ne hbd.symm hdf2p,
      Equiv.swap_apply_of_ne_of_ne hdf1p hdf2m]
  have hπ_f1p : π f1p = f1p := by
    simp only [π, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne haf1p.symm hf1pf1m,
      Equiv.swap_apply_of_ne_of_ne hbf1p.symm hf1pf2p, Equiv.swap_apply_left, hf'f2m]
  have hπ_f1m : π f1m = f1m := by
    simp only [π, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab haf2p,
      Equiv.swap_apply_of_ne_of_ne haf1p haf2m, hf'a]
  have hπ_f2p : π f2p = f2p := by
    simp only [π, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne haf2p.symm hf1mf2p.symm, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hbf1p hbf2m, hf'b]
  have hπ_f2m : π f2m = f2m := by
    simp only [π, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne haf2m.symm hf1mf2m.symm,
      Equiv.swap_apply_of_ne_of_ne hbf2m.symm hf2pf2m.symm, Equiv.swap_apply_right, hf'f1p]
  have hf'_fac : f' = π * Equiv.swap a' f1m * Equiv.swap b' f2p * Equiv.swap f1p f2m := by
    simp only [π, mul_assoc, Equiv.swap_mul_self, mul_one]
  have hf_fac : f = π * Equiv.swap d' f1p * Equiv.swap c' f2m * Equiv.swap f2p f1m := by
    apply Equiv.ext; intro x
    by_cases h1 : x = a'
    · subst h1; simp only [Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne haf2p haf1m, Equiv.swap_apply_of_ne_of_ne hac haf2m,
        Equiv.swap_apply_of_ne_of_ne had haf1p, hπ_a, hfa]
    · by_cases h2 : x = b'
      · subst h2; simp only [Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne hbf2p hbf1m, Equiv.swap_apply_of_ne_of_ne hbc hbf2m,
          Equiv.swap_apply_of_ne_of_ne hbd hbf1p, hπ_b, hfb]
      · by_cases h3 : x = c'
        · subst h3; simp only [Equiv.Perm.mul_apply]
          rw [Equiv.swap_apply_of_ne_of_ne hcf2p hcf1m, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hdf2m.symm hf1pf2m.symm, hπ_f2m, hfc]
        · by_cases h4 : x = d'
          · subst h4; simp only [Equiv.Perm.mul_apply]
            rw [Equiv.swap_apply_of_ne_of_ne hdf2p hdf1m,
              Equiv.swap_apply_of_ne_of_ne hcd.symm hdf2m, Equiv.swap_apply_left, hπ_f1p, hfd]
          · by_cases h5 : x = f1p
            · subst h5; simp only [Equiv.Perm.mul_apply]
              rw [Equiv.swap_apply_of_ne_of_ne hf1pf2p hf1pf1m,
                Equiv.swap_apply_of_ne_of_ne hcf1p.symm hf1pf2m, Equiv.swap_apply_right,
                hπ_d, hff1p]
            · by_cases h6 : x = f1m
              · subst h6; simp only [Equiv.Perm.mul_apply]
                rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hcf2p.symm hf2pf2m,
                  Equiv.swap_apply_of_ne_of_ne hdf2p.symm hf1pf2p.symm, hπ_f2p, hff1m]
              · by_cases h7 : x = f2p
                · subst h7; simp only [Equiv.Perm.mul_apply]
                  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hcf1m.symm hf1mf2m,
                    Equiv.swap_apply_of_ne_of_ne hdf1m.symm hf1pf1m.symm, hπ_f1m, hff2p]
                · by_cases h8 : x = f2m
                  · subst h8; simp only [Equiv.Perm.mul_apply]
                    rw [Equiv.swap_apply_of_ne_of_ne hf2pf2m.symm hf1mf2m.symm,
                      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hcd hcf1p, hπ_c, hff2m]
                  · simp only [π, Equiv.Perm.mul_apply]
                    rw [Equiv.swap_apply_of_ne_of_ne h7 h6, Equiv.swap_apply_of_ne_of_ne h3 h8,
                      Equiv.swap_apply_of_ne_of_ne h4 h5, Equiv.swap_apply_of_ne_of_ne h1 h6,
                      Equiv.swap_apply_of_ne_of_ne h2 h7, Equiv.swap_apply_of_ne_of_ne h5 h8]
                    exact hother x h1 h2 h3 h4 h5 h6 h7 h8
  let π1 := π * Equiv.swap a' f1m
  let π2 := π1 * Equiv.swap b' f2p
  have hπ1_f2p : π1 f2p = f2p := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne haf2p.symm hf1mf2p.symm, hπ_f2p]
  have hπ2_f2m : π2 f2m = f2m := by
    simp only [π2, π1, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hbf2m.symm hf2pf2m.symm,
      Equiv.swap_apply_of_ne_of_ne haf2m.symm hf1mf2m.symm, hπ_f2m]
  have ho1 : orbitCount π1 + 1 = orbitCount π :=
    orbitCount_mul_swap_add_one_of_not_sameCycle (not_sameCycle_of_fixed hπ_f1m haf1m)
  have ho2 : orbitCount π2 + 1 = orbitCount π1 :=
    orbitCount_mul_swap_add_one_of_not_sameCycle (not_sameCycle_of_fixed hπ1_f2p hbf2p)
  have ho3 : orbitCount f' + 1 = orbitCount π2 := by
    rw [hf'_fac]; exact orbitCount_mul_swap_add_one_of_not_sameCycle
      (not_sameCycle_of_fixed hπ2_f2m hf1pf2m)
  let ρ1 := π * Equiv.swap d' f1p
  let ρ2 := ρ1 * Equiv.swap c' f2m
  have hρ1_f2m : ρ1 f2m = f2m := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hdf2m.symm hf1pf2m.symm, hπ_f2m]
  have hρ2_f1m : ρ2 f1m = f1m := by
    simp only [ρ2, ρ1, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hcf1m.symm hf1mf2m,
      Equiv.swap_apply_of_ne_of_ne hdf1m.symm hf1pf1m.symm, hπ_f1m]
  have hr1 : orbitCount ρ1 + 1 = orbitCount π :=
    orbitCount_mul_swap_add_one_of_not_sameCycle (not_sameCycle_of_fixed hπ_f1p hdf1p)
  have hr2 : orbitCount ρ2 + 1 = orbitCount ρ1 :=
    orbitCount_mul_swap_add_one_of_not_sameCycle (not_sameCycle_of_fixed hρ1_f2m hcf2m)
  have hr3 : orbitCount f + 1 = orbitCount ρ2 := by
    rw [hf_fac]; exact orbitCount_mul_swap_add_one_of_not_sameCycle
      (not_sameCycle_of_fixed hρ2_f1m hf1mf2p.symm)
  omega

end BigonSwapSurgery

section LocalBigonSurgery

private def flipHalfEdgeFn (n k : ℕ) (p : Fin (2 * n) × Bool) : Fin (2 * n) × Bool :=
  (flipPerm (2 * n) k p.1, if p.1.val < k then p.2 else !p.2)

private theorem flipHalfEdgeFn_involutive (n k : ℕ) :
    Function.Involutive (flipHalfEdgeFn n k) := by
  rintro ⟨i, b⟩
  simp only [flipHalfEdgeFn, flipPerm_apply_apply, flipPerm_val_lt_iff]
  split_ifs <;> simp

private def flipHalfEdgePerm (n k : ℕ) : Equiv.Perm (Fin (4 * n)) :=
  (visitHalfEdgeEquiv n).permCongr
    ((flipHalfEdgeFn_involutive n k).toPerm (flipHalfEdgeFn n k))

private theorem flipHalfEdgePerm_apply (n k : ℕ) (i : Fin (2 * n)) (b : Bool) :
    flipHalfEdgePerm n k (visitHalfEdgeEquiv n (i, b)) =
      visitHalfEdgeEquiv n (flipPerm (2 * n) k i, if i.val < k then b else !b) := by
  simp [flipHalfEdgePerm, flipHalfEdgeFn]

private theorem flipHalfEdgePerm_symm (n k : ℕ) :
    (flipHalfEdgePerm n k).symm = flipHalfEdgePerm n k := by
  apply Equiv.ext; intro x
  obtain ⟨⟨i, b⟩, rfl⟩ := (visitHalfEdgeEquiv n).surjective x
  rw [Equiv.symm_apply_eq, flipHalfEdgePerm_apply, flipHalfEdgePerm_apply]
  simp only [flipPerm_apply_apply, flipPerm_val_lt_iff]
  split_ifs <;> simp

private theorem isPlanar_singleFlipMatching_of_pos_signs {n : ℕ}
    (M : PerfectMatching (Fin (2 * n))) (k : ℕ)
    (h : HasAdjacentInterlacingChords M k) (sign : Fin n → ℤˣ)
    (hplan : (toBasedOrientedGaussCode M sign).toOrientedPDCode.toPDCode.IsPlanar)
    (hs0 : sign (chordRank M ⟨0, by have := h.k_add_two_le; omega⟩) = 1)
    (hs1 : sign (chordRank M ⟨k - 1, by have := h.k_add_two_le; omega⟩) = 1) :
    ∃ sign' : Fin n → ℤˣ,
      (toBasedOrientedGaussCode (singleFlipMatching M k h) sign').toOrientedPDCode.toPDCode.IsPlanar
      := by
  have hk_lo := h.two_le_k; have hk_hi := h.k_add_two_le
  have hn : n ≠ 0 := h.n_ne_zero; have h2n : NeZero (2 * n) := ⟨by omega⟩
  have htf : (true : Bool) ≠ false := Bool.false_ne_true.symm
  set M' := singleFlipMatching M k h; set τ := flipPerm (2 * n) k
  set u0 : Fin (2 * n) := ⟨0, by omega⟩; set u1 : Fin (2 * n) := ⟨k - 1, by omega⟩
  set v0 : Fin (2 * n) := ⟨k, by omega⟩; set v1 : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
  let sign' : Fin n → ℤˣ := fun c' ↦
    let u' := firstVisit M' c'; let v' := secondVisit M' c'
    if u' = u0 ∨ u' = u1 then -1
    else if u'.val < k ∧ v'.val < k then sign (chordRank M (τ u'))
    else -sign (chordRank M (τ u'))
  refine ⟨sign', ?_⟩
  set D := toBasedOrientedGaussCode M sign; set D' := toBasedOrientedGaussCode M' sign'
  set P := D.toOrientedPDCode.toPDCode; set P' := D'.toOrientedPDCode.toPDCode
  have hface_P : P.faceCount = n + 2 :=
    (isPlanar_toOrientedPDCode_iff_faceCount hn D).mp hplan
  rw [isPlanar_toOrientedPDCode_iff_faceCount hn D']
  set H := visitHalfEdgeEquiv n
  set φ := flipHalfEdgePerm n k
  set a' := H (u1, false)
  set b' := H (u0, true)
  set c' := H (v1, false)
  set d' := H (v0, true)
  set f1p := H (v1, true)
  set f1m := H (u0, false)
  set f2p := H (u1, true)
  set f2m := H (v0, false)
  have hφ_a' : φ a' = a' := by
    rw [flipHalfEdgePerm_apply, flipPerm_apply_of_lt (by dsimp [u1]; omega)]
    simp [a', H, show u1.val < k by dsimp [u1]; omega]
  have hφ_b' : φ b' = b' := by
    rw [flipHalfEdgePerm_apply, flipPerm_apply_of_lt (by dsimp [u0]; omega)]
    simp [b', H, show u0.val < k by dsimp [u0]; omega]
  have hφ_f1m : φ f1m = f1m := by
    rw [flipHalfEdgePerm_apply, flipPerm_apply_of_lt (by dsimp [u0]; omega)]
    simp [f1m, H, show u0.val < k by dsimp [u0]; omega]
  have hφ_f2p : φ f2p = f2p := by
    rw [flipHalfEdgePerm_apply, flipPerm_apply_of_lt (by dsimp [u1]; omega)]
    simp [f2p, H, show u1.val < k by dsimp [u1]; omega]
  have hφ_c' : φ c' = d' := by
    rw [flipHalfEdgePerm_apply, flipPerm_apply_of_le (by dsimp [v1]; omega)]
    simp only [d', H, show ¬ (v1.val < k) by dsimp [v1]; omega, ↓reduceIte, Bool.not_false]
    congr 2; ext; dsimp [v0, v1]; omega
  have hφ_d' : φ d' = c' := by
    rw [flipHalfEdgePerm_apply, flipPerm_apply_of_le (by dsimp [v0]; omega)]
    simp only [c', H, show ¬ (v0.val < k) by dsimp [v0]; omega, ↓reduceIte, Bool.not_true]
    congr 2; ext; dsimp [v0, v1]; omega
  have hφ_f1p : φ f1p = f2m := by
    rw [flipHalfEdgePerm_apply, flipPerm_apply_of_le (by dsimp [v1]; omega)]
    simp only [f2m, H, show ¬ (v1.val < k) by dsimp [v1]; omega, ↓reduceIte, Bool.not_true]
    congr 2; ext; dsimp [v0, v1]; omega
  have hφ_f2m : φ f2m = f1p := by
    rw [flipHalfEdgePerm_apply, flipPerm_apply_of_le (by dsimp [v0]; omega)]
    simp only [f1p, H, show ¬ (v0.val < k) by dsimp [v0]; omega, ↓reduceIte, Bool.not_false]
    congr 2; ext; dsimp [v0, v1]; omega
  have hMu0 : M.val u0 = v0 := h.partner_zero (by omega)
  have hMv0 : M.val v0 = u0 := h.partner_k (by omega)
  have hMu1 : M.val u1 = v1 := h.partner_k_sub_one (by omega)
  have hMv1 : M.val v1 = u1 := h.partner_last (by omega)
  have hM'u0 : M'.val u0 = v0 := singleFlipMatching_val_zero M k h
  have hM'v0 : M'.val v0 = u0 := singleFlipMatching_val_k M k h
  have hM'u1 : M'.val u1 = v1 := singleFlipMatching_val_k_sub_one M k h
  have hM'v1 : M'.val v1 = u1 := singleFlipMatching_val_last M k h
  have hsc0 : sign (chordRank M u0) = 1 := hs0
  have hsc0' : sign (chordRank M v0) = 1 := by rw [← hMu0, chordRank_partner, hsc0]
  have hsc1 : sign (chordRank M u1) = 1 := hs1
  have hsc1' : sign (chordRank M v1) = 1 := by rw [← hMu1, chordRank_partner, hsc1]
  have hu0v0 : u0 < v0 := Fin.lt_def.mpr (by dsimp [u0, v0]; omega)
  have hv0u0 : ¬ (v0 < u0) := not_lt.mpr hu0v0.le
  have hu1v1 : u1 < v1 := Fin.lt_def.mpr (by dsimp [u1, v1]; omega)
  have hv1u1 : ¬ (v1 < u1) := not_lt.mpr hu1v1.le
  have hs'0 : sign' (chordRank M' u0) = -1 := by
    have hfv : firstVisit M' (chordRank M' u0) = u0 := by
      rw [firstVisit_chordRank, hM'u0, min_eq_left hu0v0.le]
    simp [sign', hfv]
  have hs'0' : sign' (chordRank M' v0) = -1 := by rw [← hM'u0, chordRank_partner, hs'0]
  have hs'1 : sign' (chordRank M' u1) = -1 := by
    have hfv : firstVisit M' (chordRank M' u1) = u1 := by
      rw [firstVisit_chordRank, hM'u1, min_eq_left hu1v1.le]
    simp [sign', hfv]
  have hs'1' : sign' (chordRank M' v1) = -1 := by rw [← hM'u1, chordRank_partner, hs'1]
  set E := P'.edgePair.val
  have hE_eq : P.edgePair.val = E := by
    apply Equiv.ext; intro x; obtain ⟨⟨i, b⟩, rfl⟩ := H.surjective x
    simp [E, P, P', D, D', H, BasedOrientedGaussCode.toOrientedPDCode_edgePair_visitHalfEdge]
  have hrot_v1 : finRotate (2 * n) v1 = u0 := by
    ext; simp [v1, u0, finRotate_apply, Fin.add_def, show 2 * n - 1 + 1 = 2 * n by omega]
  have hrot_u1 : finRotate (2 * n) u1 = v0 := by
    ext; simp [u1, v0, finRotate_apply, Fin.add_def, show k - 1 + 1 = k by omega,
      Nat.mod_eq_of_lt (by omega : k < 2 * n)]
  have hE_f1p : E f1p = f1m := by
    simp [E, P', D', f1p, f1m, H, BasedOrientedGaussCode.toOrientedPDCode_edgePair_visitHalfEdge,
      hrot_v1]
  have hE_f1m : E f1m = f1p := by rw [← hE_f1p, P'.edgePair.apply_apply]
  have hE_f2p : E f2p = f2m := by
    simp [E, P', D', f2p, f2m, H, BasedOrientedGaussCode.toOrientedPDCode_edgePair_visitHalfEdge,
      hrot_u1]
  have hE_f2m : E f2m = f2p := by rw [← hE_f2p, P'.edgePair.apply_apply]
  have hφE_other : ∀ x, x ≠ f1p → x ≠ f1m → x ≠ f2p → x ≠ f2m →
      φ.permCongr E x = E x := by
    intro x h1 h2 h3 h4
    obtain ⟨⟨i, fl⟩, rfl⟩ := H.surjective x
    rw [Equiv.permCongr_apply, flipHalfEdgePerm_symm, flipHalfEdgePerm_apply]
    by_cases hilt : i.val < k
    · simp only [hilt, ↓reduceIte, flipPerm_apply_of_lt hilt]
      cases fl
      · have hi0 : i.val ≠ 0 := fun h0 ↦ h2 (congrArg (fun z ↦ H (z, false)) (Fin.ext h0))
        have hrot : (finRotate (2 * n)).symm i = ⟨i.val - 1, by omega⟩ := by
          rw [Equiv.symm_apply_eq]; ext
          simp [finRotate_apply, Fin.add_def, show i.val - 1 + 1 = i.val by omega,
            Nat.mod_eq_of_lt i.isLt]
        simp only [E, P', D', H, BasedOrientedGaussCode.toOrientedPDCode_edgePair_visitHalfEdge,
          Bool.false_eq_true, ↓reduceIte, hrot]
        rw [flipHalfEdgePerm_apply]
        have hlt1 : (⟨i.val - 1, by omega⟩ : Fin (2 * n)).val < k := by dsimp; omega
        simp [hlt1]
      · have hik1 : i.val ≠ k - 1 := fun h0 ↦ h3 (congrArg (fun z ↦ H (z, true)) (Fin.ext h0))
        have hrot : finRotate (2 * n) i = ⟨i.val + 1, by omega⟩ := by
          ext; simp [finRotate_apply, Fin.add_def, Nat.mod_eq_of_lt (by omega : i.val + 1 < 2 * n)]
        simp only [E, P', D', H, BasedOrientedGaussCode.toOrientedPDCode_edgePair_visitHalfEdge,
          ↓reduceIte, hrot]
        rw [flipHalfEdgePerm_apply]
        have hlt1 : (⟨i.val + 1, by omega⟩ : Fin (2 * n)).val < k := by dsimp; omega
        simp [hlt1]
    · have hile : k ≤ i.val := not_lt.mp hilt
      simp only [hilt, ↓reduceIte]
      cases fl
      · have hik : i.val ≠ k := fun h0 ↦ h4 (congrArg (fun z ↦ H (z, false)) (Fin.ext h0))
        have hτi : (τ i).val = 2 * n - 1 + k - i.val := by rw [flipPerm_apply_of_le hile]
        have hrot1 : finRotate (2 * n) (τ i) = ⟨2 * n - 1 + k - i.val + 1, by omega⟩ := by
          ext; simp [finRotate_apply, Fin.add_def, hτi,
            Nat.mod_eq_of_lt (by omega : 2 * n - 1 + k - i.val + 1 < 2 * n)]
        have hrot2 : (finRotate (2 * n)).symm i = ⟨i.val - 1, by omega⟩ := by
          rw [Equiv.symm_apply_eq]; ext
          simp [finRotate_apply, Fin.add_def, show i.val - 1 + 1 = i.val by omega,
            Nat.mod_eq_of_lt i.isLt]
        simp only [E, P', D', H, BasedOrientedGaussCode.toOrientedPDCode_edgePair_visitHalfEdge,
          Bool.not_false, Bool.false_eq_true, ↓reduceIte, hrot2]
        rw [show finRotate (2 * n) (flipPerm (2 * n) k i) =
            ⟨2 * n - 1 + k - i.val + 1, by omega⟩ from hrot1, flipHalfEdgePerm_apply]
        have hge : ¬ ((⟨2 * n - 1 + k - i.val + 1, by omega⟩ : Fin (2 * n)).val < k) := by
          dsimp; omega
        simp only [hge, ↓reduceIte, Bool.not_false]
        congr 2; rw [flipPerm_apply_of_le (not_lt.mp hge)]; ext; dsimp; omega
      · have hilast : i.val ≠ 2 * n - 1 :=
          fun h0 ↦ h1 (congrArg (fun z ↦ H (z, true)) (Fin.ext h0))
        have hτi : (τ i).val = 2 * n - 1 + k - i.val := by rw [flipPerm_apply_of_le hile]
        have hrot1 : (finRotate (2 * n)).symm (τ i) = ⟨2 * n - 1 + k - i.val - 1, by omega⟩ := by
          rw [Equiv.symm_apply_eq]; ext
          simp [finRotate_apply, Fin.add_def, hτi,
            show 2 * n - 1 + k - i.val - 1 + 1 = 2 * n - 1 + k - i.val by omega,
            Nat.mod_eq_of_lt (by omega : 2 * n - 1 + k - i.val < 2 * n)]
        have hrot2 : finRotate (2 * n) i = ⟨i.val + 1, by omega⟩ := by
          ext; simp [finRotate_apply, Fin.add_def, Nat.mod_eq_of_lt (by omega : i.val + 1 < 2 * n)]
        simp only [E, P', D', H, BasedOrientedGaussCode.toOrientedPDCode_edgePair_visitHalfEdge,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrot2]
        rw [show (finRotate (2 * n)).symm (flipPerm (2 * n) k i) =
            ⟨2 * n - 1 + k - i.val - 1, by omega⟩ from hrot1, flipHalfEdgePerm_apply]
        have hge : ¬ ((⟨2 * n - 1 + k - i.val - 1, by omega⟩ : Fin (2 * n)).val < k) := by
          dsimp; omega
        simp only [hge, ↓reduceIte, Bool.not_true]
        congr 2; rw [flipPerm_apply_of_le (not_lt.mp hge)]; ext; dsimp; omega
  have hφE_f1p : φ.permCongr E f1p = f2p := by
    rw [Equiv.permCongr_apply, flipHalfEdgePerm_symm, hφ_f1p, hE_f2m, hφ_f2p]
  have hφE_f2p : φ.permCongr E f2p = f1p := by
    rw [Equiv.permCongr_apply, flipHalfEdgePerm_symm, hφ_f2p, hE_f2p, hφ_f2m]
  have hφE_f1m : φ.permCongr E f1m = f2m := by
    rw [Equiv.permCongr_apply, flipHalfEdgePerm_symm, hφ_f1m, hE_f1m, hφ_f1p]
  have hφE_f2m : φ.permCongr E f2m = f1m := by
    rw [Equiv.permCongr_apply, flipHalfEdgePerm_symm, hφ_f2m, hE_f1p, hφ_f1m]
  have hrot_interior : ∀ (i : Fin (2 * n)) (fl : Bool),
      i.val ≠ 0 → i.val ≠ k - 1 → i.val ≠ k → i.val ≠ 2 * n - 1 →
      φ.permCongr P.crossingRotation (H (i, fl)) = P'.crossingRotation (H (i, fl)) := by
    intro i fl hi0 hik1 hik hilast
    set j := M'.val i
    have hj_eq : j = τ (M.val (τ i)) :=
      singleFlipMatching_val_of_mem_interior M k h hi0 hik1 hik hilast
    have hMτi : M.val (τ i) = τ j := by rw [hj_eq, flipPerm_apply_apply]
    have hj0 : j.val ≠ 0 := fun h0 ↦
      partner_ne_of_ne_partner M' hM'u0 (fun heq ↦ hik (congrArg Fin.val heq)) (Fin.ext h0)
    have hjk1 : j.val ≠ k - 1 := fun h0 ↦
      partner_ne_of_ne_partner M' hM'u1 (fun heq ↦ hilast (congrArg Fin.val heq)) (Fin.ext h0)
    have hcr_eq : chordRank M (τ (firstVisit M' (chordRank M' i))) = chordRank M (τ i) := by
      rw [firstVisit_chordRank]
      rcases min_choice i j with hm | hm
      · rw [hm]
      · rw [hm, ← hMτi, chordRank_partner]
    have hu'_ne : firstVisit M' (chordRank M' i) ≠ u0 ∧
        firstVisit M' (chordRank M' i) ≠ u1 := by
      rw [firstVisit_chordRank]
      rcases min_choice i j with hm | hm
      · rw [hm]; exact ⟨fun h ↦ hi0 (congrArg Fin.val h), fun h ↦ hik1 (congrArg Fin.val h)⟩
      · rw [hm]; exact ⟨fun h ↦ hj0 (congrArg Fin.val h), fun h ↦ hjk1 (congrArg Fin.val h)⟩
    have hboth_lt : (firstVisit M' (chordRank M' i)).val < k ∧
        (secondVisit M' (chordRank M' i)).val < k ↔ i.val < k ∧ j.val < k := by
      have hfv := firstVisit_chordRank M' i
      have hsv : secondVisit M' (chordRank M' i) = max i j := by
        rw [secondVisit_apply, hfv]
        rcases le_total i j with hle | hle
        · rw [min_eq_left hle, max_eq_right hle]
        · rw [min_eq_right hle, max_eq_left hle, M'.apply_apply]
      rw [hfv, hsv]
      rcases le_total i j with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
      · rw [min_eq_right hle, max_eq_left hle, and_comm]
    have hsign'_val : sign' (chordRank M' i) =
        if i.val < k ∧ j.val < k then sign (chordRank M (τ i))
        else -sign (chordRank M (τ i)) := by
      simp only [sign', hu'_ne.1, hu'_ne.2, or_self, ↓reduceIte, hboth_lt, hcr_eq]
    rw [Equiv.permCongr_apply, flipHalfEdgePerm_symm, flipHalfEdgePerm_apply,
      crossingRotation_toBasedOrientedGaussCode, crossingRotation_toBasedOrientedGaussCode,
      hMτi, flipHalfEdgePerm_apply]
    congr 1
    refine Prod.ext (flipPerm_apply_apply (2 * n) k j) ?_
    dsimp only
    have hτj_lt : (τ j).val < k ↔ j.val < k := flipPerm_val_lt_iff (2 * n) k j
    change (if (τ j).val < k then
        (if i.val < k then fl else !fl) ^^ decide (τ i < τ j) !=
          decide (sign (chordRank M (τ i)) = 1)
      else !((if i.val < k then fl else !fl) ^^ decide (τ i < τ j) !=
        decide (sign (chordRank M (τ i)) = 1))) =
      (fl ^^ decide (i < j) != decide (sign' (chordRank M' i) = 1))
    simp only [hτj_lt]
    have hneg_dec : decide ((-sign (chordRank M (τ i))) = 1) =
        !decide (sign (chordRank M (τ i)) = 1) := by
      rcases Int.units_eq_one_or (sign (chordRank M (τ i))) with hs | hs <;> simp [hs]
    by_cases hilt : i.val < k <;> by_cases hjlt : j.val < k
    · have hτi : τ i = i := flipPerm_apply_of_lt hilt
      have hτj : τ j = j := flipPerm_apply_of_lt hjlt
      simp [hilt, hjlt, hsign'_val, hτi, hτj]
    · have hij : i < j := Fin.lt_def.mpr (by omega)
      have hτij : τ i < τ j := by
        rw [flipPerm_apply_of_lt hilt, flipPerm_apply_of_le (not_lt.mp hjlt)]
        exact Fin.lt_def.mpr (by dsimp; omega)
      simp only [hilt, hjlt, and_false, ↓reduceIte, hsign'_val, hneg_dec, hij, hτij]
      cases fl <;> cases decide (sign (chordRank M (τ i)) = 1) <;> rfl
    · have hij : ¬ (i < j) := not_lt.mpr (Fin.le_def.mpr (by omega))
      have hτij : ¬ (τ i < τ j) := by
        rw [flipPerm_apply_of_le (not_lt.mp hilt), flipPerm_apply_of_lt hjlt]
        exact not_lt.mpr (Fin.le_def.mpr (by dsimp; omega))
      simp only [hilt, hjlt, false_and, ↓reduceIte, hsign'_val, hneg_dec, hij, hτij]
      cases fl <;> cases decide (sign (chordRank M (τ i)) = 1) <;> rfl
    · have hlt_iff : τ i < τ j ↔ j < i :=
        flipPerm_lt_flipPerm_iff (not_lt.mp hilt) (not_lt.mp hjlt)
      have hdec : decide (τ i < τ j) = !decide (i < j) := by
        by_cases hij : i < j
        · have hnot : ¬ (τ i < τ j) := by rw [hlt_iff]; exact lt_asymm hij
          simp [hij, hnot]
        · have hji : j < i := (lt_or_gt_of_ne (M'.apply_ne i).symm).resolve_left hij
          have hlt : τ i < τ j := hlt_iff.mpr hji
          simp [hij, hlt]
      simp only [hilt, hjlt, and_false, ↓reduceIte, hsign'_val, hneg_dec, hdec]
      cases fl <;> cases decide (i < j) <;> cases decide (sign (chordRank M (τ i)) = 1) <;> rfl
  set f' := P'.facePerm; set f := φ.permCongr P.facePerm
  have hf_def : f = (φ.permCongr E) * (φ.permCongr P.crossingRotation) := by
    change φ.permCongr P.facePerm = _
    rw [PDCode.facePerm_def, Equiv.permCongr_mul, hE_eq]
  have hf_app : ∀ x, f x = φ.permCongr E (φ (P.crossingRotation (φ x))) := by
    intro x
    rw [hf_def, Equiv.Perm.mul_apply, Equiv.permCongr_apply φ P.crossingRotation x,
      flipHalfEdgePerm_symm]
  have hs'0_ne : sign' (chordRank M' u0) ≠ 1 := by rw [hs'0]; decide
  have hs'0'_ne : sign' (chordRank M' v0) ≠ 1 := by rw [hs'0']; decide
  have hs'1_ne : sign' (chordRank M' u1) ≠ 1 := by rw [hs'1]; decide
  have hs'1'_ne : sign' (chordRank M' v1) ≠ 1 := by rw [hs'1']; decide
  have hf'_f1m : f' f1m = E d' := by
    simp [f', PDCode.facePerm_apply, E, P', D', f1m, d', H,
      crossingRotation_toBasedOrientedGaussCode, hM'u0, hs'0_ne, hu0v0]
  have hf'_d' : f' d' = E b' := by
    simp [f', PDCode.facePerm_apply, E, P', D', d', b', H,
      crossingRotation_toBasedOrientedGaussCode, hM'v0, hs'0'_ne, hv0u0]
  have hf'_f2p : f' f2p = E c' := by
    simp [f', PDCode.facePerm_apply, E, P', D', f2p, c', H,
      crossingRotation_toBasedOrientedGaussCode, hM'u1, hs'1_ne, hu1v1]
  have hf'_c' : f' c' = E a' := by
    simp [f', PDCode.facePerm_apply, E, P', D', c', a', H,
      crossingRotation_toBasedOrientedGaussCode, hM'v1, hs'1'_ne, hv1u1]
  have hφE_a' : φ.permCongr E a' = E a' :=
    hφE_other a' (visitHalfEdge_ne_of_snd Bool.false_ne_true)
      (visitHalfEdge_ne_of_fst (by dsimp [u1, u0]; omega))
      (visitHalfEdge_ne_of_snd Bool.false_ne_true)
      (visitHalfEdge_ne_of_fst (by dsimp [u1, v0]; omega))
  have hφE_b' : φ.permCongr E b' = E b' :=
    hφE_other b' (visitHalfEdge_ne_of_fst (by dsimp [u0, v1]; omega))
      (visitHalfEdge_ne_of_snd htf) (visitHalfEdge_ne_of_fst (by dsimp [u0, u1]; omega))
      (visitHalfEdge_ne_of_snd htf)
  have hφE_c' : φ.permCongr E c' = E c' :=
    hφE_other c' (visitHalfEdge_ne_of_snd Bool.false_ne_true)
      (visitHalfEdge_ne_of_fst (by dsimp [v1, u0]; omega))
      (visitHalfEdge_ne_of_snd Bool.false_ne_true)
      (visitHalfEdge_ne_of_fst (by dsimp [v1, v0]; omega))
  have hφE_d' : φ.permCongr E d' = E d' :=
    hφE_other d' (visitHalfEdge_ne_of_fst (by dsimp [v0, v1]; omega))
      (visitHalfEdge_ne_of_snd htf) (visitHalfEdge_ne_of_fst (by dsimp [v0, u1]; omega))
      (visitHalfEdge_ne_of_snd htf)
  have hpw : ([a', b', c', d', f1p, f1m, f2p, f2m] : List (Fin (4 * n))).Pairwise (· ≠ ·) := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    refine ⟨⟨visitHalfEdge_ne_of_snd Bool.false_ne_true,
        visitHalfEdge_ne_of_fst (by dsimp [u1, v1]; omega),
        visitHalfEdge_ne_of_snd Bool.false_ne_true, visitHalfEdge_ne_of_snd Bool.false_ne_true,
        visitHalfEdge_ne_of_fst (by dsimp [u1, u0]; omega),
        visitHalfEdge_ne_of_snd Bool.false_ne_true,
        visitHalfEdge_ne_of_fst (by dsimp [u1, v0]; omega)⟩,
      ⟨visitHalfEdge_ne_of_snd htf, visitHalfEdge_ne_of_fst (by dsimp [u0, v0]; omega),
        visitHalfEdge_ne_of_fst (by dsimp [u0, v1]; omega), visitHalfEdge_ne_of_snd htf,
        visitHalfEdge_ne_of_fst (by dsimp [u0, u1]; omega), visitHalfEdge_ne_of_snd htf⟩,
      ⟨visitHalfEdge_ne_of_snd Bool.false_ne_true, visitHalfEdge_ne_of_snd Bool.false_ne_true,
        visitHalfEdge_ne_of_fst (by dsimp [v1, u0]; omega),
        visitHalfEdge_ne_of_snd Bool.false_ne_true,
        visitHalfEdge_ne_of_fst (by dsimp [v1, v0]; omega)⟩,
      ⟨visitHalfEdge_ne_of_fst (by dsimp [v0, v1]; omega), visitHalfEdge_ne_of_snd htf,
        visitHalfEdge_ne_of_fst (by dsimp [v0, u1]; omega), visitHalfEdge_ne_of_snd htf⟩,
      ⟨visitHalfEdge_ne_of_snd htf, visitHalfEdge_ne_of_fst (by dsimp [v1, u1]; omega),
        visitHalfEdge_ne_of_snd htf⟩,
      ⟨visitHalfEdge_ne_of_snd Bool.false_ne_true,
        visitHalfEdge_ne_of_fst (by dsimp [u0, v0]; omega)⟩,
      ⟨visitHalfEdge_ne_of_snd htf, fun _ h ↦ h.elim⟩⟩
  have horb_eq : orbitCount f' = orbitCount f := by
    refine orbitCount_eq_of_bigon_surgery f f' a' b' c' d' f1p f1m f2p f2m hpw
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [PDCode.facePerm_apply,
        show P'.crossingRotation a' = f1p by
          simp [P', D', a', f1p, H, crossingRotation_toBasedOrientedGaussCode, hM'u1, hs'1_ne,
            hu1v1], hE_f1p]
    · rw [PDCode.facePerm_apply,
        show P'.crossingRotation b' = f2m by
          simp [P', D', b', f2m, H, crossingRotation_toBasedOrientedGaussCode, hM'u0, hs'0_ne,
            hu0v0], hE_f2m]
    · rw [PDCode.facePerm_apply,
        show P'.crossingRotation f1p = f2p by
          simp [P', D', f1p, f2p, H, crossingRotation_toBasedOrientedGaussCode, hM'v1, hs'1'_ne,
            hv1u1], hE_f2p]
    · rw [PDCode.facePerm_apply,
        show P'.crossingRotation f2m = f1m by
          simp [P', D', f2m, f1m, H, crossingRotation_toBasedOrientedGaussCode, hM'v0, hs'0'_ne,
            hv0u0], hE_f1m]
    · rw [hf_app, hφ_a',
        show P.crossingRotation a' = c' by
          simp [P, D, a', c', H, crossingRotation_toBasedOrientedGaussCode, hMu1, hsc1, hu1v1],
        hφ_c', hφE_d', hf'_f1m]
    · rw [hf_app, hφ_b',
        show P.crossingRotation b' = d' by
          simp [P, D, b', d', H, crossingRotation_toBasedOrientedGaussCode, hMu0, hsc0, hu0v0],
        hφ_d', hφE_c', hf'_f2p]
    · rw [hf_app, hφ_c',
        show P.crossingRotation d' = f1m by
          simp [P, D, d', f1m, H, crossingRotation_toBasedOrientedGaussCode, hMv0, hsc0', hv0u0],
        hφ_f1m, hφE_f1m]
    · rw [hf_app, hφ_d',
        show P.crossingRotation c' = f2p by
          simp [P, D, c', f2p, H, crossingRotation_toBasedOrientedGaussCode, hMv1, hsc1', hv1u1],
        hφ_f2p, hφE_f2p]
    · rw [hf_app, hφ_f1p,
        show P.crossingRotation f2m = b' by
          simp [P, D, f2m, b', H, crossingRotation_toBasedOrientedGaussCode, hMv0, hsc0', hv0u0],
        hφ_b', hφE_b', hf'_d']
    · rw [hf_app, hφ_f1m,
        show P.crossingRotation f1m = f2m by
          simp [P, D, f1m, f2m, H, crossingRotation_toBasedOrientedGaussCode, hMu0, hsc0, hu0v0],
        hφ_f2m, hφE_f1p]
    · rw [hf_app, hφ_f2p,
        show P.crossingRotation f2p = f1p by
          simp [P, D, f2p, f1p, H, crossingRotation_toBasedOrientedGaussCode, hMu1, hsc1, hu1v1],
        hφ_f1p, hφE_f2m]
    · rw [hf_app, hφ_f2m,
        show P.crossingRotation f1p = a' by
          simp [P, D, f1p, a', H, crossingRotation_toBasedOrientedGaussCode, hMv1, hsc1', hv1u1],
        hφ_a', hφE_a', hf'_c']
    · intro x ha hb hc hd h1 h2 h3 h4
      obtain ⟨⟨i, fl⟩, rfl⟩ := H.surjective x
      have hi0 : i.val ≠ 0 := fun h0 ↦ by
        cases fl
        · exact h2 (congrArg (fun z ↦ H (z, false)) (Fin.ext h0))
        · exact hb (congrArg (fun z ↦ H (z, true)) (Fin.ext h0))
      have hik1 : i.val ≠ k - 1 := fun h0 ↦ by
        cases fl
        · exact ha (congrArg (fun z ↦ H (z, false)) (Fin.ext h0))
        · exact h3 (congrArg (fun z ↦ H (z, true)) (Fin.ext h0))
      have hik : i.val ≠ k := fun h0 ↦ by
        cases fl
        · exact h4 (congrArg (fun z ↦ H (z, false)) (Fin.ext h0))
        · exact hd (congrArg (fun z ↦ H (z, true)) (Fin.ext h0))
      have hilast : i.val ≠ 2 * n - 1 := fun h0 ↦ by
        cases fl
        · exact hc (congrArg (fun z ↦ H (z, false)) (Fin.ext h0))
        · exact h1 (congrArg (fun z ↦ H (z, true)) (Fin.ext h0))
      rw [hf_def, Equiv.Perm.mul_apply, hrot_interior i fl hi0 hik1 hik hilast,
        PDCode.facePerm_apply, crossingRotation_toBasedOrientedGaussCode]
      have hM'i0 : (M'.val i).val ≠ 0 := fun h0 ↦
        partner_ne_of_ne_partner M' hM'u0 (fun heq ↦ hik (congrArg Fin.val heq)) (Fin.ext h0)
      have hM'ik1 : (M'.val i).val ≠ k - 1 := fun h0 ↦
        partner_ne_of_ne_partner M' hM'u1 (fun heq ↦ hilast (congrArg Fin.val heq)) (Fin.ext h0)
      have hM'ik : (M'.val i).val ≠ k := fun h0 ↦
        partner_ne_of_ne_partner M' hM'v0 (fun heq ↦ hi0 (congrArg Fin.val heq)) (Fin.ext h0)
      have hM'ilast : (M'.val i).val ≠ 2 * n - 1 := fun h0 ↦
        partner_ne_of_ne_partner M' hM'v1 (fun heq ↦ hik1 (congrArg Fin.val heq)) (Fin.ext h0)
      exact hφE_other _
        (visitHalfEdge_ne_of_fst (by dsimp [v1]; omega))
        (visitHalfEdge_ne_of_fst (by dsimp [u0]; omega))
        (visitHalfEdge_ne_of_fst (by dsimp [u1]; omega))
        (visitHalfEdge_ne_of_fst (by dsimp [v0]; omega))
  rw [PDCode.faceCount_def, horb_eq, orbitCount_permCongr, ← PDCode.faceCount_def, hface_P]

/-- Performing a single flip along two adjacent interlacing chords preserves planar realizability
of a chord matching. -/
theorem isRealizableMatching_singleFlipMatching {n : ℕ}
    (M : PerfectMatching (Fin (2 * n))) (k : ℕ)
    (h : HasAdjacentInterlacingChords M k) (hreal : IsRealizableMatching M) :
    IsRealizableMatching (singleFlipMatching M k h) := by
  have hn : n ≠ 0 := h.n_ne_zero
  obtain ⟨sign, hplan⟩ := (isRealizableMatching_iff_exists_sign_isPlanar hn M).mp hreal
  rw [isRealizableMatching_iff_exists_sign_isPlanar hn]
  have hseq := sign_eq_of_isPlanar_hasAdjacentInterlacingChords M k h sign hplan
  rcases Int.units_eq_one_or (sign (chordRank M ⟨0, by have := h.k_add_two_le; omega⟩)) with
      hs0 | hs0
  · exact isPlanar_singleFlipMatching_of_pos_signs M k h sign hplan hs0 (hseq.trans hs0)
  · have hplan' : (toBasedOrientedGaussCode M (-sign)).toOrientedPDCode.toPDCode.IsPlanar :=
      (isPlanar_toBasedOrientedGaussCode_neg hn M sign).mpr hplan
    exact isPlanar_singleFlipMatching_of_pos_signs M k h (-sign) hplan'
      (by simp [hs0]) (by simp [hseq, hs0])

/-- A chord matching with adjacent interlacing chords is planar realizable iff its single-flipped
matching is planar realizable. -/
theorem isRealizableMatching_singleFlipMatching_iff {n : ℕ}
    (M : PerfectMatching (Fin (2 * n))) (k : ℕ) (h : HasAdjacentInterlacingChords M k) :
    IsRealizableMatching (singleFlipMatching M k h) ↔ IsRealizableMatching M := by
  refine ⟨fun h' ↦ ?_, isRealizableMatching_singleFlipMatching M k h⟩
  have hback := isRealizableMatching_singleFlipMatching (singleFlipMatching M k h) k
    (hasAdjacentInterlacingChords_singleFlipMatching M k h) h'
  rwa [singleFlipMatching_singleFlipMatching] at hback

end LocalBigonSurgery

end Papers.arxiv_2407_09144
