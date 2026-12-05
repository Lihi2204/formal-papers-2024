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

public import Papers.arxiv_2407_09144.FlipMatching
import TauCeti.Combinatorics.PermutationTriple.EulerCharacteristic
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Equal-Sign Constraint for Adjacent Interlacing Chords in Planar Diagrams

This module proves that in any planar crossing-sign realization of a chord matching `M` with two
adjacent interlacing chords `(0, k)` and `(k - 1, 2 * n - 1)`, the two chords must receive the
same crossing sign (`sign_eq_of_isPlanar_hasAdjacentInterlacingChords`).

If they had opposite signs, detaching the two external half-edge pairings and splitting the two
crossing 4-cycles into 2-cycles and fixed points would yield a permutation triple whose Euler
characteristic exceeds twice its number of monodromy orbits, contradicting
`TauCeti.PermutationTriple.eulerChar_le_two_mul_card_monodromyOrbits`.

## Main declarations

* `not_sameCycle_of_fixed`: a fixed point of `σ` cannot lie in the same cycle as any distinct point.
* `sign_eq_of_isPlanar_hasAdjacentInterlacingChords`: planar realizations assign equal crossing
  signs to adjacent interlacing chords.

## Source correspondence

* Section 4 (`sec:preserved`), Proof of Theorem (Figures 9–10): impossibility of opposite local
  crossing orientations on the two adjacent interlacing chords.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_09144

open Equiv Equiv.Perm TauCeti

section SwapHelpers

/-- A fixed point `y` of `σ` does not share a cycle with any distinct element `x`. -/
theorem not_sameCycle_of_fixed {α : Type*} {σ : Equiv.Perm α} {x y : α}
    (hfix : σ y = y) (hne : x ≠ y) : ¬ σ.SameCycle x y := by
  intro h
  obtain ⟨k, hk⟩ := h.symm
  have hinv : σ⁻¹ y = y := Equiv.Perm.inv_eq_iff_eq.mpr hfix.symm
  have hpow : ∀ z : ℤ, (σ ^ z) y = y := fun z ↦ by
    induction z using Int.induction_on with
    | zero => simp
    | succ m ih => rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hfix, ih]
    | pred m ih => rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply, hinv, ih]
  exact hne (hk.symm.trans (hpow k))

private theorem splitFourCycle_spec {α : Type*} [Finite α] [DecidableEq α]
    (σ : Equiv.Perm α) {x0 x1 x2 x3 : α}
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h03 : x0 ≠ x3)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (hs0 : σ x0 = x1) (hs1 : σ x1 = x2) (hs2 : σ x2 = x3) (hs3 : σ x3 = x0) :
    let ρ := σ * Equiv.swap x1 x3 * Equiv.swap x2 x3
    orbitCount ρ = orbitCount σ + 2 ∧
      ρ x0 = x1 ∧ ρ x1 = x0 ∧ ρ x2 = x2 ∧ ρ x3 = x3 ∧
      ∀ y, y ≠ x1 → y ≠ x2 → y ≠ x3 → ρ y = σ y := by
  intro ρ
  let ρ1 := σ * Equiv.swap x1 x3
  have hρ1_x2 : ρ1 x2 = x3 := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h12.symm h23, hs2]
  have horb1 : orbitCount ρ1 = orbitCount σ + 1 :=
    orbitCount_mul_swap_of_sameCycle h13
      ⟨2, by rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, sq, Equiv.Perm.mul_apply,
        hs1, hs2]⟩
  have horb2 : orbitCount ρ = orbitCount σ + 2 := by
    rw [orbitCount_mul_swap_of_sameCycle h23 ⟨1, by simpa [ρ1] using hρ1_x2⟩, horb1]
  refine ⟨horb2, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ρ, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne h02 h03, Equiv.swap_apply_of_ne_of_ne h01 h03, hs0]
  · simp only [ρ, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne h12 h13, Equiv.swap_apply_left, hs3]
  · simp only [ρ, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right, hs1]
  · simp only [ρ, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h12.symm h23, hs2]
  · intro y hy1 hy2 hy3
    simp only [ρ, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hy2 hy3, Equiv.swap_apply_of_ne_of_ne hy1 hy3]

private theorem orbitCount_add_four_of_insert_four {α : Type*} [Finite α]
    (fnew f : Equiv.Perm α) (d b e1p e1m e2p e2m : α)
    (hdb : d ≠ b) (hde1p : d ≠ e1p) (hde1m : d ≠ e1m) (hde2p : d ≠ e2p) (hde2m : d ≠ e2m)
    (hbe1p : b ≠ e1p) (hbe1m : b ≠ e1m) (hbe2p : b ≠ e2p) (hbe2m : b ≠ e2m)
    (he1pe1m : e1p ≠ e1m) (he1pe2p : e1p ≠ e2p) (he1pe2m : e1p ≠ e2m)
    (he1me2p : e1m ≠ e2p) (he1me2m : e1m ≠ e2m) (he2pe2m : e2p ≠ e2m)
    (hfix1 : fnew e1p = e1p) (hfix2 : fnew e1m = e1m)
    (hfix3 : fnew e2p = e2p) (hfix4 : fnew e2m = e2m)
    (hfd : f d = e2m) (hfe2m : f e2m = e1p) (hfe1p : f e1p = fnew d)
    (hfb : f b = e2p) (hfe2p : f e2p = e1m) (hfe1m : f e1m = fnew b)
    (hother : ∀ x, x ≠ d → x ≠ b → x ≠ e1p → x ≠ e1m → x ≠ e2p → x ≠ e2m → f x = fnew x) :
    orbitCount fnew = orbitCount f + 4 := by
  classical
  let g1 := fnew * Equiv.swap d e1p
  let g2 := g1 * Equiv.swap d e2m
  let g3 := g2 * Equiv.swap b e1m
  have hfeq : f = g3 * Equiv.swap b e2p := by
    apply Equiv.ext; intro x
    by_cases h1 : x = d
    · subst h1; simp only [g3, g2, g1, Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne hdb hde2p, Equiv.swap_apply_of_ne_of_ne hdb hde1m,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hde2m.symm he1pe2m.symm, hfix4, hfd]
    · by_cases h2 : x = b
      · subst h2; simp only [g3, g2, g1, Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbe2p.symm he1me2p.symm,
          Equiv.swap_apply_of_ne_of_ne hde2p.symm he2pe2m,
          Equiv.swap_apply_of_ne_of_ne hde2p.symm he1pe2p.symm, hfix3, hfb]
      · by_cases h3 : x = e1p
        · subst h3; simp only [g3, g2, g1, Equiv.Perm.mul_apply]
          rw [Equiv.swap_apply_of_ne_of_ne hbe1p.symm he1pe2p,
            Equiv.swap_apply_of_ne_of_ne hbe1p.symm he1pe1m,
            Equiv.swap_apply_of_ne_of_ne hde1p.symm he1pe2m, Equiv.swap_apply_right, hfe1p]
        · by_cases h4 : x = e1m
          · subst h4; simp only [g3, g2, g1, Equiv.Perm.mul_apply]
            rw [Equiv.swap_apply_of_ne_of_ne hbe1m.symm he1me2p, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne hdb.symm hbe2m,
              Equiv.swap_apply_of_ne_of_ne hdb.symm hbe1p, hfe1m]
          · by_cases h5 : x = e2p
            · subst h5; simp only [g3, g2, g1, Equiv.Perm.mul_apply]
              rw [Equiv.swap_apply_right, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne hde1m.symm he1me2m,
                Equiv.swap_apply_of_ne_of_ne hde1m.symm he1pe1m.symm, hfix2, hfe2p]
            · by_cases h6 : x = e2m
              · subst h6; simp only [g3, g2, g1, Equiv.Perm.mul_apply]
                rw [Equiv.swap_apply_of_ne_of_ne hbe2m.symm he2pe2m.symm,
                  Equiv.swap_apply_of_ne_of_ne hbe2m.symm he1me2m.symm,
                  Equiv.swap_apply_right, Equiv.swap_apply_left, hfix1, hfe2m]
              · simp only [g3, g2, g1, Equiv.Perm.mul_apply]
                rw [Equiv.swap_apply_of_ne_of_ne h2 h5, Equiv.swap_apply_of_ne_of_ne h2 h4,
                  Equiv.swap_apply_of_ne_of_ne h1 h6, Equiv.swap_apply_of_ne_of_ne h1 h3]
                exact hother x h1 h2 h3 h4 h5 h6
  have hg1 : g1 e2m = e2m := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hde2m.symm he1pe2m.symm, hfix4]
  have hg2 : g2 e1m = e1m := by
    simp only [g2, g1, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hde1m.symm he1me2m,
      Equiv.swap_apply_of_ne_of_ne hde1m.symm he1pe1m.symm, hfix2]
  have hg3 : g3 e2p = e2p := by
    simp only [g3, g2, g1, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hbe2p.symm he1me2p.symm,
      Equiv.swap_apply_of_ne_of_ne hde2p.symm he2pe2m,
      Equiv.swap_apply_of_ne_of_ne hde2p.symm he1pe2p.symm, hfix3]
  have ho1 : orbitCount g1 + 1 = orbitCount fnew :=
    orbitCount_mul_swap_add_one_of_not_sameCycle (not_sameCycle_of_fixed hfix1 hde1p)
  have ho2 : orbitCount g2 + 1 = orbitCount g1 :=
    orbitCount_mul_swap_add_one_of_not_sameCycle (not_sameCycle_of_fixed hg1 hde2m)
  have ho3 : orbitCount g3 + 1 = orbitCount g2 :=
    orbitCount_mul_swap_add_one_of_not_sameCycle (not_sameCycle_of_fixed hg2 hbe1m)
  have ho4 : orbitCount f + 1 = orbitCount g3 := by
    rw [hfeq]; exact orbitCount_mul_swap_add_one_of_not_sameCycle (not_sameCycle_of_fixed hg3 hbe2p)
  omega

end SwapHelpers

section OppositeSignImpossibility

private theorem sign_eq_of_opposite_case {n : ℕ}
    (M : PerfectMatching (Fin (2 * n))) (k : ℕ)
    (h : HasAdjacentInterlacingChords M k) (sign : Fin n → ℤˣ)
    (hplan : (toBasedOrientedGaussCode M sign).toOrientedPDCode.toPDCode.IsPlanar)
    (hs1 : sign (chordRank M ⟨k - 1, by have := h.k_add_two_le; omega⟩) = 1)
    (hs0 : sign (chordRank M ⟨0, by have := h.k_add_two_le; omega⟩) = -1) :
    False := by
  have hk_lo := h.two_le_k; have hk_hi := h.k_add_two_le
  have hn : n ≠ 0 := h.n_ne_zero; have h2n : NeZero (2 * n) := ⟨by omega⟩
  have htf : (true : Bool) ≠ false := Bool.false_ne_true.symm
  set D := toBasedOrientedGaussCode M sign
  set P := D.toOrientedPDCode.toPDCode
  have hface_eq : P.faceCount = n + 2 := (isPlanar_toOrientedPDCode_iff_faceCount hn D).mp hplan
  set u0 : Fin (2 * n) := ⟨0, by omega⟩; set u1 : Fin (2 * n) := ⟨k - 1, by omega⟩
  set v0 : Fin (2 * n) := ⟨k, by omega⟩; set v1 : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
  set H := visitHalfEdgeEquiv n
  set a := H (u1, false); set d := H (v1, false); set e2p := H (u1, true); set e1p := H (v1, true)
  set e1m := H (u0, false); set c := H (v0, true); set b := H (u0, true); set e2m := H (v0, false)
  have hMu0 : M.val u0 = v0 := h.partner_zero (by omega)
  have hMv0 : M.val v0 = u0 := h.partner_k (by omega)
  have hMu1 : M.val u1 = v1 := h.partner_k_sub_one (by omega)
  have hMv1 : M.val v1 = u1 := h.partner_last (by omega)
  have hsc0 : sign (chordRank M u0) = -1 := hs0
  have hsc0' : sign (chordRank M v0) = -1 := by rw [← hMu0, chordRank_partner, hsc0]
  have hsc1 : sign (chordRank M u1) = 1 := hs1
  have hsc1' : sign (chordRank M v1) = 1 := by rw [← hMu1, chordRank_partner, hsc1]
  have hsc0_ne : sign (chordRank M u0) ≠ 1 := by rw [hsc0]; decide
  have hsc0'_ne : sign (chordRank M v0) ≠ 1 := by rw [hsc0']; decide
  set σ0 := P.crossingRotation; set σ1 := P.edgePair.val
  have hu1v1 : u1 < v1 := Fin.lt_def.mpr (by dsimp [u1, v1]; omega)
  have hv1u1 : ¬ (v1 < u1) := not_lt.mpr hu1v1.le
  have hu0v0 : u0 < v0 := Fin.lt_def.mpr (by dsimp [u0, v0]; omega)
  have hv0u0 : ¬ (v0 < u0) := not_lt.mpr hu0v0.le
  have hσ0_a : σ0 a = d := by
    simp [σ0, P, D, a, d, H, crossingRotation_toBasedOrientedGaussCode, hMu1, hsc1, hu1v1]
  have hσ0_d : σ0 d = e2p := by
    simp [σ0, P, D, d, e2p, H, crossingRotation_toBasedOrientedGaussCode, hMv1, hsc1', hv1u1]
  have hσ0_e2p : σ0 e2p = e1p := by
    simp [σ0, P, D, e2p, e1p, H, crossingRotation_toBasedOrientedGaussCode, hMu1, hsc1, hu1v1]
  have hσ0_e1p : σ0 e1p = a := by
    simp [σ0, P, D, e1p, a, H, crossingRotation_toBasedOrientedGaussCode, hMv1, hsc1', hv1u1]
  have hσ0_c : σ0 c = b := by
    simp [σ0, P, D, c, b, H, crossingRotation_toBasedOrientedGaussCode, hMv0, hsc0'_ne, hv0u0]
  have hσ0_b : σ0 b = e2m := by
    simp [σ0, P, D, b, e2m, H, crossingRotation_toBasedOrientedGaussCode, hMu0, hsc0_ne, hu0v0]
  have hσ0_e2m : σ0 e2m = e1m := by
    simp [σ0, P, D, e2m, e1m, H, crossingRotation_toBasedOrientedGaussCode, hMv0, hsc0'_ne, hv0u0]
  have hσ0_e1m : σ0 e1m = c := by
    simp [σ0, P, D, e1m, c, H, crossingRotation_toBasedOrientedGaussCode, hMu0, hsc0_ne, hu0v0]
  have hrot_v1 : finRotate (2 * n) v1 = u0 := by
    ext; simp [v1, u0, finRotate_apply, Fin.add_def, show 2 * n - 1 + 1 = 2 * n by omega]
  have hrot_u1 : finRotate (2 * n) u1 = v0 := by
    ext; simp [u1, v0, finRotate_apply, Fin.add_def, show k - 1 + 1 = k by omega,
      Nat.mod_eq_of_lt (by omega : k < 2 * n)]
  have hσ1_e1p : σ1 e1p = e1m := by
    simp [σ1, P, D, e1p, e1m, H, BasedOrientedGaussCode.toOrientedPDCode_edgePair_visitHalfEdge,
      hrot_v1]
  have hσ1_e1m : σ1 e1m = e1p := by rw [← hσ1_e1p, P.edgePair.apply_apply]
  have hσ1_e2p : σ1 e2p = e2m := by
    simp [σ1, P, D, e2p, e2m, H, BasedOrientedGaussCode.toOrientedPDCode_edgePair_visitHalfEdge,
      hrot_u1]
  have hσ1_e2m : σ1 e2m = e2p := by rw [← hσ1_e2p, P.edgePair.apply_apply]
  let ρ2 := σ0 * Equiv.swap d e1p * Equiv.swap e2p e1p
  obtain ⟨horb_ρ2, hρ2_a, hρ2_d, hρ2_e2p, hρ2_e1p, hρ2_other⟩ := splitFourCycle_spec σ0
    (visitHalfEdge_ne_of_fst (by dsimp [u1, v1]; omega))
    (visitHalfEdge_ne_of_snd Bool.false_ne_true) (visitHalfEdge_ne_of_snd Bool.false_ne_true)
    (visitHalfEdge_ne_of_snd Bool.false_ne_true) (visitHalfEdge_ne_of_snd Bool.false_ne_true)
    (visitHalfEdge_ne_of_fst (by dsimp [u1, v1]; omega))
    hσ0_a hσ0_d hσ0_e2p hσ0_e1p
  let σ0' := ρ2 * Equiv.swap b e1m * Equiv.swap e2m e1m
  have hρ2_c : ρ2 c = b :=
    (hρ2_other c (visitHalfEdge_ne_of_snd htf)
      (visitHalfEdge_ne_of_fst (by dsimp [v0, u1]; omega))
      (visitHalfEdge_ne_of_fst (by dsimp [v0, v1]; omega))).trans hσ0_c
  have hρ2_b : ρ2 b = e2m :=
    (hρ2_other b (visitHalfEdge_ne_of_snd htf)
      (visitHalfEdge_ne_of_fst (by dsimp [u0, u1]; omega))
      (visitHalfEdge_ne_of_fst (by dsimp [u0, v1]; omega))).trans hσ0_b
  have hρ2_e2m : ρ2 e2m = e1m :=
    (hρ2_other e2m (visitHalfEdge_ne_of_fst (by dsimp [v0, v1]; omega))
      (visitHalfEdge_ne_of_snd Bool.false_ne_true)
      (visitHalfEdge_ne_of_snd Bool.false_ne_true)).trans hσ0_e2m
  have hρ2_e1m : ρ2 e1m = c :=
    (hρ2_other e1m (visitHalfEdge_ne_of_fst (by dsimp [u0, v1]; omega))
      (visitHalfEdge_ne_of_snd Bool.false_ne_true)
      (visitHalfEdge_ne_of_snd Bool.false_ne_true)).trans hσ0_e1m
  obtain ⟨horb_σ0', hσ0'_c, hσ0'_b, hσ0'_e2m, hσ0'_e1m, hσ0'_other_ρ2⟩ := splitFourCycle_spec ρ2
    (visitHalfEdge_ne_of_fst (by dsimp [v0, u0]; omega))
    (visitHalfEdge_ne_of_snd htf) (visitHalfEdge_ne_of_snd htf)
    (visitHalfEdge_ne_of_snd htf) (visitHalfEdge_ne_of_snd htf)
    (visitHalfEdge_ne_of_fst (by dsimp [v0, u0]; omega))
    hρ2_c hρ2_b hρ2_e2m hρ2_e1m
  have hσ0'_orb : orbitCount σ0' = n + 4 := by
    rw [horb_σ0', horb_ρ2, P.orbitCount_crossingRotation]
  have hσ0'_a : σ0' a = d :=
    (hσ0'_other_ρ2 a (visitHalfEdge_ne_of_snd Bool.false_ne_true)
      (visitHalfEdge_ne_of_fst (by dsimp [u1, v0]; omega))
      (visitHalfEdge_ne_of_fst (by dsimp [u1, u0]; omega))).trans hρ2_a
  have hσ0'_d : σ0' d = a :=
    (hσ0'_other_ρ2 d (visitHalfEdge_ne_of_snd Bool.false_ne_true)
      (visitHalfEdge_ne_of_fst (by dsimp [v1, v0]; omega))
      (visitHalfEdge_ne_of_fst (by dsimp [v1, u0]; omega))).trans hρ2_d
  have hσ0'_e2p : σ0' e2p = e2p :=
    (hσ0'_other_ρ2 e2p (visitHalfEdge_ne_of_fst (by dsimp [u1, u0]; omega))
      (visitHalfEdge_ne_of_snd htf) (visitHalfEdge_ne_of_snd htf)).trans hρ2_e2p
  have hσ0'_e1p : σ0' e1p = e1p :=
    (hσ0'_other_ρ2 e1p (visitHalfEdge_ne_of_fst (by dsimp [v1, u0]; omega))
      (visitHalfEdge_ne_of_snd htf) (visitHalfEdge_ne_of_snd htf)).trans hρ2_e1p
  have hσ0'_other : ∀ x, x ≠ d → x ≠ b → x ≠ e1p → x ≠ e1m → x ≠ e2p → x ≠ e2m →
      σ0' x = σ0 x := fun x hd hb h1 h2 h3 h4 ↦
    (hσ0'_other_ρ2 x hb h4 h2).trans (hρ2_other x hd h3 h1)
  let τ1 := σ1 * Equiv.swap e1p e1m
  let σ1' := τ1 * Equiv.swap e2p e2m
  have horb_τ1 : orbitCount τ1 = 2 * n + 1 := by
    rw [orbitCount_mul_swap_of_sameCycle (visitHalfEdge_ne_of_snd htf) ⟨1, by simpa using hσ1_e1p⟩,
      P.orbitCount_edgePair]
  have hσ1'_orb : orbitCount σ1' = 2 * n + 2 := by
    have hτ1_e2p : τ1 e2p = e2m := by
      rw [Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (visitHalfEdge_ne_of_fst (by dsimp [u1, v1]; omega))
          (visitHalfEdge_ne_of_snd htf), hσ1_e2p]
    rw [orbitCount_mul_swap_of_sameCycle (visitHalfEdge_ne_of_snd htf) ⟨1, by simpa using hτ1_e2p⟩,
      horb_τ1]
  have hσ1'_e1p : σ1' e1p = e1p := by
    simp only [σ1', τ1, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (visitHalfEdge_ne_of_fst (by dsimp [v1, u1]; omega))
          (visitHalfEdge_ne_of_snd htf), Equiv.swap_apply_left, hσ1_e1m]
  have hσ1'_e1m : σ1' e1m = e1m := by
    simp only [σ1', τ1, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (visitHalfEdge_ne_of_snd Bool.false_ne_true)
          (visitHalfEdge_ne_of_fst (by dsimp [u0, v0]; omega)), Equiv.swap_apply_right, hσ1_e1p]
  have hσ1'_e2p : σ1' e2p = e2p := by
    simp only [σ1', τ1, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (visitHalfEdge_ne_of_snd Bool.false_ne_true)
        (visitHalfEdge_ne_of_fst (by dsimp [v0, u0]; omega)), hσ1_e2m]
  have hσ1'_e2m : σ1' e2m = e2m := by
    simp only [σ1', τ1, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (visitHalfEdge_ne_of_fst (by dsimp [u1, v1]; omega))
        (visitHalfEdge_ne_of_snd htf), hσ1_e2p]
  have hσ1'_other : ∀ x, x ≠ e1p → x ≠ e1m → x ≠ e2p → x ≠ e2m → σ1' x = σ1 x := by
    intro x h1 h2 h3 h4; simp only [σ1', τ1, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_of_ne_of_ne h1 h2]
  let fnew := σ1' * σ0'
  have horb_fnew : orbitCount fnew = P.faceCount + 4 := by
    rw [PDCode.faceCount_def]
    refine orbitCount_add_four_of_insert_four fnew P.facePerm d b e1p e1m e2p e2m
      (visitHalfEdge_ne_of_snd Bool.false_ne_true) (visitHalfEdge_ne_of_snd Bool.false_ne_true)
      (visitHalfEdge_ne_of_fst (by dsimp [v1, u0]; omega))
      (visitHalfEdge_ne_of_snd Bool.false_ne_true)
      (visitHalfEdge_ne_of_fst (by dsimp [v1, v0]; omega))
      (visitHalfEdge_ne_of_fst (by dsimp [u0, v1]; omega)) (visitHalfEdge_ne_of_snd htf)
      (visitHalfEdge_ne_of_fst (by dsimp [u0, u1]; omega)) (visitHalfEdge_ne_of_snd htf)
      (visitHalfEdge_ne_of_snd htf) (visitHalfEdge_ne_of_fst (by dsimp [v1, u1]; omega))
      (visitHalfEdge_ne_of_snd htf) (visitHalfEdge_ne_of_snd Bool.false_ne_true)
      (visitHalfEdge_ne_of_fst (by dsimp [u0, v0]; omega)) (visitHalfEdge_ne_of_snd htf)
      (by rw [Equiv.Perm.mul_apply, hσ0'_e1p, hσ1'_e1p])
      (by rw [Equiv.Perm.mul_apply, hσ0'_e1m, hσ1'_e1m])
      (by rw [Equiv.Perm.mul_apply, hσ0'_e2p, hσ1'_e2p])
      (by rw [Equiv.Perm.mul_apply, hσ0'_e2m, hσ1'_e2m])
      (by rw [PDCode.facePerm_apply, hσ0_d, hσ1_e2p])
      (by rw [PDCode.facePerm_apply, hσ0_e2m, hσ1_e1m])
      (by
        rw [PDCode.facePerm_apply, hσ0_e1p, Equiv.Perm.mul_apply, hσ0'_d]
        exact (hσ1'_other a (visitHalfEdge_ne_of_snd Bool.false_ne_true)
          (visitHalfEdge_ne_of_fst (by dsimp [u1, u0]; omega))
          (visitHalfEdge_ne_of_snd Bool.false_ne_true)
          (visitHalfEdge_ne_of_fst (by dsimp [u1, v0]; omega))).symm)
      (by rw [PDCode.facePerm_apply, hσ0_b, hσ1_e2m])
      (by rw [PDCode.facePerm_apply, hσ0_e2p, hσ1_e1p])
      (by
        rw [PDCode.facePerm_apply, hσ0_e1m, Equiv.Perm.mul_apply, hσ0'_b]
        exact (hσ1'_other c (visitHalfEdge_ne_of_fst (by dsimp [v0, v1]; omega))
          (visitHalfEdge_ne_of_snd htf) (visitHalfEdge_ne_of_fst (by dsimp [v0, u1]; omega))
          (visitHalfEdge_ne_of_snd htf)).symm)
      (fun x hd hb h1 h2 h3 h4 ↦ by
        rw [PDCode.facePerm_apply, Equiv.Perm.mul_apply, hσ0'_other x hd hb h1 h2 h3 h4]
        exact (hσ1'_other (σ0 x)
          (fun h ↦ h3 (σ0.injective (h.trans hσ0_e2p.symm)))
          (fun h ↦ h4 (σ0.injective (h.trans hσ0_e2m.symm)))
          (fun h ↦ hd (σ0.injective (h.trans hσ0_d.symm)))
          (fun h ↦ hb (σ0.injective (h.trans hσ0_b.symm)))).symm)
  let t' := PermutationTriple.ofTwo σ0' σ1'
  have hstep_σ0' : ∀ x, x ∈ MulAction.orbit t'.monodromyGroup b →
      σ0' x ∈ MulAction.orbit t'.monodromyGroup b := by
    rintro x ⟨g, rfl⟩; exact ⟨⟨σ0', t'.σ0_mem_monodromyGroup⟩ * g, rfl⟩
  have hstep_σ1' : ∀ x, x ∈ MulAction.orbit t'.monodromyGroup b →
      σ1' x ∈ MulAction.orbit t'.monodromyGroup b := by
    rintro x ⟨g, rfl⟩; exact ⟨⟨σ1', t'.σ1_mem_monodromyGroup⟩ * g, rfl⟩
  have hσ0'_sq_int : ∀ (i : Fin (2 * n)) (fl : Bool),
      i.val ≠ 0 → i.val ≠ k - 1 → i.val ≠ k → i.val ≠ 2 * n - 1 →
      (σ0' ^ 2) (H (i, fl)) = H (i, !fl) := by
    intro i fl hi0 hik1 hik hilast
    have hnot : ∀ (j : Fin (2 * n)) (b' : Bool),
        j.val ≠ 0 → j.val ≠ k - 1 → j.val ≠ k → j.val ≠ 2 * n - 1 →
        σ0' (H (j, b')) = σ0 (H (j, b')) := fun j b' hj0 hjk1 hjk hjlast ↦
      hσ0'_other (H (j, b'))
        (visitHalfEdge_ne_of_fst (by dsimp [v1]; omega))
        (visitHalfEdge_ne_of_fst (by dsimp [u0]; omega))
        (visitHalfEdge_ne_of_fst (by dsimp [v1]; omega))
        (visitHalfEdge_ne_of_fst (by dsimp [u0]; omega))
        (visitHalfEdge_ne_of_fst (by dsimp [u1]; omega))
        (visitHalfEdge_ne_of_fst (by dsimp [v0]; omega))
    have hMi0 : (M.val i).val ≠ 0 := fun h0 ↦
      partner_ne_of_ne_partner M hMu0 (fun heq ↦ hik (congrArg Fin.val heq)) (Fin.ext h0)
    have hMik1 : (M.val i).val ≠ k - 1 := fun h0 ↦
      partner_ne_of_ne_partner M hMu1 (fun heq ↦ hilast (congrArg Fin.val heq)) (Fin.ext h0)
    have hMik : (M.val i).val ≠ k := fun h0 ↦
      partner_ne_of_ne_partner M hMv0 (fun heq ↦ hi0 (congrArg Fin.val heq)) (Fin.ext h0)
    have hMilast : (M.val i).val ≠ 2 * n - 1 := fun h0 ↦
      partner_ne_of_ne_partner M hMv1 (fun heq ↦ hik1 (congrArg Fin.val heq)) (Fin.ext h0)
    rw [sq, Equiv.Perm.mul_apply, hnot i fl hi0 hik1 hik hilast]
    have hσ0i : σ0 (H (i, fl)) =
        H (M.val i, xor fl (decide (i < M.val i) != decide (sign (chordRank M i) = 1))) :=
      crossingRotation_toBasedOrientedGaussCode M sign i fl
    rw [hσ0i, hnot (M.val i) _ hMi0 hMik1 hMik hMilast, ← hσ0i, ← Equiv.Perm.mul_apply, ← sq]
    exact crossingRotation_sq_toBasedOrientedGaussCode M sign i fl
  have hF1 : ∀ j : ℕ, (hj : j ≤ k - 1) →
      (j < k - 1 → H (⟨j, by omega⟩, true) ∈ MulAction.orbit t'.monodromyGroup b) ∧
      (0 < j → H (⟨j, by omega⟩, false) ∈ MulAction.orbit t'.monodromyGroup b) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨fun _ ↦ MulAction.mem_orbit_self b, fun h0 ↦ absurd h0 (by omega)⟩
    | succ j ih =>
      intro hj
      have hfalse : H (⟨j + 1, by omega⟩, false) ∈ MulAction.orbit t'.monodromyGroup b := by
        have hstep := hstep_σ1' _ ((ih (by omega)).1 (by omega))
        rw [hσ1'_other _
          (visitHalfEdge_ne_of_fst (by dsimp [v1]; omega)) (visitHalfEdge_ne_of_snd htf)
          (visitHalfEdge_ne_of_fst (by dsimp [u1]; omega)) (visitHalfEdge_ne_of_snd htf)] at hstep
        have hrot : finRotate (2 * n) ⟨j, by omega⟩ = ⟨j + 1, by omega⟩ := by
          ext; simp [finRotate_apply, Fin.add_def, Nat.mod_eq_of_lt (by omega : j + 1 < 2 * n)]
        simpa [σ1, P, D, H, BasedOrientedGaussCode.toOrientedPDCode_edgePair_visitHalfEdge, hrot]
          using hstep
      refine ⟨fun hlt ↦ ?_, fun _ ↦ hfalse⟩
      have h2 := hstep_σ0' _ (hstep_σ0' _ hfalse)
      rw [← Equiv.Perm.mul_apply, ← sq,
        hσ0'_sq_int ⟨j + 1, by omega⟩ false (by dsimp; omega) (by dsimp; omega)
          (by dsimp; omega) (by dsimp; omega)] at h2
      simpa using h2
  have hd_orb : d ∈ MulAction.orbit t'.monodromyGroup b := by
    simpa [hσ0'_a] using hstep_σ0' a ((hF1 (k - 1) (le_refl _)).2 (by omega))
  have hF2 : ∀ m : ℕ, (hm : m ≤ 2 * n - 1 - k) →
      (m < 2 * n - 1 - k →
        H (⟨2 * n - 1 - m, by omega⟩, false) ∈ MulAction.orbit t'.monodromyGroup b) ∧
      (0 < m →
        H (⟨2 * n - 1 - m, by omega⟩, true) ∈ MulAction.orbit t'.monodromyGroup b) := by
    intro m
    induction m with
    | zero =>
      intro _; exact ⟨fun _ ↦ by simpa [d, v1] using hd_orb, fun h0 ↦ absurd h0 (by omega)⟩
    | succ m ih =>
      intro hm
      have htrue : H (⟨2 * n - 1 - (m + 1), by omega⟩, true) ∈
          MulAction.orbit t'.monodromyGroup b := by
        have hstep := hstep_σ1' _ ((ih (by omega)).1 (by omega))
        rw [hσ1'_other _
          (visitHalfEdge_ne_of_snd Bool.false_ne_true)
          (visitHalfEdge_ne_of_fst (by dsimp [u0]; omega))
          (visitHalfEdge_ne_of_snd Bool.false_ne_true)
          (visitHalfEdge_ne_of_fst (by dsimp [v0]; omega))] at hstep
        have hrot : (finRotate (2 * n)).symm ⟨2 * n - 1 - m, by omega⟩ =
            ⟨2 * n - 1 - (m + 1), by omega⟩ := by
          rw [Equiv.symm_apply_eq]; ext
          simp [finRotate_apply, Fin.add_def,
            show 2 * n - 1 - (m + 1) + 1 = 2 * n - 1 - m by omega,
            Nat.mod_eq_of_lt (by omega : 2 * n - 1 - m < 2 * n)]
        simpa [σ1, P, D, H, BasedOrientedGaussCode.toOrientedPDCode_edgePair_visitHalfEdge, hrot]
          using hstep
      refine ⟨fun hlt ↦ ?_, fun _ ↦ htrue⟩
      have h2 := hstep_σ0' _ (hstep_σ0' _ htrue)
      rw [← Equiv.Perm.mul_apply, ← sq,
        hσ0'_sq_int ⟨2 * n - 1 - (m + 1), by omega⟩ true (by dsimp; omega) (by dsimp; omega)
          (by dsimp; omega) (by dsimp; omega)] at h2
      simpa using h2
  let f5 : Fin 5 → MulAction.orbitRel.Quotient t'.monodromyGroup (Fin (4 * n)) :=
    fun r ↦ match r with
      | ⟨0, _⟩ => ⟦b⟧ | ⟨1, _⟩ => ⟦e1p⟧ | ⟨2, _⟩ => ⟦e1m⟧ | ⟨3, _⟩ => ⟦e2p⟧ | ⟨4, _⟩ => ⟦e2m⟧
  have hf5_surj : Function.Surjective f5 := by
    intro q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    obtain ⟨⟨i, fl⟩, rfl⟩ := H.surjective x
    have horb_q : ∀ y, y ∈ MulAction.orbit t'.monodromyGroup b →
        (⟦y⟧ : MulAction.orbitRel.Quotient t'.monodromyGroup (Fin (4 * n))) = ⟦b⟧ :=
      fun y hy ↦ Quotient.sound hy
    cases fl
    · by_cases hi0 : i.val = 0
      · refine ⟨2, ?_⟩; have : i = u0 := Fin.ext hi0; subst this; rfl
      · by_cases hik : i.val < k
        · exact ⟨0, (horb_q _ ((hF1 i.val (by omega)).2 (by omega))).symm⟩
        · by_cases hiek : i.val = k
          · refine ⟨4, ?_⟩; have : i = v0 := Fin.ext hiek; subst this; rfl
          · refine ⟨0, (horb_q _ ?_).symm⟩
            have h1 := (hF2 (2 * n - 1 - i.val) (by omega)).1 (by omega)
            have hi_eq : (⟨2 * n - 1 - (2 * n - 1 - i.val), by omega⟩ : Fin (2 * n)) = i :=
              Fin.ext (by dsimp; omega)
            rwa [hi_eq] at h1
    · by_cases hik1 : i.val < k - 1
      · exact ⟨0, (horb_q _ ((hF1 i.val (by omega)).1 hik1)).symm⟩
      · by_cases hiek1 : i.val = k - 1
        · refine ⟨3, ?_⟩; have : i = u1 := Fin.ext hiek1; subst this; rfl
        · by_cases hilast : i.val = 2 * n - 1
          · refine ⟨1, ?_⟩; have : i = v1 := Fin.ext hilast; subst this; rfl
          · refine ⟨0, (horb_q _ ?_).symm⟩
            have h1 := (hF2 (2 * n - 1 - i.val) (by omega)).2 (by omega)
            have hi_eq : (⟨2 * n - 1 - (2 * n - 1 - i.val), by omega⟩ : Fin (2 * n)) = i :=
              Fin.ext (by dsimp; omega)
            rwa [hi_eq] at h1
  have hcard_le : Nat.card (MulAction.orbitRel.Quotient t'.monodromyGroup (Fin (4 * n))) ≤ 5 := by
    simpa using Nat.card_le_card_of_surjective f5 hf5_surj
  have heuler := t'.eulerChar_le_two_mul_card_monodromyOrbits
  rw [t'.eulerChar_def, PermutationTriple.ofTwo_σ0, PermutationTriple.ofTwo_σ1,
    PermutationTriple.ofTwo_σinf, Equiv.Perm.orbitCount_inv] at heuler
  change (orbitCount σ0' : ℤ) + orbitCount σ1' + orbitCount fnew - ↑(4 * n) ≤ _ at heuler
  rw [hσ0'_orb, hσ1'_orb, horb_fnew, hface_eq] at heuler
  omega

/-- In any planar crossing-sign realization of a chord matching `M` with adjacent interlacing
chords `(0, k)` and `(k - 1, 2 * n - 1)`, the two chords receive the same crossing sign. -/
theorem sign_eq_of_isPlanar_hasAdjacentInterlacingChords {n : ℕ}
    (M : PerfectMatching (Fin (2 * n))) (k : ℕ)
    (h : HasAdjacentInterlacingChords M k) (sign : Fin n → ℤˣ)
    (hplan : (toBasedOrientedGaussCode M sign).toOrientedPDCode.toPDCode.IsPlanar) :
    sign (chordRank M ⟨k - 1, by have := h.k_add_two_le; omega⟩) =
      sign (chordRank M ⟨0, by have := h.k_add_two_le; omega⟩) := by
  set c1 := chordRank M ⟨k - 1, by have := h.k_add_two_le; omega⟩
  set c0 := chordRank M ⟨0, by have := h.k_add_two_le; omega⟩
  rcases Int.units_eq_one_or (sign c1) with h1 | h1 <;>
    rcases Int.units_eq_one_or (sign c0) with h0 | h0
  · rw [h1, h0]
  · exact (sign_eq_of_opposite_case M k h sign hplan h1 h0).elim
  · have hplan' : (toBasedOrientedGaussCode M (-sign)).toOrientedPDCode.toPDCode.IsPlanar :=
      (isPlanar_toBasedOrientedGaussCode_neg h.n_ne_zero M sign).mpr hplan
    have h1' : (-sign) c1 = 1 := by simp [h1]
    have h0' : (-sign) c0 = -1 := by simp [h0]
    exact (sign_eq_of_opposite_case M k h (-sign) hplan' h1' h0').elim
  · rw [h1, h0]

end OppositeSignImpossibility

end Papers.arxiv_2407_09144
