module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurt Mehlhorn, "Maximizing Nash Social
   Welfare in 2-Value Instances: A Simpler Proof for the Half-Integer Case", arXiv:2411.06924,
   https://arxiv.org/abs/2411.06924. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06924.WalkDecomposition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hinges, Walk Simplicity, and Optimality of the Phase 2 Allocation

This module completes the main optimality proof (Section 2, `main.tex:897–954`) of Kurt Mehlhorn,
*"Maximizing Nash Social Welfare in 2-Value Instances: A Simpler Proof for the Half-Integer Case"*
(`arXiv:2411.06924`):

* **Lemma `lights in hinges` (`main.tex:903`)**: all hinge nodes on a walk starting in
  `O_{1/2} ∩ (A_0 ∪ A_1)` belong to `O_{1/2}`, every `A`-hinge owns at least `2s` light goods in
  `O`, and every `O`-hinge owns at least `2s` light goods in `A`.
* **Theorem (`main.tex:952`)**: every Phase 2 output `A` is globally Nash Social Welfare optimal!
* **Lemma (`main.tex:917`)**: every walk in the decomposition of `A^H ⊕ O^H` is a simple path,
  accompanied by the non-vacuous hinge-cycle elimination lemma `exists_hinge_cycle_elim`.

## Main definitions

* `Papers.arxiv_2411_06924.HalfIntInstance.optHingeSet`: the hinge set `A_{1/2} ∩ O_{±1/2}`
  on `N_s` (`main.tex:897`).

## Main results

* `Papers.arxiv_2411_06924.lemma_lights_in_hinges`: Lemma `lights in hinges` (`main.tex:903`).
* `Papers.arxiv_2411_06924.theorem_algorithm_optimal`: Theorem (`main.tex:952`) — `A` is optimal.
* `Papers.arxiv_2411_06924.lemma_walk_is_simple_path`: Lemma (`main.tex:917`).
* `Papers.arxiv_2411_06924.exists_hinge_cycle_elim`: non-vacuous cycle elimination for repeated
  vertices with opposite-type boundary edges on any symmetric-difference walk.
-/

namespace Papers.arxiv_2411_06924

public section

open Cslib.GameTheory.FairDivision.Indivisible

section OptimalityProof

variable {n m : ℕ} {I : HalfIntInstance n m}

/-- The canonical hinge set `A_{1/2} ∩ O_{±1/2}` inside `N_s` (`main.tex:897`). -/
def HalfIntInstance.optHingeSet (I : HalfIntInstance n m) (B A O : BundleAllocation n m)
    (hn : 0 < n) : Finset (Fin n) :=
  (I.smallAgents B hn).filter fun v =>
    I.doubledVal A v = I.minDoubledVal B hn + 1 ∧
    (I.doubledVal O v = I.minDoubledVal B hn + 1 ∨ I.doubledVal O v = I.minDoubledVal B hn - 1)

theorem HalfIntInstance.mem_optHingeSet {B A O : BundleAllocation n m} {hn : 0 < n} {v : Fin n} :
    v ∈ I.optHingeSet B A O hn ↔
      v ∈ I.smallAgents B hn ∧
      I.doubledVal A v = I.minDoubledVal B hn + 1 ∧
      (I.doubledVal O v = I.minDoubledVal B hn + 1 ∨
        I.doubledVal O v = I.minDoubledVal B hn - 1) := by
  simp [HalfIntInstance.optHingeSet]

/-- Parity helper: every agent in `optHingeSet` has the same heavy-degree parity in `A` and `O`. -/
theorem optHingeSet_hdeg_parity {B A O : BundleAllocation n m} {hn : 0 < n}
    (htwoX : 0 < I.minDoubledVal B hn) {v : Fin n} (hv : v ∈ I.optHingeSet B A O hn) :
    I.hdeg A v % 2 = I.hdeg O v % 2 := by
  have ⟨_, hA, hO⟩ := I.mem_optHingeSet.1 hv
  have hodd : I.heavyDoubled % 2 = 1 := I.heavyDoubled_mod_two
  have hpar (X : BundleAllocation n m) : I.doubledVal X v % 2 = I.hdeg X v % 2 := by
    have h1 : I.doubledVal X v = I.heavyDoubled * I.hdeg X v + 2 * I.ldeg X v := rfl
    have h2 : (I.heavyDoubled * I.hdeg X v) % 2 = I.hdeg X v % 2 := by
      rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod]
    omega
  have := hpar A; have := hpar O
  rcases hO with h | h <;> omega

/-- Capacity helper derived from `lemma_max_number_of_heavy`: whenever `twoX` and `twoX + 1` are
achievable, `r_{1/2} - 1 ≤ r₀`, `r₁ ≤ r_{1/2} + 1`, and `r₀ ≤ r₁`. -/
private theorem maxHeavy_basic_bounds {twoX : ℕ}
    (hach0 : I.IsAchievableDoubled twoX) (hachHalf : I.IsAchievableDoubled (twoX + 1)) :
    I.maxHeavy (twoX + 1) - 1 ≤ I.maxHeavy twoX ∧
    I.maxHeavy (twoX + 2) ≤ I.maxHeavy (twoX + 1) + 1 ∧
    I.maxHeavy twoX ≤ I.maxHeavy (twoX + 2) := by
  have hlm := lemma_max_number_of_heavy (I := I) hach0 hachHalf
  dsimp only at hlm
  by_cases hdvd : I.heavyDoubled ∣ twoX + 2
  · have ⟨h1, h2, h3⟩ := hlm.1 hdvd; omega
  · have hne : (I.maxHeavy (twoX + 1) + 1) * I.heavyDoubled ≠ twoX + 2 :=
      fun heq => hdvd ⟨I.maxHeavy (twoX + 1) + 1, by rw [mul_comm]; exact heq.symm⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ⟨h1, h2⟩ := hlm.2.1 hdvd hlt; omega
    · have ⟨h1, h2, _⟩ := hlm.2.2 hdvd hgt; omega

/-- Feasibility of a doubled target value `twoW` at heavy degree `d` from `d ≤ maxHeavy twoW` and
parity `d % 2 = twoW % 2`. -/
private theorem feasible_of_le_maxHeavy {twoW d : ℕ} (hach : I.IsAchievableDoubled twoW)
    (hle : d ≤ I.maxHeavy twoW) (hpar : d % 2 = twoW % 2) :
    I.heavyDoubled * d ≤ twoW ∧ (twoW - I.heavyDoubled * d) % 2 = 0 := by
  have hspec := I.maxHeavy_spec hach
  have hmul : I.heavyDoubled * d ≤ I.heavyDoubled * I.maxHeavy twoW := Nat.mul_le_mul_left _ hle
  have hodd : I.heavyDoubled % 2 = 1 := I.heavyDoubled_mod_two
  have hmod : (I.heavyDoubled * d) % 2 = d % 2 := by
    rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod]
  exact ⟨le_trans hmul hspec.1, by omega⟩

/-- Helper: when `A` and `O` agree on `largeAgents`, any heavy allocation `D` with
`D.owner g ∈ {HA.owner g, HO.owner g}` satisfies the `recombine_on_subset` agreement hypotheses
for BOTH `A` and `O` on `N_s = I.smallAgents B hn`. -/
private theorem agree_smallAgents_of_symDiff {B A O : BundleAllocation n m} {hn : 0 < n}
    (hA : I.IsHeavyRespecting A) (hO : I.IsHeavyRespecting O)
    (hlarge : ∀ v ∈ I.largeAgents B hn, A.bundle v = O.bundle v)
    (D : HeavyAlloc I)
    (hor : ∀ g : { g : Fin m // I.IsHeavyGood g },
      D.owner g = (HeavyAlloc.ofBundle A hA).owner g ∨
      D.owner g = (HeavyAlloc.ofBundle O hO).owner g) :
    (∀ g, (HeavyAlloc.ofBundle A hA).owner g ∉ I.smallAgents B hn →
      D.owner g = (HeavyAlloc.ofBundle A hA).owner g) ∧
    (∀ g, (HeavyAlloc.ofBundle A hA).owner g ∈ I.smallAgents B hn →
      D.owner g ∈ I.smallAgents B hn) ∧
    (∀ g, (HeavyAlloc.ofBundle O hO).owner g ∉ I.smallAgents B hn →
      D.owner g = (HeavyAlloc.ofBundle O hO).owner g) ∧
    (∀ g, (HeavyAlloc.ofBundle O hO).owner g ∈ I.smallAgents B hn →
      D.owner g ∈ I.smallAgents B hn) := by
  have heq_on_large (g : { g : Fin m // I.IsHeavyGood g }) :
      ((HeavyAlloc.ofBundle A hA).owner g ∈ I.largeAgents B hn ∨
       (HeavyAlloc.ofBundle O hO).owner g ∈ I.largeAgents B hn) →
      (HeavyAlloc.ofBundle A hA).owner g = (HeavyAlloc.ofBundle O hO).owner g := by
    rintro (hAL | hOL)
    · have hmA : g.1 ∈ A.bundle ((HeavyAlloc.ofBundle A hA).owner g) :=
        HeavyAlloc.ofBundle_owner_mem hA g
      have hmO : g.1 ∈ O.bundle ((HeavyAlloc.ofBundle A hA).owner g) := (hlarge _ hAL) ▸ hmA
      exact ((HeavyAlloc.ofBundle_owner_eq_iff hO g _).2 hmO).symm
    · have hmO : g.1 ∈ O.bundle ((HeavyAlloc.ofBundle O hO).owner g) :=
        HeavyAlloc.ofBundle_owner_mem hO g
      have hmA : g.1 ∈ A.bundle ((HeavyAlloc.ofBundle O hO).owner g) := (hlarge _ hOL).symm ▸ hmO
      exact (HeavyAlloc.ofBundle_owner_eq_iff hA g _).2 hmA
  have hnotS_iff (v : Fin n) : v ∉ I.smallAgents B hn ↔ v ∈ I.largeAgents B hn := by
    simp only [HalfIntInstance.mem_smallAgents, HalfIntInstance.mem_largeAgents]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hnot
    have hEq := heq_on_large g (Or.inl ((hnotS_iff _).1 hnot))
    rcases hor g with h | h
    · exact h
    · exact h.trans hEq.symm
  · intro g hin
    rcases hor g with h | h
    · exact h.symm ▸ hin
    · rw [h]; by_contra hnot
      have hEq := heq_on_large g (Or.inr ((hnotS_iff _).1 hnot))
      exact hnot (hEq ▸ hin)
  · intro g hnot
    have hEq := heq_on_large g (Or.inr ((hnotS_iff _).1 hnot))
    rcases hor g with h | h
    · exact h.trans hEq
    · exact h
  · intro g hin
    rcases hor g with h | h
    · rw [h]; by_contra hnot
      have hEq := heq_on_large g (Or.inl ((hnotS_iff _).1 hnot))
      exact hnot (hEq.symm ▸ hin)
    · exact h.symm ▸ hin

/-- **Lemma `lights in hinges` (`main.tex:903`)**: for any walk `W` of `A^H ⊕ O^H` (with hinges in
`A_{1/2} ∩ O_{±1/2}`) starting at an agent `i ∈ O_{1/2} ∩ (A_0 ∪ A_1)`:
1. Every hinge node `h` of `W` lies in `O_{1/2}` (doubled value `twoX + 1`).
2. Every `A`-hinge owns at least `2s` (`I.heavyDoubled`) light goods in `O`.
3. Every `O`-hinge owns at least `2s` (`I.heavyDoubled`) light goods in `A`. -/
theorem lemma_lights_in_hinges {H : HeavyAlloc I} {B A O : BundleAllocation n m} {hn : 0 < n}
    (hA : I.IsPhase2Output H B hn A) (hO : I.IsClosestOptimal A O)
    (htwoX : 0 < I.minDoubledVal B hn)
    (W : SymDiffWalk (HeavyAlloc.ofBundle A hA.2.2.1.1) (HeavyAlloc.ofBundle O hO.1.1)
      (I.optHingeSet B A O hn))
    (hstart_S : stubAgent (W.steps[0]'W.nonempty) ∈ I.smallAgents B hn)
    (hstart_O : I.doubledVal O (stubAgent (W.steps[0]'W.nonempty)) = I.minDoubledVal B hn + 1)
    (hstart_A : I.doubledVal A (stubAgent (W.steps[0]'W.nonempty)) ≠ I.minDoubledVal B hn + 1) :
    ∀ (r : ℕ) (hr : r + 1 < W.steps.length),
      (flipGood (W.steps[r]'(by omega))).2 = (W.steps[r + 1]'hr).2 →
      let h := stubAgent (W.steps[r + 1]'hr)
      I.doubledVal O h = I.minDoubledVal B hn + 1 ∧
      ((W.steps[r + 1]'hr).2 = false → I.heavyDoubled ≤ I.ldeg O h) ∧
      ((W.steps[r + 1]'hr).2 = true → I.heavyDoubled ≤ I.ldeg A h) := by
  classical
  have ⟨hH, hB, hAcand, _, _⟩ := hA
  set twoX := I.minDoubledVal B hn
  let HA := HeavyAlloc.ofBundle A hAcand.1
  let HO := HeavyAlloc.ofBundle O hO.1.1
  have hagreeL := (lemma_agree_on_large hA hO htwoX).2
  have hho := (lemma_heavy_only_x_plus_one hA hO htwoX).1
  -- Both `twoX` and `twoX + 1` are achievable (`twoX` in `B`, `twoX + 1` at `i` in `O`).
  have hach0 : I.IsAchievableDoubled twoX := by
    obtain ⟨u, hu⟩ := I.exists_eq_minDoubledVal B hn
    have h1 := I.isAchievableDoubled_of_doubledVal B u
    rwa [hu] at h1
  have hachHalf : I.IsAchievableDoubled (twoX + 1) := by
    have h1 := I.isAchievableDoubled_of_doubledVal O (stubAgent (W.steps[0]'W.nonempty))
    rwa [hstart_O] at h1
  obtain ⟨hr_half_le, _, _⟩ := maxHeavy_basic_bounds (I := I) hach0 hachHalf
  have hodd : I.heavyDoubled % 2 = 1 := I.heavyDoubled_mod_two
  have hpar_dv (X : BundleAllocation n m) (v : Fin n) : I.doubledVal X v % 2 = I.hdeg X v % 2 :=
    I.doubledVal_mod_two X v
  -- Positivity of `doubledVal O v` for all `v`.
  have hB_pos : 0 < I.doubledProd B := Finset.prod_pos fun k _ =>
    lt_of_lt_of_le htwoX (I.minDoubledVal_le B hn k)
  have hO_prod_pos : 0 < I.doubledProd O := by
    have hle := (I.nsw_le_nsw_iff_doubledProd_le hn hB.1 hO.1.1).1 (hO.1.2 B hB.1)
    omega
  have hO_pos (k : Fin n) : 0 < I.doubledVal O k := by
    by_contra h0
    have : I.doubledProd O = 0 := Finset.prod_eq_zero (Finset.mem_univ k) (by omega)
    omega
  -- Helper: given an alternating segment `[a..b]` (no interior hinges) connecting two distinct
  -- agents `u, h ∈ N_s` with `doubledVal O u = twoX + 1`, `doubledVal O h = twoX - 1`, and
  -- feasible new degrees `HO'.hdeg u ≤ maxHeavy twoX` and `HO'.hdeg h ≤ maxHeavy twoX`,
  -- derive `False`!
  have hcontra_seg (a b : ℕ) (hab : a ≤ b) (hb : b < W.steps.length)
      (hno_hinge : ∀ r (hr : r ∈ Finset.Ico a b),
        (flipGood (W.steps[r]'(by have := (Finset.mem_Ico.1 hr).2; omega))).2 ≠
          (W.steps[r + 1]'(by have := (Finset.mem_Ico.1 hr).2; omega)).2)
      (u h : Fin n) (huS : u ∈ I.smallAgents B hn) (hhS : h ∈ I.smallAgents B hn)
      (huh : u ≠ h)
      (hu_eq : stubAgent (W.steps[a]'(by omega)) = u)
      (hh_eq : stubAgent (flipGood (W.steps[b]'hb)) = h)
      (huO : I.doubledVal O u = twoX + 1) (hhO : I.doubledVal O h = twoX - 1)
      (hu_deg : ((W.steps[a]'(by omega)).2 = false → I.hdeg O u + 1 ≤ I.maxHeavy twoX))
      (hh_deg : ((flipGood (W.steps[b]'hb)).2 = false → I.hdeg O h + 1 ≤ I.maxHeavy twoX)) :
      False := by
    obtain ⟨_, HO', hdeg_form, hsum_deg, _, _, hor_both, _⟩ := W.flipSegment hab hb
    obtain ⟨_, _, hagree_out, hagree_in⟩ := agree_smallAgents_of_symDiff hAcand.1 hO.1.1 hagreeL
      HO' (fun g => (hor_both g).2.symm)
    -- Compute `HO'.hdeg v` for every `v`!
    have hsum_zero (v : Fin n) :
        ∑ r ∈ Finset.Ico a b,
          (if hr : r + 1 < W.steps.length then
            stubDelta v (flipGood (W.steps[r]'(by omega))) + stubDelta v (W.steps[r + 1]'hr)
           else 0) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hrb : r + 1 < W.steps.length := by have := (Finset.mem_Ico.1 hr).2; omega
      rw [dite_eq_left hrb]
      exact W.through_delta_zero v hrb (hno_hinge r hr)
    have hHO'_delta (v : Fin n) :
        (HO'.hdeg v : ℤ) - I.hdeg O v =
          -(stubDelta v (W.steps[a]'(by omega)) + stubDelta v (flipGood (W.steps[b]'hb))) := by
      have h1 := hdeg_form v
      rw [hsum_zero v, add_zero] at h1
      have h2 := hsum_deg v
      rw [HeavyAlloc.ofBundle_hdeg, HeavyAlloc.ofBundle_hdeg] at h2
      rw [HeavyAlloc.ofBundle_hdeg] at h1
      omega
    have htypes := (W.alternating_segment_types hab hb hno_hinge).2
    have hHO'_u : (HO'.hdeg u : ℤ) =
        I.hdeg O u + (if (W.steps[a]'(by omega)).2 then -1 else 1) := by
      have h1 := hHO'_delta u
      simp only [stubDelta_eq, hu_eq, hh_eq, huh.symm, ↓reduceIte] at h1
      split_ifs at h1 ⊢ <;> omega
    have hHO'_h : (HO'.hdeg h : ℤ) = I.hdeg O h +
        (if (flipGood (W.steps[b]'hb)).2 then -1 else 1) := by
      have h1 := hHO'_delta h
      simp only [stubDelta_eq, hu_eq, hh_eq, huh, ↓reduceIte] at h1
      split_ifs at h1 ⊢ <;> omega
    have hHO'_other (v : Fin n) (hvu : v ≠ u) (hvh : v ≠ h) : HO'.hdeg v = I.hdeg O v := by
      have h1 := hHO'_delta v
      simp only [stubDelta_eq, hu_eq, hh_eq, hvu.symm, hvh.symm, ↓reduceIte] at h1
      omega
    -- Set targets `t u = twoX`, `t h = twoX`, `t v = doubledVal O v` elsewhere!
    let t : Fin n → ℕ := fun v => if v = u ∨ v = h then twoX else I.doubledVal O v
    have ht_sum : ∑ v ∈ I.smallAgents B hn, t v = ∑ v ∈ I.smallAgents B hn, I.doubledVal O v := by
      have hexp (f : Fin n → ℕ) : ∑ v ∈ I.smallAgents B hn, f v =
          f u + f h + ∑ v ∈ ((I.smallAgents B hn).erase u).erase h, f v := by
        have hh' : h ∈ (I.smallAgents B hn).erase u := Finset.mem_erase.2 ⟨huh.symm, hhS⟩
        rw [← Finset.add_sum_erase _ f huS, ← Finset.add_sum_erase _ f hh']; omega
      rw [hexp t, hexp (I.doubledVal O)]
      have hrest : ∑ v ∈ ((I.smallAgents B hn).erase u).erase h, t v =
          ∑ v ∈ ((I.smallAgents B hn).erase u).erase h, I.doubledVal O v :=
        Finset.sum_congr rfl fun v hv => by
          have hvh := (Finset.mem_erase.1 hv).1
          have hvu := (Finset.mem_erase.1 (Finset.mem_erase.1 hv).2).1
          simp [t, hvu, hvh]
      rw [hrest]; simp [t]; omega
    have ht_feas (v : Fin n) (hv : v ∈ I.smallAgents B hn) :
        I.heavyDoubled * HO'.hdeg v ≤ t v ∧ (t v - I.heavyDoubled * HO'.hdeg v) % 2 = 0 := by
      rcases eq_or_ne v u with hvu | hvu
      · rw [hvu]; simp only [t, true_or, ↓reduceIte]
        have hpar_u := hpar_dv O u
        have hle_u : HO'.hdeg u ≤ I.maxHeavy twoX := by
          cases hb_a : (W.steps[a]'(by omega)).2
          · simp only [hb_a, Bool.false_eq_true, ↓reduceIte] at hHO'_u
            have := hu_deg hb_a; omega
          · simp only [hb_a, ↓reduceIte] at hHO'_u
            have h1 := I.hdeg_le_maxHeavy O u; rw [huO] at h1; omega
        exact feasible_of_le_maxHeavy hach0 hle_u (by
          cases hb_a : (W.steps[a]'(by omega)).2 <;> simp [hb_a] at hHO'_u <;> omega)
      · rcases eq_or_ne v h with hvh | hvh
        · rw [hvh]; simp only [t, or_true, ↓reduceIte]
          have hpar_h := hpar_dv O h
          have hle_h : HO'.hdeg h ≤ I.maxHeavy twoX := by
            cases hb_b : (flipGood (W.steps[b]'hb)).2
            · simp only [hb_b, Bool.false_eq_true, ↓reduceIte] at hHO'_h
              have := hh_deg hb_b; omega
            · simp only [hb_b, ↓reduceIte] at hHO'_h
              have h1 : I.hdeg O h ≤ I.maxHeavy (twoX + 1) := by
                have h2 := I.maxHeavy_spec hachHalf
                refine h2.2.2.2 (I.hdeg O h) ?_ ?_
                · have : I.doubledVal O h = I.heavyDoubled * I.hdeg O h + 2 * I.ldeg O h := rfl
                  omega
                · have h3 : I.doubledVal O h = I.heavyDoubled * I.hdeg O h + 2 * I.ldeg O h := rfl
                  omega
              omega
          exact feasible_of_le_maxHeavy hach0 hle_h (by
            cases hb_b : (flipGood (W.steps[b]'hb)).2 <;> simp [hb_b] at hHO'_h <;> omega)
        · simp only [t, hvu, hvh, or_self, ↓reduceIte, hHO'_other v hvu hvh]
          have : I.doubledVal O v = I.heavyDoubled * I.hdeg O v + 2 * I.ldeg O v := rfl; omega
    obtain ⟨O', hO'hr, hO'out, _, _, hO'dv⟩ :=
      recombine_on_subset hO.1.1 HO' hagree_out hagree_in t ht_sum ht_feas
    have hO'_other (k : Fin n) (hku : k ≠ u) (hkh : k ≠ h) :
        I.doubledVal O' k = I.doubledVal O k := by
      by_cases hkS : k ∈ I.smallAgents B hn
      · rw [hO'dv k hkS]; simp [t, hku, hkh]
      · simp only [HalfIntInstance.doubledVal_eq_mul_add, HalfIntInstance.hdeg_eq_card,
        HalfIntInstance.ldeg_eq_card,
          hO'out k hkS]
    have hpair : I.doubledVal O u * I.doubledVal O h < I.doubledVal O' u * I.doubledVal O' h := by
      rw [huO, hhO, hO'dv u huS, hO'dv h hhS]; simp only [t, true_or, or_true, ↓reduceIte]
      obtain ⟨k, hk⟩ : ∃ k, twoX = k + 1 := ⟨twoX - 1, by omega⟩
      rw [hk, show k + 1 - 1 = k by omega]
      have hd : (k + 1 + 1) * k + 1 = (k + 1) * (k + 1) := by ring
      omega
    have hlt_prod := doubledProd_lt_of_pair huh (fun k _ _ => hO_pos k) hO'_other hpair
    have hle_prod := (I.nsw_le_nsw_iff_doubledProd_le hn hO'hr hO.1.1).1 (hO.1.2 O' hO'hr)
    omega
  -- Strong induction on hinge index `r` for `doubledVal O (stubAgent W.steps[r+1]) = twoX + 1`.
  have hall_Ohalf : ∀ (r : ℕ) (hr : r + 1 < W.steps.length),
      (flipGood (W.steps[r]'(by omega))).2 = (W.steps[r + 1]'hr).2 →
      I.doubledVal O (stubAgent (W.steps[r + 1]'hr)) = twoX + 1 := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr hhinge
      set h := stubAgent (W.steps[r + 1]'hr)
      have ⟨hh_mem, hh_maj⟩ := W.trans_hinge r hr hhinge
      have ⟨hhS, hhA, hhO_or⟩ := I.mem_optHingeSet.1 hh_mem
      rcases hhO_or with hhO_half | hhO_m1
      · exact hhO_half
      · exfalso
        have hh_eq : stubAgent (flipGood (W.steps[r]'(by omega))) = h :=
          (W.trans_agent r hr).symm
        have hh_deg : (flipGood (W.steps[r]'(by omega))).2 = false →
            I.hdeg O h + 1 ≤ I.maxHeavy twoX := by
          intro hf
          have hf' : (W.steps[r + 1]'hr).2 = false := hhinge.symm.trans hf
          simp only [hf', Bool.false_eq_true, ↓reduceIte] at hh_maj
          rw [HeavyAlloc.ofBundle_hdeg, HeavyAlloc.ofBundle_hdeg] at hh_maj
          have hpar_h := optHingeSet_hdeg_parity htwoX hh_mem
          have hh_def : stubAgent (W.steps[r + 1]'hr) = h := rfl
          rw [hh_def] at hh_maj hpar_h
          have hle_A : I.hdeg A h ≤ I.maxHeavy (twoX + 1) := by
            have := I.hdeg_le_maxHeavy A h; rwa [hhA] at this
          omega
        -- Check whether there is an earlier hinge `p < r`.
        let prevHinges := (Finset.range r).filter fun p =>
          if hp : p + 1 < W.steps.length then
            (flipGood (W.steps[p]'(by omega))).2 = (W.steps[p + 1]'hp).2
          else False
        by_cases hprev : prevHinges.Nonempty
        · -- Take the largest earlier hinge `p = prevHinges.max' hprev`.
          set p := prevHinges.max' hprev
          have hp_mem : p ∈ prevHinges := Finset.max'_mem prevHinges hprev
          have hp_lt : p < r := Finset.mem_range.1 (Finset.mem_filter.1 hp_mem).1
          have hp_hr : p + 1 < W.steps.length := by omega
          have hp_hinge : (flipGood (W.steps[p]'(by omega))).2 = (W.steps[p + 1]'hp_hr).2 := by
            have h1 := (Finset.mem_filter.1 hp_mem).2; rwa [dite_eq_left hp_hr] at h1
          set h' := stubAgent (W.steps[p + 1]'hp_hr)
          have hh'_O : I.doubledVal O h' = twoX + 1 := ih p hp_lt hp_hr hp_hinge
          have hh'_ne : h' ≠ h := fun heq => by
            have hh_def' : stubAgent (W.steps[r + 1]'hr) = h := rfl
            rw [heq] at hh'_O; rw [hh_def'] at hhO_m1; omega
          have ⟨hh'_mem, hh'_maj⟩ := W.trans_hinge p hp_hr hp_hinge
          have ⟨hh'S, hh'A, _⟩ := I.mem_optHingeSet.1 hh'_mem
          have hh'_deg : (W.steps[p + 1]'hp_hr).2 = false →
              I.hdeg O h' + 1 ≤ I.maxHeavy twoX := by
            intro hf
            simp only [hf, Bool.false_eq_true, ↓reduceIte] at hh'_maj
            rw [HeavyAlloc.ofBundle_hdeg, HeavyAlloc.ofBundle_hdeg] at hh'_maj
            have hpar_h' := optHingeSet_hdeg_parity htwoX hh'_mem
            have hh'_def : stubAgent (W.steps[p + 1]'hp_hr) = h' := rfl
            rw [hh'_def] at hh'_maj hpar_h'
            have hle_A : I.hdeg A h' ≤ I.maxHeavy (twoX + 1) := by
              have := I.hdeg_le_maxHeavy A h'; rwa [hh'A] at this
            omega
          have hno_mid : ∀ q (hq : q ∈ Finset.Ico (p + 1) r),
              (flipGood (W.steps[q]'(by have := (Finset.mem_Ico.1 hq).2; omega))).2 ≠
                (W.steps[q + 1]'(by have := (Finset.mem_Ico.1 hq).2; omega)).2 := by
            intro q hq heq
            have ⟨hq1, hq2⟩ := Finset.mem_Ico.1 hq
            have hq_mem : q ∈ prevHinges := Finset.mem_filter.2
              ⟨Finset.mem_range.2 hq2, by rw [dite_eq_left (by omega)]; exact heq⟩
            have hle := Finset.le_max' prevHinges q hq_mem
            omega
          exact hcontra_seg (p + 1) r (by omega) (by omega) hno_mid h' h hh'S hhS hh'_ne rfl hh_eq
            hh'_O hhO_m1 hh'_deg hh_deg
        · -- `r` is the FIRST hinge: segment `[0..r]` connects `i` and `h`!
          rw [Finset.not_nonempty_iff_eq_empty] at hprev
          set i := stubAgent (W.steps[0]'W.nonempty)
          have hih : i ≠ h := fun heq => W.start_not_hinge (by change i ∈ _; rw [heq]; exact hh_mem)
          have hi_deg : (W.steps[0]'W.nonempty).2 = false → I.hdeg O i + 1 ≤ I.maxHeavy twoX := by
            intro hf
            have hi_maj := W.start_majority
            simp only [hf, Bool.false_eq_true, ↓reduceIte] at hi_maj
            rw [HeavyAlloc.ofBundle_hdeg, HeavyAlloc.ofBundle_hdeg] at hi_maj
            have hi_def : stubAgent (W.steps[0]'W.nonempty) = i := rfl
            rw [hi_def] at hi_maj
            have ⟨hAlo, hAhi⟩ := hAcand.2.2 i hstart_S
            have hAi_le : I.hdeg A i ≤ I.maxHeavy twoX := by
              by_cases hA0 : I.doubledVal A i = twoX
              · have := I.hdeg_le_maxHeavy A i; rwa [hA0] at this
              · have hA1 : I.doubledVal A i = twoX + 2 := by omega
                have hld_pos : 0 < I.ldeg A i := by
                  by_contra h0
                  have := (hho i hstart_S hA1 (by omega)).1; omega
                refine (I.maxHeavy_spec hach0).2.2.2 (I.hdeg A i) ?_ ?_
                · have : I.doubledVal A i = I.heavyDoubled * I.hdeg A i + 2 * I.ldeg A i := rfl
                  omega
                · have : I.doubledVal A i = I.heavyDoubled * I.hdeg A i + 2 * I.ldeg A i := rfl
                  omega
            omega
          have hno_mid : ∀ q (hq : q ∈ Finset.Ico 0 r),
              (flipGood (W.steps[q]'(by have := (Finset.mem_Ico.1 hq).2; omega))).2 ≠
                (W.steps[q + 1]'(by have := (Finset.mem_Ico.1 hq).2; omega)).2 := by
            intro q hq heq
            have hq2 := (Finset.mem_Ico.1 hq).2
            have hq_mem : q ∈ prevHinges := Finset.mem_filter.2
              ⟨Finset.mem_range.2 hq2, by rw [dite_eq_left (by omega)]; exact heq⟩
            rw [hprev] at hq_mem; exact Finset.notMem_empty q hq_mem
          exact hcontra_seg 0 r (Nat.zero_le r) (by omega) hno_mid i h hstart_S hhS hih rfl hh_eq
            hstart_O hhO_m1 hi_deg hh_deg
  -- Deduce light-good lower bounds (`≥ 2s = I.heavyDoubled`) from equal values + `|Δ hdeg| ≥ 2`.
  intro r hr hhinge
  set h := stubAgent (W.steps[r + 1]'hr)
  have hh_def : stubAgent (W.steps[r + 1]'hr) = h := rfl
  have hhO : I.doubledVal O h = twoX + 1 := hall_Ohalf r hr hhinge
  have ⟨hh_mem, hh_maj⟩ := W.trans_hinge r hr hhinge
  have ⟨_, hhA, _⟩ := I.mem_optHingeSet.1 hh_mem
  have hpar_h := optHingeSet_hdeg_parity htwoX hh_mem
  rw [hh_def] at hh_maj hhA hpar_h
  refine ⟨hhO, fun hf => ?_, fun ht => ?_⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hh_maj
    rw [HeavyAlloc.ofBundle_hdeg, HeavyAlloc.ofBundle_hdeg] at hh_maj
    have hgap : I.hdeg O h + 2 ≤ I.hdeg A h := by omega
    have hmul : I.heavyDoubled * (I.hdeg O h + 2) ≤ I.heavyDoubled * I.hdeg A h :=
      Nat.mul_le_mul_left _ hgap
    rw [mul_add] at hmul
    have h1 : I.doubledVal A h = I.heavyDoubled * I.hdeg A h + 2 * I.ldeg A h := rfl
    have h2 : I.doubledVal O h = I.heavyDoubled * I.hdeg O h + 2 * I.ldeg O h := rfl
    omega
  · simp only [ht, ↓reduceIte] at hh_maj
    rw [HeavyAlloc.ofBundle_hdeg, HeavyAlloc.ofBundle_hdeg] at hh_maj
    have hgap : I.hdeg A h + 2 ≤ I.hdeg O h := by omega
    have hmul : I.heavyDoubled * (I.hdeg A h + 2) ≤ I.heavyDoubled * I.hdeg O h :=
      Nat.mul_le_mul_left _ hgap
    rw [mul_add] at hmul
    have h1 : I.doubledVal A h = I.heavyDoubled * I.hdeg A h + 2 * I.ldeg A h := rfl
    have h2 : I.doubledVal O h = I.heavyDoubled * I.hdeg O h + 2 * I.ldeg O h := rfl
    omega

/-- Helper for Case 2 of `theorem_algorithm_optimal`: given `HA'` agreeing with `A` outside `N_s`
whose degrees are feasible at `i, j` for `twoX + 1` and at all other small agents for their
existing values (with `HA'.hdeg k = I.hdeg A k` for `k ∈ A_1` or `k ∈ A_0` when `i, j` share the
same value), recombine lights on `N_s` to contradict `A` maximizing `halfCount`. -/
private theorem contra_case2_A_01 {H : HeavyAlloc I} {B A : BundleAllocation n m} {hn : 0 < n}
    (hA : I.IsPhase2Output H B hn A) (HA' : HeavyAlloc I)
    (hA_out : ∀ g : { g : Fin m // I.IsHeavyGood g },
      (HeavyAlloc.ofBundle A hA.2.2.1.1).owner g ∉ I.smallAgents B hn →
        HA'.owner g = (HeavyAlloc.ofBundle A hA.2.2.1.1).owner g)
    (hA_in : ∀ g : { g : Fin m // I.IsHeavyGood g },
      (HeavyAlloc.ofBundle A hA.2.2.1.1).owner g ∈ I.smallAgents B hn →
        HA'.owner g ∈ I.smallAgents B hn)
    {i j : Fin n} (hij : i ≠ j)
    (hiS : i ∈ I.smallAgents B hn) (hjS : j ∈ I.smallAgents B hn)
    (hiA_ne : I.doubledVal A i ≠ I.minDoubledVal B hn + 1)
    (hjA_ne : I.doubledVal A j ≠ I.minDoubledVal B hn + 1)
    (hHA'_i_feas : I.heavyDoubled * HA'.hdeg i ≤ I.minDoubledVal B hn + 1 ∧
      (I.minDoubledVal B hn + 1 - I.heavyDoubled * HA'.hdeg i) % 2 = 0)
    (hHA'_j_feas : I.heavyDoubled * HA'.hdeg j ≤ I.minDoubledVal B hn + 1 ∧
      (I.minDoubledVal B hn + 1 - I.heavyDoubled * HA'.hdeg j) % 2 = 0)
    (hother_feas : ∀ v ∈ I.smallAgents B hn, v ≠ i → v ≠ j →
      I.heavyDoubled * HA'.hdeg v ≤ I.doubledVal A v ∧
      (I.doubledVal A v - I.heavyDoubled * HA'.hdeg v) % 2 = 0)
    (hex_k1 : ∃ k₁ ∈ I.smallAgents B hn,
      I.doubledVal A k₁ = I.minDoubledVal B hn + 2 ∧ 0 < I.ldeg A k₁ ∧
      (i ≠ k₁ → j ≠ k₁ → HA'.hdeg k₁ = I.hdeg A k₁))
    (hex_k0 : ∃ k₀ ∈ I.smallAgents B hn,
      I.doubledVal A k₀ = I.minDoubledVal B hn ∧
      (i ≠ k₀ → j ≠ k₀ → HA'.hdeg k₀ = I.hdeg A k₀)) :
    False := by
  classical
  have ⟨_, _, hAcand, hAhalf, _⟩ := hA
  set twoX := I.minDoubledVal B hn
  have hcontra_A (t : Fin n → ℕ)
      (ht_i : t i = twoX + 1)
      (ht_preserve : ∀ v ∈ I.smallAgents B hn, I.doubledVal A v = twoX + 1 → t v = twoX + 1)
      (ht_sum : ∑ v ∈ I.smallAgents B hn, t v = ∑ v ∈ I.smallAgents B hn, I.doubledVal A v)
      (ht_range : ∀ v ∈ I.smallAgents B hn, twoX ≤ t v ∧ t v ≤ twoX + 2)
      (ht_feas : ∀ v ∈ I.smallAgents B hn,
        I.heavyDoubled * HA'.hdeg v ≤ t v ∧ (t v - I.heavyDoubled * HA'.hdeg v) % 2 = 0) :
      False := by
    obtain ⟨A', hA'hr, hA'out, _, _, hA'dv⟩ :=
      recombine_on_subset hAcand.1 HA' hA_out hA_in t ht_sum ht_feas
    have hA'cand : I.IsSmallBundleCandidate B hn A' := by
      refine ⟨hA'hr, fun v hvL => ?_, fun v hvS => by rw [hA'dv v hvS]; exact ht_range v hvS⟩
      have hvNot : v ∉ I.smallAgents B hn :=
        Finset.disjoint_right.1 (I.disjoint_smallAgents_largeAgents B hn) hvL
      exact (hA'out v hvNot).trans (hAcand.2.1 v hvL)
    have hssub : (I.smallAgents B hn).filter (fun v => I.doubledVal A v = twoX + 1) ⊂
        (I.smallAgents B hn).filter (fun v => I.doubledVal A' v = twoX + 1) := by
      refine (Finset.ssubset_iff_of_subset fun v hv => ?_).2
        ⟨i, Finset.mem_filter.2 ⟨hiS, by rw [hA'dv i hiS, ht_i]⟩,
          fun hm => hiA_ne (Finset.mem_filter.1 hm).2⟩
      have hvS := (Finset.mem_filter.1 hv).1
      have hvd := (Finset.mem_filter.1 hv).2
      exact Finset.mem_filter.2 ⟨hvS, by rw [hA'dv v hvS]; exact ht_preserve v hvS hvd⟩
    have hlt_half : I.halfCount B hn A < I.halfCount B hn A' := Finset.card_lt_card hssub
    have := hAhalf A' hA'cand; omega
  have ⟨hiAlo, hiAhi⟩ := hAcand.2.2 i hiS
  have ⟨hjAlo, hjAhi⟩ := hAcand.2.2 j hjS
  by_cases hboth0 : I.doubledVal A i = twoX ∧ I.doubledVal A j = twoX
  · obtain ⟨k₁, hk₁S, hk₁A, hk₁_ld, hHA'_k1⟩ := hex_k1
    have hik₁ : i ≠ k₁ := by intro h; subst h; omega
    have hjk₁ : j ≠ k₁ := by intro h; subst h; omega
    let t : Fin n → ℕ := fun v =>
      if v = i ∨ v = j then twoX + 1 else if v = k₁ then twoX else I.doubledVal A v
    refine hcontra_A t (by simp [t]) (fun v _ hv => by
      dsimp only [t]; split_ifs with h1 h2
      · rfl
      · subst h2; omega
      · exact hv) ?_
      (fun v hv => by dsimp only [t]; split_ifs <;> [omega; omega; exact hAcand.2.2 v hv])
      (fun v hv => ?_)
    · have hexp (f : Fin n → ℕ) : ∑ v ∈ I.smallAgents B hn, f v =
          f i + f j + f k₁ + ∑ v ∈ (((I.smallAgents B hn).erase i).erase j).erase k₁, f v := by
        have hj' : j ∈ (I.smallAgents B hn).erase i := Finset.mem_erase.2 ⟨hij.symm, hjS⟩
        have hk' : k₁ ∈ ((I.smallAgents B hn).erase i).erase j :=
          Finset.mem_erase.2 ⟨hjk₁.symm, Finset.mem_erase.2 ⟨hik₁.symm, hk₁S⟩⟩
        rw [← Finset.add_sum_erase _ f hiS, ← Finset.add_sum_erase _ f hj',
          ← Finset.add_sum_erase _ f hk']; omega
      rw [hexp t, hexp (I.doubledVal A)]
      have hrest : ∑ v ∈ (((I.smallAgents B hn).erase i).erase j).erase k₁, t v =
          ∑ v ∈ (((I.smallAgents B hn).erase i).erase j).erase k₁, I.doubledVal A v :=
        Finset.sum_congr rfl fun v hv => by
          have hvk := (Finset.mem_erase.1 hv).1
          have hvj := (Finset.mem_erase.1 (Finset.mem_erase.1 hv).2).1
          have hvi := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hv).2).2).1
          simp [t, hvi, hvj, hvk]
      rw [hrest]; simp [t, hik₁.symm, hjk₁.symm]; omega
    · rcases eq_or_ne v i with rfl | hvi
      · simpa [t] using hHA'_i_feas
      · rcases eq_or_ne v j with rfl | hvj
        · simpa [t] using hHA'_j_feas
        · rcases eq_or_ne v k₁ with hvk | hvk
          · rw [hvk]; simp only [t, hik₁.symm, hjk₁.symm, or_self, ↓reduceIte, hHA'_k1 hik₁ hjk₁]
            have : I.doubledVal A k₁ = I.heavyDoubled * I.hdeg A k₁ + 2 * I.ldeg A k₁ := rfl
            omega
          · simpa [t, hvi, hvj, hvk] using hother_feas v hv hvi hvj
  · by_cases hboth1 : I.doubledVal A i = twoX + 2 ∧ I.doubledVal A j = twoX + 2
    · obtain ⟨k₀, hk₀S, hk₀A, hHA'_k0⟩ := hex_k0
      have hik₀ : i ≠ k₀ := by intro h; subst h; omega
      have hjk₀ : j ≠ k₀ := by intro h; subst h; omega
      let t : Fin n → ℕ := fun v =>
        if v = i ∨ v = j then twoX + 1 else if v = k₀ then twoX + 2 else I.doubledVal A v
      refine hcontra_A t (by simp [t]) (fun v _ hv => by
        dsimp only [t]; split_ifs with h1 h2
        · rfl
        · subst h2; omega
        · exact hv) ?_
        (fun v hv => by dsimp only [t]; split_ifs <;> [omega; omega; exact hAcand.2.2 v hv])
        (fun v hv => ?_)
      · have hexp (f : Fin n → ℕ) : ∑ v ∈ I.smallAgents B hn, f v =
            f i + f j + f k₀ + ∑ v ∈ (((I.smallAgents B hn).erase i).erase j).erase k₀, f v := by
          have hj' : j ∈ (I.smallAgents B hn).erase i := Finset.mem_erase.2 ⟨hij.symm, hjS⟩
          have hk' : k₀ ∈ ((I.smallAgents B hn).erase i).erase j :=
            Finset.mem_erase.2 ⟨hjk₀.symm, Finset.mem_erase.2 ⟨hik₀.symm, hk₀S⟩⟩
          rw [← Finset.add_sum_erase _ f hiS, ← Finset.add_sum_erase _ f hj',
            ← Finset.add_sum_erase _ f hk']; omega
        rw [hexp t, hexp (I.doubledVal A)]
        have hrest : ∑ v ∈ (((I.smallAgents B hn).erase i).erase j).erase k₀, t v =
            ∑ v ∈ (((I.smallAgents B hn).erase i).erase j).erase k₀, I.doubledVal A v :=
          Finset.sum_congr rfl fun v hv => by
            have hvk := (Finset.mem_erase.1 hv).1
            have hvj := (Finset.mem_erase.1 (Finset.mem_erase.1 hv).2).1
            have hvi := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hv).2).2).1
            simp [t, hvi, hvj, hvk]
        rw [hrest]; simp [t, hik₀.symm, hjk₀.symm]; omega
      · rcases eq_or_ne v i with rfl | hvi
        · simpa [t] using hHA'_i_feas
        · rcases eq_or_ne v j with rfl | hvj
          · simpa [t] using hHA'_j_feas
          · rcases eq_or_ne v k₀ with hvk | hvk
            · rw [hvk]; simp only [t, hik₀.symm, hjk₀.symm, or_self, ↓reduceIte, hHA'_k0 hik₀ hjk₀]
              have : I.doubledVal A k₀ = I.heavyDoubled * I.hdeg A k₀ + 2 * I.ldeg A k₀ := rfl
              omega
            · simpa [t, hvi, hvj, hvk] using hother_feas v hv hvi hvj
    · let t : Fin n → ℕ := fun v => if v = i ∨ v = j then twoX + 1 else I.doubledVal A v
      refine hcontra_A t (by simp [t]) (fun v _ hv => by
        dsimp only [t]; split_ifs <;> [rfl; exact hv]) ?_
        (fun v hv => by dsimp only [t]; split_ifs <;> [omega; exact hAcand.2.2 v hv])
        (fun v hv => ?_)
      · have hexp (f : Fin n → ℕ) : ∑ v ∈ I.smallAgents B hn, f v =
            f i + f j + ∑ v ∈ ((I.smallAgents B hn).erase i).erase j, f v := by
          have hj' : j ∈ (I.smallAgents B hn).erase i := Finset.mem_erase.2 ⟨hij.symm, hjS⟩
          rw [← Finset.add_sum_erase _ f hiS, ← Finset.add_sum_erase _ f hj']; omega
        rw [hexp t, hexp (I.doubledVal A)]
        have hrest : ∑ v ∈ ((I.smallAgents B hn).erase i).erase j, t v =
            ∑ v ∈ ((I.smallAgents B hn).erase i).erase j, I.doubledVal A v :=
          Finset.sum_congr rfl fun v hv => by
            have hvj := (Finset.mem_erase.1 hv).1
            have hvi := (Finset.mem_erase.1 (Finset.mem_erase.1 hv).2).1
            simp [t, hvi, hvj]
        rw [hrest]; simp [t]; omega
      · rcases eq_or_ne v i with rfl | hvi
        · simpa [t] using hHA'_i_feas
        · rcases eq_or_ne v j with rfl | hvj
          · simpa [t] using hHA'_j_feas
          · simpa [t, hvi, hvj] using hother_feas v hv hvi hvj

/-- Degree-bound package obtained by flipping an entire maximal walk `W` of `A^H ⊕ O^H` starting
at `i ∈ (O_{1/2} \ A_{1/2}) ∩ N_s` with hinges in `optHingeSet`. -/
private theorem walk_flip_degree_bounds {H : HeavyAlloc I} {B A O : BundleAllocation n m}
    {hn : 0 < n} (hA : I.IsPhase2Output H B hn A) (hO : I.IsClosestOptimal A O)
    (htwoX : 0 < I.minDoubledVal B hn)
    (hachHalf : I.IsAchievableDoubled (I.minDoubledVal B hn + 1))
    (W : SymDiffWalk (HeavyAlloc.ofBundle A hA.2.2.1.1) (HeavyAlloc.ofBundle O hO.1.1)
      (I.optHingeSet B A O hn))
    {i : Fin n} (hW_start : stubAgent (W.steps[0]'W.nonempty) = i)
    (hiS : i ∈ I.smallAgents B hn) (hiO : I.doubledVal O i = I.minDoubledVal B hn + 1)
    (hiA_ne : I.doubledVal A i ≠ I.minDoubledVal B hn + 1) :
    ∃ HA' HO' : HeavyAlloc I,
      HA'.dist (HeavyAlloc.ofBundle O hO.1.1) <
        (HeavyAlloc.ofBundle A hA.2.2.1.1).dist (HeavyAlloc.ofBundle O hO.1.1) ∧
      HO'.dist (HeavyAlloc.ofBundle A hA.2.2.1.1) <
        (HeavyAlloc.ofBundle O hO.1.1).dist (HeavyAlloc.ofBundle A hA.2.2.1.1) ∧
      (∀ g : { g : Fin m // I.IsHeavyGood g },
        (HeavyAlloc.ofBundle A hA.2.2.1.1).owner g ∉ I.smallAgents B hn →
          HA'.owner g = (HeavyAlloc.ofBundle A hA.2.2.1.1).owner g) ∧
      (∀ g : { g : Fin m // I.IsHeavyGood g },
        (HeavyAlloc.ofBundle A hA.2.2.1.1).owner g ∈ I.smallAgents B hn →
          HA'.owner g ∈ I.smallAgents B hn) ∧
      (∀ g : { g : Fin m // I.IsHeavyGood g },
        (HeavyAlloc.ofBundle O hO.1.1).owner g ∉ I.smallAgents B hn →
          HO'.owner g = (HeavyAlloc.ofBundle O hO.1.1).owner g) ∧
      (∀ g : { g : Fin m // I.IsHeavyGood g },
        (HeavyAlloc.ofBundle O hO.1.1).owner g ∈ I.smallAgents B hn →
          HO'.owner g ∈ I.smallAgents B hn) ∧
      stubAgent (flipGood (W.steps[W.steps.length - 1]'(by have := W.nonempty; omega))) ∈
        I.smallAgents B hn ∧
      (∀ v ∈ I.optHingeSet B A O hn,
        HA'.hdeg v ≤ I.maxHeavy (I.minDoubledVal B hn + 1) ∧
        HA'.hdeg v % 2 = (I.minDoubledVal B hn + 1) % 2 ∧
        (HO'.hdeg v ≠ I.hdeg O v → I.doubledVal O v = I.minDoubledVal B hn + 1 ∧
          HO'.hdeg v ≤ I.maxHeavy (I.minDoubledVal B hn + 1) ∧
          HO'.hdeg v % 2 = (I.minDoubledVal B hn + 1) % 2)) ∧
      (∀ v, v ∉ I.optHingeSet B A O hn →
        (HO'.hdeg v : ℤ) - I.hdeg O v =
          -(stubDelta v (W.steps[0]'W.nonempty) +
            stubDelta v (flipGood (W.steps[W.steps.length - 1]'(by have := W.nonempty; omega))))) ∧
      (∀ v, v ∉ I.optHingeSet B A O hn →
        (HA'.hdeg v : ℤ) - I.hdeg A v =
          stubDelta v (W.steps[0]'W.nonempty) +
            stubDelta v
              (flipGood (W.steps[W.steps.length - 1]'(by have := W.nonempty; omega)))) := by
  classical
  have ⟨_, _, hAcand, _, _⟩ := hA
  set twoX := I.minDoubledVal B hn
  let HA := HeavyAlloc.ofBundle A hAcand.1
  let HO := HeavyAlloc.ofBundle O hO.1.1
  have hagreeL := (lemma_agree_on_large hA hO htwoX).2
  have hodd : I.heavyDoubled % 2 = 1 := I.heavyDoubled_mod_two
  have hpar_dv (X : BundleAllocation n m) (v : Fin n) : I.doubledVal X v % 2 = I.hdeg X v % 2 :=
    I.doubledVal_mod_two X v
  have hhinges_O := lemma_lights_in_hinges hA hO htwoX W (hW_start.symm ▸ hiS)
    (hW_start.symm ▸ hiO) (hW_start.symm ▸ hiA_ne)
  have hWne : 0 < W.steps.length := W.nonempty
  set L := W.steps.length - 1
  obtain ⟨HA', HO', hdeg_form, hsum_deg, hdistA, hdistO, hor_both, _⟩ :=
    W.flipSegment (a := 0) (b := L) (Nat.zero_le L) (by omega)
  obtain ⟨hA_out, hA_in, _, _⟩ := agree_smallAgents_of_symDiff hAcand.1 hO.1.1 hagreeL
    HA' (fun g => (hor_both g).1)
  obtain ⟨_, _, hO_out, hO_in⟩ := agree_smallAgents_of_symDiff hAcand.1 hO.1.1 hagreeL
    HO' (fun g => (hor_both g).2.symm)
  set j := stubAgent (flipGood (W.steps[L]'(by omega)))
  have hjS : j ∈ I.smallAgents B hn := by
    by_contra hnotS
    have hjL : j ∈ I.largeAgents B hn := by
      simp only [HalfIntInstance.mem_smallAgents, HalfIntInstance.mem_largeAgents] at hnotS ⊢; omega
    have hj_maj : if (flipGood (W.steps[L]'(by omega))).2 = true then HA.hdeg j < HO.hdeg j
        else HO.hdeg j < HA.hdeg j := W.end_majority
    have hdeg_eq : HA.hdeg j = HO.hdeg j := by
      rw [HeavyAlloc.ofBundle_hdeg, HeavyAlloc.ofBundle_hdeg]
      simp only [HalfIntInstance.hdeg_eq_card, hagreeL j hjL]
    split_ifs at hj_maj <;> omega
  let cA (v : Fin n) : ℕ := ((Finset.range L).filter fun r =>
    if hr : r + 1 < W.steps.length then
      stubAgent (W.steps[r + 1]'hr) = v ∧ (flipGood (W.steps[r]'(by omega))).2 = false ∧
      (W.steps[r + 1]'hr).2 = false
    else False).card
  let cO (v : Fin n) : ℕ := ((Finset.range L).filter fun r =>
    if hr : r + 1 < W.steps.length then
      stubAgent (W.steps[r + 1]'hr) = v ∧ (flipGood (W.steps[r]'(by omega))).2 = true ∧
      (W.steps[r + 1]'hr).2 = true
    else False).card
  have hsum_hinge_eq (v : Fin n) :
      ∑ r ∈ Finset.Ico 0 L,
        (if hr : r + 1 < W.steps.length then
          stubDelta v (flipGood (W.steps[r]'(by omega))) + stubDelta v (W.steps[r + 1]'hr)
         else 0) = 2 * (cO v : ℤ) - 2 * (cA v : ℤ) := by
    have hIco : Finset.Ico 0 L = Finset.range L := by
      ext r; simp only [Finset.mem_Ico, Finset.mem_range, Nat.zero_le, true_and]
    rw [hIco]
    have hcO_eq : (cO v : ℤ) = ∑ r ∈ Finset.range L,
        if hr : r + 1 < W.steps.length then
          if stubAgent (W.steps[r + 1]'hr) = v ∧ (flipGood (W.steps[r]'(by omega))).2 = true ∧
            (W.steps[r + 1]'hr).2 = true then (1 : ℤ) else 0
        else 0 := by
      simp only [cO, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun r _ => by by_cases hr : r + 1 < W.steps.length <;> simp [hr]
    have hcA_eq : (cA v : ℤ) = ∑ r ∈ Finset.range L,
        if hr : r + 1 < W.steps.length then
          if stubAgent (W.steps[r + 1]'hr) = v ∧ (flipGood (W.steps[r]'(by omega))).2 = false ∧
            (W.steps[r + 1]'hr).2 = false then (1 : ℤ) else 0
        else 0 := by
      simp only [cA, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun r _ => by by_cases hr : r + 1 < W.steps.length <;> simp [hr]
    rw [hcO_eq, hcA_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hlt : r + 1 < W.steps.length := by have := Finset.mem_range.1 hr; omega
    rw [dite_eq_left hlt, dite_eq_left hlt, dite_eq_left hlt]
    by_cases hsame : (flipGood (W.steps[r]'(by omega))).2 = (W.steps[r + 1]'hlt).2
    · rw [W.hinge_delta_eq v hlt hsame]
      cases hb : (W.steps[r + 1]'hlt).2
      · simp only [hsame.trans hb, Bool.false_eq_true, and_false, and_true, ↓reduceIte]
        split_ifs <;> omega
      · simp only [hsame.trans hb, Bool.true_eq_false, and_false, and_true, ↓reduceIte]
        split_ifs <;> omega
    · rw [W.through_delta_zero v hlt hsame]
      have hf1 : ¬ ((flipGood (W.steps[r]'(by omega))).2 = true ∧ (W.steps[r + 1]'hlt).2 = true) :=
        fun ⟨h1, h2⟩ => hsame (h1.trans h2.symm)
      have hf2 :
          ¬ ((flipGood (W.steps[r]'(by omega))).2 = false ∧ (W.steps[r + 1]'hlt).2 = false) :=
        fun ⟨h1, h2⟩ => hsame (h1.trans h2.symm)
      simp only [hf1, hf2, and_false, ↓reduceIte, mul_zero, sub_self]
  have hc_zero_of_not_hinge (v : Fin n) (hv : v ∉ I.optHingeSet B A O hn) :
      cA v = 0 ∧ cO v = 0 := by
    constructor
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r hr hcond
      have hlt : r + 1 < W.steps.length := by have := Finset.mem_range.1 hr; omega
      rw [dite_eq_left hlt] at hcond
      have ⟨hag, h1, h2⟩ := hcond
      exact hv (hag ▸ (W.trans_hinge r hlt (h1.trans h2.symm)).1)
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r hr hcond
      have hlt : r + 1 < W.steps.length := by have := Finset.mem_range.1 hr; omega
      rw [dite_eq_left hlt] at hcond
      have ⟨hag, h1, h2⟩ := hcond
      exact hv (hag ▸ (W.trans_hinge r hlt (h1.trans h2.symm)).1)
  have hW_end : stubAgent (flipGood (W.steps[L]'(by omega))) = j := rfl
  refine ⟨HA', HO', hdistA, hdistO, hA_out, hA_in, hO_out, hO_in, hjS, ?_, ?_, ?_⟩
  · intro v hv
    have hvi : v ≠ i := fun h => W.start_not_hinge (hW_start.symm ▸ h ▸ hv)
    have hvj : v ≠ j := by intro h; apply W.end_not_hinge; change j ∈ _; exact h ▸ hv
    have hform := hdeg_form v
    rw [hsum_hinge_eq v] at hform
    simp only [stubDelta_eq, hW_start, hW_end, hvi.symm, hvj.symm, ↓reduceIte, zero_add] at hform
    have hsum_v := hsum_deg v
    have hHA_v : HA.hdeg v = I.hdeg A v := HeavyAlloc.ofBundle_hdeg hAcand.1 v
    have hHO_v : HO.hdeg v = I.hdeg O v := HeavyAlloc.ofBundle_hdeg hO.1.1 v
    rw [HeavyAlloc.ofBundle_hdeg] at hform
    rw [HeavyAlloc.ofBundle_hdeg, HeavyAlloc.ofBundle_hdeg] at hsum_v
    have hbl : 2 * cA v ≤ I.hdeg A v - I.hdeg O v := by
      have := W.hinge_bound_left v; rwa [HeavyAlloc.ofBundle_hdeg, HeavyAlloc.ofBundle_hdeg] at this
    have hbr : 2 * cO v ≤ I.hdeg O v - I.hdeg A v := by
      have := W.hinge_bound_right v
      rwa [HeavyAlloc.ofBundle_hdeg, HeavyAlloc.ofBundle_hdeg] at this
    have ⟨_, hvA, _⟩ := I.mem_optHingeSet.1 hv
    have hleA : I.hdeg A v ≤ I.maxHeavy (twoX + 1) := by
      have := I.hdeg_le_maxHeavy A v; rwa [hvA] at this
    have hparA : I.hdeg A v % 2 = (twoX + 1) % 2 := by have := hpar_dv A v; omega
    have hleO : I.hdeg O v ≤ I.maxHeavy (twoX + 1) := by
      have hspec := I.maxHeavy_spec hachHalf
      refine hspec.2.2.2 (I.hdeg O v) ?_ ?_
      · have h1 : I.doubledVal O v = I.heavyDoubled * I.hdeg O v + 2 * I.ldeg O v := rfl
        have := (I.mem_optHingeSet.1 hv).2.2; rcases this with h | h <;> omega
      · have h1 : I.doubledVal O v = I.heavyDoubled * I.hdeg O v + 2 * I.ldeg O v := rfl
        have := (I.mem_optHingeSet.1 hv).2.2; rcases this with h | h <;> omega
    have hparO : I.hdeg O v % 2 = (twoX + 1) % 2 := by
      have := optHingeSet_hdeg_parity htwoX hv; omega
    refine ⟨by change HA'.hdeg v ≤ I.maxHeavy (twoX + 1); omega,
      by change HA'.hdeg v % 2 = (twoX + 1) % 2; omega, fun hne => ?_⟩
    have hex_r : ∃ r, ∃ hr : r + 1 < W.steps.length,
        stubAgent (W.steps[r + 1]'hr) = v ∧
        (flipGood (W.steps[r]'(by omega))).2 = (W.steps[r + 1]'hr).2 := by
      by_cases h1 : 0 < cA v
      · obtain ⟨r, hr⟩ := Finset.card_pos.1 h1
        have hlt : r + 1 < W.steps.length := by
          have := Finset.mem_range.1 (Finset.mem_filter.1 hr).1; omega
        have h2 := (Finset.mem_filter.1 hr).2; rw [dite_eq_left hlt] at h2
        exact ⟨r, hlt, h2.1, h2.2.1.trans h2.2.2.symm⟩
      · have h2pos : 0 < cO v := by omega
        obtain ⟨r, hr⟩ := Finset.card_pos.1 h2pos
        have hlt : r + 1 < W.steps.length := by
          have := Finset.mem_range.1 (Finset.mem_filter.1 hr).1; omega
        have h2 := (Finset.mem_filter.1 hr).2; rw [dite_eq_left hlt] at h2
        exact ⟨r, hlt, h2.1, h2.2.1.trans h2.2.2.symm⟩
    obtain ⟨r, hr, hag, hsame⟩ := hex_r
    have hvO : I.doubledVal O v = twoX + 1 := hag ▸ (hhinges_O r hr hsame).1
    exact ⟨hvO, by change HO'.hdeg v ≤ I.maxHeavy (twoX + 1); omega,
      by change HO'.hdeg v % 2 = (twoX + 1) % 2; omega⟩
  · intro v hv
    have h1 := hdeg_form v
    rw [hsum_hinge_eq v, (hc_zero_of_not_hinge v hv).1, (hc_zero_of_not_hinge v hv).2] at h1
    have h2 := hsum_deg v
    rw [HeavyAlloc.ofBundle_hdeg, HeavyAlloc.ofBundle_hdeg] at h2
    rw [HeavyAlloc.ofBundle_hdeg] at h1
    change (HO'.hdeg v : ℤ) - I.hdeg O v =
      -(stubDelta v (W.steps[0]'W.nonempty) + stubDelta v (flipGood (W.steps[L]'(by omega))))
    omega
  · intro v hv
    have h1 := hdeg_form v
    rw [hsum_hinge_eq v, (hc_zero_of_not_hinge v hv).1, (hc_zero_of_not_hinge v hv).2] at h1
    rw [HeavyAlloc.ofBundle_hdeg] at h1
    change (HA'.hdeg v : ℤ) - I.hdeg A v =
      stubDelta v (W.steps[0]'W.nonempty) + stubDelta v (flipGood (W.steps[L]'(by omega)))
    omega

private theorem parity_step_one {a b d x : ℕ} (hstep : (b : ℤ) - a = 1 ∨ (b : ℤ) - a = -1)
    (hpar : d % 2 = a % 2) (hlo : x ≤ d) (hhi : d ≤ x + 2) (hne : d ≠ x + 1) :
    b % 2 = (x + 1) % 2 := by
  rcases hstep with h | h <;> omega

private theorem parity_step_one_from_half {a b d x : ℕ}
    (hstep : (b : ℤ) - a = 1 ∨ (b : ℤ) - a = -1) (hpar : d % 2 = a % 2) (hd : d = x + 1) :
    b % 2 = x % 2 := by
  rcases hstep with h | h <;> omega

private theorem le_maxHeavy_of_step {a b o r1 r2 : ℕ}
    (hstep : (b : ℤ) - a = 1 ∧ a < o ∨ (b : ℤ) - a = -1 ∧ o < a)
    (ha : a ≤ r2) (ho : o ≤ r1) (hr : r2 ≤ r1 + 1) : b ≤ r1 := by
  rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

private theorem eq_add_one_of_sub_int {a b : ℕ} (h : (b : ℤ) - a = 1) : b = a + 1 := by omega
private theorem add_one_eq_of_sub_int {a b : ℕ} (h : (b : ℤ) - a = -1) : b + 1 = a := by omega
private theorem le_of_sub_one_le {a b r1 r2 : ℕ} (h : (b : ℤ) - a = -1) (ha : a ≤ r2)
    (hr : r2 ≤ r1 + 1) : b ≤ r1 := by omega
private theorem eq_add_two_of_range {d x : ℕ} (hlo : x ≤ d) (hhi : d ≤ x + 2)
    (hne1 : d ≠ x + 1) (hne0 : d ≠ x) : d = x + 2 := by omega
private theorem eq_or_add_two_of_range {d x : ℕ} (hlo : x - 1 ≤ d) (hhi : d ≤ x + 2)
    (hno : ¬ (d = x + 1 ∨ d = x - 1)) : d = x ∨ d = x + 2 := by omega

/-- **Theorem (`main.tex:952`)**: every Phase 2 output allocation `A` is globally Nash Social
Welfare optimal among all heavy-respecting allocations! -/
theorem theorem_algorithm_optimal {H : HeavyAlloc I} {B A : BundleAllocation n m} {hn : 0 < n}
    (hA : I.IsPhase2Output H B hn A) :
    I.IsNSWOptimal A := by
  classical
  have ⟨hH, hB, hAcand, hAhalf, _⟩ := hA
  set twoX := I.minDoubledVal B hn
  -- Edge case `twoX = 0`: every heavy-respecting allocation has `NSW = 0`.
  by_cases hzero : twoX = 0
  · exact isNSWOptimal_of_minDoubledVal_eq_zero hH hB hAcand.1 hzero
  have htwoX : 0 < twoX := Nat.pos_of_ne_zero hzero
  by_contra hsubopt
  obtain ⟨O, hO⟩ := I.exists_isClosestOptimal hn A
  have hlm := lemma_less_more hA hO htwoX hsubopt
  have hagreeL := (lemma_agree_on_large hA hO htwoX).2
  have hxo := (lemma_xo hA hO htwoX).2
  have hho := lemma_heavy_only_x_plus_one hA hO htwoX
  -- Existence of `k₁ ∈ A_1` containing a light good (else `A` is optimal by `hho.2`),
  -- and existence of `k₀ ∈ A_0` (else `A` is balanced on `N_s` and hence optimal).
  have hex_k1 : ∃ k₁ ∈ I.smallAgents B hn, I.doubledVal A k₁ = twoX + 2 ∧ 0 < I.ldeg A k₁ := by
    by_contra hno
    push Not at hno
    exact hsubopt (hho.2 fun i hiS hi1 => Nat.eq_zero_of_le_zero (hno i hiS hi1))
  have hex_k0 : ∃ k₀ ∈ I.smallAgents B hn, I.doubledVal A k₀ = twoX := by
    by_contra hno
    push Not at hno
    have hbal : ∀ a ∈ I.smallAgents B hn, ∀ b ∈ I.smallAgents B hn,
        I.doubledVal A a ≤ I.doubledVal A b + 1 := fun a ha b hb => by
      have ⟨ha1, ha2⟩ := hAcand.2.2 a ha
      have ⟨hb1, hb2⟩ := hAcand.2.2 b hb
      have hna := hno a ha; have hnb := hno b hb; omega
    have hsum_small := sum_doubledVal_smallAgents_eq hAcand.1 hO.1.1 hagreeL
    have hprod_le := prod_le_of_balanced_nat (I.smallAgents B hn)
      (I.doubledVal A) (I.doubledVal O) hsum_small hbal
    have hprod_split (X : BundleAllocation n m) :
        I.doubledProd X = (∏ v ∈ I.smallAgents B hn, I.doubledVal X v) *
          (∏ v ∈ I.largeAgents B hn, I.doubledVal X v) := by
      simp only [HalfIntInstance.doubledProd_eq_prod]
      rw [← Finset.prod_union (I.disjoint_smallAgents_largeAgents B hn),
        I.smallAgents_union_largeAgents B hn]
    have hprodL_eq : ∏ v ∈ I.largeAgents B hn, I.doubledVal A v =
        ∏ v ∈ I.largeAgents B hn, I.doubledVal O v :=
      Finset.prod_congr rfl fun v hv => by
        simp only [HalfIntInstance.doubledVal_eq_mul_add, HalfIntInstance.hdeg_eq_card,
          HalfIntInstance.ldeg_eq_card,
          hagreeL v hv]
    have hfull_le : I.doubledProd O ≤ I.doubledProd A := by
      rw [hprod_split O, hprod_split A, ← hprodL_eq]
      exact Nat.mul_le_mul_right _ hprod_le
    exact hsubopt ⟨hAcand.1, fun X hX => le_trans (hO.1.2 X hX)
      ((I.nsw_le_nsw_iff_doubledProd_le hn hO.1.1 hAcand.1).2 hfull_le)⟩
  -- Pick `i ∈ O_{1/2} ∩ (A_0 ∪ A_1)` using `halfCount A < halfCount O`.
  have hex_i : ∃ i ∈ I.smallAgents B hn, I.doubledVal O i = twoX + 1 ∧
      I.doubledVal A i ≠ twoX + 1 := by
    by_contra hno
    push Not at hno
    have hsub : (I.smallAgents B hn).filter (fun i => I.doubledVal O i = twoX + 1) ⊆
        (I.smallAgents B hn).filter (fun i => I.doubledVal A i = twoX + 1) := fun i hi =>
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hi).1,
        hno i (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi).2⟩
    have := Finset.card_le_card hsub
    have hlm' : ((I.smallAgents B hn).filter fun i => I.doubledVal A i = twoX + 1).card <
        ((I.smallAgents B hn).filter fun i => I.doubledVal O i = twoX + 1).card := hlm.1
    omega
  obtain ⟨i, hiS, hiO, hiA_ne⟩ := hex_i
  -- Achievability and capacity bounds for `twoX`, `twoX + 1`, `twoX + 2`.
  have hach0 : I.IsAchievableDoubled twoX := by
    obtain ⟨u, hu⟩ := I.exists_eq_minDoubledVal B hn
    have h1 := I.isAchievableDoubled_of_doubledVal B u
    rwa [hu] at h1
  have hachHalf : I.IsAchievableDoubled (twoX + 1) := by
    have h1 := I.isAchievableDoubled_of_doubledVal O i
    rwa [hiO] at h1
  have hach1 : I.IsAchievableDoubled (twoX + 2) := by
    obtain ⟨k₁, _, hk₁, _⟩ := hex_k1
    have h1 := I.isAchievableDoubled_of_doubledVal A k₁
    rwa [hk₁] at h1
  obtain ⟨hr_half_le, hr1_le, hr0_le_r1⟩ := maxHeavy_basic_bounds (I := I) hach0 hachHalf
  have hodd : I.heavyDoubled % 2 = 1 := I.heavyDoubled_mod_two
  have hpar_dv (X : BundleAllocation n m) (v : Fin n) : I.doubledVal X v % 2 = I.hdeg X v % 2 :=
    I.doubledVal_mod_two X v
  -- Construct a maximal walk `W` starting at `i` in `HA ⊕ HO` with hinges in `optHingeSet`.
  set HA := HeavyAlloc.ofBundle A hAcand.1
  set HO := HeavyAlloc.ofBundle O hO.1.1
  have hpar_hinge : ∀ v ∈ I.optHingeSet B A O hn, HA.hdeg v % 2 = HO.hdeg v % 2 := fun v hv => by
    rw [HeavyAlloc.ofBundle_hdeg, HeavyAlloc.ofBundle_hdeg]
    exact optHingeSet_hdeg_parity htwoX hv
  have hi_not_hinge : i ∉ I.optHingeSet B A O hn := fun hm =>
    hiA_ne (I.mem_optHingeSet.1 hm).2.1
  have hi_hdeg_ne : HA.hdeg i ≠ HO.hdeg i := by
    rw [HeavyAlloc.ofBundle_hdeg, HeavyAlloc.ofBundle_hdeg]
    have h1 := hpar_dv A i; have h2 := hpar_dv O i; have ⟨hlo, hhi⟩ := hAcand.2.2 i hiS
    omega
  obtain ⟨W, hW_start⟩ := exists_symDiff_walk HA HO (I.optHingeSet B A O hn) hpar_hinge
    hi_not_hinge hi_hdeg_ne
  have hWne : 0 < W.steps.length := W.nonempty
  set j := stubAgent (flipGood (W.steps[W.steps.length - 1]'(by omega)))
  have hW_end : stubAgent (flipGood (W.steps[W.steps.length - 1]'(by omega))) = j := rfl
  obtain ⟨HA', HO', hdistA, hdistO, hA_out, hA_in, hO_out, hO_in, hjS, hhinge_bounds,
    hHO'_nonhinge, hHA'_nonhinge⟩ :=
    walk_flip_degree_bounds hA hO htwoX hachHalf W hW_start hiS hiO hiA_ne
  -- Helper: contradicting `IsClosestOptimal A O` from `HO'` + targets `t` on `N_s` with same
  -- multiset / product on `N_s`!
  have hcontra_O (t : Fin n → ℕ)
      (ht_sum : ∑ v ∈ I.smallAgents B hn, t v = ∑ v ∈ I.smallAgents B hn, I.doubledVal O v)
      (ht_feas : ∀ v ∈ I.smallAgents B hn,
        I.heavyDoubled * HO'.hdeg v ≤ t v ∧ (t v - I.heavyDoubled * HO'.hdeg v) % 2 = 0)
      (ht_prod : ∏ v ∈ I.smallAgents B hn, I.doubledVal O v ≤ ∏ v ∈ I.smallAgents B hn, t v) :
      False := by
    obtain ⟨O', hO'hr, hO'out, hO'heavy, _, hO'dv⟩ :=
      recombine_on_subset hO.1.1 HO' hO_out hO_in t ht_sum ht_feas
    have hprod_split (X : BundleAllocation n m) :
        I.doubledProd X = (∏ v ∈ I.smallAgents B hn, I.doubledVal X v) *
          (∏ v ∈ I.largeAgents B hn, I.doubledVal X v) := by
      simp only [HalfIntInstance.doubledProd_eq_prod]
      rw [← Finset.prod_union (I.disjoint_smallAgents_largeAgents B hn),
        I.smallAgents_union_largeAgents B hn]
    have hprodL : ∏ v ∈ I.largeAgents B hn, I.doubledVal O' v =
        ∏ v ∈ I.largeAgents B hn, I.doubledVal O v :=
      Finset.prod_congr rfl fun v hv => by
        have hvNot : v ∉ I.smallAgents B hn :=
          Finset.disjoint_right.1 (I.disjoint_smallAgents_largeAgents B hn) hv
        simp only [HalfIntInstance.doubledVal_eq_mul_add, HalfIntInstance.hdeg_eq_card,
          HalfIntInstance.ldeg_eq_card,
          hO'out v hvNot]
    have hprodS : ∏ v ∈ I.smallAgents B hn, I.doubledVal O' v = ∏ v ∈ I.smallAgents B hn, t v :=
      Finset.prod_congr rfl fun v hv => hO'dv v hv
    have hprod_le : I.doubledProd O ≤ I.doubledProd O' := by
      rw [hprod_split O, hprod_split O', hprodL, hprodS]
      exact Nat.mul_le_mul_right _ ht_prod
    have hO'_opt : I.IsNSWOptimal O' :=
      ⟨hO'hr, fun X hX => le_trans (hO.1.2 X hX)
        ((I.nsw_le_nsw_iff_doubledProd_le hn hO.1.1 hO'hr).2 hprod_le)⟩
    have hHO'_eq : HeavyAlloc.ofBundle O' hO'hr = HO' := HeavyAlloc.ext <| funext fun g =>
      (HeavyAlloc.ofBundle_owner_eq_iff hO'hr g (HO'.owner g)).2 (hO'heavy g)
    have hdist_lt : I.heavyDist A O' < I.heavyDist A O := by
      rw [← HeavyAlloc.ofBundle_dist hAcand.1 hO'hr, ← HeavyAlloc.ofBundle_dist hAcand.1 hO.1.1,
        hHO'_eq]
      have hsym (K₁ K₂ : HeavyAlloc I) : K₁.dist K₂ = K₂.dist K₁ := by
        simp only [HeavyAlloc.dist_eq_card]; congr 1; ext x; simp [ne_comm]
      rw [hsym HA HO', hsym HA HO]
      exact hdistO
    have := hO.2 O' hO'_opt; omega
  -- NOW SPLIT INTO THE THREE EXHAUSTIVE CASES FOR `j`:
  -- Case 1: `j = i` -> augment `HO'` to `O` with IDENTICAL target values `t v = doubledVal O v`!
  by_cases hji : j = i
  · refine hcontra_O (I.doubledVal O) rfl (fun v hvS => ?_) le_rfl
    by_cases hvH : v ∈ I.optHingeSet B A O hn
    · by_cases hEq : HO'.hdeg v = I.hdeg O v
      · rw [hEq]; have : I.doubledVal O v = I.heavyDoubled * I.hdeg O v + 2 * I.ldeg O v := rfl
        omega
      · obtain ⟨hvO, hle, hpar⟩ := (hhinge_bounds v hvH).2.2 hEq
        rw [hvO]; exact feasible_of_le_maxHeavy hachHalf hle hpar
    · rcases eq_or_ne v i with hvi | hvi
      · rw [hvi]
        -- At `v = i = j`: `same_endpoint_gap` + odd `|HA - HO|` gives `|HA - HO| ≥ 3`!
        have hgap := W.same_endpoint_gap (hW_start.trans hji.symm)
        have h1 := hHO'_nonhinge i (hvi ▸ hvH)
        simp only [stubDelta_eq, hW_start, hW_end, hji, ↓reduceIte] at h1
        have hpar_Ai := hpar_dv A i; have hpar_Oi := hpar_dv O i
        have ⟨hAlo, hAhi⟩ := hAcand.2.2 i hiS
        have hAi_le : I.hdeg A i ≤ I.maxHeavy (twoX + 2) := by
          by_cases hA0 : I.doubledVal A i = twoX
          · have := I.hdeg_le_maxHeavy A i; rw [hA0] at this; omega
          · have hA1 : I.doubledVal A i = twoX + 2 := by omega
            have := I.hdeg_le_maxHeavy A i; rwa [hA1] at this
        have hOi_le : I.hdeg O i ≤ I.maxHeavy (twoX + 1) := by
          have := I.hdeg_le_maxHeavy O i; rwa [hiO] at this
        rw [hiO]
        refine feasible_of_le_maxHeavy hachHalf ?_ ?_
        · cases hb0 : (W.steps[0]'W.nonempty).2
          · have hbL : (flipGood (W.steps[W.steps.length - 1]'(by omega))).2 = false :=
              hgap.1.symm.trans hb0
            have hmaj := hgap.2
            simp only [hb0, Bool.false_eq_true, ↓reduceIte, hW_start] at hmaj
            rw [HeavyAlloc.ofBundle_hdeg, HeavyAlloc.ofBundle_hdeg] at hmaj
            simp only [hb0, hbL, Bool.false_eq_true, ↓reduceIte] at h1
            omega
          · have hbL : (flipGood (W.steps[W.steps.length - 1]'(by omega))).2 = true :=
              hgap.1.symm.trans hb0
            simp only [hb0, hbL, ↓reduceIte] at h1
            omega
        · cases hb0 : (W.steps[0]'W.nonempty).2
          · have hbL : (flipGood (W.steps[W.steps.length - 1]'(by omega))).2 = false :=
              hgap.1.symm.trans hb0
            simp only [hb0, hbL, Bool.false_eq_true, ↓reduceIte] at h1; omega
          · have hbL : (flipGood (W.steps[W.steps.length - 1]'(by omega))).2 = true :=
              hgap.1.symm.trans hb0
            simp only [hb0, hbL, ↓reduceIte] at h1; omega
      · have hvj : v ≠ j := by rwa [hji]
        have h1 := hHO'_nonhinge v hvH
        simp only [stubDelta_eq, hW_start, hW_end, hvi.symm, hvj.symm, ↓reduceIte] at h1
        have hEq : HO'.hdeg v = I.hdeg O v := by omega
        rw [hEq]; have : I.doubledVal O v = I.heavyDoubled * I.hdeg O v + 2 * I.ldeg O v := rfl
        omega
  -- Now `i ≠ j`!
  have hij : i ≠ j := Ne.symm hji
  -- Case 2: `j ∈ A_0 ∪ A_1` (i.e. `doubledVal A j ≠ twoX + 1`): augment `HA'` to `A`!
  by_cases hjA_ne : I.doubledVal A j ≠ twoX + 1
  · have hHA'_i_feas : I.heavyDoubled * HA'.hdeg i ≤ twoX + 1 ∧
        (twoX + 1 - I.heavyDoubled * HA'.hdeg i) % 2 = 0 := by
      have h1 := hHA'_nonhinge i hi_not_hinge
      simp only [stubDelta_eq, hW_start, hW_end, hij.symm, ↓reduceIte] at h1
      have hmaj := W.start_majority
      rw [hW_start, HeavyAlloc.ofBundle_hdeg, HeavyAlloc.ofBundle_hdeg] at hmaj
      have hpar_Ai := hpar_dv A i; have ⟨hAlo, hAhi⟩ := hAcand.2.2 i hiS
      have hAi_le : I.hdeg A i ≤ I.maxHeavy (twoX + 2) := by
        by_cases hA0 : I.doubledVal A i = twoX
        · have := I.hdeg_le_maxHeavy A i; rw [hA0] at this; omega
        · have := I.hdeg_le_maxHeavy A i; rw [show I.doubledVal A i = twoX + 2 by omega] at this
          exact this
      have hOi_le : I.hdeg O i ≤ I.maxHeavy (twoX + 1) := by
        have := I.hdeg_le_maxHeavy O i; rwa [hiO] at this
      refine feasible_of_le_maxHeavy hachHalf ?_ ?_
      · refine le_maxHeavy_of_step (a := I.hdeg A i) (o := I.hdeg O i) (r2 := I.maxHeavy (twoX + 2))
          ?_ hAi_le hOi_le hr1_le
        cases hb : (W.steps[0]'W.nonempty).2
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, add_zero] at h1 hmaj
          exact Or.inr ⟨h1, hmaj⟩
        · simp only [hb, ↓reduceIte, add_zero] at h1 hmaj
          exact Or.inl ⟨h1, hmaj⟩
      · refine parity_step_one ?_ hpar_Ai hAlo hAhi hiA_ne
        cases hb : (W.steps[0]'W.nonempty).2
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, add_zero] at h1; exact Or.inr h1
        · simp only [hb, ↓reduceIte, add_zero] at h1; exact Or.inl h1
    have hHA'_j_feas : I.heavyDoubled * HA'.hdeg j ≤ twoX + 1 ∧
        (twoX + 1 - I.heavyDoubled * HA'.hdeg j) % 2 = 0 := by
      have h1 := hHA'_nonhinge j W.end_not_hinge
      simp only [stubDelta_eq, hW_start, hW_end, hij, ↓reduceIte] at h1
      have hmaj : if (flipGood (W.steps[W.steps.length - 1]'(by omega))).2 = true then
            HA.hdeg j < HO.hdeg j else HO.hdeg j < HA.hdeg j := W.end_majority
      rw [HeavyAlloc.ofBundle_hdeg, HeavyAlloc.ofBundle_hdeg] at hmaj
      have hpar_Aj := hpar_dv A j; have hpar_Oj := hpar_dv O j
      have ⟨hAlo, hAhi⟩ := hAcand.2.2 j hjS
      have ⟨hOlo, hOhi⟩ := hxo j hjS
      have hAj_le : I.hdeg A j ≤ I.maxHeavy (twoX + 2) := by
        by_cases hA0 : I.doubledVal A j = twoX
        · have := I.hdeg_le_maxHeavy A j; rw [hA0] at this; omega
        · have := I.hdeg_le_maxHeavy A j; rw [show I.doubledVal A j = twoX + 2 by omega] at this
          exact this
      have hOj_bound : I.hdeg A j < I.hdeg O j → I.hdeg A j + 1 ≤ I.maxHeavy (twoX + 1) := by
        intro hlt
        by_cases hO_half : I.doubledVal O j = twoX + 1 ∨ I.doubledVal O j = twoX - 1
        · have hOj_le : I.hdeg O j ≤ I.maxHeavy (twoX + 1) := by
            refine (I.maxHeavy_spec hachHalf).2.2.2 (I.hdeg O j) ?_ ?_
            · have : I.doubledVal O j = I.heavyDoubled * I.hdeg O j + 2 * I.ldeg O j := rfl
              rcases hO_half with h | h <;> omega
            · have : I.doubledVal O j = I.heavyDoubled * I.hdeg O j + 2 * I.ldeg O j := rfl
              rcases hO_half with h | h <;> omega
          omega
        · have hOj_le : I.hdeg O j ≤ I.maxHeavy (twoX + 2) := by
            by_cases h0 : I.doubledVal O j = twoX
            · have := I.hdeg_le_maxHeavy O j; rw [h0] at this; omega
            · have := I.hdeg_le_maxHeavy O j
              rw [show I.doubledVal O j = twoX + 2 by omega] at this; exact this
          omega
      refine feasible_of_le_maxHeavy hachHalf ?_ ?_
      · cases hb : (flipGood (W.steps[W.steps.length - 1]'(by omega))).2
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, zero_add] at h1 hmaj
          exact le_of_sub_one_le h1 hAj_le hr1_le
        · simp only [hb, ↓reduceIte, zero_add] at h1 hmaj
          rw [eq_add_one_of_sub_int h1]; exact hOj_bound hmaj
      · refine parity_step_one ?_ hpar_Aj hAlo hAhi hjA_ne
        cases hb : (flipGood (W.steps[W.steps.length - 1]'(by omega))).2
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, zero_add] at h1; exact Or.inr h1
        · simp only [hb, ↓reduceIte, zero_add] at h1; exact Or.inl h1
    have hother_feas (v : Fin n) (hvS : v ∈ I.smallAgents B hn) (hvi : v ≠ i) (hvj : v ≠ j) :
        I.heavyDoubled * HA'.hdeg v ≤ I.doubledVal A v ∧
        (I.doubledVal A v - I.heavyDoubled * HA'.hdeg v) % 2 = 0 := by
      by_cases hvH : v ∈ I.optHingeSet B A O hn
      · have ⟨hle, hpar, _⟩ := hhinge_bounds v hvH
        rw [(I.mem_optHingeSet.1 hvH).2.1]
        exact feasible_of_le_maxHeavy hachHalf hle hpar
      · have h1 := hHA'_nonhinge v hvH
        simp only [stubDelta_eq, hW_start, hW_end, hvi.symm, hvj.symm, ↓reduceIte] at h1
        have hEq : HA'.hdeg v = I.hdeg A v := by clear * - h1; omega
        rw [hEq]; exact ⟨by simp only [HalfIntInstance.doubledVal_eq_mul_add]; omega,
          by simp only [HalfIntInstance.doubledVal_eq_mul_add]; omega⟩
    refine contra_case2_A_01 hA HA' hA_out hA_in hij hiS hjS hiA_ne hjA_ne hHA'_i_feas hHA'_j_feas
      hother_feas ?_ ?_
    · obtain ⟨k₁, hk₁S, hk₁A, hk₁_ld⟩ := hex_k1
      refine ⟨k₁, hk₁S, hk₁A, hk₁_ld, fun hik₁ hjk₁ => ?_⟩
      have hk₁_notH : k₁ ∉ I.optHingeSet B A O hn := fun hm => by
        have := (I.mem_optHingeSet.1 hm).2.1; clear * - this hk₁A; omega
      have h1 := hHA'_nonhinge k₁ hk₁_notH
      simp only [stubDelta_eq, hW_start, hW_end, hik₁, hjk₁, ↓reduceIte] at h1; clear * - h1; omega
    · obtain ⟨k₀, hk₀S, hk₀A⟩ := hex_k0
      refine ⟨k₀, hk₀S, hk₀A, fun hik₀ hjk₀ => ?_⟩
      have hk₀_notH : k₀ ∉ I.optHingeSet B A O hn := fun hm => by
        have := (I.mem_optHingeSet.1 hm).2.1; clear * - this hk₀A; omega
      have h1 := hHA'_nonhinge k₀ hk₀_notH
      simp only [stubDelta_eq, hW_start, hW_end, hik₀, hjk₀, ↓reduceIte] at h1; clear * - h1; omega
  -- Case 3: `j ∈ (O_0 ∪ O_1) ∩ A_{1/2}`: augment `HO'` to `O` swapping targets at `i` and `j`.
  have hjA_half : I.doubledVal A j = twoX + 1 := not_ne_iff.1 hjA_ne
  have hjO_01 : I.doubledVal O j = twoX ∨ I.doubledVal O j = twoX + 2 := by
    have ⟨hlo, hhi⟩ := hxo j hjS
    exact eq_or_add_two_of_range hlo hhi fun h =>
      W.end_not_hinge (I.mem_optHingeSet.2 ⟨hjS, hjA_half, h⟩)
  let t : Fin n → ℕ := fun v =>
    if v = i then I.doubledVal O j else if v = j then I.doubledVal O i else I.doubledVal O v
  refine hcontra_O t ?_ (fun v hvS => ?_) ?_
  · have hexp (f : Fin n → ℕ) : ∑ v ∈ I.smallAgents B hn, f v =
        f i + f j + ∑ v ∈ ((I.smallAgents B hn).erase i).erase j, f v := by
      have hj' : j ∈ (I.smallAgents B hn).erase i := Finset.mem_erase.2 ⟨hij.symm, hjS⟩
      rw [← Finset.add_sum_erase _ f hiS, ← Finset.add_sum_erase _ f hj', add_assoc]
    rw [hexp t, hexp (I.doubledVal O)]
    have hrest : ∑ v ∈ ((I.smallAgents B hn).erase i).erase j, t v =
        ∑ v ∈ ((I.smallAgents B hn).erase i).erase j, I.doubledVal O v :=
      Finset.sum_congr rfl fun v hv => by
        simp [t, (Finset.mem_erase.1 (Finset.mem_erase.1 hv).2).1, (Finset.mem_erase.1 hv).1]
    rw [hrest]; simp only [t, hij.symm, ↓reduceIte]; rw [add_comm (I.doubledVal O j)]
  · rcases eq_or_ne v i with hvi | hvi
    · rw [hvi]; simp only [t, ↓reduceIte]
      have h1 := hHO'_nonhinge i hi_not_hinge
      simp only [stubDelta_eq, hW_start, hW_end, hij.symm, ↓reduceIte] at h1
      have hmaj := W.start_majority
      rw [hW_start, HeavyAlloc.ofBundle_hdeg, HeavyAlloc.ofBundle_hdeg] at hmaj
      have hOi_le : I.hdeg O i ≤ I.maxHeavy (twoX + 1) := by
        have := I.hdeg_le_maxHeavy O i; rwa [hiO] at this
      have hAi_le0 : I.hdeg A i ≤ I.maxHeavy twoX := by
        have ⟨hAlo, hAhi⟩ := hAcand.2.2 i hiS
        by_cases hA0 : I.doubledVal A i = twoX
        · have := I.hdeg_le_maxHeavy A i; rwa [hA0] at this
        · have hA1 : I.doubledVal A i = twoX + 2 := eq_add_two_of_range hAlo hAhi hiA_ne hA0
          have hld_pos : 0 < I.ldeg A i := Nat.pos_of_ne_zero fun h0 => by
            have := (hho.1 i hiS hA1 h0).1; clear * - this hiO; omega
          refine (I.maxHeavy_spec hach0).2.2.2 (I.hdeg A i) ?_ ?_
          · have hdv : I.doubledVal A i = I.heavyDoubled * I.hdeg A i + 2 * I.ldeg A i := rfl
            clear * - hdv hA1 hld_pos; omega
          · have hdv : I.doubledVal A i = I.heavyDoubled * I.hdeg A i + 2 * I.ldeg A i := rfl
            clear * - hdv hA1 hld_pos; omega
      have hHO'_i_le0 : HO'.hdeg i ≤ I.maxHeavy twoX := by
        cases hb : (W.steps[0]'W.nonempty).2
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, add_zero, neg_neg] at h1 hmaj
          rw [eq_add_one_of_sub_int h1]; exact Nat.succ_le_of_lt (lt_of_lt_of_le hmaj hAi_le0)
        · simp only [hb, ↓reduceIte, add_zero] at h1 hmaj
          exact le_of_sub_one_le h1 hOi_le (Nat.le_add_of_sub_le hr_half_le)
      have hHO'_i_par : HO'.hdeg i % 2 = twoX % 2 := by
        refine parity_step_one_from_half ?_ (hpar_dv O i) hiO
        cases hb : (W.steps[0]'W.nonempty).2
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, add_zero, neg_neg] at h1; exact Or.inl h1
        · simp only [hb, ↓reduceIte, add_zero] at h1; exact Or.inr h1
      rcases hjO_01 with hj0 | hj1
      · rw [hj0]; exact feasible_of_le_maxHeavy hach0 hHO'_i_le0 hHO'_i_par
      · rw [hj1]
        exact feasible_of_le_maxHeavy hach1 (le_trans hHO'_i_le0 hr0_le_r1)
          (by rw [hHO'_i_par, Nat.add_mod_right])
    · rcases eq_or_ne v j with hvj | hvj
      · rw [hvj]; simp only [t, hij.symm, ↓reduceIte, hiO]
        have h1 := hHO'_nonhinge j W.end_not_hinge
        simp only [stubDelta_eq, hW_start, hW_end, hij, ↓reduceIte] at h1
        have hmaj : if (flipGood (W.steps[W.steps.length - 1]'(by omega))).2 = true then
              HA.hdeg j < HO.hdeg j else HO.hdeg j < HA.hdeg j := W.end_majority
        rw [HeavyAlloc.ofBundle_hdeg, HeavyAlloc.ofBundle_hdeg] at hmaj
        have hAj_le : I.hdeg A j ≤ I.maxHeavy (twoX + 1) := by
          have := I.hdeg_le_maxHeavy A j; rwa [hjA_half] at this
        have hOj_le : I.hdeg O j ≤ I.maxHeavy (twoX + 2) := by
          rcases hjO_01 with h | h
          · have := I.hdeg_le_maxHeavy O j; rw [h] at this; exact le_trans this hr0_le_r1
          · have := I.hdeg_le_maxHeavy O j; rwa [h] at this
        refine feasible_of_le_maxHeavy hachHalf ?_ ?_
        · cases hb : (flipGood (W.steps[W.steps.length - 1]'(by omega))).2
          · simp only [hb, Bool.false_eq_true, ↓reduceIte, zero_add, neg_neg] at h1 hmaj
            rw [eq_add_one_of_sub_int h1]; exact Nat.succ_le_of_lt (lt_of_lt_of_le hmaj hAj_le)
          · simp only [hb, ↓reduceIte, zero_add] at h1 hmaj
            exact le_of_sub_one_le h1 hOj_le hr1_le
        · refine parity_step_one ?_ (hpar_dv O j)
            (by clear * - hjO_01; rcases hjO_01 with h | h <;> omega)
            (by clear * - hjO_01; rcases hjO_01 with h | h <;> omega)
            (by clear * - hjO_01; rcases hjO_01 with h | h <;> omega)
          cases hb : (flipGood (W.steps[W.steps.length - 1]'(by omega))).2
          · simp only [hb, Bool.false_eq_true, ↓reduceIte, zero_add, neg_neg] at h1; exact Or.inl h1
          · simp only [hb, ↓reduceIte, zero_add] at h1; exact Or.inr h1
      · simp only [t, hvi, hvj, ↓reduceIte]
        by_cases hvH : v ∈ I.optHingeSet B A O hn
        · by_cases hEq : HO'.hdeg v = I.hdeg O v
          · rw [hEq]; exact ⟨by simp only [HalfIntInstance.doubledVal_eq_mul_add]; omega,
              by simp only [HalfIntInstance.doubledVal_eq_mul_add]; omega⟩
          · obtain ⟨hvO, hle, hpar⟩ := (hhinge_bounds v hvH).2.2 hEq
            rw [hvO]; exact feasible_of_le_maxHeavy hachHalf hle hpar
        · have h1 := hHO'_nonhinge v hvH
          simp only [stubDelta_eq, hW_start, hW_end, hvi.symm, hvj.symm, ↓reduceIte] at h1
          have hEq : HO'.hdeg v = I.hdeg O v := by clear * - h1; omega
          rw [hEq]; exact ⟨by simp only [HalfIntInstance.doubledVal_eq_mul_add]; omega,
            by simp only [HalfIntInstance.doubledVal_eq_mul_add]; omega⟩
  · have hexp (f : Fin n → ℕ) : ∏ v ∈ I.smallAgents B hn, f v =
        f i * f j * ∏ v ∈ ((I.smallAgents B hn).erase i).erase j, f v := by
      have hj' : j ∈ (I.smallAgents B hn).erase i := Finset.mem_erase.2 ⟨hij.symm, hjS⟩
      rw [← Finset.mul_prod_erase _ f hiS, ← Finset.mul_prod_erase _ f hj', mul_assoc]
    rw [hexp (I.doubledVal O), hexp t]
    have hrest : ∏ v ∈ ((I.smallAgents B hn).erase i).erase j, t v =
        ∏ v ∈ ((I.smallAgents B hn).erase i).erase j, I.doubledVal O v :=
      Finset.prod_congr rfl fun v hv => by
        simp [t, (Finset.mem_erase.1 (Finset.mem_erase.1 hv).2).1, (Finset.mem_erase.1 hv).1]
    rw [hrest]; simp only [t, hij.symm, ↓reduceIte]; rw [mul_comm (I.doubledVal O j)]

/-! ### Walk simplicity (`main.tex:917`) and non-vacuous hinge-cycle elimination -/

/-- The list of agents visited along a `SymDiffWalk` (entry agent of each step plus final exit
agent). -/
def SymDiffWalk.agents {H₁ H₂ : HeavyAlloc I} {HingeSet : Finset (Fin n)}
    (W : SymDiffWalk H₁ H₂ HingeSet) : List (Fin n) :=
  W.steps.map stubAgent ++
    [stubAgent (flipGood (W.steps[W.steps.length - 1]'(by have := W.nonempty; omega)))]

/-- **Lemma (`main.tex:917`)**: for any Phase 2 output `A` and any closest optimal allocation `O`,
every walk `W` in the decomposition of `A^H ⊕ O^H` is a simple path (no agent occurs twice). -/
theorem lemma_walk_is_simple_path {H : HeavyAlloc I} {B A O : BundleAllocation n m} {hn : 0 < n}
    (hA : I.IsPhase2Output H B hn A) (hO : I.IsClosestOptimal A O)
    (W : SymDiffWalk (HeavyAlloc.ofBundle A hA.2.2.1.1) (HeavyAlloc.ofBundle O hO.1.1)
      (I.optHingeSet B A O hn)) :
    W.agents.Nodup := by
  have hAopt : I.IsNSWOptimal A := theorem_algorithm_optimal hA
  have hdist0 : I.heavyDist A O = 0 := by
    have h1 := hO.2 A hAopt
    have h2 : I.heavyDist A A = 0 := by
      rw [← HeavyAlloc.ofBundle_dist hA.2.2.1.1 hA.2.2.1.1]; simp [HeavyAlloc.dist_eq_card]
    omega
  rw [← HeavyAlloc.ofBundle_dist hA.2.2.1.1 hO.1.1, HeavyAlloc.dist_eq_card, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff] at hdist0
  exact absurd (W.steps[0]'W.nonempty).1.2 (hdist0 (Finset.mem_univ _))

/-- **Non-vacuous hinge-cycle elimination (`main.tex:918–919`)**: for ANY two heavy allocations
`H₁, H₂` and ANY `SymDiffWalk H₁ H₂ HingeSet` containing a closed sub-walk `[a..b]`
(`a ≤ b < W.steps.length`) starting and ending at the same agent with OPPOSITE boundary stub types
(the even-hinge / alternating-cycle case of `main.tex:918`), flipping `[a..b]` yields dual heavy
allocations `(H₁', H₂')` strictly closer to each other that preserve EVERY non-hinge agent's heavy
degree identically and change every hinge agent's heavy degree by an even integer bounded by
`|H₁.hdeg v - H₂.hdeg v|`. -/
theorem exists_hinge_cycle_elim {H₁ H₂ : HeavyAlloc I} {HingeSet : Finset (Fin n)}
    (W : SymDiffWalk H₁ H₂ HingeSet) {a b : ℕ} (hab : a ≤ b) (hb : b < W.steps.length)
    (hclosed : stubAgent (W.steps[a]'(by omega)) = stubAgent (flipGood (W.steps[b]'hb)))
    (hopp : (W.steps[a]'(by omega)).2 ≠ (flipGood (W.steps[b]'hb)).2) :
    ∃ H₁' H₂' : HeavyAlloc I,
      H₁'.dist H₂ < H₁.dist H₂ ∧
      H₂'.dist H₁ < H₂.dist H₁ ∧
      (∀ v : Fin n, v ∉ HingeSet → H₁'.hdeg v = H₁.hdeg v ∧ H₂'.hdeg v = H₂.hdeg v) ∧
      (∀ v : Fin n, H₁'.hdeg v % 2 = H₁.hdeg v % 2 ∧ H₂'.hdeg v % 2 = H₂.hdeg v % 2) ∧
      (∀ v : Fin n, min (H₁.hdeg v) (H₂.hdeg v) ≤ H₁'.hdeg v ∧
        H₁'.hdeg v ≤ max (H₁.hdeg v) (H₂.hdeg v)) ∧
      (∀ v : Fin n, min (H₁.hdeg v) (H₂.hdeg v) ≤ H₂'.hdeg v ∧
        H₂'.hdeg v ≤ max (H₁.hdeg v) (H₂.hdeg v)) := by
  classical
  obtain ⟨H₁', H₂', hdeg_form, hsum_deg, hdist1, hdist2, _, _⟩ := W.flipSegment hab hb
  -- Boundary terms cancel identically for EVERY agent `v` because `hclosed` and `hopp`!
  have hbd_zero (v : Fin n) :
      stubDelta v (W.steps[a]'(by omega)) + stubDelta v (flipGood (W.steps[b]'hb)) = 0 := by
    simp only [stubDelta_eq, hclosed]
    cases h1 : (W.steps[a]'(by omega)).2 <;> cases h2 : (flipGood (W.steps[b]'hb)).2 <;>
      simp_all <;> split_ifs <;> omega
  refine ⟨H₁', H₂', hdist1, hdist2, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have h1 := hdeg_form v
    rw [hbd_zero v, zero_add] at h1
    have hsum0 : ∑ r ∈ Finset.Ico a b,
        (if hr : r + 1 < W.steps.length then
          stubDelta v (flipGood (W.steps[r]'(by omega))) + stubDelta v (W.steps[r + 1]'hr)
         else 0) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hlt : r + 1 < W.steps.length := by have := (Finset.mem_Ico.1 hr).2; omega
      rw [dite_eq_left hlt]
      by_cases hsame : (flipGood (W.steps[r]'(by omega))).2 = (W.steps[r + 1]'hlt).2
      · rw [W.hinge_delta_eq v hlt hsame]
        have hne : stubAgent (W.steps[r + 1]'hlt) ≠ v :=
          fun heq => hv (heq ▸ (W.trans_hinge r hlt hsame).1)
        simp [hne]
      · exact W.through_delta_zero v hlt hsame
    rw [hsum0] at h1
    have h2 := hsum_deg v; omega
  · intro v
    have h1 := hdeg_form v
    rw [hbd_zero v, zero_add] at h1
    have heven : ∃ k : ℤ,
        ∑ r ∈ Finset.Ico a b,
          (if hr : r + 1 < W.steps.length then
            stubDelta v (flipGood (W.steps[r]'(by omega))) + stubDelta v (W.steps[r + 1]'hr)
           else 0) = 2 * k := by
      refine ⟨∑ r ∈ Finset.Ico a b,
        if hr : r + 1 < W.steps.length then
          if (flipGood (W.steps[r]'(by omega))).2 = (W.steps[r + 1]'hr).2 then
            if stubAgent (W.steps[r + 1]'hr) = v then
              if (W.steps[r + 1]'hr).2 then 1 else -1
            else 0
          else 0
        else 0, ?_⟩
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hlt : r + 1 < W.steps.length := by have := (Finset.mem_Ico.1 hr).2; omega
      rw [dite_eq_left hlt, dite_eq_left hlt]
      by_cases hsame : (flipGood (W.steps[r]'(by omega))).2 = (W.steps[r + 1]'hlt).2
      · simp only [hsame, ↓reduceIte]; rw [W.hinge_delta_eq v hlt hsame]; split_ifs <;> ring
      · simp only [hsame, ↓reduceIte]; rw [W.through_delta_zero v hlt hsame]; ring
    obtain ⟨k, hk⟩ := heven
    rw [hk] at h1
    have h2 := hsum_deg v; omega
  · intro v
    have h1 := hdeg_form v
    rw [hbd_zero v, zero_add] at h1
    let cA := ((Finset.Ico a b).filter fun r =>
      if hr : r + 1 < W.steps.length then
        stubAgent (W.steps[r + 1]'hr) = v ∧ (flipGood (W.steps[r]'(by omega))).2 = false ∧
        (W.steps[r + 1]'hr).2 = false
      else False).card
    let cO := ((Finset.Ico a b).filter fun r =>
      if hr : r + 1 < W.steps.length then
        stubAgent (W.steps[r + 1]'hr) = v ∧ (flipGood (W.steps[r]'(by omega))).2 = true ∧
        (W.steps[r + 1]'hr).2 = true
      else False).card
    have hsum_eq : ∑ r ∈ Finset.Ico a b,
        (if hr : r + 1 < W.steps.length then
          stubDelta v (flipGood (W.steps[r]'(by omega))) + stubDelta v (W.steps[r + 1]'hr)
         else 0) = 2 * (cO : ℤ) - 2 * (cA : ℤ) := by
      have hcO : (cO : ℤ) = ∑ r ∈ Finset.Ico a b,
          if hr : r + 1 < W.steps.length then
            if stubAgent (W.steps[r + 1]'hr) = v ∧ (flipGood (W.steps[r]'(by omega))).2 = true ∧
              (W.steps[r + 1]'hr).2 = true then (1 : ℤ) else 0
          else 0 := by
        simp only [cO, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun r _ => by by_cases hr : r + 1 < W.steps.length <;> simp [hr]
      have hcA : (cA : ℤ) = ∑ r ∈ Finset.Ico a b,
          if hr : r + 1 < W.steps.length then
            if stubAgent (W.steps[r + 1]'hr) = v ∧ (flipGood (W.steps[r]'(by omega))).2 = false ∧
              (W.steps[r + 1]'hr).2 = false then (1 : ℤ) else 0
          else 0 := by
        simp only [cA, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun r _ => by by_cases hr : r + 1 < W.steps.length <;> simp [hr]
      rw [hcO, hcA, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hlt : r + 1 < W.steps.length := by have := (Finset.mem_Ico.1 hr).2; omega
      rw [dite_eq_left hlt, dite_eq_left hlt, dite_eq_left hlt]
      by_cases hsame : (flipGood (W.steps[r]'(by omega))).2 = (W.steps[r + 1]'hlt).2
      · rw [W.hinge_delta_eq v hlt hsame]
        cases hb' : (W.steps[r + 1]'hlt).2
        · simp only [hsame.trans hb', Bool.false_eq_true, and_false, and_true, ↓reduceIte]
          split_ifs <;> omega
        · simp only [hsame.trans hb', Bool.true_eq_false, and_false, and_true, ↓reduceIte]
          split_ifs <;> omega
      · rw [W.through_delta_zero v hlt hsame]
        have hf1 : ¬ ((flipGood (W.steps[r]'(by omega))).2 = true ∧
            (W.steps[r + 1]'hlt).2 = true) := fun ⟨x, y⟩ => hsame (x.trans y.symm)
        have hf2 : ¬ ((flipGood (W.steps[r]'(by omega))).2 = false ∧
            (W.steps[r + 1]'hlt).2 = false) := fun ⟨x, y⟩ => hsame (x.trans y.symm)
        simp only [hf1, hf2, and_false, ↓reduceIte, mul_zero, sub_self]
    have hsub_range : Finset.Ico a b ⊆ Finset.range (W.steps.length - 1) := fun r hr =>
      Finset.mem_range.2 (by have := (Finset.mem_Ico.1 hr).2; omega)
    have hbl : 2 * cA ≤ H₁.hdeg v - H₂.hdeg v :=
      le_trans
        (Nat.mul_le_mul_left 2 (Finset.card_le_card (Finset.filter_subset_filter _ hsub_range)))
        (W.hinge_bound_left v)
    have hbr : 2 * cO ≤ H₂.hdeg v - H₁.hdeg v :=
      le_trans
        (Nat.mul_le_mul_left 2 (Finset.card_le_card (Finset.filter_subset_filter _ hsub_range)))
        (W.hinge_bound_right v)
    rw [hsum_eq] at h1
    omega
  · intro v
    have h1 := hdeg_form v
    rw [hbd_zero v, zero_add] at h1
    have h2 := hsum_deg v
    -- Reuse the symmetric bound directly from `hsum_deg` + the bound on `H₁'`.
    let cA := ((Finset.Ico a b).filter fun r =>
      if hr : r + 1 < W.steps.length then
        stubAgent (W.steps[r + 1]'hr) = v ∧ (flipGood (W.steps[r]'(by omega))).2 = false ∧
        (W.steps[r + 1]'hr).2 = false
      else False).card
    let cO := ((Finset.Ico a b).filter fun r =>
      if hr : r + 1 < W.steps.length then
        stubAgent (W.steps[r + 1]'hr) = v ∧ (flipGood (W.steps[r]'(by omega))).2 = true ∧
        (W.steps[r + 1]'hr).2 = true
      else False).card
    have hsum_eq : ∑ r ∈ Finset.Ico a b,
        (if hr : r + 1 < W.steps.length then
          stubDelta v (flipGood (W.steps[r]'(by omega))) + stubDelta v (W.steps[r + 1]'hr)
         else 0) = 2 * (cO : ℤ) - 2 * (cA : ℤ) := by
      have hcO : (cO : ℤ) = ∑ r ∈ Finset.Ico a b,
          if hr : r + 1 < W.steps.length then
            if stubAgent (W.steps[r + 1]'hr) = v ∧ (flipGood (W.steps[r]'(by omega))).2 = true ∧
              (W.steps[r + 1]'hr).2 = true then (1 : ℤ) else 0
          else 0 := by
        simp only [cO, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun r _ => by by_cases hr : r + 1 < W.steps.length <;> simp [hr]
      have hcA : (cA : ℤ) = ∑ r ∈ Finset.Ico a b,
          if hr : r + 1 < W.steps.length then
            if stubAgent (W.steps[r + 1]'hr) = v ∧ (flipGood (W.steps[r]'(by omega))).2 = false ∧
              (W.steps[r + 1]'hr).2 = false then (1 : ℤ) else 0
          else 0 := by
        simp only [cA, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun r _ => by by_cases hr : r + 1 < W.steps.length <;> simp [hr]
      rw [hcO, hcA, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hlt : r + 1 < W.steps.length := by have := (Finset.mem_Ico.1 hr).2; omega
      rw [dite_eq_left hlt, dite_eq_left hlt, dite_eq_left hlt]
      by_cases hsame : (flipGood (W.steps[r]'(by omega))).2 = (W.steps[r + 1]'hlt).2
      · rw [W.hinge_delta_eq v hlt hsame]
        cases hb' : (W.steps[r + 1]'hlt).2
        · simp only [hsame.trans hb', Bool.false_eq_true, and_false, and_true, ↓reduceIte]
          split_ifs <;> omega
        · simp only [hsame.trans hb', Bool.true_eq_false, and_false, and_true, ↓reduceIte]
          split_ifs <;> omega
      · rw [W.through_delta_zero v hlt hsame]
        have hf1 : ¬ ((flipGood (W.steps[r]'(by omega))).2 = true ∧
            (W.steps[r + 1]'hlt).2 = true) := fun ⟨x, y⟩ => hsame (x.trans y.symm)
        have hf2 : ¬ ((flipGood (W.steps[r]'(by omega))).2 = false ∧
            (W.steps[r + 1]'hlt).2 = false) := fun ⟨x, y⟩ => hsame (x.trans y.symm)
        simp only [hf1, hf2, and_false, ↓reduceIte, mul_zero, sub_self]
    have hsub_range : Finset.Ico a b ⊆ Finset.range (W.steps.length - 1) := fun r hr =>
      Finset.mem_range.2 (by have := (Finset.mem_Ico.1 hr).2; omega)
    have hbl : 2 * cA ≤ H₁.hdeg v - H₂.hdeg v :=
      le_trans
        (Nat.mul_le_mul_left 2 (Finset.card_le_card (Finset.filter_subset_filter _ hsub_range)))
        (W.hinge_bound_left v)
    have hbr : 2 * cO ≤ H₂.hdeg v - H₁.hdeg v :=
      le_trans
        (Nat.mul_le_mul_left 2 (Finset.card_le_card (Finset.filter_subset_filter _ hsub_range)))
        (W.hinge_bound_right v)
    rw [hsum_eq] at h1
    omega

end OptimalityProof

end

end Papers.arxiv_2411_06924
