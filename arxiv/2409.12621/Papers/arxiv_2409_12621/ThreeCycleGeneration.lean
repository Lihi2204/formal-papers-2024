module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Belk, Collin Bleak, Martyn Quick,
   Rachel Skipper, "The Maximality of $T$ in Thompson's group $V$", arXiv:2409.12621,
   https://arxiv.org/abs/2409.12621, DOI: https://doi.org/10.1007/s00013-025-02136-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Thompson.Swaps
public import Papers.arxiv_2409_12621.InterleavedSwaps

/-!
# Generation of Thompson's Group $V$ by $T$ and Any Small-Support $3$-Cycle

This module formalizes Lemma 3.6 (`\label{lem:VFromThreeAndT}`, lines 158–192) of J. Belk,
C. Bleak, M. Quick, and R. Skipper, *The maximality of $T$ in Thompson's group $V$*
(`arXiv:2409.12621`, *Archiv der Mathematik*, 2025, `TMaxInV.tex`):

1. **Interleaved reduction for small-support $3$-cycles**: any small-support cone $3$-cycle
   $(\alpha_1\;\alpha_2\;\alpha_3)$ in $V$ can be conjugated within $\langle (\alpha_1\;\alpha_2\;
   \alpha_3), T \rangle$ to an interleaved cone $3$-cycle, so that either it or its inverse is
   conjugate via $T$ to $(00\;100\;1100)$ (`exists_thompsonT_conj_or_inv_to_00_100_1100`).
2. **Commutator-product identity and swap assembly**: inside $\langle (00\;100\;1100), T \rangle$,
   multiplying $(00\;100\;1100)$ with its $T$-conjugate $(00\;100\;1110)$ yields the interleaved
   double transposition $(00\;1100)(100\;1110)$ (`coneThreeCycle_00_100_1100_mul_1110`), whose
   $T$-conjugates $(000\;1000)(010\;1010)$ and $(001\;1001)(011\;1011)$ multiply to the
   small-support swap $(0\;10)$.
3. **Generation of $V$ by $T$ and any small-support $3$-cycle**:
   `closure_coneThreeCycle_thompsonT_eq_top` and `eq_top_of_thompsonT_le_of_coneThreeCycle_mem`,
   together with the sharpness witness `closure_coneThreeCycle_0_10_11_thompsonT_ne_top` showing
   that the full-support $3$-cycle $(0\;10\;11) \in T$ does not generate $V$ with $T$.

## Main declarations

- `Papers.arxiv_2409_12621.exists_thompsonT_conj_or_inv_to_00_100_1100`,
- `Papers.arxiv_2409_12621.coneThreeCycle_00_100_1100_mul_1110`,
- `Papers.arxiv_2409_12621.closure_coneThreeCycle_thompsonT_eq_top`,
- `Papers.arxiv_2409_12621.eq_top_of_thompsonT_le_of_coneThreeCycle_mem`,
- `Papers.arxiv_2409_12621.not_hasSmallSupport_coneThreeCycle_0_10_11`,
- `Papers.arxiv_2409_12621.closure_coneThreeCycle_0_10_11_thompsonT_eq`,
- `Papers.arxiv_2409_12621.closure_coneThreeCycle_0_10_11_thompsonT_ne_top`.

## Source correspondence

- Source file: `TMaxInV.tex` (`arXiv:2409.12621`)
  - Section 3, lines 158–192:
    `Papers.arxiv_2409_12621.exists_thompsonT_conj_or_inv_to_00_100_1100`,
    `Papers.arxiv_2409_12621.coneThreeCycle_00_100_1100_mul_1110`,
    `Papers.arxiv_2409_12621.closure_coneThreeCycle_thompsonT_eq_top`,
    `Papers.arxiv_2409_12621.eq_top_of_thompsonT_le_of_coneThreeCycle_mem`.

## Formalization Notes

None.
-/

public section

open Set Function ThompsonGroupV PiNat BinaryTree
open scoped BinaryTree Finset

namespace Papers.arxiv_2409_12621

/-! ### 1. Interleaved reduction for small-support $3$-cycles -/

private def threeCyclePerm {N : ℕ} (q₁ q₂ q₃ : Fin N) : Equiv.Perm (Fin N) :=
  Equiv.swap q₁ q₃ * Equiv.swap q₁ q₂

private lemma threeCyclePerm_apply_one {N : ℕ} {q₁ q₂ q₃ : Fin N}
    (h₁₂ : q₁ ≠ q₂) (h₂₃ : q₂ ≠ q₃) :
    threeCyclePerm q₁ q₂ q₃ q₁ = q₂ := by
  change Equiv.swap q₁ q₃ (Equiv.swap q₁ q₂ q₁) = q₂
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h₁₂.symm h₂₃]

private lemma threeCyclePerm_apply_two {N : ℕ} {q₁ q₂ q₃ : Fin N} :
    threeCyclePerm q₁ q₂ q₃ q₂ = q₃ := by
  change Equiv.swap q₁ q₃ (Equiv.swap q₁ q₂ q₂) = q₃
  rw [Equiv.swap_apply_right, Equiv.swap_apply_left]

private lemma threeCyclePerm_apply_three {N : ℕ} {q₁ q₂ q₃ : Fin N}
    (h₁₃ : q₁ ≠ q₃) (h₂₃ : q₂ ≠ q₃) :
    threeCyclePerm q₁ q₂ q₃ q₃ = q₁ := by
  change Equiv.swap q₁ q₃ (Equiv.swap q₁ q₂ q₃) = q₁
  rw [Equiv.swap_apply_of_ne_of_ne h₁₃.symm h₂₃.symm, Equiv.swap_apply_right]

private lemma threeCyclePerm_apply_of_ne {N : ℕ} {q₁ q₂ q₃ x : Fin N}
    (hx₁ : x ≠ q₁) (hx₂ : x ≠ q₂) (hx₃ : x ≠ q₃) :
    threeCyclePerm q₁ q₂ q₃ x = x := by
  change Equiv.swap q₁ q₃ (Equiv.swap q₁ q₂ x) = x
  rw [Equiv.swap_apply_of_ne_of_ne hx₁ hx₂, Equiv.swap_apply_of_ne_of_ne hx₁ hx₃]

private lemma threeCyclePerm_inv {N : ℕ} (q₁ q₂ q₃ : Fin N) :
    (threeCyclePerm q₁ q₂ q₃)⁻¹ = threeCyclePerm q₁ q₃ q₂ := by
  dsimp [threeCyclePerm]; rw [mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv]

private lemma threeCyclePerm_rotate {N : ℕ} {q₁ q₂ q₃ : Fin N}
    (h₁₂ : q₁ ≠ q₂) (h₁₃ : q₁ ≠ q₃) (h₂₃ : q₂ ≠ q₃) :
    threeCyclePerm q₁ q₂ q₃ = threeCyclePerm q₂ q₃ q₁ := by
  ext x
  rcases eq_or_ne x q₁ with rfl | hx₁
  · rw [threeCyclePerm_apply_one h₁₂ h₂₃, threeCyclePerm_apply_three h₁₂.symm h₁₃.symm]
  · rcases eq_or_ne x q₂ with rfl | hx₂
    · rw [threeCyclePerm_apply_two, threeCyclePerm_apply_one h₂₃ h₁₃.symm]
    · rcases eq_or_ne x q₃ with rfl | hx₃
      · rw [threeCyclePerm_apply_three h₁₃ h₂₃, threeCyclePerm_apply_two]
      · rw [threeCyclePerm_apply_of_ne hx₁ hx₂ hx₃, threeCyclePerm_apply_of_ne hx₂ hx₃ hx₁]

private lemma conj_threeCyclePerm {N : ℕ} (ρ : Equiv.Perm (Fin N)) (q₁ q₂ q₃ : Fin N) :
    ρ * threeCyclePerm q₁ q₂ q₃ * ρ⁻¹ = threeCyclePerm (ρ q₁) (ρ q₂) (ρ q₃) := by
  ext x
  have hswap (u v y : Fin N) : ρ (Equiv.swap u v (ρ.symm y)) = Equiv.swap (ρ u) (ρ v) y := by
    rw [Equiv.swap_apply_def]
    split_ifs with h₁ h₂
    · have hy : y = ρ u := (Equiv.symm_apply_eq ρ).mp h₁
      rw [hy, Equiv.swap_apply_left]
    · have hy : y = ρ v := (Equiv.symm_apply_eq ρ).mp h₂
      rw [hy, Equiv.swap_apply_right]
    · have hnu : y ≠ ρ u := fun h ↦ h₁ ((Equiv.symm_apply_eq ρ).mpr h)
      have hnv : y ≠ ρ v := fun h ↦ h₂ ((Equiv.symm_apply_eq ρ).mpr h)
      rw [Equiv.swap_apply_of_ne_of_ne hnu hnv, Equiv.apply_symm_apply]
  simp only [threeCyclePerm, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.inv_def]
  rw [← Equiv.symm_apply_apply ρ (Equiv.swap q₁ q₂ (ρ.symm x)), hswap q₁ q₂, hswap q₁ q₃]

private def rotPerm {N : ℕ} (hN : 0 < N) (s : ℕ) : Equiv.Perm (Fin N) where
  toFun i := ⟨(i.1 + s) % N, Nat.mod_lt _ hN⟩
  invFun j := ⟨(j.1 + (N - s % N)) % N, Nat.mod_lt _ hN⟩
  left_inv i := Fin.ext <| by
    have hsum : s + (N - s % N) = N + N * (s / N) := by
      have := Nat.div_add_mod s N; have := Nat.mod_lt s hN; omega
    dsimp only; rw [Nat.mod_add_mod, Nat.add_assoc, hsum, ← Nat.add_assoc,
      Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  right_inv j := Fin.ext <| by
    have hsum : N - s % N + s = N + N * (s / N) := by
      have := Nat.div_add_mod s N; have := Nat.mod_lt s hN; omega
    dsimp only; rw [Nat.mod_add_mod, Nat.add_assoc, hsum, ← Nat.add_assoc,
      Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]

private lemma treePerm_rotPerm_mem_thompsonT (D : BinaryTree Unit) (s : ℕ) :
    treePerm D (rotPerm D.numLeaves_pos s) ∈ thompsonT := by
  rw [treePerm_def, mkTreePair_mem_thompsonT_iff, isCyclicEquiv_iff]
  exact ⟨s, fun _ ↦ rfl⟩

private lemma add_mod_ne_self_of_lt {a d N : ℕ} (ha : a < N) (hd1 : 0 < d) (hd2 : d < N) :
    (a + d) % N ≠ a := by
  intro h
  rcases lt_or_ge (a + d) N with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · have hsub : a + d - N < N := by omega
    have heq : a + d = (a + d - N) + N := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hsub] at h; omega

private lemma add_mod_ne_add_mod_of_lt {a d₁ d₂ N : ℕ} (h1 : d₁ < d₂) (h2 : d₂ < N) :
    (a + d₁) % N ≠ (a + d₂) % N := by
  intro h
  have h1' : ((a + d₁) % N + (d₂ - d₁)) % N = (a + d₂) % N := by
    rw [Nat.mod_add_mod, show a + d₁ + (d₂ - d₁) = a + d₂ by omega]
  rw [h] at h1'
  exact add_mod_ne_self_of_lt (Nat.mod_lt _ (by omega)) (by omega) (by omega) h1'

private lemma isInterleavedRepOn_threeCyclePerm_of_nonadj {D : BinaryTree Unit}
    {q₁ q₂ q₃ : Fin D.numLeaves} (h₁₂ : q₁ ≠ q₂) (h₁₃ : q₁ ≠ q₃) (h₂₃ : q₂ ≠ q₃)
    (hn12 : (q₁.1 + 1) % D.numLeaves ≠ q₂.1) (hn13 : (q₁.1 + 1) % D.numLeaves ≠ q₃.1)
    (hn21 : (q₂.1 + 1) % D.numLeaves ≠ q₁.1) (hn23 : (q₂.1 + 1) % D.numLeaves ≠ q₃.1)
    (hn31 : (q₃.1 + 1) % D.numLeaves ≠ q₁.1) (hn32 : (q₃.1 + 1) % D.numLeaves ≠ q₂.1) :
    IsInterleavedRepOn D (threeCyclePerm q₁ q₂ q₃) := by
  rw [isInterleavedRepOn_iff_succ_fixed]
  have hself : ∀ x : Fin D.numLeaves, (x.1 + 1) % D.numLeaves ≠ x.1 := fun x hx ↦ by
    have hN : 2 ≤ D.numLeaves := by
      have := q₁.2; have := q₂.2; have := Fin.val_ne_iff.mpr h₁₂; omega
    exact add_mod_ne_self_of_lt x.2 Nat.one_pos (by omega) hx
  intro m hm
  have hm_cases : m = q₁ ∨ m = q₂ ∨ m = q₃ := by
    by_contra hnot; push Not at hnot
    exact hm (threeCyclePerm_apply_of_ne hnot.1 hnot.2.1 hnot.2.2)
  rcases hm_cases with rfl | rfl | rfl
  · exact threeCyclePerm_apply_of_ne (fun h ↦ hself m (congrArg Fin.val h))
      (fun h ↦ hn12 (congrArg Fin.val h)) (fun h ↦ hn13 (congrArg Fin.val h))
  · exact threeCyclePerm_apply_of_ne (fun h ↦ hn21 (congrArg Fin.val h))
      (fun h ↦ hself m (congrArg Fin.val h)) (fun h ↦ hn23 (congrArg Fin.val h))
  · exact threeCyclePerm_apply_of_ne (fun h ↦ hn31 (congrArg Fin.val h))
      (fun h ↦ hn32 (congrArg Fin.val h)) (fun h ↦ hself m (congrArg Fin.val h))

private lemma exists_interleaved_of_consec {D : BinaryTree Unit}
    (h6 : 6 ≤ D.numLeaves) {H : Subgroup ThompsonGroupV} (hT : thompsonT ≤ H)
    (a : Fin D.numLeaves) :
    let step : ℕ → Fin D.numLeaves :=
      fun d ↦ ⟨(a.1 + d) % D.numLeaves, Nat.mod_lt _ D.numLeaves_pos⟩
    treePerm D (threeCyclePerm (step 0) (step 1) (step 2)) ∈ H →
    ∃ (r₁ r₂ r₃ : Fin D.numLeaves),
      r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧
      treePerm D (threeCyclePerm r₁ r₂ r₃) ∈ H ∧
      IsInterleavedRepOn D (threeCyclePerm r₁ r₂ r₃) := by
  intro step hc₀
  let N := D.numLeaves
  have hstep_ne_of_lt : ∀ {d₁ d₂ : ℕ}, d₁ < d₂ → d₂ < 6 → step d₁ ≠ step d₂ := fun h1 h2 heq ↦
    add_mod_ne_add_mod_of_lt h1 (by omega) (congrArg Fin.val heq)
  have hstep_ne : ∀ {d₁ d₂ : ℕ}, d₁ < 6 → d₂ < 6 → d₁ ≠ d₂ → step d₁ ≠ step d₂ := by
    intro d₁ d₂ h1 h2 hne
    rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
    · exact hstep_ne_of_lt hlt h2
    · exact absurd rfl hne
    · exact (hstep_ne_of_lt hgt h1).symm
  have hstep_succ (d : ℕ) : ((step d).1 + 1) % N = (step (d + 1)).1 := by
    dsimp [step]; rw [Nat.mod_add_mod, Nat.add_assoc]
  have hnonadj (d₁ d₂ : ℕ) (h1 : d₁ < 5) (h2 : d₂ < 6) (hsucc : d₁ + 1 ≠ d₂) :
      ((step d₁).1 + 1) % N ≠ (step d₂).1 := by
    rw [hstep_succ]; exact fun h ↦ hstep_ne (by omega) h2 hsucc (Fin.ext h)
  have hrot_step (s d : ℕ) : rotPerm D.numLeaves_pos s (step d) = step (d + s) := Fin.ext <| by
    dsimp [rotPerm, step]; rw [Nat.mod_add_mod, Nat.add_assoc]
  have hconj_rot (s d₁ d₂ d₃ : ℕ)
      (hmem : treePerm D (threeCyclePerm (step d₁) (step d₂) (step d₃)) ∈ H) :
      treePerm D (threeCyclePerm (step (d₁ + s)) (step (d₂ + s)) (step (d₃ + s))) ∈ H := by
    let t := treePerm D (rotPerm D.numLeaves_pos s)
    have ht_mem : t ∈ H := hT (treePerm_rotPerm_mem_thompsonT D s)
    have heq : t * treePerm D (threeCyclePerm (step d₁) (step d₂) (step d₃)) * t⁻¹ =
        treePerm D (threeCyclePerm (step (d₁ + s)) (step (d₂ + s)) (step (d₃ + s))) := by
      rw [← map_inv, ← map_mul, ← map_mul, conj_threeCyclePerm, hrot_step, hrot_step, hrot_step]
    rw [← heq]; exact H.mul_mem (H.mul_mem ht_mem hmem) (H.inv_mem ht_mem)
  -- (0 1 2) -> (2 3 4) -> (0 1 3) -> (0 2 3) -> (0 2 4)
  have hc₁ : treePerm D (threeCyclePerm (step 2) (step 3) (step 4)) ∈ H := by
    simpa using hconj_rot 2 0 1 2 hc₀
  have hc₂ : treePerm D (threeCyclePerm (step 0) (step 1) (step 3)) ∈ H := by
    have heq : treePerm D (threeCyclePerm (step 0) (step 1) (step 3)) =
        treePerm D (threeCyclePerm (step 2) (step 3) (step 4)) *
          treePerm D (threeCyclePerm (step 0) (step 1) (step 2)) *
          (treePerm D (threeCyclePerm (step 2) (step 3) (step 4)))⁻¹ := by
      rw [← map_inv, ← map_mul, ← map_mul, conj_threeCyclePerm,
        threeCyclePerm_apply_of_ne (hstep_ne (by omega) (by omega) (by omega))
          (hstep_ne (by omega) (by omega) (by omega)) (hstep_ne (by omega) (by omega) (by omega)),
        threeCyclePerm_apply_of_ne (hstep_ne (by omega) (by omega) (by omega))
          (hstep_ne (by omega) (by omega) (by omega)) (hstep_ne (by omega) (by omega) (by omega)),
        threeCyclePerm_apply_one (hstep_ne (by omega) (by omega) (by omega))
          (hstep_ne (by omega) (by omega) (by omega))]
    rw [heq]; exact H.mul_mem (H.mul_mem hc₁ hc₀) (H.inv_mem hc₁)
  have hc₃ : treePerm D (threeCyclePerm (step 1) (step 2) (step 4)) ∈ H := by
    simpa using hconj_rot 1 0 1 3 hc₂
  have hc₄ : treePerm D (threeCyclePerm (step 0) (step 2) (step 3)) ∈ H := by
    have heq : treePerm D (threeCyclePerm (step 0) (step 2) (step 3)) =
        treePerm D (threeCyclePerm (step 1) (step 2) (step 4)) *
          treePerm D (threeCyclePerm (step 0) (step 1) (step 3)) *
          (treePerm D (threeCyclePerm (step 1) (step 2) (step 4)))⁻¹ := by
      rw [← map_inv, ← map_mul, ← map_mul, conj_threeCyclePerm,
        threeCyclePerm_apply_of_ne (hstep_ne (by omega) (by omega) (by omega))
          (hstep_ne (by omega) (by omega) (by omega)) (hstep_ne (by omega) (by omega) (by omega)),
        threeCyclePerm_apply_one (hstep_ne (by omega) (by omega) (by omega))
          (hstep_ne (by omega) (by omega) (by omega)),
        threeCyclePerm_apply_of_ne (hstep_ne (by omega) (by omega) (by omega))
          (hstep_ne (by omega) (by omega) (by omega)) (hstep_ne (by omega) (by omega) (by omega))]
    rw [heq]; exact H.mul_mem (H.mul_mem hc₃ hc₂) (H.inv_mem hc₃)
  have hc₅ : treePerm D (threeCyclePerm (step 1) (step 3) (step 4)) ∈ H := by
    simpa using hconj_rot 1 0 2 3 hc₄
  have hc₆ : treePerm D (threeCyclePerm (step 0) (step 2) (step 4)) ∈ H := by
    have heq : treePerm D (threeCyclePerm (step 0) (step 2) (step 4)) =
        treePerm D (threeCyclePerm (step 1) (step 3) (step 4)) *
          treePerm D (threeCyclePerm (step 0) (step 2) (step 3)) *
          (treePerm D (threeCyclePerm (step 1) (step 3) (step 4)))⁻¹ := by
      rw [← map_inv, ← map_mul, ← map_mul, conj_threeCyclePerm,
        threeCyclePerm_apply_of_ne (hstep_ne (by omega) (by omega) (by omega))
          (hstep_ne (by omega) (by omega) (by omega)) (hstep_ne (by omega) (by omega) (by omega)),
        threeCyclePerm_apply_of_ne (hstep_ne (by omega) (by omega) (by omega))
          (hstep_ne (by omega) (by omega) (by omega)) (hstep_ne (by omega) (by omega) (by omega)),
        threeCyclePerm_apply_two]
    rw [heq]; exact H.mul_mem (H.mul_mem hc₅ hc₄) (H.inv_mem hc₅)
  exact ⟨step 0, step 2, step 4,
    hstep_ne (by omega) (by omega) (by omega),
    hstep_ne (by omega) (by omega) (by omega),
    hstep_ne (by omega) (by omega) (by omega), hc₆,
    isInterleavedRepOn_threeCyclePerm_of_nonadj
      (hstep_ne (by omega) (by omega) (by omega))
      (hstep_ne (by omega) (by omega) (by omega))
      (hstep_ne (by omega) (by omega) (by omega))
      (hnonadj 0 2 (by omega) (by omega) (by omega))
      (hnonadj 0 4 (by omega) (by omega) (by omega))
      (hnonadj 2 0 (by omega) (by omega) (by omega))
      (hnonadj 2 4 (by omega) (by omega) (by omega))
      (hnonadj 4 0 (by omega) (by omega) (by omega))
      (hnonadj 4 2 (by omega) (by omega) (by omega))⟩

private lemma exists_interleaved_threeCyclePerm_of_adj {D : BinaryTree Unit}
    (h6 : 6 ≤ D.numLeaves) {q₁ q₂ q₃ : Fin D.numLeaves}
    (h₁₂ : q₁ ≠ q₂) (h₁₃ : q₁ ≠ q₃) (h₂₃ : q₂ ≠ q₃)
    (hadj : (q₁.1 + 1) % D.numLeaves = q₂.1) :
    ∃ (r₁ r₂ r₃ : Fin D.numLeaves),
      r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧
      treePerm D (threeCyclePerm r₁ r₂ r₃) ∈
        Subgroup.closure (insert (treePerm D (threeCyclePerm q₁ q₂ q₃))
          (thompsonT : Set ThompsonGroupV)) ∧
      IsInterleavedRepOn D (threeCyclePerm r₁ r₂ r₃) := by
  let c₀ := treePerm D (threeCyclePerm q₁ q₂ q₃)
  let H := Subgroup.closure (insert c₀ (thompsonT : Set ThompsonGroupV))
  have hc₀ : c₀ ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  have hT : thompsonT ≤ H := fun _ ht ↦ Subgroup.subset_closure (Set.mem_insert_of_mem _ ht)
  let N := D.numLeaves
  let step : ℕ → Fin N := fun d ↦ ⟨(q₁.1 + d) % N, Nat.mod_lt _ D.numLeaves_pos⟩
  have hstep_ne : ∀ {d₁ d₂ : ℕ}, d₁ < 6 → d₂ < 6 → d₁ ≠ d₂ → step d₁ ≠ step d₂ := by
    intro d₁ d₂ h1 h2 hne
    rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
    · exact fun heq ↦ add_mod_ne_add_mod_of_lt hlt (by omega) (congrArg Fin.val heq)
    · exact absurd rfl hne
    · exact fun heq ↦ add_mod_ne_add_mod_of_lt hgt (by omega) (congrArg Fin.val heq).symm
  have hq₁ : q₁ = step 0 := Fin.ext (by dsimp [step]; exact (Nat.mod_eq_of_lt q₁.2).symm)
  have hq₂ : q₂ = step 1 := Fin.ext hadj.symm
  have hrot_step (s d : ℕ) : rotPerm D.numLeaves_pos s (step d) = step (d + s) := Fin.ext <| by
    dsimp [rotPerm, step]; rw [Nat.mod_add_mod, Nat.add_assoc]
  have hstep_succ (d : ℕ) : ((step d).1 + 1) % N = (step (d + 1)).1 := by
    dsimp [step]; rw [Nat.mod_add_mod, Nat.add_assoc]
  have hconj_rot (s : ℕ) (a b c : Fin N) (hmem : treePerm D (threeCyclePerm a b c) ∈ H) :
      treePerm D (threeCyclePerm (rotPerm D.numLeaves_pos s a)
        (rotPerm D.numLeaves_pos s b) (rotPerm D.numLeaves_pos s c)) ∈ H := by
    let t := treePerm D (rotPerm D.numLeaves_pos s)
    have ht_mem : t ∈ H := hT (treePerm_rotPerm_mem_thompsonT D s)
    have heq : t * treePerm D (threeCyclePerm a b c) * t⁻¹ =
        treePerm D (threeCyclePerm (rotPerm D.numLeaves_pos s a)
          (rotPerm D.numLeaves_pos s b) (rotPerm D.numLeaves_pos s c)) := by
      rw [← map_inv, ← map_mul, ← map_mul, conj_threeCyclePerm]
    rw [← heq]; exact H.mul_mem (H.mul_mem ht_mem hmem) (H.inv_mem ht_mem)
  by_cases hq₃_2 : q₃ = step 2
  · refine exists_interleaved_of_consec h6 hT q₁ ?_
    change treePerm D (threeCyclePerm (step 0) (step 1) (step 2)) ∈ H
    rwa [← hq₁, ← hq₂, ← hq₃_2]
  · by_cases hq₃_last : ((q₃.1 + 1) % N) = q₁.1
    · refine exists_interleaved_of_consec h6 hT q₃ ?_
      have h1 : (⟨(q₃.1 + 1) % N, Nat.mod_lt _ D.numLeaves_pos⟩ : Fin N) = q₁ := Fin.ext hq₃_last
      have h2 : (⟨(q₃.1 + 2) % N, Nat.mod_lt _ D.numLeaves_pos⟩ : Fin N) = q₂ := Fin.ext <| by
        dsimp; rw [show q₃.1 + 2 = (q₃.1 + 1) + 1 by omega, ← Nat.mod_add_mod, hq₃_last, hadj]
      change treePerm D (threeCyclePerm
        ⟨(q₃.1 + 0) % N, _⟩ ⟨(q₃.1 + 1) % N, _⟩ ⟨(q₃.1 + 2) % N, _⟩) ∈ H
      have h0 : (⟨(q₃.1 + 0) % N, Nat.mod_lt _ D.numLeaves_pos⟩ : Fin N) = q₃ :=
        Fin.ext (by dsimp; exact Nat.mod_eq_of_lt q₃.2)
      rw [h0, h1, h2, ← threeCyclePerm_rotate h₂₃ h₁₂.symm h₁₃.symm,
        ← threeCyclePerm_rotate h₁₂ h₁₃ h₂₃]; exact hc₀
    · let q₃' := rotPerm D.numLeaves_pos 1 q₃
      have h01 := hstep_ne (by omega) (by omega) (show 0 ≠ 1 by omega)
      have h02 := hstep_ne (by omega) (by omega) (show 0 ≠ 2 by omega)
      have h12 := hstep_ne (by omega) (by omega) (show 1 ≠ 2 by omega)
      have h03 := hstep_ne (by omega) (by omega) (show 0 ≠ 3 by omega)
      have h23 := hstep_ne (by omega) (by omega) (show 2 ≠ 3 by omega)
      have hq₃_0 : q₃ ≠ step 0 := hq₁ ▸ h₁₃.symm
      have hq₃_1 : q₃ ≠ step 1 := hq₂ ▸ h₂₃.symm
      have hq₃'_0 : q₃' ≠ step 0 := fun h ↦
        hq₃_last ((congrArg Fin.val h).trans (congrArg Fin.val hq₁).symm)
      have hq₃'_1 : q₃' ≠ step 1 := fun h ↦ hq₃_0 ((rotPerm D.numLeaves_pos 1).injective
        (h.trans (hrot_step 1 0).symm))
      have hq₃'_2 : q₃' ≠ step 2 := by
        intro h
        have hinj : rotPerm D.numLeaves_pos 1 q₃ = rotPerm D.numLeaves_pos 1 (step 1) :=
          h.trans (hrot_step 1 1).symm
        exact hq₃_1 ((rotPerm D.numLeaves_pos 1).injective hinj)
      have hq₃'_q₃ : q₃' ≠ q₃ := fun h ↦
        add_mod_ne_self_of_lt q₃.2 Nat.one_pos (by omega) (congrArg Fin.val h)
      have hc₀' : treePerm D (threeCyclePerm (step 0) (step 1) q₃) ∈ H := by rwa [← hq₁, ← hq₂]
      have hc₁ : treePerm D (threeCyclePerm (step 1) (step 2) q₃') ∈ H := by
        have h := hconj_rot 1 (step 0) (step 1) q₃ hc₀'
        rwa [hrot_step 1 0, hrot_step 1 1] at h
      have hc₂ : treePerm D (threeCyclePerm (step 0) (step 2) q₃) ∈ H := by
        have heq : treePerm D (threeCyclePerm (step 0) (step 2) q₃) =
            treePerm D (threeCyclePerm (step 1) (step 2) q₃') *
              treePerm D (threeCyclePerm (step 0) (step 1) q₃) *
              (treePerm D (threeCyclePerm (step 1) (step 2) q₃'))⁻¹ := by
          rw [← map_inv, ← map_mul, ← map_mul, conj_threeCyclePerm,
            threeCyclePerm_apply_of_ne h01 h02 hq₃'_0.symm,
            threeCyclePerm_apply_one h12 hq₃'_2.symm,
            threeCyclePerm_apply_of_ne (x := q₃) hq₃_1 (fun h ↦ hq₃_2 h) hq₃'_q₃.symm]
        rw [heq]; exact H.mul_mem (H.mul_mem hc₁ hc₀') (H.inv_mem hc₁)
      by_cases hq₃_3 : q₃ = step 3
      · have hc₂' : treePerm D (threeCyclePerm (step 0) (step 2) (step 3)) ∈ H := by rwa [← hq₃_3]
        have hc₃ : treePerm D (threeCyclePerm (step 1) (step 3) (step 4)) ∈ H := by
          simpa [hrot_step] using hconj_rot 1 (step 0) (step 2) (step 3) hc₂'
        have h04 := hstep_ne (by omega) (by omega) (show 0 ≠ 4 by omega)
        have h13 := hstep_ne (by omega) (by omega) (show 1 ≠ 3 by omega)
        have h14 := hstep_ne (by omega) (by omega) (show 1 ≠ 4 by omega)
        have h23 := hstep_ne (by omega) (by omega) (show 2 ≠ 3 by omega)
        have h24 := hstep_ne (by omega) (by omega) (show 2 ≠ 4 by omega)
        have h34 := hstep_ne (by omega) (by omega) (show 3 ≠ 4 by omega)
        have hc₄ : treePerm D (threeCyclePerm (step 0) (step 2) (step 4)) ∈ H := by
          have heq : treePerm D (threeCyclePerm (step 0) (step 2) (step 4)) =
              treePerm D (threeCyclePerm (step 1) (step 3) (step 4)) *
                treePerm D (threeCyclePerm (step 0) (step 2) (step 3)) *
                (treePerm D (threeCyclePerm (step 1) (step 3) (step 4)))⁻¹ := by
            rw [← map_inv, ← map_mul, ← map_mul, conj_threeCyclePerm,
              threeCyclePerm_apply_of_ne h01 h03 h04,
              threeCyclePerm_apply_of_ne h12.symm h23 h24,
              threeCyclePerm_apply_two]
          rw [heq]; exact H.mul_mem (H.mul_mem hc₃ hc₂') (H.inv_mem hc₃)
        exact ⟨step 0, step 2, step 4, h02, h04, h24, hc₄,
          isInterleavedRepOn_threeCyclePerm_of_nonadj h02 h04 h24
            (by rw [hstep_succ]; exact fun h ↦ h12 (Fin.ext h))
            (by rw [hstep_succ]; exact fun h ↦ h14 (Fin.ext h))
            (by rw [hstep_succ]; exact fun h ↦ h03.symm (Fin.ext h))
            (by rw [hstep_succ]; exact fun h ↦ h34 (Fin.ext h))
            (by rw [hstep_succ]; exact fun h ↦
              hstep_ne (by omega) (by omega) (by omega) (Fin.ext h))
            (by rw [hstep_succ]; exact fun h ↦
              hstep_ne (by omega) (by omega) (by omega) (Fin.ext h))⟩
      · refine ⟨step 0, step 2, q₃, h02, hq₃_0.symm, fun h ↦ hq₃_2 h.symm, hc₂,
          isInterleavedRepOn_threeCyclePerm_of_nonadj h02 hq₃_0.symm (fun h ↦ hq₃_2 h.symm)
            (by rw [hstep_succ]; exact fun h ↦ h12 (Fin.ext h))
            (by rw [hstep_succ]; exact fun h ↦ hq₃_1.symm (Fin.ext h))
            (by rw [hstep_succ]; exact fun h ↦ h03.symm (Fin.ext h))
            (by rw [hstep_succ]; exact fun h ↦ hq₃_3 (Fin.ext h).symm)
            (by rwa [← hq₁])
            (fun h ↦ hq₃'_2 (Fin.ext h))⟩

private lemma exists_interleaved_threeCyclePerm {D : BinaryTree Unit}
    (h6 : 6 ≤ D.numLeaves) {p₁ p₂ p₃ : Fin D.numLeaves}
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃) :
    ∃ (r₁ r₂ r₃ : Fin D.numLeaves),
      r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧
      treePerm D (threeCyclePerm r₁ r₂ r₃) ∈
        Subgroup.closure (insert (treePerm D (threeCyclePerm p₁ p₂ p₃))
          (thompsonT : Set ThompsonGroupV)) ∧
      IsInterleavedRepOn D (threeCyclePerm r₁ r₂ r₃) := by
  let c₀ := treePerm D (threeCyclePerm p₁ p₂ p₃)
  let H := Subgroup.closure (insert c₀ (thompsonT : Set ThompsonGroupV))
  have hc₀ : c₀ ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  let N := D.numLeaves
  have hinv_closure {a b c : Fin N}
      (heq : c₀⁻¹ = treePerm D (threeCyclePerm a b c)) :
      Subgroup.closure (insert (treePerm D (threeCyclePerm a b c))
        (thompsonT : Set ThompsonGroupV)) ≤ H := by
    rw [Subgroup.closure_le]
    rintro g (rfl | hgT)
    · rw [← heq]; exact H.inv_mem hc₀
    · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ hgT)
  by_cases ha12 : (p₁.1 + 1) % N = p₂.1
  · exact exists_interleaved_threeCyclePerm_of_adj h6 h₁₂ h₁₃ h₂₃ ha12
  · by_cases ha23 : (p₂.1 + 1) % N = p₃.1
    · obtain ⟨r₁, r₂, r₃, hr₁₂, hr₁₃, hr₂₃, hmem, hint⟩ :=
        exists_interleaved_threeCyclePerm_of_adj h6 h₂₃ h₁₂.symm h₁₃.symm ha23
      rw [← threeCyclePerm_rotate h₁₂ h₁₃ h₂₃] at hmem
      exact ⟨r₁, r₂, r₃, hr₁₂, hr₁₃, hr₂₃, hmem, hint⟩
    · by_cases ha31 : (p₃.1 + 1) % N = p₁.1
      · obtain ⟨r₁, r₂, r₃, hr₁₂, hr₁₃, hr₂₃, hmem, hint⟩ :=
          exists_interleaved_threeCyclePerm_of_adj h6 h₁₃.symm h₂₃.symm h₁₂ ha31
        rw [← threeCyclePerm_rotate h₂₃ h₁₂.symm h₁₃.symm,
          ← threeCyclePerm_rotate h₁₂ h₁₃ h₂₃] at hmem
        exact ⟨r₁, r₂, r₃, hr₁₂, hr₁₃, hr₂₃, hmem, hint⟩
      · by_cases ha21 : (p₂.1 + 1) % N = p₁.1
        · obtain ⟨r₁, r₂, r₃, hr₁₂, hr₁₃, hr₂₃, hmem, hint⟩ :=
            exists_interleaved_threeCyclePerm_of_adj h6 h₁₂.symm h₂₃ h₁₃ ha21
          exact ⟨r₁, r₂, r₃, hr₁₂, hr₁₃, hr₂₃,
            hinv_closure (by dsimp [c₀]; rw [← map_inv, threeCyclePerm_inv,
              threeCyclePerm_rotate h₁₃ h₁₂ h₂₃.symm,
              threeCyclePerm_rotate h₂₃.symm h₁₃.symm h₁₂.symm]) hmem, hint⟩
        · by_cases ha32 : (p₃.1 + 1) % N = p₂.1
          · obtain ⟨r₁, r₂, r₃, hr₁₂, hr₁₃, hr₂₃, hmem, hint⟩ :=
              exists_interleaved_threeCyclePerm_of_adj h6 h₂₃.symm h₁₃.symm h₁₂.symm ha32
            exact ⟨r₁, r₂, r₃, hr₁₂, hr₁₃, hr₂₃,
              hinv_closure (by dsimp [c₀]; rw [← map_inv, threeCyclePerm_inv,
                threeCyclePerm_rotate h₁₃ h₁₂ h₂₃.symm]) hmem, hint⟩
          · by_cases ha13 : (p₁.1 + 1) % N = p₃.1
            · obtain ⟨r₁, r₂, r₃, hr₁₂, hr₁₃, hr₂₃, hmem, hint⟩ :=
                exists_interleaved_threeCyclePerm_of_adj h6 h₁₃ h₁₂ h₂₃.symm ha13
              exact ⟨r₁, r₂, r₃, hr₁₂, hr₁₃, hr₂₃,
                hinv_closure (by dsimp [c₀]; rw [← map_inv, threeCyclePerm_inv]) hmem, hint⟩
            · exact ⟨p₁, p₂, p₃, h₁₂, h₁₃, h₂₃, hc₀,
                isInterleavedRepOn_threeCyclePerm_of_nonadj h₁₂ h₁₃ h₂₃
                  ha12 ha13 ha21 ha23 ha31 ha32⟩

private lemma exists_splitLeaf_preserving_three {D : BinaryTree Unit}
    {α₁ α₂ α₃ : List Bool} (h₁ : α₁ ∈ D.leaves) (h₂ : α₂ ∈ D.leaves) (h₃ : α₃ ∈ D.leaves)
    (h4 : 4 ≤ D.numLeaves) :
    ∃ D' : BinaryTree Unit, D'.numLeaves = D.numLeaves + 1 ∧
      α₁ ∈ D'.leaves ∧ α₂ ∈ D'.leaves ∧ α₃ ∈ D'.leaves := by
  obtain ⟨p₁, hp₁⟩ := mem_leaves_iff_exists_leafAddr.mp h₁
  obtain ⟨p₂, hp₂⟩ := mem_leaves_iff_exists_leafAddr.mp h₂
  obtain ⟨p₃, hp₃⟩ := mem_leaves_iff_exists_leafAddr.mp h₃
  have hex : ∃ u : Fin D.numLeaves, u ≠ p₁ ∧ u ≠ p₂ ∧ u ≠ p₃ := by
    by_contra! hall
    have hsub : (Finset.univ : Finset (Fin D.numLeaves)) ⊆ {p₁, p₂, p₃} := fun x _ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : x = p₁
      · exact Or.inl h1
      · by_cases h2 : x = p₂
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (hall x h1 h2))
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    have h3 : ({p₁, p₂, p₃} : Finset (Fin D.numLeaves)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
    omega
  obtain ⟨u, hu₁, hu₂, hu₃⟩ := hex
  have keep_mem {m : Fin D.numLeaves} (hm : m ≠ u) : D.leafAddr m ∈ (D.splitLeaf u).leaves := by
    rcases lt_or_gt_of_ne (Fin.val_ne_iff.mpr hm) with hlt | hgt
    · let m' : Fin (D.splitLeaf u).numLeaves :=
        ⟨m.1, by rw [D.numLeaves_splitLeaf]; have := m.2; omega⟩
      exact D.leafAddr_splitLeaf_of_lt (k := m') hlt ▸ (D.splitLeaf u).leafAddr_mem_leaves m'
    · let m' : Fin (D.splitLeaf u).numLeaves :=
        ⟨m.1 + 1, by rw [D.numLeaves_splitLeaf]; have := m.2; omega⟩
      exact D.leafAddr_splitLeaf_of_gt (k := m') (show u.1 + 1 < m'.1 by dsimp [m']; omega) ▸
        (D.splitLeaf u).leafAddr_mem_leaves m'
  exact ⟨D.splitLeaf u, D.numLeaves_splitLeaf u,
    hp₁ ▸ keep_mem hu₁.symm, hp₂ ▸ keep_mem hu₂.symm, hp₃ ▸ keep_mem hu₃.symm⟩

private def stdSevenTree : BinaryTree Unit :=
  (.nil △ .nil) △ ((.nil △ .nil) △ ((.nil △ .nil) △ .nil))

private def stdThreeSeq : Fin 3 → List Bool :=
  ![[false, false], [true, false, false], [true, true, false, false]]

private lemma isOrderedAddrSeq_stdThreeSeq : IsOrderedAddrSeq stdThreeSeq := by decide

private lemma isCircularInterleavedAddrSeq_stdThreeSeq :
    IsCircularInterleavedAddrSeq stdSevenTree stdThreeSeq := by decide

private lemma exists_thompsonT_conj_of_ordered_interleaved_three
    {D : BinaryTree Unit} {r₁ r₂ r₃ : Fin D.numLeaves}
    (hD : IsInterleavedRepOn D (threeCyclePerm r₁ r₂ r₃))
    (hord : IsOrderedAddrSeq ![D.leafAddr r₁, D.leafAddr r₂, D.leafAddr r₃]) :
    ∃ g ∈ thompsonT,
      g * treePerm D (threeCyclePerm r₁ r₂ r₃) * g⁻¹ =
        coneThreeCycle [false, false] [true, false, false] [true, true, false, false]
          (by decide) (by decide) (by decide) := by
  have h₁₂ : r₁ ≠ r₂ := fun h ↦ by
    have := hord (show (0 : Fin 3) < 1 by decide); simp [h] at this
  have h₁₃ : r₁ ≠ r₃ := fun h ↦ by
    have := hord (show (0 : Fin 3) < 2 by decide); simp [h] at this
  have h₂₃ : r₂ ≠ r₃ := fun h ↦ by
    have := hord (show (1 : Fin 3) < 2 by decide); simp [h] at this
  let ξ : Fin 3 → List Bool := ![D.leafAddr r₁, D.leafAddr r₂, D.leafAddr r₃]
  have hξ_int : IsCircularInterleavedAddrSeq D ξ :=
    isCircularInterleavedAddrSeq_of_isInterleavedRepOn hD fun i ↦ by
      fin_cases i
      · exact ⟨r₁, fun h ↦ h₁₂ (h.symm.trans (threeCyclePerm_apply_one h₁₂ h₂₃)), rfl⟩
      · exact ⟨r₂, fun h ↦ h₂₃ (h.symm.trans threeCyclePerm_apply_two), rfl⟩
      · exact ⟨r₃, fun h ↦ h₁₃.symm (h.symm.trans (threeCyclePerm_apply_three h₁₃ h₂₃)), rfl⟩
  obtain ⟨g, hgT, hsmul⟩ := exists_thompsonT_smul_prependWord_of_circularInterleaved
    hord hξ_int isOrderedAddrSeq_stdThreeSeq isCircularInterleavedAddrSeq_stdThreeSeq
  refine ⟨g, hgT, ?_⟩
  rw [threeCyclePerm, treePerm_swap_mul_swap D h₁₂ h₁₃ h₂₃]
  exact conj_coneThreeCycle_of_smul_prependWord _ _ _ (hsmul 0) (hsmul 1) (hsmul 2)

/-- Every small-support elementary cone $3$-cycle `coneThreeCycle α₁ α₂ α₃ h₁₂ h₁₃ h₂₃` can be
conjugated within `⟨coneThreeCycle α₁ α₂ α₃, T⟩` and then via `thompsonT` (up to inversion) to
the canonical interleaved $3$-cycle `(00\;100\;1100)`. -/
theorem exists_thompsonT_conj_or_inv_to_00_100_1100 {α₁ α₂ α₃ : List Bool}
    (h₁₂ : Incomparable α₁ α₂) (h₁₃ : Incomparable α₁ α₃) (h₂₃ : Incomparable α₂ α₃)
    (hsmall : HasSmallSupport (coneThreeCycle α₁ α₂ α₃ h₁₂ h₁₃ h₂₃)) :
    coneThreeCycle [false, false] [true, false, false] [true, true, false, false]
        (by decide) (by decide) (by decide) ∈
      Subgroup.closure (insert (coneThreeCycle α₁ α₂ α₃ h₁₂ h₁₃ h₂₃)
        (thompsonT : Set ThompsonGroupV)) := by
  let c₀ := coneThreeCycle α₁ α₂ α₃ h₁₂ h₁₃ h₂₃
  let H := Subgroup.closure (insert c₀ (thompsonT : Set ThompsonGroupV))
  let S : Finset (List Bool) := {α₁, α₂, α₃}
  have hS : (S : Set (List Bool)).Pairwise Incomparable := fun u hu v hv huv ↦ by
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact absurd rfl huv | exact h₁₂ | exact h₁₂.symm
            | exact h₁₃ | exact h₁₃.symm | exact h₂₃ | exact h₂₃.symm
  obtain ⟨D₀, hD₀⟩ := exists_tree_of_pairwise_incomparable hS
  have hex : ∃ x : ℕ → Bool, x ∉ wordCylinder α₁ ∪ wordCylinder α₂ ∪ wordCylinder α₃ := by
    by_contra! hall
    exact ((hasSmallSupport_coneThreeCycle_iff α₁ α₂ α₃ h₁₂ h₁₃ h₂₃).mp hsmall)
      (Set.eq_univ_of_forall hall)
  obtain ⟨x, hx⟩ := hex
  obtain ⟨i₁, hi₁⟩ := mem_leaves_iff_exists_leafAddr.mp (hD₀ α₁ (by simp [S]))
  obtain ⟨i₂, hi₂⟩ := mem_leaves_iff_exists_leafAddr.mp (hD₀ α₂ (by simp [S]))
  obtain ⟨i₃, hi₃⟩ := mem_leaves_iff_exists_leafAddr.mp (hD₀ α₃ (by simp [S]))
  let k₀ := D₀.leafIdx x
  have h4_D₀ : 4 ≤ D₀.numLeaves := by
    have hk1 : k₀ ≠ i₁ := fun h ↦ hx (Or.inl (Or.inl
      (hi₁ ▸ h ▸ D₀.mem_wordCylinder_leafAddr_leafIdx x)))
    have hk2 : k₀ ≠ i₂ := fun h ↦ hx (Or.inl (Or.inr
      (hi₂ ▸ h ▸ D₀.mem_wordCylinder_leafAddr_leafIdx x)))
    have hk3 : k₀ ≠ i₃ := fun h ↦ hx (Or.inr
      (hi₃ ▸ h ▸ D₀.mem_wordCylinder_leafAddr_leafIdx x))
    have h12' : i₁ ≠ i₂ := fun h ↦ h₁₂.ne (hi₁.symm.trans ((congrArg D₀.leafAddr h).trans hi₂))
    have h13' : i₁ ≠ i₃ := fun h ↦ h₁₃.ne (hi₁.symm.trans ((congrArg D₀.leafAddr h).trans hi₃))
    have h23' : i₂ ≠ i₃ := fun h ↦ h₂₃.ne (hi₂.symm.trans ((congrArg D₀.leafAddr h).trans hi₃))
    have := i₁.2; have := i₂.2; have := i₃.2; have := k₀.2
    have := Fin.val_ne_iff.mpr hk1; have := Fin.val_ne_iff.mpr hk2; have := Fin.val_ne_iff.mpr hk3
    have := Fin.val_ne_iff.mpr h12'; have := Fin.val_ne_iff.mpr h13'
    have := Fin.val_ne_iff.mpr h23'
    omega
  obtain ⟨D₁, hN₁, h1_D₁, h2_D₁, h3_D₁⟩ := exists_splitLeaf_preserving_three
    (hD₀ α₁ (by simp [S])) (hD₀ α₂ (by simp [S])) (hD₀ α₃ (by simp [S])) h4_D₀
  obtain ⟨D, hN, h1_D, h2_D, h3_D⟩ :=
    exists_splitLeaf_preserving_three h1_D₁ h2_D₁ h3_D₁ (by omega)
  have h6 : 6 ≤ D.numLeaves := by omega
  obtain ⟨p₁, hp₁⟩ := mem_leaves_iff_exists_leafAddr.mp h1_D
  obtain ⟨p₂, hp₂⟩ := mem_leaves_iff_exists_leafAddr.mp h2_D
  obtain ⟨p₃, hp₃⟩ := mem_leaves_iff_exists_leafAddr.mp h3_D
  have hp₁₂ : p₁ ≠ p₂ := fun h ↦ h₁₂.ne (hp₁.symm.trans ((congrArg D.leafAddr h).trans hp₂))
  have hp₁₃ : p₁ ≠ p₃ := fun h ↦ h₁₃.ne (hp₁.symm.trans ((congrArg D.leafAddr h).trans hp₃))
  have hp₂₃ : p₂ ≠ p₃ := fun h ↦ h₂₃.ne (hp₂.symm.trans ((congrArg D.leafAddr h).trans hp₃))
  have hc₀_eq : treePerm D (threeCyclePerm p₁ p₂ p₃) = c₀ := by
    rw [threeCyclePerm, treePerm_swap_mul_swap D hp₁₂ hp₁₃ hp₂₃]; simp only [hp₁, hp₂, hp₃]; rfl
  obtain ⟨r₁, r₂, r₃, hr₁₂, hr₁₃, hr₂₃, hr_mem, hr_int⟩ :=
    exists_interleaved_threeCyclePerm h6 hp₁₂ hp₁₃ hp₂₃
  rw [hc₀_eq] at hr_mem
  have hfinish {u₁ u₂ u₃ : Fin D.numLeaves}
      (hu_int : IsInterleavedRepOn D (threeCyclePerm u₁ u₂ u₃))
      (hu_mem : treePerm D (threeCyclePerm u₁ u₂ u₃) ∈ H)
      (hu_ord : IsOrderedAddrSeq ![D.leafAddr u₁, D.leafAddr u₂, D.leafAddr u₃]) :
      coneThreeCycle [false, false] [true, false, false] [true, true, false, false]
        (by decide) (by decide) (by decide) ∈ H := by
    obtain ⟨g, hgT, hconj⟩ := exists_thompsonT_conj_of_ordered_interleaved_three hu_int hu_ord
    rw [← hconj]
    have hgH : g ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ hgT)
    exact H.mul_mem (H.mul_mem hgH hu_mem) (H.inv_mem hgH)
  have hfinish_pair {u₁ u₂ u₃ : Fin D.numLeaves}
      (hu₁₂ : u₁ ≠ u₂) (hu₁₃ : u₁ ≠ u₃) (hu₂₃ : u₂ ≠ u₃)
      (hu_int : IsInterleavedRepOn D (threeCyclePerm u₁ u₂ u₃))
      (hu_mem : treePerm D (threeCyclePerm u₁ u₂ u₃) ∈ H)
      (hlt12 : AddrLt (D.leafAddr u₁) (D.leafAddr u₂))
      (hlt13 : AddrLt (D.leafAddr u₁) (D.leafAddr u₃)) :
      coneThreeCycle [false, false] [true, false, false] [true, true, false, false]
        (by decide) (by decide) (by decide) ∈ H := by
    rcases lt_trichotomy u₂ u₃ with h23 | rfl | h32
    · refine hfinish hu_int hu_mem (isOrderedAddrSeq_iff_succ.mpr fun i hi ↦ ?_)
      rcases i with ⟨_ | _ | _ | n, hi⟩
      · exact hlt12
      · exact D.addrLt_leafAddr_iff.mpr h23
      · dsimp at hi; omega
      · dsimp at hi; omega
    · exact absurd rfl hu₂₃
    · have hu_inv_int : IsInterleavedRepOn D (threeCyclePerm u₁ u₃ u₂) := by
        rw [← threeCyclePerm_inv]; exact hu_int.inv
      have hu_inv_mem : treePerm D (threeCyclePerm u₁ u₃ u₂) ∈ H := by
        have : (treePerm D (threeCyclePerm u₁ u₂ u₃))⁻¹ =
            treePerm D (threeCyclePerm u₁ u₃ u₂) := by
          rw [← map_inv, threeCyclePerm_inv]
        rw [← this]; exact H.inv_mem hu_mem
      refine hfinish hu_inv_int hu_inv_mem (isOrderedAddrSeq_iff_succ.mpr fun i hi ↦ ?_)
      rcases i with ⟨_ | _ | _ | n, hi⟩
      · exact hlt13
      · exact D.addrLt_leafAddr_iff.mpr h32
      · dsimp at hi; omega
      · dsimp at hi; omega
  rcases lt_trichotomy r₁ r₂ with h12 | rfl | h21
  · rcases lt_trichotomy r₁ r₃ with h13 | rfl | h31
    · exact hfinish_pair hr₁₂ hr₁₃ hr₂₃ hr_int hr_mem
        (D.addrLt_leafAddr_iff.mpr h12) (D.addrLt_leafAddr_iff.mpr h13)
    · exact absurd rfl hr₁₃
    · have hrot_int : IsInterleavedRepOn D (threeCyclePerm r₃ r₁ r₂) := by
        rw [← threeCyclePerm_rotate hr₂₃ hr₁₂.symm hr₁₃.symm,
          ← threeCyclePerm_rotate hr₁₂ hr₁₃ hr₂₃]; exact hr_int
      have hrot_mem : treePerm D (threeCyclePerm r₃ r₁ r₂) ∈ H := by
        rw [← threeCyclePerm_rotate hr₂₃ hr₁₂.symm hr₁₃.symm,
          ← threeCyclePerm_rotate hr₁₂ hr₁₃ hr₂₃]; exact hr_mem
      exact hfinish_pair hr₁₃.symm hr₂₃.symm hr₁₂ hrot_int hrot_mem
        (D.addrLt_leafAddr_iff.mpr h31) (D.addrLt_leafAddr_iff.mpr (lt_trans h31 h12))
  · exact absurd rfl hr₁₂
  · rcases lt_trichotomy r₂ r₃ with h23 | rfl | h32
    · have hrot_int : IsInterleavedRepOn D (threeCyclePerm r₂ r₃ r₁) := by
        rw [← threeCyclePerm_rotate hr₁₂ hr₁₃ hr₂₃]; exact hr_int
      have hrot_mem : treePerm D (threeCyclePerm r₂ r₃ r₁) ∈ H := by
        rw [← threeCyclePerm_rotate hr₁₂ hr₁₃ hr₂₃]; exact hr_mem
      exact hfinish_pair hr₂₃ hr₁₂.symm hr₁₃.symm hrot_int hrot_mem
        (D.addrLt_leafAddr_iff.mpr h23) (D.addrLt_leafAddr_iff.mpr h21)
    · exact absurd rfl hr₂₃
    · have hrot_int : IsInterleavedRepOn D (threeCyclePerm r₃ r₁ r₂) := by
        rw [← threeCyclePerm_rotate hr₂₃ hr₁₂.symm hr₁₃.symm,
          ← threeCyclePerm_rotate hr₁₂ hr₁₃ hr₂₃]; exact hr_int
      have hrot_mem : treePerm D (threeCyclePerm r₃ r₁ r₂) ∈ H := by
        rw [← threeCyclePerm_rotate hr₂₃ hr₁₂.symm hr₁₃.symm,
          ← threeCyclePerm_rotate hr₁₂ hr₁₃ hr₂₃]; exact hr_mem
      exact hfinish_pair hr₁₃.symm hr₂₃.symm hr₁₂ hrot_int hrot_mem
        (D.addrLt_leafAddr_iff.mpr (lt_trans h32 h21)) (D.addrLt_leafAddr_iff.mpr h32)

/-! ### 2. Commutator-product computation and generation of $V$ -/

/-- The product `(00\;100\;1100) * (00\;100\;1110)` in `ThompsonGroupV` equals the disjoint double
transposition `(00\;1100) * (100\;1110)`. -/
theorem coneThreeCycle_00_100_1100_mul_1110 :
    coneThreeCycle [false, false] [true, false, false] [true, true, false, false]
        (by decide) (by decide) (by decide) *
      coneThreeCycle [false, false] [true, false, false] [true, true, true, false]
        (by decide) (by decide) (by decide) =
      coneSwap [false, false] [true, true, false, false] (by decide) *
        coneSwap [true, false, false] [true, true, true, false] (by decide) := by
  let a₀ : List Bool := [false, false]
  let a₁ : List Bool := [true, false, false]
  let a₂ : List Bool := [true, true, false, false]
  let a₃ : List Bool := [true, true, true, false]
  have hnot (u v : List Bool) (huv : Incomparable u v) (w : ℕ → Bool) :
      prependWord u w ∉ wordCylinder v := fun hm ↦
    Set.disjoint_left.mp (disjoint_wordCylinder_iff_incomparable.mpr huv)
      (prependWord_mem_wordCylinder u w) hm
  apply ext_smul; intro x
  by_cases h0 : x ∈ wordCylinder a₀
  · rw [← range_prependWord] at h0; obtain ⟨w, rfl⟩ := h0
    have hn1 : prependWord a₀ w ∉ wordCylinder a₁ ∪ wordCylinder a₃ := by
      simp [hnot a₀ a₁ (by decide) w, hnot a₀ a₃ (by decide) w]
    rw [mul_smul, coneThreeCycle_smul_prependWord_one, coneThreeCycle_smul_prependWord_two,
      mul_smul, coneSwap_smul_of_notMem _ _ _ hn1, coneSwap_smul_prependWord_left]
  · by_cases h1 : x ∈ wordCylinder a₁
    · rw [← range_prependWord] at h1; obtain ⟨w, rfl⟩ := h1
      have hn1 : prependWord a₃ w ∉ wordCylinder a₀ ∪ wordCylinder a₁ ∪ wordCylinder a₂ := by
        simp [hnot a₃ a₀ (by decide) w, hnot a₃ a₁ (by decide) w, hnot a₃ a₂ (by decide) w]
      have hn2 : prependWord a₃ w ∉ wordCylinder a₀ ∪ wordCylinder a₂ := by
        simp [hnot a₃ a₀ (by decide) w, hnot a₃ a₂ (by decide) w]
      rw [mul_smul, coneThreeCycle_smul_prependWord_two,
        coneThreeCycle_smul_of_notMem _ _ _ _ _ _ hn1,
        mul_smul, coneSwap_smul_prependWord_left, coneSwap_smul_of_notMem _ _ _ hn2]
    · by_cases h2 : x ∈ wordCylinder a₂
      · rw [← range_prependWord] at h2; obtain ⟨w, rfl⟩ := h2
        have hn1 : prependWord a₂ w ∉ wordCylinder a₀ ∪ wordCylinder a₁ ∪ wordCylinder a₃ := by
          simp [hnot a₂ a₀ (by decide) w, hnot a₂ a₁ (by decide) w, hnot a₂ a₃ (by decide) w]
        have hn2 : prependWord a₂ w ∉ wordCylinder a₁ ∪ wordCylinder a₃ := by
          simp [hnot a₂ a₁ (by decide) w, hnot a₂ a₃ (by decide) w]
        rw [mul_smul, coneThreeCycle_smul_of_notMem _ _ _ _ _ _ hn1,
          coneThreeCycle_smul_prependWord_three,
          mul_smul, coneSwap_smul_of_notMem _ _ _ hn2, coneSwap_smul_prependWord_right]
      · by_cases h3 : x ∈ wordCylinder a₃
        · rw [← range_prependWord] at h3; obtain ⟨w, rfl⟩ := h3
          have hn1 : prependWord a₁ w ∉ wordCylinder a₀ ∪ wordCylinder a₂ := by
            simp [hnot a₁ a₀ (by decide) w, hnot a₁ a₂ (by decide) w]
          rw [mul_smul, coneThreeCycle_smul_prependWord_three, coneThreeCycle_smul_prependWord_one,
            mul_smul, coneSwap_smul_prependWord_right, coneSwap_smul_of_notMem _ _ _ hn1]
        · have hx1 : x ∉ wordCylinder a₀ ∪ wordCylinder a₁ ∪ wordCylinder a₃ := by simp [h0, h1, h3]
          have hx2 : x ∉ wordCylinder a₀ ∪ wordCylinder a₁ ∪ wordCylinder a₂ := by simp [h0, h1, h2]
          have hx3 : x ∉ wordCylinder a₁ ∪ wordCylinder a₃ := by simp [h1, h3]
          have hx4 : x ∉ wordCylinder a₀ ∪ wordCylinder a₂ := by simp [h0, h2]
          rw [mul_smul, coneThreeCycle_smul_of_notMem _ _ _ _ _ _ hx1,
            coneThreeCycle_smul_of_notMem _ _ _ _ _ _ hx2,
            mul_smul, coneSwap_smul_of_notMem _ _ _ hx3, coneSwap_smul_of_notMem _ _ _ hx4]

private def eightLeafFourTree : BinaryTree Unit :=
  (.nil △ .nil) △ ((.nil △ .nil) △ ((.nil △ .nil) △ (.nil △ .nil)))

private def tenLeafEvenOddTree : BinaryTree Unit :=
  ((.nil △ .nil) △ (.nil △ .nil)) △ (((.nil △ .nil) △ (.nil △ .nil)) △ (.nil △ .nil))

private def fourSeqSrc : Fin 4 → List Bool :=
  ![[false, false], [true, false, false], [true, true, false, false], [true, true, true, false]]

private def fourSeqEven : Fin 4 → List Bool :=
  ![[false, false, false], [false, true, false],
    [true, false, false, false], [true, false, true, false]]

private def fourSeqOdd : Fin 4 → List Bool :=
  ![[false, false, true], [false, true, true],
    [true, false, false, true], [true, false, true, true]]

private lemma isOrderedAddrSeq_fourSeqSrc : IsOrderedAddrSeq fourSeqSrc := by decide
private lemma isOrderedAddrSeq_fourSeqEven : IsOrderedAddrSeq fourSeqEven := by decide
private lemma isOrderedAddrSeq_fourSeqOdd : IsOrderedAddrSeq fourSeqOdd := by decide

private lemma isCircularInterleavedAddrSeq_fourSeqSrc :
    IsCircularInterleavedAddrSeq eightLeafFourTree fourSeqSrc := by decide
private lemma isCircularInterleavedAddrSeq_fourSeqEven :
    IsCircularInterleavedAddrSeq tenLeafEvenOddTree fourSeqEven := by decide
private lemma isCircularInterleavedAddrSeq_fourSeqOdd :
    IsCircularInterleavedAddrSeq tenLeafEvenOddTree fourSeqOdd := by decide

/-- **Generation of $V$ by $T$ and any $3$-cycle of small support**: if `coneThreeCycle α₁ α₂ α₃`
has small support, then the subgroup of `ThompsonGroupV` generated by `coneThreeCycle α₁ α₂ α₃` and
`thompsonT` is the entire group `ThompsonGroupV`. -/
theorem closure_coneThreeCycle_thompsonT_eq_top {α₁ α₂ α₃ : List Bool}
    (h₁₂ : Incomparable α₁ α₂) (h₁₃ : Incomparable α₁ α₃) (h₂₃ : Incomparable α₂ α₃)
    (hsmall : HasSmallSupport (coneThreeCycle α₁ α₂ α₃ h₁₂ h₁₃ h₂₃)) :
    Subgroup.closure (insert (coneThreeCycle α₁ α₂ α₃ h₁₂ h₁₃ h₂₃)
      (thompsonT : Set ThompsonGroupV)) = ⊤ := by
  let H := Subgroup.closure (insert (coneThreeCycle α₁ α₂ α₃ h₁₂ h₁₃ h₂₃)
    (thompsonT : Set ThompsonGroupV))
  have hT : thompsonT ≤ H := fun _ ht ↦ Subgroup.subset_closure (Set.mem_insert_of_mem _ ht)
  let c_std := coneThreeCycle [false, false] [true, false, false] [true, true, false, false]
    (by decide) (by decide) (by decide)
  have hc_std : c_std ∈ H := exists_thompsonT_conj_or_inv_to_00_100_1100 h₁₂ h₁₃ h₂₃ hsmall
  let α_alt : Fin 3 → List Bool :=
    ![[false, false], [true, false, false], [true, true, true, false]]
  have hα_alt_ord : IsOrderedAddrSeq α_alt := by decide
  have hα_alt_int : IsCircularInterleavedAddrSeq eightLeafFourTree α_alt := by decide
  obtain ⟨x, hxT, hx_smul⟩ := exists_thompsonT_smul_prependWord_of_circularInterleaved
    isOrderedAddrSeq_stdThreeSeq isCircularInterleavedAddrSeq_stdThreeSeq
    hα_alt_ord hα_alt_int
  let c_alt := coneThreeCycle [false, false] [true, false, false] [true, true, true, false]
    (by decide) (by decide) (by decide)
  have hc_alt : c_alt ∈ H := by
    have hconj : x * c_std * x⁻¹ = c_alt :=
      conj_coneThreeCycle_of_smul_prependWord _ _ _ (hx_smul 0) (hx_smul 1) (hx_smul 2)
    rw [← hconj]; exact H.mul_mem (H.mul_mem (hT hxT) hc_std) (hT (thompsonT.inv_mem hxT))
  have hp₁ : coneSwap [false, false] [true, true, false, false] (by decide) *
      coneSwap [true, false, false] [true, true, true, false] (by decide) ∈ H := by
    rw [← coneThreeCycle_00_100_1100_mul_1110]; exact H.mul_mem hc_std hc_alt
  let e₀ := coneSwap [false, false, false] [true, false, false, false] (by decide)
  let e₁ := coneSwap [false, true, false] [true, false, true, false] (by decide)
  let o₀ := coneSwap [false, false, true] [true, false, false, true] (by decide)
  let o₁ := coneSwap [false, true, true] [true, false, true, true] (by decide)
  let q_even := e₀ * e₁
  let q_odd := o₀ * o₁
  obtain ⟨y, hyT, hy_smul⟩ := exists_thompsonT_smul_prependWord_of_circularInterleaved
    isOrderedAddrSeq_fourSeqSrc isCircularInterleavedAddrSeq_fourSeqSrc
    isOrderedAddrSeq_fourSeqEven isCircularInterleavedAddrSeq_fourSeqEven
  obtain ⟨z, hzT, hz_smul⟩ := exists_thompsonT_smul_prependWord_of_circularInterleaved
    isOrderedAddrSeq_fourSeqSrc isCircularInterleavedAddrSeq_fourSeqSrc
    isOrderedAddrSeq_fourSeqOdd isCircularInterleavedAddrSeq_fourSeqOdd
  have hq_even : q_even ∈ H := by
    have hconj : y * (coneSwap (fourSeqSrc 0) (fourSeqSrc 2) (by decide) *
        coneSwap (fourSeqSrc 1) (fourSeqSrc 3) (by decide)) * y⁻¹ = q_even := by
      have heq : y * (coneSwap (fourSeqSrc 0) (fourSeqSrc 2) (by decide) *
          coneSwap (fourSeqSrc 1) (fourSeqSrc 3) (by decide)) * y⁻¹ =
          (y * coneSwap (fourSeqSrc 0) (fourSeqSrc 2) (by decide) * y⁻¹) *
            (y * coneSwap (fourSeqSrc 1) (fourSeqSrc 3) (by decide) * y⁻¹) := by group
      rw [heq, conj_coneSwap_of_smul_prependWord _ (hy_smul 0) (hy_smul 2),
        conj_coneSwap_of_smul_prependWord _ (hy_smul 1) (hy_smul 3)]; rfl
    rw [← hconj]; exact H.mul_mem (H.mul_mem (hT hyT) hp₁) (hT (thompsonT.inv_mem hyT))
  have hq_odd : q_odd ∈ H := by
    have hconj : z * (coneSwap (fourSeqSrc 0) (fourSeqSrc 2) (by decide) *
        coneSwap (fourSeqSrc 1) (fourSeqSrc 3) (by decide)) * z⁻¹ = q_odd := by
      have heq : z * (coneSwap (fourSeqSrc 0) (fourSeqSrc 2) (by decide) *
          coneSwap (fourSeqSrc 1) (fourSeqSrc 3) (by decide)) * z⁻¹ =
          (z * coneSwap (fourSeqSrc 0) (fourSeqSrc 2) (by decide) * z⁻¹) *
            (z * coneSwap (fourSeqSrc 1) (fourSeqSrc 3) (by decide) * z⁻¹) := by group
      rw [heq, conj_coneSwap_of_smul_prependWord _ (hz_smul 0) (hz_smul 2),
        conj_coneSwap_of_smul_prependWord _ (hz_smul 1) (hz_smul 3)]; rfl
    rw [← hconj]; exact H.mul_mem (H.mul_mem (hT hzT) hp₁) (hT (thompsonT.inv_mem hzT))
  have hcomm : Commute e₁ o₀ :=
    commute_coneSwap_of_incomparable _ _ (by decide) (by decide) (by decide) (by decide)
  let s_0_10 := coneSwap [false] [true, false] (by decide)
  have hswap_0_10 : s_0_10 ∈ H := by
    have hprod : q_even * q_odd = s_0_10 := by
      have hsplit0 : coneSwap [false, false] [true, false, false] (by decide) = e₀ * o₀ :=
        coneSwap_eq_mul_append_bool [false, false] [true, false, false] (by decide)
      have hsplit1 : coneSwap [false, true] [true, false, true] (by decide) = e₁ * o₁ :=
        coneSwap_eq_mul_append_bool [false, true] [true, false, true] (by decide)
      have hsplit : s_0_10 =
          coneSwap [false, false] [true, false, false] (by decide) *
            coneSwap [false, true] [true, false, true] (by decide) :=
        coneSwap_eq_mul_append_bool [false] [true, false] (by decide)
      rw [hsplit, hsplit0, hsplit1]
      dsimp [q_even, q_odd]
      calc (e₀ * e₁) * (o₀ * o₁) = e₀ * (e₁ * o₀) * o₁ := by group
        _ = e₀ * (o₀ * e₁) * o₁ := by rw [hcomm.eq]
        _ = (e₀ * o₀) * (e₁ * o₁) := by group
    rw [← hprod]; exact H.mul_mem hq_even hq_odd
  have hsmall_0_10 : HasSmallSupport s_0_10 := by
    rw [hasSmallSupport_coneSwap_iff]
    intro huniv
    have hmem : (fun _ : ℕ ↦ true) ∈
        wordCylinder [false] ∪ wordCylinder [true, false] := huniv ▸ Set.mem_univ _
    rcases hmem with h0 | h10
    · have := mem_wordCylinder_iff.mp h0 0 (by simp); simp at this
    · have := mem_wordCylinder_iff.mp h10 1 (by simp); simp at this
  exact eq_top_of_thompsonT_le_of_coneSwap_mem hT (by decide) hsmall_0_10 hswap_0_10

/-- Subgroup containment form of `closure_coneThreeCycle_thompsonT_eq_top`: any subgroup `H` of
`ThompsonGroupV` containing `thompsonT` and a small-support cone $3$-cycle equals `⊤`. -/
theorem eq_top_of_thompsonT_le_of_coneThreeCycle_mem {H : Subgroup ThompsonGroupV}
    (hT : thompsonT ≤ H) {α₁ α₂ α₃ : List Bool}
    (h₁₂ : Incomparable α₁ α₂) (h₁₃ : Incomparable α₁ α₃) (h₂₃ : Incomparable α₂ α₃)
    (hsmall : HasSmallSupport (coneThreeCycle α₁ α₂ α₃ h₁₂ h₁₃ h₂₃))
    (hc : coneThreeCycle α₁ α₂ α₃ h₁₂ h₁₃ h₂₃ ∈ H) : H = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← closure_coneThreeCycle_thompsonT_eq_top h₁₂ h₁₃ h₂₃ hsmall, Subgroup.closure_le]
  rintro g (rfl | hgT)
  · exact hc
  · exact hT hgT

/-- The full-support $3$-cycle `(0\;10\;11)` does not have small support. -/
theorem not_hasSmallSupport_coneThreeCycle_0_10_11 :
    ¬ HasSmallSupport (coneThreeCycle [false] [true, false] [true, true]
      (by decide) (by decide) (by decide)) := by
  rw [hasSmallSupport_coneThreeCycle_iff, not_not]
  refine Set.eq_univ_of_forall fun x ↦ ?_
  cases hx0 : x 0
  · exact Or.inl (Or.inl (mem_wordCylinder_iff.mpr fun i hi ↦ by
      obtain rfl : i = 0 := by simpa using hi
      exact hx0))
  · cases hx1 : x 1
    · exact Or.inl (Or.inr (mem_wordCylinder_iff.mpr fun i hi ↦ by
        simp only [List.length_cons, List.length_nil] at hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h0 | h1
        · obtain rfl : i = 0 := by omega
          exact hx0
        · obtain rfl : i = 1 := by omega
          exact hx1))
    · exact Or.inr (mem_wordCylinder_iff.mpr fun i hi ↦ by
        simp only [List.length_cons, List.length_nil] at hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h0 | h1
        · obtain rfl : i = 0 := by omega
          exact hx0
        · obtain rfl : i = 1 := by omega
          exact hx1)

/-- Because `(0\;10\;11) ∈ thompsonT`, adjoining `(0\;10\;11)` to `thompsonT` yields `thompsonT`. -/
theorem closure_coneThreeCycle_0_10_11_thompsonT_eq :
    Subgroup.closure (insert (coneThreeCycle [false] [true, false] [true, true]
      (by decide) (by decide) (by decide)) (thompsonT : Set ThompsonGroupV)) = thompsonT := by
  have hmem : coneThreeCycle [false] [true, false] [true, true]
      (by decide) (by decide) (by decide) ∈ thompsonT := by
    let D : BinaryTree Unit := .nil △ (.nil △ .nil)
    have h : coneThreeCycle [false] [true, false] [true, true]
        (by decide) (by decide) (by decide) =
        treePerm D (threeCyclePerm ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩) := by
      rw [threeCyclePerm, treePerm_swap_mul_swap D (by decide) (by decide) (by decide)]; congr 1
    rw [h, treePerm_def, mkTreePair_mem_thompsonT_iff,
      ← cyclicBreakCountEquiv_eq_zero_iff D.numLeaves_pos, cyclicBreakCountEquiv_def]
    decide
  rw [Set.insert_eq_of_mem hmem, thompsonT.closure_eq]

/-- Sharpness of the small-support hypothesis in `closure_coneThreeCycle_thompsonT_eq_top`:
adjoining the full-support $3$-cycle `(0\;10\;11)` to `thompsonT` does not generate
`ThompsonGroupV`. -/
theorem closure_coneThreeCycle_0_10_11_thompsonT_ne_top :
    Subgroup.closure (insert (coneThreeCycle [false] [true, false] [true, true]
      (by decide) (by decide) (by decide)) (thompsonT : Set ThompsonGroupV)) ≠ ⊤ := by
  rw [closure_coneThreeCycle_0_10_11_thompsonT_eq]; exact thompsonT_ne_top

end Papers.arxiv_2409_12621
