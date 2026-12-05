module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janko Gravner, David Sivakoff, "Competing
   deterministic growth models in two dimensions", arXiv:2405.14723,
   https://arxiv.org/abs/2405.14723v1, DOI: https://doi.org/10.1214/25-ejp1424. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14723.RedFreeArea
public import Papers.arxiv_2405_14723.Theorem1Part1AndRedWins

/-!
# Errata Witnesses and Sharp Repairs (`arxiv-2405.14723`)

Formalizes concrete counterexample witnesses and sharp repairs for source discrepancies in
`main.tex` under the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Erratum 1 (`main.tex` lines 480-484, `lem:red wins`, eq. `eq:GH`)**:
   - `errataGHConfig` and `erratum_lemRedWins_GH_false`: shows that the unguarded `G`-interval
     bound $\epsilon \tau r / p$ fails to block blue when $2 \tau r < 1$: for $r = 1/4$,
     $\epsilon = 1$, $p = 1/100$, $\rho = \tau = 1$, events `G` and `H` both hold literally, yet
     `(0, 0)` becomes blue and never red for every tie-breaking coin assignment.
2. **Erratum 2 (`main.tex` line 700, `blockingS` `ℓ ≥ 1` off-by-one typo)**:
   - `twoLayerContBlue`, `erratum_blockingS_ge_one_escape`, and `repaired_two_layer_contBarrier`:
     with unshifted `S₁ = 0` (`α = 1`, `m = 3`), a path at `x = -11 / 64` escapes past height
     `2m = 6` in cost `11 / 64 < h₀ + h₁ = 9 / 32`, whereas with `S₁ = blockingS α m 1 = -h₀`,
     every avoiding HV-path reaching height `2m` has length at least `α * (h₀ + h₁)`.
3. **Erratum 4a (`main.tex` lines 1052, 1060, 1064-1076, untruncated blocking for `ρ ≥ 2`)**:
   - `erratum_untruncated_blocking_empty_of_two_le`: when `ρ ≥ 2`, `layerBoxHeight L α m ℓ < ρ`
     for all sufficiently large `ℓ`, so the untruncated `blockingBoolInd` fails identically and
     `rightGap (blockingBoolInd ...) k β = ⊤` for all `β`, making its expectation `⊤`.
4. **Erratum 4b (`main.tex` lines 1055-1056, `w B p < 1` at threshold blocking layers)**:
   - `erratum_activation_wBp_ge_one` and `erratum_activation_wBp_gt_two_witness`: at the threshold
     scale `L * g_ℓ ≥ C / p`, `(L * actWidth α αBar m ℓ) * B * p` need not be `< 1` and in fact
     exceeds `2` uniformly for all `0 < p ≤ 1` when `α = 1/4`, `αBar = 1/2`, `m = 9`, `B = 1`,
     `C = 100`.

Note that `erratum_redFree_area_formula_false` (disproving the `main.tex` line 973 `2 D ∑ Z_k`
typo) is already proved in `Papers.arxiv-2405.14723.RedFreeArea`, and the `main.tex` line 1093
`δ / (τ p)` erratum belongs to `Papers.arxiv-2405.14723.OneDimLongRangeBoxes`.

## Source correspondence

Corresponds to `main.tex` (Sections 2, 3.2, and 4, lines
480-484, 700, 1052-1077).
-/

public section

namespace Papers.arxiv_2405_14723

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section ErratumGH

/-- Counterexample initial configuration for `eq:GH`: `(50, 0)` is `.red`, `{30} × [-200, 200]`
is `.blue`, and all other sites are `.empty`. -/
def errataGHConfig (z : ℤ × ℤ) : SiteColor :=
  if z = (50, 0) then .red
  else if z.1 = 30 ∧ |z.2| ≤ 200 then .blue
  else .empty

/-- Unapplied definitional equation for `errataGHConfig`. -/
lemma errataGHConfig_def :
    errataGHConfig = fun z : ℤ × ℤ ↦
      if z = (50, 0) then .red
      else if z.1 = 30 ∧ |z.2| ≤ 200 then .blue
      else .empty := by rfl

/-- Pointwise evaluation formula for `errataGHConfig`. -/
@[simp] lemma errataGHConfig_apply (z : ℤ × ℤ) :
    errataGHConfig z =
      if z = (50, 0) then .red
      else if z.1 = 30 ∧ |z.2| ≤ 200 then .blue
      else .empty := by rfl

/-- Characterization of `.red` sites in `errataGHConfig`. -/
lemma errataGHConfig_eq_red_iff {z : ℤ × ℤ} :
    errataGHConfig z = .red ↔ z = (50, 0) := by
  rw [errataGHConfig_apply]; split_ifs <;> simp_all

/-- Characterization of `.blue` sites in `errataGHConfig`. -/
lemma errataGHConfig_eq_blue_iff {z : ℤ × ℤ} :
    errataGHConfig z = .blue ↔ z.1 = 30 ∧ |z.2| ≤ 200 := by
  rw [errataGHConfig_apply]
  split_ifs with h1 h2
  · subst h1; simp
  · simp [h2]
  · simp [h2]

private lemma ballL1_one_chain_l1_le_idx :
    ∀ (γ : List (ℤ × ℤ)) (hγ : γ ≠ []),
      γ.IsChain (fun u v ↦ u - v ∈ ballL1 1) →
      ∀ i : Fin γ.length,
        |(γ[i]).1 - (γ.head hγ).1| + |(γ[i]).2 - (γ.head hγ).2| ≤ (i.1 : ℤ)
  | [], hγ, _, _ => absurd rfl hγ
  | [a], _, _, i => by simp
  | a :: b :: rest, _, hch, i => by
    rw [List.isChain_cons_cons] at hch
    rcases i with ⟨_ | m, hm⟩
    · simp
    · have hm_lt : m < (b :: rest).length := by
        simp only [List.length_cons] at hm ⊢; omega
      have ih := ballL1_one_chain_l1_le_idx (b :: rest) (List.cons_ne_nil b rest) hch.2
        ⟨m, hm_lt⟩
      have hmem := mem_ballL1_abs_iff.mp hch.1
      simp only [Prod.fst_sub, Prod.snd_sub, Nat.cast_one] at hmem
      have htri1 := abs_sub_le ((b :: rest)[m]'hm_lt).1 b.1 a.1
      have htri2 := abs_sub_le ((b :: rest)[m]'hm_lt).2 b.2 a.2
      have hcomm1 := abs_sub_comm a.1 b.1
      have hcomm2 := abs_sub_comm a.2 b.2
      have hhead_b : (b :: rest).head (List.cons_ne_nil b rest) = b := rfl
      have hhead_a : (a :: b :: rest).head (List.cons_ne_nil a _) = a := rfl
      rw [hhead_b] at ih
      simp only [Fin.getElem_fin] at ih
      simp only [Fin.getElem_fin, List.getElem_cons_succ, hhead_a, Nat.cast_add, Nat.cast_one]
      linarith

private lemma exists_idx_fst_eq_of_ballL1_one (k : ℤ) :
    ∀ (γ : List (ℤ × ℤ)) (hγ : γ ≠ []),
      γ.IsChain (fun u v ↦ u - v ∈ ballL1 1) →
      k ≤ (γ.head hγ).1 → (γ.getLast hγ).1 ≤ k →
      ∃ i : Fin γ.length, (γ[i]).1 = k
  | [], hγ, _, _, _ => absurd rfl hγ
  | [a], _, _, h1, h2 => ⟨⟨0, by simp⟩, by simp at h1 h2 ⊢; omega⟩
  | a :: b :: rest, _, hch, h1, h2 => by
    rw [List.isChain_cons_cons] at hch
    by_cases ha : a.1 = k
    · exact ⟨⟨0, by simp⟩, ha⟩
    · have hmem := mem_ballL1_abs_iff.mp hch.1
      simp only [Prod.fst_sub, Prod.snd_sub, Nat.cast_one] at hmem
      have hab : |a.1 - b.1| ≤ 1 := by linarith [abs_nonneg (a.2 - b.2)]
      have hhead : (a :: b :: rest).head (List.cons_ne_nil a _) = a := rfl
      rw [hhead] at h1
      have hkb : k ≤ b.1 := by have := abs_le.mp hab; omega
      have hlast : (b :: rest).getLast (List.cons_ne_nil b rest) =
          (a :: b :: rest).getLast (List.cons_ne_nil a _) := rfl
      obtain ⟨j, hj⟩ := exists_idx_fst_eq_of_ballL1_one k (b :: rest) (List.cons_ne_nil b rest)
        hch.2 hkb (hlast ▸ h2)
      exact ⟨⟨j.1 + 1, by simp only [List.length_cons]; omega⟩, by simpa using hj⟩

private lemma stateAt_errataGHConfig_ne_red {coin : ℤ × ℤ → Bool} {s : ℝ}
    (hs0 : 0 ≤ s) (hs30 : s ≤ 30) {z : ℤ × ℤ} (hz : z.1 ≤ 30) :
    stateAt (horizNbhd 1) (ballL1 1) (1 / 4) errataGHConfig coin s z ≠ .red := by
  intro hred
  obtain ⟨γ, hγ, hhead, hlast, hch, hlen, ks, _, _, _, _, _, hnb⟩ :=
    exists_red_chain_of_stateAt_eq_red (by norm_num : (0 : ℝ) < 1 / 4) hs0 hred
  have hhead_pt : γ.head hγ = (50, 0) := errataGHConfig_eq_red_iff.mp hhead
  obtain ⟨i, hi⟩ := exists_idx_fst_eq_of_ballL1_one 30 γ hγ hch
    (by rw [hhead_pt]; norm_num) (by rw [hlast]; exact hz)
  have hnb_i : errataGHConfig (γ[i]) ≠ .blue := by
    have := hnb (γ[i]) (List.getElem_mem i.2) 0
    simpa [stateAt_zero] using this
  have hy_gt : 201 ≤ |(γ[i]).2| := by
    by_contra hle
    exact hnb_i (errataGHConfig_eq_blue_iff.mpr ⟨hi, by omega⟩)
  have hl1 := ballL1_one_chain_l1_le_idx γ hγ hch i
  rw [hhead_pt, hi] at hl1
  simp only [Fin.getElem_fin, sub_zero] at hl1 hy_gt
  norm_num at hl1
  have hi_le : (i.1 : ℤ) ≤ ((γ.length - 1 : ℕ) : ℤ) := by have := i.2; omega
  have hfl : ⌊s / (1 / 4 : ℝ)⌋₊ ≤ 120 := Nat.floor_le_of_le (by linarith)
  omega

/-- Erratum 1 disproof (`lem:red wins`, `eq:GH`): for `r = 1/4`, `ε = 1`, `p = 1/100`, `ρ = 1`,
`τ = 1`, the configuration `errataGHConfig` satisfies both events `G` and `H` literally as
printed, yet `(0, 0)` becomes `.blue` and never `.red` for every coin assignment. -/
theorem erratum_lemRedWins_GH_false :
    let r : ℝ := 1 / 4
    let ε : ℝ := 1
    let p : ℝ := 1 / 100
    let ρ : ℕ := 1
    let τ : ℕ := 1
    (∀ u : ℤ, |(u : ℝ)| ≤ ε * (τ : ℝ) * r / p → errataGHConfig (u, 0) ≠ .blue) ∧
    (∃ x y : ℤ, 0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ ε / (2 * p) ∧ 0 ≤ (y : ℝ) ∧
      (y : ℝ) ≤ ε / Real.sqrt p ∧ errataGHConfig (x, y) = .red ∧
      ∀ u v : ℤ, |(u - x : ℝ)| ≤ 2 * ε * (τ : ℝ) * r / Real.sqrt p →
        0 ≤ (v : ℝ) → (v : ℝ) ≤ ε / Real.sqrt p → errataGHConfig (u, v) ≠ .blue) ∧
    (∀ coin : ℤ × ℤ → Bool,
      eventuallyBlue (horizNbhd τ) (ballL1 ρ) r errataGHConfig coin (0, 0) ∧
      ¬ eventuallyRed (horizNbhd τ) (ballL1 ρ) r errataGHConfig coin (0, 0)) := by
  intro r ε p ρ τ
  have hsq : Real.sqrt p = 1 / 10 := by
    rw [show p = (1 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_⟩
  · intro u hu hblue
    have hu_le : |(u : ℝ)| ≤ 25 := by dsimp only [ε, τ, r, p] at hu; norm_num at hu; exact hu
    have hu_int : u ≤ 25 := Int.cast_le.mp (le_trans (le_abs_self _) hu_le)
    have h30 := (errataGHConfig_eq_blue_iff.mp hblue).1
    omega
  · refine ⟨50, 0, by norm_num, by norm_num, by norm_num, by rw [hsq]; norm_num,
      by simp, fun u v huv _ _ hblue ↦ ?_⟩
    rw [hsq] at huv
    have huv' : |(u : ℝ) - 50| ≤ 5 := by
      dsimp only [ε, τ, r] at huv; norm_num at huv; exact huv
    have hu_ge : (45 : ℝ) ≤ (u : ℝ) := by linarith [(abs_le.mp huv').1]
    have h30' := (errataGHConfig_eq_blue_iff.mp hblue).1
    dsimp only at h30'
    rw [h30'] at hu_ge
    norm_num at hu_ge
  · intro coin
    have hblue_step : ∀ k : ℕ, k ≤ 30 →
        stateAt (horizNbhd 1) (ballL1 1) (1 / 4) errataGHConfig coin (k : ℝ)
          ((30 - (k : ℤ)), 0) = .blue := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hk_blue := ih (by omega)
        have hplus : ((30 - ((k + 1 : ℕ) : ℤ), (0 : ℤ)) + unitE1) = (30 - (k : ℤ), 0) := by
          ext <;> simp [unitE1_def]; omega
        refine stateAt_eq_blue_of_no_red_step (by norm_num : (0 : ℝ) < 1 / 4)
          (Nat.succ_pos k) (by exact_mod_cast Nat.lt_succ_self k) le_rfl
          (by simp [horizNbhd_def, unitE1_def]) (hplus ▸ hk_blue)
          (fun hred ↦ by
            have := Prod.mk.inj (errataGHConfig_eq_red_iff.mp hred)
            omega)
          fun y hy s' hs0 hs_lt ↦ ?_
        have hy_abs := mem_ballL1_abs_iff.mp hy
        simp only [Nat.cast_one] at hy_abs
        have hs30 : s' ≤ 30 := by
          have hk30 : ((k + 1 : ℕ) : ℝ) ≤ 30 := by exact_mod_cast hk
          linarith
        have hx_le : ((30 - ((k + 1 : ℕ) : ℤ), (0 : ℤ)) + y).1 ≤ 30 := by
          simp only [Prod.fst_add]
          have := abs_le.mp (show |y.1| ≤ 1 by linarith [abs_nonneg y.2])
          omega
        exact stateAt_errataGHConfig_ne_red hs0 hs30 hx_le
    have hb0 : eventuallyBlue (horizNbhd τ) (ballL1 ρ) r errataGHConfig coin (0, 0) := by
      refine ⟨30, by norm_num, ?_⟩
      dsimp only [τ, ρ, r]
      simpa using hblue_step 30 le_rfl
    exact ⟨hb0, fun hred ↦
      not_eventuallyBlue_and_eventuallyRed (by norm_num : (0 : ℝ) < 1 / 4) ⟨hb0, hred⟩⟩

end ErratumGH

section ErratumBlockingS

/-- Combined two-layer continuous blue bar barrier (`ℓ = 0, 1`) with shift `S₁` on layer `1`. -/
noncomputable def twoLayerContBlue (α : ℝ) (m : ℕ) (S₁ : ℝ) : Set (ℝ × ℝ) :=
  contBlueBars (blockingG α m 0) (blockingH α m 0) m ∪
    ((fun z : ℝ × ℝ ↦ (z.1 + S₁, z.2 + (m : ℝ))) ''
      contBlueBars (blockingG α m 1) (blockingH α m 1) m)

/-- Definitional expansion of `twoLayerContBlue`. -/
lemma twoLayerContBlue_def (α : ℝ) (m : ℕ) (S₁ : ℝ) :
    twoLayerContBlue α m S₁ =
      contBlueBars (blockingG α m 0) (blockingH α m 0) m ∪
        ((fun z : ℝ × ℝ ↦ (z.1 + S₁, z.2 + (m : ℝ))) ''
          contBlueBars (blockingG α m 1) (blockingH α m 1) m) := by rfl

/-- Membership characterization for `twoLayerContBlue`. -/
@[simp, grind =] lemma mem_twoLayerContBlue_iff {α : ℝ} {m : ℕ} {S₁ : ℝ} {z : ℝ × ℝ} :
    z ∈ twoLayerContBlue α m S₁ ↔
      z ∈ contBlueBars (blockingG α m 0) (blockingH α m 0) m ∨
        (z.1 - S₁, z.2 - (m : ℝ)) ∈ contBlueBars (blockingG α m 1) (blockingH α m 1) m := by
  rw [twoLayerContBlue_def, Set.mem_union, Set.mem_image]
  constructor
  · rintro (h | ⟨w, hw, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (by simpa using hw)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨(z.1 - S₁, z.2 - (m : ℝ)), h, by ext <;> simp⟩

/-- Erratum 2 disproof (`blockingS` off-by-one typo `ℓ ≥ 1`): for `α = 1`, `m = 3` and unshifted
`S₁ = 0`, the HV-path `[(0, 0), (-11 / 64, 0), (-11 / 64, 6)]` avoids both layers of bars and
reaches height `6 = 2m` with length `11 / 64 < blockingH 1 3 0 + blockingH 1 3 1 = 9 / 32`. -/
theorem erratum_blockingS_ge_one_escape :
    let γ : List (ℝ × ℝ) := [(0, 0), (-11 / 64, 0), (-11 / 64, 6)]
    IsHVPath γ ∧ γ.head (by simp) ∈ contRedInit (blockingF 1 3 0) ∧
      AvoidsSet γ (twoLayerContBlue 1 3 0) ∧ 6 ≤ (γ.getLast (by simp)).2 ∧
      contLen 1 γ < blockingH 1 3 0 + blockingH 1 3 1 := by
  intro γ
  have hx_lt : ∀ w : ℝ × ℝ, w.1 = -11 / 64 → w ∉ twoLayerContBlue 1 3 0 := by
    intro w hw1 hw_mem
    rw [mem_twoLayerContBlue_iff, mem_contBlueBars_iff, mem_contBlueBars_iff] at hw_mem
    rcases hw_mem with ⟨k, hk1, _, _⟩ | ⟨k, hk1, _, _⟩
    · have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg k.1
      rw [blockingG_zero, blockingH_zero, hw1] at hk1
      linarith
    · have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg k.1
      rw [blockingG_succ, blockingG_zero, blockingH_succ, blockingH_zero, compLambda_def, hw1]
        at hk1
      norm_num at hk1
      linarith
  refine ⟨by simp [γ], by simp [γ, blockingF_def], ?_, by simp [γ], ?_⟩
  · dsimp only [γ]
    rw [avoidsSet_cons_cons, avoidsSet_cons_cons, avoidsSet_singleton]
    refine ⟨?_, ?_, hx_lt (-11 / 64, 6) rfl⟩
    · rw [Set.disjoint_left]
      intro w hw hblue
      have hw2 := snd_eq_of_mem_hvSeg (u := (0, 0)) (v := (-11 / 64, 0)) rfl hw
      rw [mem_twoLayerContBlue_iff, mem_contBlueBars_iff, mem_contBlueBars_iff] at hblue
      rcases hblue with ⟨k, _, _, hk2⟩ | ⟨k, _, _, hk2⟩
      · have : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg k.1
        linarith
      · have : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg k.1
        dsimp only at hk2
        linarith
    · rw [Set.disjoint_left]
      intro w hw hblue
      exact hx_lt w (fst_eq_of_mem_hvSeg (u := (-11 / 64, 0)) (v := (-11 / 64, 6)) rfl hw) hblue
  · simp [γ, contLen_apply, blockingH_def, compLambda_def]
    norm_num

private lemma hvSeg_subset_left_of_mem {u v w : ℝ × ℝ} (hw : w ∈ hvSeg u v) :
    hvSeg u w ⊆ hvSeg u v := by
  rcases hw with ⟨s, ⟨hs0, hs1⟩, rfl⟩
  rintro z ⟨t, ⟨ht0, ht1⟩, rfl⟩
  refine ⟨t * s, ⟨mul_nonneg ht0 hs0, (mul_le_of_le_one_left hs0 ht1).trans hs1⟩, ?_⟩
  ext <;> dsimp only <;> ring

private lemma hvSeg_subset_right_of_mem {u v w : ℝ × ℝ} (hw : w ∈ hvSeg u v) :
    hvSeg w v ⊆ hvSeg u v := by
  rcases hw with ⟨s, ⟨hs0, hs1⟩, rfl⟩
  rintro z ⟨t, ⟨ht0, ht1⟩, rfl⟩
  refine ⟨s + t - s * t, ⟨by nlinarith, by nlinarith⟩, ?_⟩
  ext <;> dsimp only <;> ring

private lemma split_isHVPath_at_height (M : ℝ) {blue : Set (ℝ × ℝ)} :
    ∀ (γ : List (ℝ × ℝ)) (hγ : IsHVPath γ),
      AvoidsSet γ blue →
      (γ.head hγ.nonempty).2 < M →
      M ≤ (γ.getLast hγ.nonempty).2 →
      ∃ (γ₁ γ₂ : List (ℝ × ℝ)) (hγ₁ : IsHVPath γ₁) (hγ₂ : IsHVPath γ₂) (xM : ℝ),
        γ₁.head hγ₁.nonempty = γ.head hγ.nonempty ∧
        γ₁.getLast hγ₁.nonempty = (xM, M) ∧
        γ₂.head hγ₂.nonempty = (xM, M) ∧
        γ₂.getLast hγ₂.nonempty = γ.getLast hγ.nonempty ∧
        AvoidsSet γ₁ blue ∧ AvoidsSet γ₂ blue ∧
        hvHorizLen γ₁ + hvHorizLen γ₂ = hvHorizLen γ
  | [], hγ, _, _, _ => absurd rfl hγ.nonempty
  | [u], _, _, hstart, hend => by simp at hstart hend; linarith
  | u :: v :: rest, hγ, hav, hstart, hend => by
    rw [isHVPath_cons_cons] at hγ
    rw [avoidsSet_cons_cons] at hav
    rcases hγ with ⟨hstep, hrest⟩
    rcases hav with ⟨hdisj, hav_rest⟩
    by_cases hvM : M ≤ v.2
    · have huv : u.2 < v.2 := lt_of_lt_of_le hstart hvM
      have hu1 : u.1 = v.1 := hstep.resolve_right huv.ne
      let w : ℝ × ℝ := (u.1, M)
      have hw_mem : w ∈ hvSeg u v := mem_hvSeg_of_between_snd hstep hstart.le hvM huv
      have hγ₁ : IsHVPath [u, w] := by simp [w]
      have hγ₂ : IsHVPath (w :: v :: rest) :=
        (isHVPath_cons_cons w v rest).mpr ⟨Or.inl hu1, hrest⟩
      have hav₁ : AvoidsSet [u, w] blue :=
        (avoidsSet_cons_cons u w [] blue).mpr
          ⟨hdisj.mono_left (hvSeg_subset_left_of_mem hw_mem),
           (avoidsSet_singleton w blue).mpr (Set.disjoint_left.mp hdisj hw_mem)⟩
      have hav₂ : AvoidsSet (w :: v :: rest) blue :=
        (avoidsSet_cons_cons w v rest blue).mpr
          ⟨hdisj.mono_left (hvSeg_subset_right_of_mem hw_mem), hav_rest⟩
      refine ⟨[u, w], w :: v :: rest, hγ₁, hγ₂, u.1, rfl, rfl, rfl, rfl, hav₁, hav₂, ?_⟩
      simp [w, hu1]
    · have hv_lt : v.2 < M := lt_of_not_ge hvM
      obtain ⟨γ₁', γ₂', hγ₁', hγ₂', xM, h1h, h1l, h2h, h2l, hav₁', hav₂', hlen'⟩ :=
        split_isHVPath_at_height M (v :: rest) hrest hav_rest hv_lt hend
      obtain ⟨v', tail, hγ₁_eq⟩ := List.exists_cons_of_ne_nil hγ₁'.nonempty
      have hv'_eq : v' = v := by simpa [hγ₁_eq] using h1h
      rw [hv'_eq] at hγ₁_eq
      rw [hγ₁_eq] at hγ₁' hav₁' hlen'
      have h1l' : (v :: tail).getLast (List.cons_ne_nil v tail) = (xM, M) := by
        simpa [hγ₁_eq] using h1l
      have hγ₁ : IsHVPath (u :: v :: tail) :=
        (isHVPath_cons_cons u v tail).mpr ⟨hstep, hγ₁'⟩
      have hav₁ : AvoidsSet (u :: v :: tail) blue :=
        (avoidsSet_cons_cons u v tail blue).mpr ⟨hdisj, hav₁'⟩
      refine ⟨u :: v :: tail, γ₂', hγ₁, hγ₂', xM, rfl, h1l', h2h, h2l, hav₁, hav₂', ?_⟩
      rw [hvHorizLen_cons_cons, hvHorizLen_cons_cons, add_assoc]
      exact congrArg (|v.1 - u.1| + ·) hlen'

/-- Repaired two-layer continuous barrier lower bound (`blockingS` starting at `ℓ = 0`): with
`S₁ = blockingS α m 1 = -blockingH α m 0`, any avoiding HV-path from
`contRedInit (blockingF α m 0)` to height `≥ 2 * m` has length at least
`α * (blockingH α m 0 + blockingH α m 1)`. -/
theorem repaired_two_layer_contBarrier {α : ℝ} {m : ℕ} (hα : 0 ≤ α) (hm1 : 1 ≤ m)
    (hm2 : 2 < α * (m : ℝ)) {γ : List (ℝ × ℝ)} (hγ : IsHVPath γ)
    (hhead : γ.head hγ.nonempty ∈ contRedInit (blockingF α m 0))
    (hav : AvoidsSet γ (twoLayerContBlue α m (blockingS α m 1)))
    (hend : 2 * (m : ℝ) ≤ (γ.getLast hγ.nonempty).2) :
    α * (blockingH α m 0 + blockingH α m 1) ≤ contLen α γ := by
  have hm_pos : 0 < m := hm1
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hh0 : 0 ≤ blockingH α m 0 := (blockingH_pos hm2 0).le
  have hh1 : 0 ≤ blockingH α m 1 := (blockingH_pos hm2 1).le
  have hf1 : 0 ≤ blockingF α m 1 := (blockingF_pos hm2 1).le
  have hhead_snd : (γ.head hγ.nonempty).2 < (m : ℝ) := by
    rw [(mem_contRedInit_iff.mp hhead).2]; exact hm_real_pos
  have hend_m : (m : ℝ) ≤ (γ.getLast hγ.nonempty).2 := by linarith
  obtain ⟨γ₁, γ₂, hγ₁, hγ₂, xM, h1h, h1l, h2h, h2l, hav₁, hav₂, hlen⟩ :=
    split_isHVPath_at_height (m : ℝ) γ hγ hav hhead_snd hend_m
  have hav₁' : AvoidsSet γ₁ (contBlueBars (blockingG α m 0) (blockingH α m 0) m) :=
    hav₁.mono fun _ hz ↦ mem_twoLayerContBlue_iff.mpr (Or.inl hz)
  have hlayer0 := contBarrier_length_ge hα hh0 hm1 (blocking_consistency α m 0) hγ₁
    (h1h ▸ hhead) hav₁' (by rw [h1l])
  rw [h1l] at hlayer0
  let S₁ : ℝ := blockingS α m 1
  let f₁ : ℝ := blockingF α m 1
  let g₁ : ℝ := blockingG α m 1
  let h₁ : ℝ := blockingH α m 1
  have hS₁_eq : S₁ = -blockingH α m 0 := by
    dsimp only [S₁]; rw [blockingS_succ, blockingS_zero, zero_sub]
  have hS₁f₁_eq : S₁ + f₁ = blockingF α m 0 + blockingH α m 0 := by
    dsimp only [S₁, f₁]; rw [blockingS_add_blockingF_succ, blockingS_zero, zero_add]
  let a : Fin m → ℝ := fun k ↦ S₁ + (k.1 : ℝ) * g₁ - (k.1 + 1 : ℝ) * h₁
  let b : Fin m → ℝ := fun k ↦ S₁ + ((k.1 : ℝ) + 1) * g₁ - (k.1 + 1 : ℝ) * h₁
  let y : Fin m → ℝ := fun k ↦ (k.1 + 1 : ℝ) + (m : ℝ)
  have hm_cast : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm1
  have hb_last : S₁ + f₁ + h₁ - 0 ≤ b ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩ := by
    dsimp only [b]; rw [hm_cast]
    have hc := blocking_consistency α m 1
    dsimp only [f₁, g₁, h₁] at hc ⊢; linarith
  have hgap : ∀ k : Fin m, ∀ hk : k.1 + 1 < m, h₁ ≤ b k - a ⟨k.1 + 1, hk⟩ := by
    intro k hk; dsimp only [a, b]; push_cast; ring_nf; exact le_rfl
  have hy : ∀ k : Fin m, ∀ hk : k.1 + 1 < m, y k ≤ y ⟨k.1 + 1, hk⟩ := by
    intro k hk; dsimp only [y]; push_cast; linarith
  have hbars : ∀ k : Fin m, Set.Icc (a k) (b k) ×ˢ ({y k} : Set ℝ) ⊆
      twoLayerContBlue α m S₁ := by
    intro k z hz
    rw [mem_twoLayerContBlue_iff]
    refine Or.inr (mem_contBlueBars_iff.mpr ⟨k, ?_, ?_, ?_⟩)
    · have := hz.1.1; dsimp only [a] at this; dsimp only; linarith
    · have := hz.1.2; dsimp only [b] at this; dsimp only; linarith
    · have hz2 := Set.mem_singleton_iff.mp hz.2
      dsimp only [y] at hz2; dsimp only; linarith
  have hlayer1 := contBarrier_potential hm_pos (L := S₁) (R := S₁ + f₁)
    (L' := S₁ - h₁) (R' := S₁ + f₁ + h₁) (hEff := h₁) (δ₀ := 0) (δ₁ := 0)
    (by linarith) hh1 (by linarith) (by linarith) le_rfl le_rfl
    (by simp [a]) hb_last hgap hy hγ₂ hav₂ hbars
    (by rw [h2h]; dsimp only [y]; norm_num)
    (by rw [h2l]; dsimp only [y]; rw [hm_cast]; linarith)
  rw [h2h, max_self, mul_zero, sub_zero, hS₁f₁_eq, hS₁_eq] at hlayer1
  have hlayer1' : α * h₁ ≤
      α * intervalDist xM (-blockingH α m 0) (blockingF α m 0 + blockingH α m 0) +
        contLen α γ₂ := by
    have hpot : h₁ ≤ intervalDist xM (-blockingH α m 0) (blockingF α m 0 + blockingH α m 0) +
        hvHorizLen γ₂ := by
      have hnn := intervalDist_nonneg (γ₂.getLast hγ₂.nonempty).1
        (-blockingH α m 0 - h₁) (blockingF α m 0 + blockingH α m 0 + h₁)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hpot hα
    rw [mul_add, ← contLen_apply] at hmul
    exact hmul
  have hlen_sum : contLen α γ₁ + contLen α γ₂ = contLen α γ := by
    rw [contLen_apply, contLen_apply, contLen_apply, ← mul_add, hlen]
  linarith

end ErratumBlockingS

section ErratumRhoGeTwo

/-- Erratum 4a (Section 4, untruncated `blockingBoolInd`): for any `ρ ≥ 2`, `layerBoxHeight`
drops strictly below `ρ` from some layer `ℓ₀` onward, so untruncated `blockingBoolInd` fails
identically for every configuration `β` and `rightGap (blockingBoolInd ...)` has integral `⊤`. -/
theorem erratum_untruncated_blocking_empty_of_two_le {ρ m : ℕ} (hρ : 2 ≤ ρ)
    {α αBar L : ℝ} (hα : 0 < α) (_hαBar : α < αBar) (hm : 2 / α < (m : ℝ)) (_hL : 0 < L)
    (k : ℤ) (BpU : unitInterval) :
    (∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, layerBoxHeight L α m ℓ < (ρ : ℤ) ∧
      (∀ (c : ℤ × ℤ) (β : ℤ × ℤ → Bool), ¬ IsSuccessfulLayerBool L α αBar m ρ ℓ c β) ∧
      ∀ (i : ℕ) (c : ℤ × ℤ),
        (bernoulliHomMeasure (ℤ × ℤ) BpU).real
          {β | ¬ IsSuccessfulBoxBool L α αBar m ρ ℓ i c β} = 1) ∧
    (∀ β : ℤ × ℤ → Bool,
      ¬ blockingBoolInd L α αBar m ρ k β ∧ rightGap (blockingBoolInd L α αBar m ρ) k β = ⊤) ∧
    ∫⁻ β, ((rightGap (blockingBoolInd L α αBar m ρ) k β : ℕ∞) : ℝ≥0∞)
      ∂(bernoulliHomMeasure (ℤ × ℤ) BpU) = ⊤ := by
  have hm2 : 2 < α * (m : ℝ) := (div_lt_iff₀' hα).mp hm
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
    rw [hm0, Nat.cast_zero, mul_zero] at hm2; linarith
  have hlam : 1 < compLambda α m := one_lt_compLambda hα hm
  have hlam_pos : 0 < compLambda α m := zero_lt_one.trans hlam
  have hsq_gt : 1 < Real.sqrt (compLambda α m) := by
    nlinarith [Real.sq_sqrt hlam_pos.le, Real.sqrt_nonneg (compLambda α m)]
  obtain ⟨ℓ₀, hℓ₀⟩ := pow_unbounded_of_one_lt L hsq_gt
  have hlayer_fail : ∀ ℓ ≥ ℓ₀, layerBoxHeight L α m ℓ < (ρ : ℤ) ∧
      (∀ (c : ℤ × ℤ) (β : ℤ × ℤ → Bool), ¬ IsSuccessfulLayerBool L α αBar m ρ ℓ c β) ∧
      ∀ (i : ℕ) (c : ℤ × ℤ),
        (bernoulliHomMeasure (ℤ × ℤ) BpU).real
          {β | ¬ IsSuccessfulBoxBool L α αBar m ρ ℓ i c β} = 1 := by
    intro ℓ hℓ
    have hpow_le : (Real.sqrt (compLambda α m)) ^ ℓ₀ ≤ (Real.sqrt (compLambda α m)) ^ ℓ :=
      pow_le_pow_right₀ hsq_gt.le hℓ
    have hrpow_eq : (compLambda α m) ^ ((ℓ : ℝ) / 2) = (Real.sqrt (compLambda α m)) ^ ℓ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hlam_pos.le]
      congr 1; ring
    have hL_lt : L < (compLambda α m) ^ ((ℓ : ℝ) / 2) := by
      rw [hrpow_eq]; exact lt_of_lt_of_le hℓ₀ hpow_le
    have hdiv_lt : L / (compLambda α m) ^ ((ℓ : ℝ) / 2) < 1 :=
      (div_lt_one (Real.rpow_pos_of_pos hlam_pos _)).mpr hL_lt
    have hH_le_one : layerBoxHeight L α m ℓ ≤ 1 := by
      rw [layerBoxHeight_def]
      exact Int.ceil_le.mpr (by simpa using hdiv_lt.le)
    have hH_lt_ρ : layerBoxHeight L α m ℓ < (ρ : ℤ) := by
      have h2ρ : (2 : ℤ) ≤ (ρ : ℤ) := by exact_mod_cast hρ
      omega
    have hbox_fail : ∀ (i : ℕ) (c : ℤ × ℤ) (β : ℤ × ℤ → Bool),
        ¬ IsSuccessfulBoxBool L α αBar m ρ ℓ i c β := by
      intro i c β hbox
      rcases (isSuccessfulBoxBool_def L α αBar m ρ ℓ i c β).mp hbox with
        ⟨y₀, hy1, hy2, _⟩
      have hdiff := boxYHi_def L α m ℓ i
      omega
    refine ⟨hH_lt_ρ, fun c β hlay ↦ hbox_fail 0 c β (hlay 0 hm_pos), fun i c ↦ ?_⟩
    rw [show {β : ℤ × ℤ → Bool | ¬ IsSuccessfulBoxBool L α αBar m ρ ℓ i c β} = Set.univ from
      Set.eq_univ_iff_forall.mpr fun β ↦ hbox_fail i c β]
    exact probReal_univ
  have hblk_fail : ∀ (k' : ℤ) (β : ℤ × ℤ → Bool), ¬ blockingBoolInd L α αBar m ρ k' β := by
    intro k' β hblk
    rw [blockingBoolInd_iff, isSuccessfulBlockingBool_def] at hblk
    exact (hlayer_fail ℓ₀ le_rfl).2.1 _ β (hblk ℓ₀)
  have hgap_top : ∀ β : ℤ × ℤ → Bool,
      rightGap (blockingBoolInd L α αBar m ρ) k β = ⊤ := fun β ↦
    (rightGap_eq_top_iff _ _ _).mpr fun n ↦ hblk_fail (k + (n : ℤ)) β
  refine ⟨⟨ℓ₀, hlayer_fail⟩, fun β ↦ ⟨hblk_fail k β, hgap_top β⟩, ?_⟩
  simp_rw [hgap_top, ENat.toENNReal_top, lintegral_const, measure_univ, mul_one]

end ErratumRhoGeTwo

section ErratumActivationWidth

private lemma erratum_activation_wBp_ge_const {c α αBar B C L p : ℝ} {m ℓ : ℕ}
    (hα : 0 < α) (hαBar : α < αBar) (hm : 2 / α < (m : ℝ))
    (hB : 0 < B) (hp : 0 < p) (hℓ : 1 ≤ ℓ)
    (hBC : c * (compLambda α m * (α / 2)) ≤ (αBar - α) * blockingH α m 0 * B * C)
    (hthresh : C / p ≤ L * blockingG α m ℓ) :
    c ≤ (L * actWidth α αBar m ℓ) * B * p ∧
      c ≤ (rescale L (actWidth α αBar m ℓ) : ℝ) * B * p := by
  have hm2 : 2 < α * (m : ℝ) := (div_lt_iff₀' hα).mp hm
  have hlam : 1 < compLambda α m := one_lt_compLambda hα hm
  have hlam_pos : 0 < compLambda α m := zero_lt_one.trans hlam
  have hh0_pos : 0 < blockingH α m 0 := blockingH_pos hm2 0
  have hcoeff_pos : 0 < compLambda α m * (α / 2) := mul_pos hlam_pos (half_pos hα)
  have hAB_pos : 0 < (αBar - α) * blockingH α m 0 * B :=
    mul_pos (mul_pos (sub_pos.mpr hαBar) hh0_pos) hB
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, ℓ = j + 1 := ⟨ℓ - 1, (Nat.sub_add_cancel hℓ).symm⟩
  have hratio : compLambda α m * (α / 2) * actWidth α αBar m (j + 1) =
      (αBar - α) * blockingH α m 0 * blockingG α m (j + 1) := by
    rw [actWidth_succ, blockingH_eq_const_mul_blockingF, blockingF_def, blockingG_def, pow_succ']
    ring
  have hCp : C ≤ L * blockingG α m (j + 1) * p := (div_le_iff₀ hp).mp hthresh
  have h1 : c * (compLambda α m * (α / 2)) ≤
      (compLambda α m * (α / 2)) * ((L * actWidth α αBar m (j + 1)) * B * p) := by
    calc c * (compLambda α m * (α / 2))
      _ ≤ (αBar - α) * blockingH α m 0 * B * C := hBC
      _ ≤ (αBar - α) * blockingH α m 0 * B * (L * blockingG α m (j + 1) * p) :=
          mul_le_mul_of_nonneg_left hCp hAB_pos.le
      _ = L * B * p * ((αBar - α) * blockingH α m 0 * blockingG α m (j + 1)) := by ring
      _ = L * B * p * (compLambda α m * (α / 2) * actWidth α αBar m (j + 1)) := by rw [hratio]
      _ = (compLambda α m * (α / 2)) * ((L * actWidth α αBar m (j + 1)) * B * p) := by ring
  have hw_ge : c ≤ (L * actWidth α αBar m (j + 1)) * B * p :=
    (mul_le_mul_iff_right₀ hcoeff_pos).mp (by linarith)
  have hres_ge : (L * actWidth α αBar m (j + 1)) * B * p ≤
      (rescale L (actWidth α αBar m (j + 1)) : ℝ) * B * p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_rescale L _) hB.le) hp.le
  exact ⟨hw_ge, hw_ge.trans hres_ge⟩

/-- Erratum 4b (Section 4, threshold activation-width product): at any threshold blocking layer
`L * g_ℓ ≥ C / p`, the activation-width product `(L * actWidth α αBar m ℓ) * B * p` (and its
integer rescaling) is at least `1` whenever `(αBar - α) * h₀ * B * C ≥ λ * (α / 2)`, refuting
`w * B * p < 1`. -/
theorem erratum_activation_wBp_ge_one {α αBar B C L p : ℝ} {m ℓ : ℕ}
    (hα : 0 < α) (hαBar : α < αBar) (hm : 2 / α < (m : ℝ))
    (hB : 0 < B) (_hC : 0 < C) (_hL : 0 < L) (hp : 0 < p) (hℓ : 1 ≤ ℓ)
    (hBC : compLambda α m * (α / 2) ≤ (αBar - α) * blockingH α m 0 * B * C)
    (hthresh : C / p ≤ L * blockingG α m ℓ) :
    1 ≤ (L * actWidth α αBar m ℓ) * B * p ∧
      1 ≤ (rescale L (actWidth α αBar m ℓ) : ℝ) * B * p :=
  erratum_activation_wBp_ge_const hα hαBar hm hB hp hℓ (by linarith) hthresh

/-- Uniform Erratum 4b witness: for `α = 1/4`, `αBar = 1/2`, `m = 9`, `B = 1`, `C = 100`, and
every `0 < p ≤ 1` with `L = p ^ (-2 / 3)`, the first layer `ℓ` with `C / p ≤ L * blockingG α m ℓ`
satisfies `1 ≤ ℓ`, `L * blockingG α m ℓ ≤ compLambda α m * (C / p)`, and
`2 ≤ (rescale L (actWidth α αBar m ℓ) : ℝ) * B * p`. -/
theorem erratum_activation_wBp_gt_two_witness :
    let α : ℝ := 1 / 4
    let αBar : ℝ := 1 / 2
    let m : ℕ := 9
    let B : ℝ := 1
    let C : ℝ := 100
    ∀ p : ℝ, 0 < p → p ≤ 1 →
      let L := p ^ (-(2 : ℝ) / 3)
      ∃ ℓ : ℕ, 1 ≤ ℓ ∧ C / p ≤ L * blockingG α m ℓ ∧
        L * blockingG α m ℓ ≤ compLambda α m * (C / p) ∧
        2 ≤ (rescale L (actWidth α αBar m ℓ) : ℝ) * B * p := by
  classical
  intro α αBar m B C p hp hp1 L
  have hα : 0 < α := by dsimp only [α]; norm_num
  have hαBar : α < αBar := by dsimp only [α, αBar]; norm_num
  have hm : 2 / α < (m : ℝ) := by dsimp only [α, m]; norm_num
  have hlam : 1 < compLambda α m := one_lt_compLambda hα hm
  have hL : 0 < L := Real.rpow_pos_of_pos hp _
  have hex : ∃ n : ℕ, C / p ≤ L * blockingG α m n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((C / p) / (L * (α / 2))) hlam
    refine ⟨n, ?_⟩
    rw [blockingG_def, ← mul_assoc]
    exact (div_lt_iff₀' (mul_pos hL (half_pos hα))).mp hn |>.le
  let ℓ := Nat.find hex
  have hℓ_spec : C / p ≤ L * blockingG α m ℓ := Nat.find_spec hex
  have hL_le_inv : L ≤ 1 / p := by
    dsimp only [L]
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hp hp1 (by norm_num)
  have h0_lt : L * blockingG α m 0 < C / p := by
    rw [blockingG_zero]
    have hmul := mul_le_mul_of_nonneg_right hL_le_inv (half_pos hα).le
    have hinv_lt : (1 / p) * (α / 2) < C / p := by
      have hrew : (1 / p) * (α / 2) = (α / 2) / p := by ring
      rw [hrew]
      exact div_lt_div_of_pos_right (by dsimp only [α, C]; norm_num) hp
    linarith
  have hℓ_pos : 1 ≤ ℓ := Nat.pos_of_ne_zero fun h0 ↦ by
    have hspec0 : C / p ≤ L * blockingG α m 0 := h0 ▸ hℓ_spec
    linarith
  have hpred_lt : L * blockingG α m (ℓ - 1) < C / p :=
    lt_of_not_ge (Nat.find_min hex (Nat.sub_lt hℓ_pos zero_lt_one))
  have hupper : L * blockingG α m ℓ ≤ compLambda α m * (C / p) := by
    have hsucc : blockingG α m ℓ = compLambda α m * blockingG α m (ℓ - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hℓ_pos, blockingG_succ]
    rw [hsucc]
    nlinarith [zero_lt_one.trans hlam]
  have hBC : 2 * (compLambda α m * (α / 2)) ≤ (αBar - α) * blockingH α m 0 * B * C := by
    dsimp only [α, αBar, m, B, C]
    rw [compLambda_def, blockingH_zero]
    norm_num
  have hge2 := (erratum_activation_wBp_ge_const hα hαBar hm zero_lt_one hp hℓ_pos hBC hℓ_spec).2
  exact ⟨ℓ, hℓ_pos, hℓ_spec, hupper, hge2⟩

end ErratumActivationWidth

end Papers.arxiv_2405_14723
