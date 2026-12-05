module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Michael. J Neely,
   "Multi-Player Resource-Sharing Games with Fair Reward Allocation", arXiv:2402.05300 (v4),
   https://arxiv.org/abs/2402.05300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05300.ThreePlayerSingleton

/-!
# Three-Player Singleton Case-1 Opponent Best-Response Property (Section III-B, Lemma 6)

Formalization of Lemma 6 (`\label{lemma:kind_of_nash}`, `main.tex:610-737`) for the three-player
singleton resource-sharing game ($m = 3, r = 1$) in Case 1 ($V_v > U_u$) of Theorem 2 from Mevan
Wijewardena and Michael J. Neely, *Multi-Player Resource-Sharing Games with Fair Reward
Allocation* (`arXiv:2402.05300v4`), together with a concrete non-degenerate intended-domain
witness ($n = 3, E = (5, 4, 3)$), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_05300.threePlayerMixedReward`,
  `Papers.arxiv_2402_05300.threePlayerMixedReward_symm`,
  `Papers.arxiv_2402_05300.threePlayerMixedReward_pure_right`,
  `Papers.arxiv_2402_05300.threePlayerMixedReward_pure_left_right`:
  expected reward of a focal player against two independent opponents in the three-player
  singleton game.
- `Papers.arxiv_2402_05300.expectedUtility_threePlayerSingletonOpt_assignPair_zero_one`,
  `Papers.arxiv_2402_05300.isMinOn_assignPair_zero_one_threePlayerSingletonOpt`,
  `Papers.arxiv_2402_05300.threePlayerMixedReward_player2_le`,
  `Papers.arxiv_2402_05300.threePlayerMixedReward_player3_le`,
  `Papers.arxiv_2402_05300.lemma6_threePlayerSingleton_bestResponse`:
  Lemma 6: in Case 1 ($V_v > U_u$), pure opponent actions
  $(e_1, e_2)$ enforce player 1's worst case and neither player 2 nor player 3 has a profitable
  unilateral deviation in $\Delta_n$.
- `Papers.arxiv_2402_05300.threePlayer_singleton_case1_bestResponse_witness`:
  concrete intended-domain verification on $n = 3, E = (5, 4, 3)$.

## Source correspondence

- Section III-B, Lemma 6 (`\label{lemma:kind_of_nash}`, `main.tex:610-737`).
-/

public section

namespace Papers.arxiv_2402_05300

/-! ### Opponent Best-Response Property in the $V_v > U_u$ Regime -/

/-- Expected reward of a focal player using mixed strategy `q` against two independent opponents
using mixed strategies `r` and `s` in the three-player singleton game: on resource `k`, the focal
player shares with both opponents with probability `r k * s k`, with one opponent with probability
`r k * (1 - s k) + (1 - r k) * s k`, and with neither with probability `(1 - r k) * (1 - s k)`. -/
noncomputable def threePlayerMixedReward {n : ℕ} (E : Fin n → ℝ)
    (q r s : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k : Fin n, q k * E k *
    (r k * s k / 3 + (r k * (1 - s k) + (1 - r k) * s k) / 2 + (1 - r k) * (1 - s k))

/-- Symmetry of `threePlayerMixedReward` in the two opponent strategies `r` and `s`. -/
theorem threePlayerMixedReward_symm {n : ℕ} (E : Fin n → ℝ)
    (q r s : EuclideanSpace ℝ (Fin n)) :
    threePlayerMixedReward E q r s = threePlayerMixedReward E q s r := by
  unfold threePlayerMixedReward
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Expansion of `threePlayerMixedReward` when the second opponent plays the pure strategy
`EuclideanSpace.single j₀ 1` on resource `j₀`. -/
theorem threePlayerMixedReward_pure_right {n : ℕ} (E : Fin n → ℝ)
    (q r : EuclideanSpace ℝ (Fin n)) (j₀ : Fin n) :
    threePlayerMixedReward E q r (EuclideanSpace.single j₀ (1 : ℝ)) =
      q j₀ * (r j₀ * E j₀ / 3 + (1 - r j₀) * E j₀ / 2) +
        ∑ k ∈ Finset.univ.erase j₀, q k * (r k * E k / 2 + (1 - r k) * E k) := by
  unfold threePlayerMixedReward
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
  congr 1
  · simp only [EuclideanSpace.single, PiLp.single_eq_same]; ring
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hne : k ≠ j₀ := (Finset.mem_erase.mp hk).1
    simp [EuclideanSpace.single, PiLp.single_eq_of_ne, hne]; ring

private theorem threePlayerMixedReward_pure_right_eq_sum {n : ℕ} (E : Fin n → ℝ)
    (q r : EuclideanSpace ℝ (Fin n)) (j₀ : Fin n) :
    threePlayerMixedReward E q r (EuclideanSpace.single j₀ (1 : ℝ)) =
      ∑ k : Fin n,
        q k * (if k = j₀ then E k / 2 - r k * E k / 6 else E k - r k * E k / 2) := by
  rw [threePlayerMixedReward_pure_right, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
  congr 1
  · simp only [↓reduceIte]; ring
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hne : k ≠ j₀ := (Finset.mem_erase.mp hk).1
    simp only [hne, ↓reduceIte]; ring

/-- Closed-form evaluation of `threePlayerMixedReward` when the focal player plays the pure
strategy on `i₀` and the second opponent plays the pure strategy on a distinct resource
`j₀ ≠ i₀`. -/
theorem threePlayerMixedReward_pure_left_right {n : ℕ} (E : Fin n → ℝ)
    (r : EuclideanSpace ℝ (Fin n)) {i₀ j₀ : Fin n} (hij : i₀ ≠ j₀) :
    threePlayerMixedReward E (EuclideanSpace.single i₀ (1 : ℝ)) r
        (EuclideanSpace.single j₀ (1 : ℝ)) =
      E i₀ - r i₀ * E i₀ / 2 := by
  rw [threePlayerMixedReward_pure_right_eq_sum,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hzero : ∑ k ∈ Finset.univ.erase i₀,
      EuclideanSpace.single i₀ (1 : ℝ) k *
        (if k = j₀ then E k / 2 - r k * E k / 6 else E k - r k * E k / 2) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hne : k ≠ i₀ := (Finset.mem_erase.mp hk).1
      simp [EuclideanSpace.single, PiLp.single_eq_of_ne, hne]
  rw [hzero, add_zero]
  simp only [EuclideanSpace.single, PiLp.single_eq_same, hij, ↓reduceIte, one_mul]

/-- In the $V_v > U_u$ regime, placing one opponent on resource $0$ and the other on resource $1$
achieves the exact worst-case expected utility of `threePlayerSingletonOpt`. -/
theorem expectedUtility_threePlayerSingletonOpt_assignPair_zero_one {n : ℕ} (hn : 2 ≤ n)
    {E : Fin n → ℝ} (hE : ∀ k, 0 < E k)
    (hCase1 : seqU E (argmaxU (by omega) E) < seqV E (argmaxV hn E)) :
    expectedUtility E (threePlayerSingletonOpt hn E) (assignPair ⟨0, by omega⟩ ⟨1, hn⟩) =
      worstCaseUtility 3 1 E (threePlayerSingletonOpt hn E) := by
  have hp : threePlayerSingletonOpt hn E = p22OptCase1 E (argmaxV hn E) := by
    rw [threePlayerSingletonOpt_def]; simp only [hCase1, ↓reduceIte]
  have hab : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, hn⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  rw [hp, expectedUtility_assignPair E _ hab,
    worstCaseUtility_p22OptCase1 hn hE (one_le_argmaxV hn E),
    ← f2Obj_p22OptCase1 hn hE (one_le_argmaxV hn E), f2Obj_def]
  have hsum : (∑ k : Fin n, E k * p22OptCase1 E (argmaxV hn E) k) =
      ∑ k : Fin n, p22OptCase1 E (argmaxV hn E) k * E k :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hsum]; ring

/-- In the $V_v > U_u$ regime, `assignPair 0 1` minimizes player 1's expected utility over
`actionSet n 2 1` when player 1 plays `threePlayerSingletonOpt`. -/
theorem isMinOn_assignPair_zero_one_threePlayerSingletonOpt {n : ℕ} (hn : 2 ≤ n)
    {E : Fin n → ℝ} (hE : ∀ k, 0 < E k)
    (hCase1 : seqU E (argmaxU (by omega) E) < seqV E (argmaxV hn E)) :
    IsMinOn (expectedUtility E (threePlayerSingletonOpt hn E)) (actionSet n 2 1)
      (assignPair ⟨0, by omega⟩ ⟨1, hn⟩) := by
  intro x hx
  change expectedUtility E (threePlayerSingletonOpt hn E) (assignPair ⟨0, by omega⟩ ⟨1, hn⟩) ≤
    expectedUtility E (threePlayerSingletonOpt hn E) x
  rw [expectedUtility_threePlayerSingletonOpt_assignPair_zero_one hn hE hCase1]
  exact worstCaseUtility_le_expectedUtility E (threePlayerSingletonOpt hn E) hx

private theorem card_filter_Icc_fin_local {n : ℕ} (c : ℕ) (w : Fin n) :
    (Finset.univ.filter (fun k : Fin n ↦ c ≤ k.1 ∧ k ≤ w)).card = w.1 + 1 - c := by
  have himg : (Finset.univ.filter (fun k : Fin n ↦ c ≤ k.1 ∧ k ≤ w)).image Fin.val =
      Finset.Icc c w.1 := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
      Finset.mem_Icc]
    exact ⟨fun ⟨_, ⟨h1, h2⟩, h3⟩ ↦ h3 ▸ ⟨h1, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨m, Nat.lt_of_le_of_lt h2 w.2⟩, ⟨h1, h2⟩, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Icc]

private theorem seqVDenom_split_zero {n : ℕ} (hn : 0 < n) (E : Fin n → ℝ) (v : Fin n) :
    seqVDenom E v = 1 / E ⟨0, hn⟩ + ∑ k : Fin n with 1 ≤ k.1 ∧ k ≤ v, 1 / E k := by
  have h1 := seqUDenom_eq hn E v
  have h2 := seqUDenom_eq_add_seqVDenom hn E v
  have h3 : 3 / E ⟨0, hn⟩ = 2 / E ⟨0, hn⟩ + 1 / E ⟨0, hn⟩ := by ring
  linarith

private theorem seqVDenom_ge_prefix_zero {n : ℕ} (hn : 0 < n) {E : Fin n → ℝ}
    (hE : ∀ k, 0 < E k) (hanti : Antitone E) (v : Fin n) :
    ((v.1 : ℝ) + 1) / E ⟨0, hn⟩ ≤ seqVDenom E v := by
  have hcard : (Finset.univ.filter (fun k : Fin n ↦ k ≤ v)).card = v.1 + 1 := by
    have h := card_filter_Icc_fin_local 0 v
    have hfilt : Finset.univ.filter (fun k : Fin n ↦ 0 ≤ k.1 ∧ k ≤ v) =
        Finset.univ.filter (fun k : Fin n ↦ k ≤ v) := by
      ext k; simp
    rw [hfilt, Nat.sub_zero] at h; exact h
  rw [seqVDenom_def]
  calc ((v.1 : ℝ) + 1) / E ⟨0, hn⟩
      = ∑ _k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≤ v), 1 / E ⟨0, hn⟩ := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
    _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≤ v), 1 / E k :=
        Finset.sum_le_sum fun k _ ↦
          one_div_le_one_div_of_le (hE k) (hanti (Fin.le_def.mpr (Nat.zero_le _)))

private theorem seqVDenom_tail_ge_one {n : ℕ} (hn : 2 ≤ n) {E : Fin n → ℝ}
    (hE : ∀ k, 0 < E k) (hanti : Antitone E) {v : Fin n} (hv1 : 1 ≤ v.1) :
    (v.1 : ℝ) / E ⟨1, hn⟩ ≤ ∑ k : Fin n with 1 ≤ k.1 ∧ k ≤ v, 1 / E k := by
  have hcard : (Finset.univ.filter (fun k : Fin n ↦ 1 ≤ k.1 ∧ k ≤ v)).card = v.1 := by
    have h := card_filter_Icc_fin_local 1 v; omega
  calc (v.1 : ℝ) / E ⟨1, hn⟩
      = ∑ _k ∈ Finset.univ.filter (fun k : Fin n ↦ 1 ≤ k.1 ∧ k ≤ v), 1 / E ⟨1, hn⟩ := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
    _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 1 ≤ k.1 ∧ k ≤ v), 1 / E k :=
        Finset.sum_le_sum fun k hk ↦
          one_div_le_one_div_of_le (hE k) (hanti (Fin.le_def.mpr (Finset.mem_filter.mp hk).2.1))

private theorem seqVDenom_le_next {n : ℕ} (hn : 2 ≤ n) {E : Fin n → ℝ} (hE : ∀ k, 0 < E k)
    (hv : (argmaxV hn E).1 + 1 < n) :
    seqVDenom E (argmaxV hn E) ≤ ((argmaxV hn E).1 : ℝ) / E ⟨(argmaxV hn E).1 + 1, hv⟩ := by
  let v := argmaxV hn E
  let vNext : Fin n := ⟨v.1 + 1, hv⟩
  have hstep := seqVDenom_step E (show vNext.1 = v.1 + 1 from rfl)
  have hle := seqV_le_argmaxV hn E (j := vNext) (by dsimp [vNext]; omega)
  rw [seqV_def, seqV_def] at hle
  have hDv := seqVDenom_pos hE v
  have hDn := seqVDenom_pos hE vNext
  rw [div_le_div_iff₀ hDn hDv, hstep] at hle
  have hnum : (vNext.1 : ℝ) = (v.1 : ℝ) + 1 := by dsimp [vNext]; push_cast; ring
  rw [hnum] at hle
  have hmul : seqVDenom E v ≤ (v.1 : ℝ) * (1 / E vNext) := by nlinarith
  rw [mul_one_div] at hmul
  exact hmul

private theorem claim1_inv_seqVDenom_le {n : ℕ} (hn : 0 < n) {E : Fin n → ℝ}
    (hE : ∀ k, 0 < E k) (hanti : Antitone E) (v : Fin n) :
    1 / seqVDenom E v ≤ E ⟨0, hn⟩ / ((v.1 : ℝ) + 1) := by
  have hD := seqVDenom_pos hE v
  have hE0 := hE ⟨0, hn⟩
  have hv_pos : (0 : ℝ) < (v.1 : ℝ) + 1 := by positivity
  have h1 := (div_le_iff₀ hE0).mp (seqVDenom_ge_prefix_zero hn hE hanti v)
  rw [div_le_div_iff₀ hD hv_pos]
  linarith

private theorem claim2_next_le_zero {n : ℕ} (hn : 2 ≤ n) {E : Fin n → ℝ}
    (hE : ∀ k, 0 < E k) (hanti : Antitone E) (hv : (argmaxV hn E).1 + 1 < n) :
    E ⟨(argmaxV hn E).1 + 1, hv⟩ ≤
      E ⟨0, by omega⟩ * ((argmaxV hn E).1 : ℝ) / (((argmaxV hn E).1 : ℝ) + 1) := by
  let v := argmaxV hn E
  let vNext : Fin n := ⟨v.1 + 1, hv⟩
  have h_chain : ((v.1 : ℝ) + 1) / E ⟨0, by omega⟩ ≤ (v.1 : ℝ) / E vNext :=
    (seqVDenom_ge_prefix_zero (by omega) hE hanti v).trans (seqVDenom_le_next hn hE hv)
  rw [div_le_div_iff₀ (hE ⟨0, by omega⟩) (hE vNext)] at h_chain
  have hv_pos : (0 : ℝ) < (v.1 : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hv_pos]
  linarith

private theorem claim3_zero_le_one {n : ℕ} (hn : 2 ≤ n) {E : Fin n → ℝ}
    (hE : ∀ k, 0 < E k) (hanti : Antitone E)
    (hCase1 : seqU E (argmaxU (by omega) E) < seqV E (argmaxV hn E)) :
    E ⟨0, by omega⟩ * ((argmaxV hn E).1 : ℝ) / (2 * ((argmaxV hn E).1 : ℝ) - 1) ≤
      E ⟨1, hn⟩ := by
  let v := argmaxV hn E
  have hUV : seqU E v ≤ seqV E v := (seqU_le_argmaxU (by omega) E v).trans hCase1.le
  rw [seqU_def, seqV_def, div_le_div_iff₀ (seqUDenom_pos hE v) (seqVDenom_pos hE v),
    seqUDenom_eq_add_seqVDenom (by omega) E v] at hUV
  push_cast at hUV
  have hD_le : seqVDenom E v ≤ (v.1 : ℝ) * (2 / E ⟨0, by omega⟩) := by nlinarith
  have hsplit := seqVDenom_split_zero (by omega) E v
  have hS_ge := seqVDenom_tail_ge_one hn hE hanti (one_le_argmaxV hn E)
  have hE0 := hE ⟨0, by omega⟩
  have hE1 := hE ⟨1, hn⟩
  have hv1_real : (1 : ℝ) ≤ (v.1 : ℝ) := by exact_mod_cast one_le_argmaxV hn E
  have hden_pos : (0 : ℝ) < 2 * (v.1 : ℝ) - 1 := by linarith
  have h_ineq : (v.1 : ℝ) / E ⟨1, hn⟩ ≤ (2 * (v.1 : ℝ) - 1) / E ⟨0, by omega⟩ := by
    have hrew : (v.1 : ℝ) * (2 / E ⟨0, by omega⟩) - 1 / E ⟨0, by omega⟩ =
        (2 * (v.1 : ℝ) - 1) / E ⟨0, by omega⟩ := by ring
    linarith
  rw [div_le_div_iff₀ hE1 hE0] at h_ineq
  rw [div_le_iff₀ hden_pos]
  linarith

private theorem claim4_next_le_one {n : ℕ} (hn : 2 ≤ n) {E : Fin n → ℝ}
    (hE : ∀ k, 0 < E k) (hanti : Antitone E)
    (hCase1 : seqU E (argmaxU (by omega) E) < seqV E (argmaxV hn E))
    (hv : (argmaxV hn E).1 + 1 < n) :
    E ⟨(argmaxV hn E).1 + 1, hv⟩ ≤
      E ⟨1, hn⟩ * (2 * ((argmaxV hn E).1 : ℝ) - 1) / (2 * ((argmaxV hn E).1 : ℝ)) := by
  let v := argmaxV hn E
  let vNext : Fin n := ⟨v.1 + 1, hv⟩
  have hE0 := hE ⟨0, by omega⟩
  have hE1 := hE ⟨1, hn⟩
  have hEn := hE vNext
  have hv1_real : (1 : ℝ) ≤ (v.1 : ℝ) := by exact_mod_cast one_le_argmaxV hn E
  have hv_pos : (0 : ℝ) < (v.1 : ℝ) := by linarith
  have hden_pos : (0 : ℝ) < 2 * (v.1 : ℝ) - 1 := by linarith
  have hc3 := (div_le_iff₀ hden_pos).mp (claim3_zero_le_one hn hE hanti hCase1)
  have hinv0 : (v.1 : ℝ) / (E ⟨1, hn⟩ * (2 * (v.1 : ℝ) - 1)) ≤ 1 / E ⟨0, by omega⟩ := by
    rw [div_le_div_iff₀ (mul_pos hE1 hden_pos) hE0]; linarith
  have hD_ge : 1 / E ⟨0, by omega⟩ + (v.1 : ℝ) / E ⟨1, hn⟩ ≤ seqVDenom E v := by
    rw [seqVDenom_split_zero (by omega) E v]
    linarith [seqVDenom_tail_ge_one hn hE hanti (one_le_argmaxV hn E)]
  have hD_le := seqVDenom_le_next hn hE hv
  have hcomb : (v.1 : ℝ) * (2 * (v.1 : ℝ)) / (E ⟨1, hn⟩ * (2 * (v.1 : ℝ) - 1)) ≤
      (v.1 : ℝ) / E vNext := by
    have hlhs : (v.1 : ℝ) / (E ⟨1, hn⟩ * (2 * (v.1 : ℝ) - 1)) + (v.1 : ℝ) / E ⟨1, hn⟩ =
        (v.1 : ℝ) * (2 * (v.1 : ℝ)) / (E ⟨1, hn⟩ * (2 * (v.1 : ℝ) - 1)) := by
      have hne1 : E ⟨1, hn⟩ ≠ 0 := hE1.ne'
      have hne2 : 2 * (v.1 : ℝ) - 1 ≠ 0 := hden_pos.ne'
      have hne3 : E ⟨1, hn⟩ * (2 * (v.1 : ℝ) - 1) ≠ 0 := mul_ne_zero hne1 hne2
      rw [div_add_div _ _ hne3 hne1, div_eq_div_iff (mul_ne_zero hne3 hne1) hne3]
      ring
    linarith
  rw [div_le_div_iff₀ (mul_pos hE1 hden_pos) hEn] at hcomb
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (v.1 : ℝ))]
  nlinarith

private theorem claim5_inv_seqVDenom_le_one {n : ℕ} (hn : 2 ≤ n) {E : Fin n → ℝ}
    (hE : ∀ k, 0 < E k) (hanti : Antitone E) :
    1 / seqVDenom E (argmaxV hn E) ≤ E ⟨1, hn⟩ / ((argmaxV hn E).1 : ℝ) := by
  let v := argmaxV hn E
  have hD := seqVDenom_pos hE v
  have hE1 := hE ⟨1, hn⟩
  have hv1_pos : (0 : ℝ) < (v.1 : ℝ) := Nat.cast_pos.mpr (one_le_argmaxV hn E)
  have hD_ge : (v.1 : ℝ) / E ⟨1, hn⟩ ≤ seqVDenom E v := by
    rw [seqVDenom_split_zero (by omega) E v]
    have h0_pos : 0 < 1 / E ⟨0, by omega⟩ := one_div_pos.mpr (hE ⟨0, by omega⟩)
    linarith [seqVDenom_tail_ge_one hn hE hanti (one_le_argmaxV hn E)]
  have h1 := (div_le_iff₀ hE1).mp hD_ge
  rw [div_le_div_iff₀ hD hv1_pos]
  linarith

private theorem pStar_mul_eq_case1 {n : ℕ} (hn : 2 ≤ n) {E : Fin n → ℝ} (hE : ∀ k, 0 < E k)
    (hCase1 : seqU E (argmaxU (by omega) E) < seqV E (argmaxV hn E)) (k : Fin n) :
    threePlayerSingletonOpt hn E k * E k =
      if k ≤ argmaxV hn E then 1 / seqVDenom E (argmaxV hn E) else 0 := by
  have hp : threePlayerSingletonOpt hn E = p22OptCase1 E (argmaxV hn E) := by
    rw [threePlayerSingletonOpt_def]; simp only [hCase1, ↓reduceIte]
  rw [hp, p22OptCase1_apply]
  split_ifs
  · have hEk := (hE k).ne'
    have hD := (seqVDenom_pos hE (argmaxV hn E)).ne'
    field_simp
  · ring

/-- In the $V_v > U_u$ regime under positive non-increasing rewards, when player 1 plays
`threePlayerSingletonOpt` and player 3 plays the pure strategy on resource $1$, player 2 cannot
increase her expected reward by deviating from resource $0$ to any mixed strategy
`q ∈ hypersimplex n 1`. -/
theorem threePlayerMixedReward_player2_le {n : ℕ} (hn : 2 ≤ n) {E : Fin n → ℝ}
    (hE : ∀ k, 0 < E k) (hanti : Antitone E)
    (hCase1 : seqU E (argmaxU (by omega) E) < seqV E (argmaxV hn E))
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ hypersimplex n 1) :
    threePlayerMixedReward E q (threePlayerSingletonOpt hn E)
        (EuclideanSpace.single ⟨1, hn⟩ (1 : ℝ)) ≤
      threePlayerMixedReward E (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ))
        (threePlayerSingletonOpt hn E) (EuclideanSpace.single ⟨1, hn⟩ (1 : ℝ)) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, hn⟩
  let v := argmaxV hn E
  let pStar := threePlayerSingletonOpt hn E
  let C := 1 / seqVDenom E v
  have hab : i0 ≠ i1 := Fin.ne_of_val_ne (by dsimp [i0, i1]; omega)
  have h0v : i0 ≤ v := Fin.le_def.mpr (Nat.zero_le _)
  have h1v : i1 ≤ v := Fin.le_def.mpr (one_le_argmaxV hn E)
  have h0prod : pStar i0 * E i0 = C := by
    dsimp only [pStar, C]; rw [pStar_mul_eq_case1 hn hE hCase1 i0, ite_eq_left h0v]
  have hrhs : threePlayerMixedReward E (EuclideanSpace.single i0 (1 : ℝ)) pStar
      (EuclideanSpace.single i1 (1 : ℝ)) = E i0 - C / 2 := by
    rw [threePlayerMixedReward_pure_left_right E pStar hab, h0prod]
  have hc1 : C ≤ E i0 / ((v.1 : ℝ) + 1) := claim1_inv_seqVDenom_le (by omega) hE hanti v
  have hv1_real : (1 : ℝ) ≤ (v.1 : ℝ) := by exact_mod_cast one_le_argmaxV hn E
  have hterm : ∀ k : Fin n,
      (if k = i1 then E k / 2 - pStar k * E k / 6 else E k - pStar k * E k / 2) ≤
        E i0 - C / 2 := by
    intro k
    by_cases hki1 : k = i1
    · subst hki1
      have h1prod : pStar i1 * E i1 = C := by
        dsimp only [pStar, C]; rw [pStar_mul_eq_case1 hn hE hCase1 i1, ite_eq_left h1v]
      simp only [↓reduceIte, h1prod]
      have hE10 : E i1 ≤ E i0 := hanti (Fin.le_def.mpr (Nat.zero_le _))
      have hC_half : C ≤ E i0 / 2 := hc1.trans
        (div_le_div_of_nonneg_left (hE i0).le (by positivity) (by linarith))
      linarith [hE i0]
    · simp only [hki1, ↓reduceIte]
      by_cases hkv : k ≤ v
      · have hkprod : pStar k * E k = C := by
          dsimp only [pStar, C]; rw [pStar_mul_eq_case1 hn hE hCase1 k, ite_eq_left hkv]
        have hEk0 : E k ≤ E i0 := hanti (Fin.le_def.mpr (Nat.zero_le _))
        linarith
      · have hkprod : pStar k * E k = 0 := by
          dsimp only [pStar]; rw [pStar_mul_eq_case1 hn hE hCase1 k, ite_eq_right hkv]
        have hlt : v.1 + 1 < n := lt_of_le_of_lt (not_le.mp hkv) k.2
        let vNext : Fin n := ⟨v.1 + 1, hlt⟩
        have hEk_le : E k ≤ E vNext :=
          hanti (show vNext ≤ k by change v.1 + 1 ≤ k.1; have := not_le.mp hkv; exact this)
        have hc2 := claim2_next_le_zero hn hE hanti hlt
        have hv_pos : (0 : ℝ) < (v.1 : ℝ) + 1 := by positivity
        have hmul1 : C * ((v.1 : ℝ) + 1) ≤ E i0 := (le_div_iff₀ hv_pos).mp hc1
        have hmul2 : E vNext * ((v.1 : ℝ) + 1) ≤ E i0 * (v.1 : ℝ) := (le_div_iff₀ hv_pos).mp hc2
        have hEvNext_le : E vNext ≤ E i0 - C / 2 := by nlinarith [hE i0]
        linarith
  rw [hrhs, threePlayerMixedReward_pure_right_eq_sum]
  calc ∑ k : Fin n, q k *
        (if k = i1 then E k / 2 - pStar k * E k / 6 else E k - pStar k * E k / 2)
      ≤ ∑ k : Fin n, q k * (E i0 - C / 2) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hterm k) (hq.1 k).1
    _ = (∑ k : Fin n, q k) * (E i0 - C / 2) := (Finset.sum_mul _ _ _).symm
    _ = E i0 - C / 2 := by rw [hq.2, one_mul]

/-- In the $V_v > U_u$ regime under positive non-increasing rewards, when player 1 plays
`threePlayerSingletonOpt` and player 2 plays the pure strategy on resource $0$, player 3 cannot
increase her expected reward by deviating from resource $1$ to any mixed strategy
`q ∈ hypersimplex n 1`. -/
theorem threePlayerMixedReward_player3_le {n : ℕ} (hn : 2 ≤ n) {E : Fin n → ℝ}
    (hE : ∀ k, 0 < E k) (hanti : Antitone E)
    (hCase1 : seqU E (argmaxU (by omega) E) < seqV E (argmaxV hn E))
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ hypersimplex n 1) :
    threePlayerMixedReward E q (threePlayerSingletonOpt hn E)
        (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)) ≤
      threePlayerMixedReward E (EuclideanSpace.single ⟨1, hn⟩ (1 : ℝ))
        (threePlayerSingletonOpt hn E) (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, hn⟩
  let v := argmaxV hn E
  let pStar := threePlayerSingletonOpt hn E
  let C := 1 / seqVDenom E v
  have hba : i1 ≠ i0 := Fin.ne_of_val_ne (by dsimp [i0, i1]; omega)
  have h0v : i0 ≤ v := Fin.le_def.mpr (Nat.zero_le _)
  have h1v : i1 ≤ v := Fin.le_def.mpr (one_le_argmaxV hn E)
  have h1prod : pStar i1 * E i1 = C := by
    dsimp only [pStar, C]; rw [pStar_mul_eq_case1 hn hE hCase1 i1, ite_eq_left h1v]
  have hrhs : threePlayerMixedReward E (EuclideanSpace.single i1 (1 : ℝ)) pStar
      (EuclideanSpace.single i0 (1 : ℝ)) = E i1 - C / 2 := by
    rw [threePlayerMixedReward_pure_left_right E pStar hba, h1prod]
  have hC_pos : 0 < C := one_div_pos.mpr (seqVDenom_pos hE v)
  have hc5 : C ≤ E i1 / (v.1 : ℝ) := claim5_inv_seqVDenom_le_one hn hE hanti
  have hv1_real : (1 : ℝ) ≤ (v.1 : ℝ) := by exact_mod_cast one_le_argmaxV hn E
  have hv_pos : (0 : ℝ) < (v.1 : ℝ) := by linarith
  have hterm : ∀ k : Fin n,
      (if k = i0 then E k / 2 - pStar k * E k / 6 else E k - pStar k * E k / 2) ≤
        E i1 - C / 2 := by
    intro k
    by_cases hki0 : k = i0
    · subst hki0
      have h0prod : pStar i0 * E i0 = C := by
        dsimp only [pStar, C]; rw [pStar_mul_eq_case1 hn hE hCase1 i0, ite_eq_left h0v]
      simp only [↓reduceIte, h0prod]
      have hden_pos : (0 : ℝ) < 2 * (v.1 : ℝ) - 1 := by linarith
      have hc3 := (div_le_iff₀ hden_pos).mp (claim3_zero_le_one hn hE hanti hCase1)
      have hmul5 : C * (v.1 : ℝ) ≤ E i1 := (le_div_iff₀ hv_pos).mp hc5
      nlinarith
    · simp only [hki0, ↓reduceIte]
      by_cases hkv : k ≤ v
      · have hkprod : pStar k * E k = C := by
          dsimp only [pStar, C]; rw [pStar_mul_eq_case1 hn hE hCase1 k, ite_eq_left hkv]
        have hk1 : i1 ≤ k := by
          change 1 ≤ k.1
          have hne : k.1 ≠ 0 := fun h ↦ hki0 (Fin.ext h)
          omega
        have hEk1 : E k ≤ E i1 := hanti hk1
        linarith
      · have hkprod : pStar k * E k = 0 := by
          dsimp only [pStar]; rw [pStar_mul_eq_case1 hn hE hCase1 k, ite_eq_right hkv]
        have hlt : v.1 + 1 < n := lt_of_le_of_lt (not_le.mp hkv) k.2
        let vNext : Fin n := ⟨v.1 + 1, hlt⟩
        have hEk_le : E k ≤ E vNext :=
          hanti (show vNext ≤ k by change v.1 + 1 ≤ k.1; have := not_le.mp hkv; exact this)
        have hc4 := claim4_next_le_one hn hE hanti hCase1 hlt
        have hmul4 : E vNext * (2 * (v.1 : ℝ)) ≤ E i1 * (2 * (v.1 : ℝ) - 1) :=
          (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (v.1 : ℝ))).mp hc4
        have hmul5 : C * (v.1 : ℝ) ≤ E i1 := (le_div_iff₀ hv_pos).mp hc5
        have hEvNext_le : E vNext ≤ E i1 - C / 2 := by nlinarith
        linarith
  rw [hrhs, threePlayerMixedReward_pure_right_eq_sum]
  calc ∑ k : Fin n, q k *
        (if k = i0 then E k / 2 - pStar k * E k / 6 else E k - pStar k * E k / 2)
      ≤ ∑ k : Fin n, q k * (E i1 - C / 2) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hterm k) (hq.1 k).1
    _ = (∑ k : Fin n, q k) * (E i1 - C / 2) := (Finset.sum_mul _ _ _).symm
    _ = E i1 - C / 2 := by rw [hq.2, one_mul]

/-- Combined opponent best-response property for the three-player singleton game in the $V_v > U_u$
regime: against `threePlayerSingletonOpt`, players 2 and 3 choosing resources $0$ and $1$
respectively enforce player 1's worst-case expected utility, and neither player 2 nor player 3 can
increase their expected reward by unilaterally deviating to any mixed strategy in
`hypersimplex n 1`. -/
theorem lemma6_threePlayerSingleton_bestResponse {n : ℕ} (hn : 2 ≤ n) {E : Fin n → ℝ}
    (hE : ∀ k, 0 < E k) (hanti : Antitone E)
    (hCase1 : seqU E (argmaxU (by omega) E) < seqV E (argmaxV hn E)) :
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, hn⟩
    let pStar := threePlayerSingletonOpt hn E
    assignPair i0 i1 ∈ actionSet n 2 1 ∧
      assignPair i0 i1 =
        (fun i : Fin n ↦ if i = i0 then 1 else 0) + (fun i : Fin n ↦ if i = i1 then 1 else 0) ∧
      IsMinOn (expectedUtility E pStar) (actionSet n 2 1) (assignPair i0 i1) ∧
      (∀ q ∈ hypersimplex n 1,
        threePlayerMixedReward E q pStar (EuclideanSpace.single i1 (1 : ℝ)) ≤
          threePlayerMixedReward E (EuclideanSpace.single i0 (1 : ℝ)) pStar
            (EuclideanSpace.single i1 (1 : ℝ))) ∧
      (∀ q ∈ hypersimplex n 1,
        threePlayerMixedReward E q pStar (EuclideanSpace.single i0 (1 : ℝ)) ≤
          threePlayerMixedReward E (EuclideanSpace.single i1 (1 : ℝ)) pStar
            (EuclideanSpace.single i0 (1 : ℝ))) := by
  dsimp only
  have hab : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, hn⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  exact ⟨assignPair_mem_actionSet hab,
    funext fun k ↦ assignPair_eq_add_ite hab k,
    isMinOn_assignPair_zero_one_threePlayerSingletonOpt hn hE hCase1,
    fun _ hq ↦ threePlayerMixedReward_player2_le hn hE hanti hCase1 hq,
    fun _ hq ↦ threePlayerMixedReward_player3_le hn hE hanti hCase1 hq⟩

/-- Concrete non-degenerate intended-domain verification of the Case-1 opponent best-response
profile on $n = 3$ resources with $E = (5, 4, 3)$, where $\vec{p}^* = (12/47, 15/47, 20/47)$,
player 1's worst-case expected utility is $120/47$, player 2's best-response expected reward is
$205/47$, and player 3's best-response expected reward is $158/47$. -/
theorem threePlayer_singleton_case1_bestResponse_witness :
    let E : Fin 3 → ℝ := ![5, 4, 3]
    let pStar := threePlayerSingletonOpt (by decide) E
    pStar = !₂[12 / 47, 15 / 47, 20 / 47] ∧
      expectedUtility E pStar (assignPair 0 1) = 120 / 47 ∧
      IsMinOn (expectedUtility E pStar) (actionSet 3 2 1) (assignPair 0 1) ∧
      threePlayerMixedReward E (EuclideanSpace.single 0 (1 : ℝ)) pStar
        (EuclideanSpace.single 1 (1 : ℝ)) = 205 / 47 ∧
      threePlayerMixedReward E (EuclideanSpace.single 1 (1 : ℝ)) pStar
        (EuclideanSpace.single 0 (1 : ℝ)) = 158 / 47 ∧
      (∀ q ∈ hypersimplex 3 1,
        threePlayerMixedReward E q pStar (EuclideanSpace.single 1 (1 : ℝ)) ≤ 205 / 47) ∧
      (∀ q ∈ hypersimplex 3 1,
        threePlayerMixedReward E q pStar (EuclideanSpace.single 0 (1 : ℝ)) ≤ 158 / 47) := by
  dsimp only
  set E : Fin 3 → ℝ := ![5, 4, 3]
  set pStar := threePlayerSingletonOpt (by decide) E
  obtain ⟨hE, hanti, _, hV2, hCase1, hmax⟩ := threePlayer_singleton_case1_witness
  have hV1 : seqV E 1 = 20 / 9 := by
    rw [seqV_def, seqVDenom_def, Finset.sum_filter, Fin.sum_univ_three]
    norm_num [E, Fin.le_def]
  have hv_eq : argmaxV (by decide) E = 2 := by
    have hv1 := one_le_argmaxV (by decide) E
    have hge := seqV_le_argmaxV (by decide) E (j := 2) (by decide)
    have hfin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := fun i ↦ by fin_cases i <;> simp
    rcases hfin3 (argmaxV (by decide) E) with h | h | h
    · rw [h] at hv1; norm_num at hv1
    · rw [h, hV1, hV2] at hge; linarith
    · exact h
  have hD2 : seqVDenom E 2 = 47 / 60 := by
    rw [seqVDenom_def, Finset.sum_filter, Fin.sum_univ_three]
    norm_num [E, Fin.le_def]
  have hpStar : pStar = !₂[12 / 47, 15 / 47, 20 / 47] := by
    have hp : pStar = p22OptCase1 E 2 := by
      dsimp only [pStar]
      rw [threePlayerSingletonOpt_def, ite_eq_left hCase1, hv_eq]
    rw [hp]
    ext i
    fin_cases i <;> simp [p22OptCase1_apply, hD2, E] <;> norm_num
  have hexp : expectedUtility E pStar (assignPair 0 1) = 120 / 47 := by
    have h1 := expectedUtility_threePlayerSingletonOpt_assignPair_zero_one (by decide) hE hCase1
    have h2 := worstCaseUtility_threePlayerSingletonOpt (by decide) hE
    have h3 := maximinUtility_three_one_eq (by decide) hE hanti
    change expectedUtility E pStar (assignPair 0 1) = worstCaseUtility 3 1 E pStar at h1
    rw [h1, h2, ← h3, hmax]
  have hmin : IsMinOn (expectedUtility E pStar) (actionSet 3 2 1) (assignPair 0 1) :=
    isMinOn_assignPair_zero_one_threePlayerSingletonOpt (by decide) hE hCase1
  have hr2 : threePlayerMixedReward E (EuclideanSpace.single 0 (1 : ℝ)) pStar
      (EuclideanSpace.single 1 (1 : ℝ)) = 205 / 47 := by
    rw [threePlayerMixedReward_pure_left_right E pStar (by decide), hpStar]
    norm_num [E]
  have hr3 : threePlayerMixedReward E (EuclideanSpace.single 1 (1 : ℝ)) pStar
      (EuclideanSpace.single 0 (1 : ℝ)) = 158 / 47 := by
    rw [threePlayerMixedReward_pure_left_right E pStar (by decide), hpStar]
    norm_num [E]
  refine ⟨hpStar, hexp, hmin, hr2, hr3, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rw [← hr2]
    exact threePlayerMixedReward_player2_le (by decide) hE hanti hCase1 hq
  · rw [← hr3]
    exact threePlayerMixedReward_player3_le (by decide) hE hanti hCase1 hq

end Papers.arxiv_2402_05300

end
