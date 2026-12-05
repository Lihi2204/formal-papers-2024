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

public import Papers.arxiv_2402_05300.Formulation
public import Papers.arxiv_2402_05300.TwoPlayerCandidates

/-!
# Two-Player General-$r$ Candidate Dominance Lemmas: Cases 1 and 4 (Appendix E)

Formalization of the active index-set structural bounds, cross-candidate objective-difference
identities, and Appendix E Dominance Lemmas 17 and 20 (`\label{lemma:comes_from_A1}` and
`\label{lemma:comes_from_A4}`) for the two-player general-$r$ resource-sharing linear program
$(\text{P-}1, 2, \dots, r)$ from Mevan Wijewardena and Michael J. Neely, *Multi-Player
Resource-Sharing Games with Fair Reward Allocation* (`arXiv:2402.05300v4`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2402_05300.isGoodTriplet_of_mem_setX1`,
  `Papers.arxiv_2402_05300.isBadTriplet_add_one_of_mem_setX1`,
  `Papers.arxiv_2402_05300.mul_partialInvSum_lt_tripletDelta_of_mem_setX1`,
  `Papers.arxiv_2402_05300.tripletDelta_pos_of_mem_setX1`,
  `Papers.arxiv_2402_05300.tripletDelta_bounds_of_mem_setX2`,
  `Papers.arxiv_2402_05300.tripletDelta_bounds_of_mem_setX3`:
  triplet inequalities for active index pairs in $\mathcal{X}_1$, $\mathcal{X}_2$, and
  $\mathcal{X}_3$.
- `Papers.arxiv_2402_05300.candP1_max_div_le_resReward_right`,
  `Papers.arxiv_2402_05300.candP1_max_resReward_add_one_div_two_le`,
  `Papers.arxiv_2402_05300.candP1_max_div_le_resReward_div_two`,
  `Papers.arxiv_2402_05300.candP1_max_resReward_add_one_le_div`,
  `Papers.arxiv_2402_05300.candP1_dominance_bounds`:
  Lemma 17 dominance bounds when $\vec{p}^{1,a,c}$ maximizes $z$ over $\mathcal{A}$.
- `Papers.arxiv_2402_05300.candP0_max_resReward_add_one_le`:
  Lemma 20 dominance bound $E_{r+1} \le E_r / 2$ when $\vec{p}^0$ maximizes $z$ over $\mathcal{A}$.

## Source correspondence

- Appendix E, Lemma 17 (`\label{lemma:comes_from_A1}`,
  `main.tex:1677-1834`): `candP1_max_div_le_resReward_right`,
  `candP1_max_resReward_add_one_div_two_le`, `candP1_max_div_le_resReward_div_two`,
  `candP1_max_resReward_add_one_le_div`, `candP1_dominance_bounds`.
- Appendix E, Lemma 20 (`\label{lemma:comes_from_A4}`, `main.tex:2193-2210`):
  `candP0_max_resReward_add_one_le`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2402_05300

/-! ### Active index set structural bounds (`setX1`, `setX2`, `setX3`) -/

/-- Index order $a < r < b \le c \le n$ for $(a, c) \in \mathcal{X}_1$ and
$b = \min\{h(a, c), c\}$. -/
theorem mem_setX1_bounds {n r : ℕ} {E : Fin n → ℝ} {a c : ℕ} (hmem : (a, c) ∈ setX1 r E) :
    a < r ∧ r < min (tripletH r E a c) c ∧ min (tripletH r E a c) c ≤ c ∧ c ≤ n := by
  rcases (mem_setX1_iff r E a c).mp hmem with ⟨ha, hcIcc, hH⟩
  rw [Finset.mem_Icc] at hcIcc
  exact ⟨ha, lt_min hH (by omega), Nat.min_le_right _ _, hcIcc.2⟩

/-- For $(a, c) \in \mathcal{X}_1$ and $b = \min\{h(a, c), c\}$, $(a, b, c)$ is a good-triplet. -/
theorem isGoodTriplet_of_mem_setX1 {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {a c : ℕ} (hmem : (a, c) ∈ setX1 r E) :
    IsGoodTriplet r E a (min (tripletH r E a c) c) c := by
  rcases (mem_setX1_iff r E a c).mp hmem with ⟨ha, hcIcc, hH⟩
  rw [Finset.mem_Icc] at hcIcc
  have hgoodH := isGoodTriplet_tripletH hE hAnti ha hH
  have hHle := tripletH_le_n (n := n) (r := r) (by omega) E a c
  have hb1 : r + 1 ≤ min (tripletH r E a c) c := le_min (by omega) hcIcc.1
  exact hgoodH.mono_mid hE hAnti ha hb1 (Nat.min_le_left _ _) hHle

/-- For $(a, c) \in \mathcal{X}_1$ with $b = \min\{h(a, c), c\} < c$, $(a, b + 1, c)$ is a
bad-triplet. -/
theorem isBadTriplet_add_one_of_mem_setX1 {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {a c : ℕ} (hmem : (a, c) ∈ setX1 r E)
    (hbc : min (tripletH r E a c) c < c) :
    IsBadTriplet r E a (min (tripletH r E a c) c + 1) c := by
  rcases (mem_setX1_iff r E a c).mp hmem with ⟨ha, hcIcc, _⟩
  rw [Finset.mem_Icc] at hcIcc
  have hHlt : tripletH r E a c < c := by
    by_contra hge
    have : min (tripletH r E a c) c = c := Nat.min_eq_right (by omega)
    omega
  rw [Nat.min_eq_left hHlt.le]
  exact isBadTriplet_tripletH_add_one hE hAnti ha (lt_of_lt_of_le hHlt hcIcc.2)

/-- Strict upper bound $E_{b+1} S_{a+1,b} < \delta$ under Assumption **A2** when
$(a, c) \in \mathcal{X}_1$ and $b = \min\{h(a, c), c\} < c$. -/
theorem mul_partialInvSum_lt_tripletDelta_of_mem_setX1 {n r : ℕ} {E : Fin n → ℝ}
    (hE : IsPosReward E) (hAnti : Antitone E) (hA2 : SatisfiesA2 r E) {a c : ℕ}
    (hmem : (a, c) ∈ setX1 r E) (hbc : min (tripletH r E a c) c < c) :
    let b := min (tripletH r E a c) c
    resReward E (b + 1) * partialInvSum E (a + 1) b < tripletDelta r a b c := by
  dsimp only
  set b := min (tripletH r E a c) c
  obtain ⟨ha, hrb, _, hcn⟩ := mem_setX1_bounds hmem
  have hbad := isBadTriplet_add_one_of_mem_setX1 hE hAnti hmem hbc
  have hb1Icc : b + 1 ∈ Finset.Icc (r + 1) n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hlt := (isBadTriplet_iff_lt hA2 ha hb1Icc).mp hbad
  have hmul := mul_partialInvSum_eq_add_one hE (a := a + 1) (b := b + 1)
    (by omega) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hmul
  have hdel : tripletDelta r a (b + 1) c = tripletDelta r a b c + 1 := by
    rw [tripletDelta_def, tripletDelta_def]; push_cast; ring
  linarith

/-- Positivity $\delta > 0$ for $(a, c) \in \mathcal{X}_1$ and $b = \min\{h(a, c), c\}$. -/
theorem tripletDelta_pos_of_mem_setX1 {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {a c : ℕ} (hmem : (a, c) ∈ setX1 r E) :
    let b := min (tripletH r E a c) c
    0 < tripletDelta r a b c := by
  dsimp only
  set b := min (tripletH r E a c) c
  obtain ⟨ha, hrb, hbc, hcn⟩ := mem_setX1_bounds hmem
  rcases eq_or_lt_of_le hbc with heq | hlt
  · rw [show b = c from heq, tripletDelta_def]
    have : (a : ℝ) < (r : ℝ) := Nat.cast_lt.mpr ha
    linarith
  · have hbad := isBadTriplet_add_one_of_mem_setX1 hE hAnti hmem hlt
    rw [isBadTriplet_def] at hbad
    have hmul := mul_partialInvSum_eq_add_one hE (a := a + 1) (b := b + 1)
      (by omega) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hmul
    have hdel : tripletDelta r a (b + 1) c = tripletDelta r a b c + 1 := by
      rw [tripletDelta_def, tripletDelta_def]; push_cast; ring
    have hEb1 : 0 < resReward E (b + 1) := resReward_pos hE (by omega) (by omega)
    have hS : 0 < partialInvSum E (a + 1) b := partialInvSum_pos hE (by omega) (by omega) (by omega)
    nlinarith

/-- Two-sided $\delta$ bounds $E_b S_{a+1,b} - 1 < \delta < E_b S_{a+1,b}$ for
$(a, b) \in \mathcal{X}_2$ and $c = e(a, b)$ under Assumption **A2**. -/
theorem tripletDelta_bounds_of_mem_setX2 {n r : ℕ} {E : Fin n → ℝ} (hA2 : SatisfiesA2 r E)
    {a b : ℕ} (hmem : (a, b) ∈ setX2 r E) :
    let c := tripletE r E a b
    resReward E b * partialInvSum E (a + 1) b - 1 < tripletDelta r a b c ∧
      tripletDelta r a b c < resReward E b * partialInvSum E (a + 1) b := by
  dsimp only
  rcases (mem_setX2_iff r E a b).mp hmem with ⟨ha, hbIcc, hbc, hcn⟩
  have hb1 : r + 1 ≤ b := (Finset.mem_Icc.mp hbIcc).1
  have hgood := isGoodTriplet_tripletE (r := r) (E := E) (a := a) (b := b) hcn
  have hbad := isBadTriplet_tripletE_sub_one (r := r) (E := E) (a := a) (b := b) (by omega)
  have hlt := (isBadTriplet_iff_lt hA2 ha hbIcc).mp hbad
  have hdel : tripletDelta r a b (tripletE r E a b - 1) =
      tripletDelta r a b (tripletE r E a b) + 1 := by
    rw [tripletDelta_def, tripletDelta_def, Nat.cast_sub (by omega), Nat.cast_one]; ring
  rw [isGoodTriplet_def] at hgood
  exact ⟨by linarith, hgood⟩

/-- Two-sided $\delta$ bounds $E_b S_{a,b} - 1 < \delta < E_b S_{a+1,b}$ for
$(b, c) \in \mathcal{X}_3$ and $a = g(b, c)$ under Assumption **A2**. -/
theorem tripletDelta_bounds_of_mem_setX3 {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) (hA2 : SatisfiesA2 r E) {b c : ℕ} (hmem : (b, c) ∈ setX3 r E) :
    let a := tripletG r E b c
    resReward E b * partialInvSum E a b - 1 < tripletDelta r a b c ∧
      tripletDelta r a b c < resReward E b * partialInvSum E (a + 1) b := by
  dsimp only
  rcases (mem_setX3_iff r E b c).mp hmem with ⟨hbIcc, _, _, ha0, har⟩
  rcases Finset.mem_Icc.mp hbIcc with ⟨hb1, hbn⟩
  have hgood := isGoodTriplet_tripletG hE hAnti hb1 hbn har
  have hbad := isBadTriplet_tripletG_sub_one hE hAnti hb1 hbn ha0
  have hlt := (isBadTriplet_iff_lt hA2 (a := tripletG r E b c - 1) (by omega) hbIcc).mp hbad
  have ha1 : tripletG r E b c - 1 + 1 = tripletG r E b c := by omega
  rw [ha1] at hlt
  have hdel : tripletDelta r (tripletG r E b c - 1) b c =
      tripletDelta r (tripletG r E b c) b c + 1 := by
    rw [tripletDelta_def, tripletDelta_def, Nat.cast_sub ha0, Nat.cast_one]; ring
  rw [isGoodTriplet_def] at hgood
  exact ⟨by linarith, hgood⟩

/-! ### Algebraic objective-difference identities -/

private theorem sum_Icc_add_right (f : ℕ → ℝ) {u v : ℕ} (huv : u ≤ v + 1) :
    (∑ i ∈ Finset.Icc u (v + 1), f i) = (∑ i ∈ Finset.Icc u v, f i) + f (v + 1) := by
  have hIcc : Finset.Icc u (v + 1) = insert (v + 1) (Finset.Icc u v) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : v + 1 ∉ Finset.Icc u v := by rw [Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert hnotmem, add_comm]

private theorem sum_Icc_sub_right (f : ℕ → ℝ) {u v : ℕ} (hv : 1 ≤ v) (huv : u ≤ v) :
    (∑ i ∈ Finset.Icc u v, f i) = (∑ i ∈ Finset.Icc u (v - 1), f i) + f v := by
  have h1 : v = v - 1 + 1 := by omega
  conv_lhs => rw [h1]
  rw [sum_Icc_add_right f (by omega), ← h1]

private theorem sum_Icc_add_left (f : ℕ → ℝ) {u v : ℕ} (huv : u ≤ v) :
    (∑ i ∈ Finset.Icc u v, f i) = f u + ∑ i ∈ Finset.Icc (u + 1) v, f i := by
  have hIcc : Finset.Icc u v = insert u (Finset.Icc (u + 1) v) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : u ∉ Finset.Icc (u + 1) v := by rw [Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert hnotmem]

private theorem obj_candP1_r_sub_one_sub_candP0 {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    {b : ℕ} (hr : 1 ≤ r) (hb : min (tripletH r E (r - 1) b) b = b) (hrb : r < b) (hbn : b ≤ n) :
    twoPlayerLP1Obj r E (candP1 r E (r - 1) b) - twoPlayerLP1Obj r E (candP0 n r) =
      tripletTheta r (r - 1) b / partialInvSum E r b - resReward E r / 2 := by
  rw [twoPlayerLP1Obj_candP1_eq hE hb (by omega) hrb hbn, twoPlayerLP1Obj_candP0 (by omega) E]
  have hr1 : r - 1 + 1 = r := by omega
  have hdel : tripletDelta r (r - 1) b b = 1 := by
    rw [tripletDelta_def, Nat.cast_sub hr, Nat.cast_one]; ring
  have hemp : Finset.Icc (b + 1) b = ∅ := Finset.Icc_eq_empty (by omega)
  rw [hr1, hdel, hemp, Finset.sum_empty, sum_Icc_sub_right _ hr hr]
  ring

private theorem obj_candP1_same_b_step_c {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    {a b c : ℕ} (hb1 : min (tripletH r E a c) c = b)
    (hb2 : min (tripletH r E a (c + 1)) (c + 1) = b) (ha : a < r) (hrb : r < b) (hbc : b ≤ c)
    (hcn : c + 1 ≤ n) :
    twoPlayerLP1Obj r E (candP1 r E a c) - twoPlayerLP1Obj r E (candP1 r E a (c + 1)) =
      tripletTheta r a b / partialInvSum E (a + 1) b - resReward E (c + 1) := by
  rw [twoPlayerLP1Obj_candP1_eq hE hb1 ha hrb (by omega),
    twoPlayerLP1Obj_candP1_eq hE hb2 ha hrb hcn,
    sum_Icc_add_right _ (by omega)]
  have hS : partialInvSum E (a + 1) b ≠ 0 :=
    (partialInvSum_pos hE (by omega) (by omega) (by omega)).ne'
  have hdel : tripletDelta r a b (c + 1) = tripletDelta r a b c - 1 := by
    rw [tripletDelta_def, tripletDelta_def]; push_cast; ring
  rw [hdel]; field_simp [hS]; ring

private theorem obj_candP1_diag_step {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    {a c : ℕ} (hb1 : min (tripletH r E a c) c = c)
    (hb2 : min (tripletH r E a (c + 1)) (c + 1) = c + 1) (ha : a < r) (hrc : r < c)
    (hcn : c + 1 ≤ n) :
    (twoPlayerLP1Obj r E (candP1 r E a c) - twoPlayerLP1Obj r E (candP1 r E a (c + 1))) *
        partialInvSum E (a + 1) c * partialInvSum E (a + 1) (c + 1) * resReward E (c + 1) =
      ((r : ℝ) - (a : ℝ)) *
        (tripletTheta r a c - resReward E (c + 1) * partialInvSum E (a + 1) c) := by
  rw [twoPlayerLP1Obj_candP1_eq hE hb1 ha hrc (by omega),
    twoPlayerLP1Obj_candP1_eq hE hb2 ha (by omega) hcn]
  have hemp1 : Finset.Icc (c + 1) c = ∅ := Finset.Icc_eq_empty (by omega)
  have hemp2 : Finset.Icc (c + 1 + 1) (c + 1) = ∅ := Finset.Icc_eq_empty (by omega)
  have hdel1 : tripletDelta r a c c = (r : ℝ) - (a : ℝ) := by rw [tripletDelta_def]; ring
  have hdel2 : tripletDelta r a (c + 1) (c + 1) = (r : ℝ) - (a : ℝ) := by
    rw [tripletDelta_def]; push_cast; ring
  have hth : tripletTheta r a (c + 1) = tripletTheta r a c + 1 := by
    rw [tripletTheta_def, tripletTheta_def]; push_cast; ring
  have hSc : partialInvSum E (a + 1) c ≠ 0 :=
    (partialInvSum_pos hE (by omega) (by omega) (by omega)).ne'
  have hSc1 : partialInvSum E (a + 1) (c + 1) ≠ 0 :=
    (partialInvSum_pos hE (by omega) (by omega) hcn).ne'
  have hEc1 : resReward E (c + 1) ≠ 0 := resReward_ne_zero hE (by omega) hcn
  have hSstep := partialInvSum_add_right E (a := a + 1) (b := c) (by omega)
  rw [hemp1, hemp2, Finset.sum_empty, hdel1, hdel2, hth]
  have hcancel :
      (tripletTheta r a c * ((r : ℝ) - (a : ℝ)) / partialInvSum E (a + 1) c -
          (tripletTheta r a c + 1) * ((r : ℝ) - (a : ℝ)) / partialInvSum E (a + 1) (c + 1)) *
        partialInvSum E (a + 1) c * partialInvSum E (a + 1) (c + 1) * resReward E (c + 1) =
      (tripletTheta r a c * ((r : ℝ) - (a : ℝ)) * partialInvSum E (a + 1) (c + 1) -
          (tripletTheta r a c + 1) * ((r : ℝ) - (a : ℝ)) * partialInvSum E (a + 1) c) *
        resReward E (c + 1) := by
    field_simp [hSc, hSc1]
  calc
    _ = (tripletTheta r a c * ((r : ℝ) - (a : ℝ)) / partialInvSum E (a + 1) c -
          (tripletTheta r a c + 1) * ((r : ℝ) - (a : ℝ)) / partialInvSum E (a + 1) (c + 1)) *
        partialInvSum E (a + 1) c * partialInvSum E (a + 1) (c + 1) * resReward E (c + 1) := by
      ring
    _ = (tripletTheta r a c * ((r : ℝ) - (a : ℝ)) * partialInvSum E (a + 1) (c + 1) -
          (tripletTheta r a c + 1) * ((r : ℝ) - (a : ℝ)) * partialInvSum E (a + 1) c) *
        resReward E (c + 1) := hcancel
    _ = _ := by rw [hSstep]; field_simp [hEc1]; ring

private theorem obj_candP1_step_a {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    {a b c : ℕ} (hb1 : min (tripletH r E a c) c = b)
    (hb2 : min (tripletH r E (a + 1) c) c = b) (ha : a + 1 < r) (hrb : r < b) (hcn : c ≤ n) :
    (twoPlayerLP1Obj r E (candP1 r E a c) - twoPlayerLP1Obj r E (candP1 r E (a + 1) c)) *
        partialInvSum E (a + 1) b * partialInvSum E (a + 2) b * resReward E (a + 1) =
      (tripletTheta r a b - (resReward E (a + 1) / 2) * partialInvSum E (a + 1) b) *
        (resReward E (a + 1) * partialInvSum E (a + 1) b - tripletDelta r a b c) := by
  have hbc : b ≤ c := by rw [← hb1]; exact Nat.min_le_right _ _
  rw [twoPlayerLP1Obj_candP1_eq hE hb1 (by omega) hrb hcn,
    twoPlayerLP1Obj_candP1_eq hE hb2 ha hrb hcn,
    sum_Icc_add_right _ (by omega)]
  have hth : tripletTheta r (a + 1) b = tripletTheta r a b - 1 / 2 := by
    rw [tripletTheta_def, tripletTheta_def]; push_cast; ring
  have hdel : tripletDelta r (a + 1) b c = tripletDelta r a b c - 1 := by
    rw [tripletDelta_def, tripletDelta_def]; push_cast; ring
  have hS1 : partialInvSum E (a + 1) b ≠ 0 :=
    (partialInvSum_pos hE (by omega) (by omega) (by omega)).ne'
  have hS2 : partialInvSum E (a + 2) b ≠ 0 :=
    (partialInvSum_pos hE (by omega) (by omega) (by omega)).ne'
  have hEa1 : resReward E (a + 1) ≠ 0 := resReward_ne_zero hE (by omega) (by omega)
  have hSstep : partialInvSum E (a + 2) b =
      partialInvSum E (a + 1) b - 1 / resReward E (a + 1) := by
    linarith [partialInvSum_add_left E (a := a + 1) (b := b) (by omega)]
  rw [hth, hdel]
  have hcancel :
      (tripletTheta r a b * tripletDelta r a b c / partialInvSum E (a + 1) b -
          resReward E (a + 1) / 2 -
          (tripletTheta r a b - 1 / 2) * (tripletDelta r a b c - 1) / partialInvSum E (a + 2) b) *
        partialInvSum E (a + 1) b * partialInvSum E (a + 2) b * resReward E (a + 1) =
      (tripletTheta r a b * tripletDelta r a b c * partialInvSum E (a + 2) b -
          (resReward E (a + 1) / 2) * partialInvSum E (a + 1) b * partialInvSum E (a + 2) b -
          (tripletTheta r a b - 1 / 2) * (tripletDelta r a b c - 1) * partialInvSum E (a + 1) b) *
        resReward E (a + 1) := by
    field_simp [hS1, hS2]
  calc
    _ = (tripletTheta r a b * tripletDelta r a b c / partialInvSum E (a + 1) b -
          resReward E (a + 1) / 2 -
          (tripletTheta r a b - 1 / 2) * (tripletDelta r a b c - 1) / partialInvSum E (a + 2) b) *
        partialInvSum E (a + 1) b * partialInvSum E (a + 2) b * resReward E (a + 1) := by
      ring
    _ = (tripletTheta r a b * tripletDelta r a b c * partialInvSum E (a + 2) b -
          (resReward E (a + 1) / 2) * partialInvSum E (a + 1) b * partialInvSum E (a + 2) b -
          (tripletTheta r a b - 1 / 2) * (tripletDelta r a b c - 1) * partialInvSum E (a + 1) b) *
        resReward E (a + 1) := hcancel
    _ = _ := by rw [hSstep]; field_simp [hEa1]; ring

/-- Factored difference between $z(\vec{p}^{1,a,c})$ and $z(\vec{p}^{2,a,b})$ at matching
indices $(a, b, c)$. -/
theorem obj_candP1_sub_candP2_same {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    {a b c : ℕ} (hb : min (tripletH r E a c) c = b) (hc : tripletE r E a b = c)
    (ha : a < r) (hrb : r < b) (hbc : b < c) (hcn : c ≤ n) :
    (twoPlayerLP1Obj r E (candP1 r E a c) - twoPlayerLP1Obj r E (candP2 r E a b)) *
        partialInvSum E (a + 1) b =
      (resReward E c * partialInvSum E (a + 1) b - tripletTheta r a b) *
        (resReward E b * partialInvSum E (a + 1) b - tripletDelta r a b c) := by
  rw [twoPlayerLP1Obj_candP1_eq hE hb ha hrb hcn, twoPlayerLP1Obj_candP2_eq hE hc ha hrb hbc hcn,
    sum_Icc_sub_right _ (u := b + 1) (v := c) (by omega) (by omega),
    ← mul_partialInvSum_sub_one hE (a := a + 1) (b := b) (by omega) (by omega) (by omega)]
  have hS : partialInvSum E (a + 1) b ≠ 0 :=
    (partialInvSum_pos hE (by omega) (by omega) (by omega)).ne'
  field_simp [hS]; ring

/-- Factored difference between $z(\vec{p}^{1,a,b+1})$ and $z(\vec{p}^{2,a,b})$ when $c = b + 1$. -/
theorem obj_candP1_sub_candP2_diag {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    {a b : ℕ} (hb : min (tripletH r E a (b + 1)) (b + 1) = b + 1)
    (hc : tripletE r E a b = b + 1) (ha : a < r) (hrb : r < b) (hbn : b + 1 ≤ n) :
    (twoPlayerLP1Obj r E (candP1 r E a (b + 1)) - twoPlayerLP1Obj r E (candP2 r E a b)) *
        partialInvSum E (a + 1) (b + 1) =
      (resReward E (b + 1) * partialInvSum E (a + 1) b - tripletTheta r a b) *
        (resReward E b * partialInvSum E (a + 1) (b + 1) - ((r : ℝ) - (a : ℝ))) := by
  rw [twoPlayerLP1Obj_candP1_eq hE hb ha (by omega) hbn,
    twoPlayerLP1Obj_candP2_eq hE hc ha hrb (by omega) hbn]
  have hemp1 : Finset.Icc (b + 1 + 1) (b + 1) = ∅ := Finset.Icc_eq_empty (by omega)
  have hemp2 : Finset.Icc (b + 1) (b + 1 - 1) = ∅ := Finset.Icc_eq_empty (by omega)
  have hdel1 : tripletDelta r a (b + 1) (b + 1) = (r : ℝ) - (a : ℝ) := by
    rw [tripletDelta_def]; push_cast; ring
  have hdel2 : tripletDelta r a b (b + 1) = (r : ℝ) - (a : ℝ) - 1 := by
    rw [tripletDelta_def]; push_cast; ring
  have hth : tripletTheta r a (b + 1) = tripletTheta r a b + 1 := by
    rw [tripletTheta_def, tripletTheta_def]; push_cast; ring
  have hmul := mul_partialInvSum_sub_one hE (a := a + 1) (b := b) (by omega) (by omega) (by omega)
  have hS1 : partialInvSum E (a + 1) (b + 1) ≠ 0 :=
    (partialInvSum_pos hE (by omega) (by omega) hbn).ne'
  have hEb1 : resReward E (b + 1) ≠ 0 := resReward_ne_zero hE (by omega) hbn
  have hSstep : partialInvSum E (a + 1) b =
      partialInvSum E (a + 1) (b + 1) - 1 / resReward E (b + 1) := by
    linarith [partialInvSum_add_right E (a := a + 1) (b := b) (by omega)]
  rw [hemp1, hemp2, Finset.sum_empty, hdel1, hdel2, hth, ← hmul]
  have hcancel :
      ((tripletTheta r a b + 1) * ((r : ℝ) - (a : ℝ)) / partialInvSum E (a + 1) (b + 1) -
          resReward E b * tripletTheta r a b -
          resReward E (b + 1) *
            ((r : ℝ) - (a : ℝ) - 1 - (resReward E b * partialInvSum E (a + 1) b - 1))) *
        partialInvSum E (a + 1) (b + 1) =
      (tripletTheta r a b + 1) * ((r : ℝ) - (a : ℝ)) -
        (resReward E b * tripletTheta r a b +
          resReward E (b + 1) * ((r : ℝ) - (a : ℝ) - resReward E b * partialInvSum E (a + 1) b)) *
        partialInvSum E (a + 1) (b + 1) := by
    field_simp [hS1]; ring
  calc
    _ = ((tripletTheta r a b + 1) * ((r : ℝ) - (a : ℝ)) / partialInvSum E (a + 1) (b + 1) -
          resReward E b * tripletTheta r a b -
          resReward E (b + 1) *
            ((r : ℝ) - (a : ℝ) - 1 - (resReward E b * partialInvSum E (a + 1) b - 1))) *
        partialInvSum E (a + 1) (b + 1) := by ring
    _ = (tripletTheta r a b + 1) * ((r : ℝ) - (a : ℝ)) -
        (resReward E b * tripletTheta r a b +
          resReward E (b + 1) * ((r : ℝ) - (a : ℝ) - resReward E b * partialInvSum E (a + 1) b)) *
        partialInvSum E (a + 1) (b + 1) := hcancel
    _ = _ := by rw [hSstep]; field_simp [hEb1]; ring

/-- Factored difference between $z(\vec{p}^{1,a,c})$ and $z(\vec{p}^{2,a,b+1})$ at shifted
indices. -/
theorem obj_candP1_sub_candP2_shift {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    {a b c : ℕ} (hb : min (tripletH r E a c) c = b) (hc : tripletE r E a (b + 1) = c + 1)
    (ha : a < r) (hrb : r < b) (hbc : b < c) (hcn : c + 1 ≤ n) :
    (twoPlayerLP1Obj r E (candP1 r E a c) - twoPlayerLP1Obj r E (candP2 r E a (b + 1))) *
        partialInvSum E (a + 1) b =
      (resReward E (c + 1) * partialInvSum E (a + 1) b - tripletTheta r a b) *
        (resReward E (b + 1) * partialInvSum E (a + 1) b - tripletDelta r a b c) := by
  rw [twoPlayerLP1Obj_candP1_eq hE hb ha hrb (by omega),
    twoPlayerLP1Obj_candP2_eq hE hc ha (by omega) (by omega) hcn]
  simp only [Nat.add_sub_cancel]
  rw [sum_Icc_add_left _ (u := b + 1) (v := c) (by omega)]
  have hth : tripletTheta r a (b + 1) = tripletTheta r a b + 1 := by
    rw [tripletTheta_def, tripletTheta_def]; push_cast; ring
  have hdel : tripletDelta r a (b + 1) (c + 1) = tripletDelta r a b c := by
    rw [tripletDelta_def, tripletDelta_def]; push_cast; ring
  have hS : partialInvSum E (a + 1) b ≠ 0 :=
    (partialInvSum_pos hE (by omega) (by omega) (by omega)).ne'
  rw [hth, hdel]; field_simp [hS]; ring

/-- Factored difference between $z(\vec{p}^{1,a,c})$ and $z(\vec{p}^{3,b,c})$ at matching
indices $(a, b, c)$. -/
theorem obj_candP1_sub_candP3_same {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    {a b c : ℕ} (hb : min (tripletH r E a c) c = b) (hg : tripletG r E b c = a)
    (ha0 : 0 < a) (har : a < r) (hrb : r < b) (hbc : b ≤ c) (hcn : c ≤ n) :
    (twoPlayerLP1Obj r E (candP1 r E a c) - twoPlayerLP1Obj r E (candP3 r E b c)) *
        partialInvSum E (a + 1) b =
      ((resReward E a / 2) * partialInvSum E (a + 1) b - tripletTheta r a b) *
        (resReward E b * partialInvSum E (a + 1) b - tripletDelta r a b c) := by
  rw [twoPlayerLP1Obj_candP1_eq hE hb har hrb hcn,
    twoPlayerLP1Obj_candP3_eq hE hg ha0 har hrb hbc hcn,
    sum_Icc_sub_right _ ha0 ha0,
    ← mul_partialInvSum_sub_one hE (a := a + 1) (b := b) (by omega) (by omega) (by omega)]
  have hS : partialInvSum E (a + 1) b ≠ 0 :=
    (partialInvSum_pos hE (by omega) (by omega) (by omega)).ne'
  field_simp [hS]; ring

/-- Factored difference between $z(\vec{p}^{1,a,c})$ and $z(\vec{p}^{3,b+1,c})$ at shifted
indices. -/
theorem obj_candP1_sub_candP3_shift {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    {a b c : ℕ} (hb : min (tripletH r E a c) c = b) (hg : tripletG r E (b + 1) c = a + 1)
    (ha : a + 1 < r) (hrb : r < b) (hbc : b + 1 ≤ c) (hcn : c ≤ n) :
    (twoPlayerLP1Obj r E (candP1 r E a c) - twoPlayerLP1Obj r E (candP3 r E (b + 1) c)) *
        partialInvSum E (a + 1) b =
      ((resReward E (a + 1) / 2) * partialInvSum E (a + 1) b - tripletTheta r a b) *
        (resReward E (b + 1) * partialInvSum E (a + 1) b - tripletDelta r a b c) := by
  rw [twoPlayerLP1Obj_candP1_eq hE hb (by omega) hrb hcn,
    twoPlayerLP1Obj_candP3_eq hE hg (by omega) ha (by omega) hbc hcn]
  simp only [Nat.add_sub_cancel]
  rw [sum_Icc_add_left _ (u := b + 1) (v := c) hbc]
  have hth : tripletTheta r (a + 1) (b + 1) = tripletTheta r a b + 1 / 2 := by
    rw [tripletTheta_def, tripletTheta_def]; push_cast; ring
  have hdel : tripletDelta r (a + 1) (b + 1) c = tripletDelta r a b c := by
    rw [tripletDelta_def, tripletDelta_def]; push_cast; ring
  have hSstep : partialInvSum E (a + 2) b =
      partialInvSum E (a + 1) b - 1 / resReward E (a + 1) := by
    linarith [partialInvSum_add_left E (a := a + 1) (b := b) (by omega)]
  have hS : partialInvSum E (a + 1) b ≠ 0 :=
    (partialInvSum_pos hE (by omega) (by omega) (by omega)).ne'
  have hEa1 : resReward E (a + 1) ≠ 0 := resReward_ne_zero hE (by omega) (by omega)
  rw [hth, hdel, hSstep]; field_simp [hS, hEa1]; ring

/-! ### Lemma 17: Dominance inequalities when best candidate is in $\mathcal{A}_1$ -/

private lemma setX1_good_and_invSum_pos {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {a c : ℕ} (hmem : (a, c) ∈ setX1 r E) :
    IsGoodTriplet r E a (min (tripletH r E a c) c) c ∧
      0 < partialInvSum E (a + 1) (min (tripletH r E a c) c) := by
  obtain ⟨ha, hrb, _, hcn⟩ := mem_setX1_bounds hmem
  exact ⟨isGoodTriplet_of_mem_setX1 hE hAnti hmem,
    partialInvSum_pos hE (by omega) (by omega) (by omega)⟩

/-- **Lemma 17, Part 1**: if $(a, c) \in \mathcal{X}_1$ and $\vec{p}^{1,a,c}$ maximizes $z$ over
$\mathcal{A}$, then $\frac{\theta}{S_{a+1,b}} \le E_c$ for $b = \min\{h(a, c), c\}$ and
$\theta = \frac{r - a}{2} + b - r$. -/
theorem candP1_max_div_le_resReward_right {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {a c : ℕ} (hmem : (a, c) ∈ setX1 r E)
    (hCandMax :
      ∀ q ∈ candidateSet r E, twoPlayerLP1Obj r E q ≤ twoPlayerLP1Obj r E (candP1 r E a c)) :
    let b := min (tripletH r E a c) c
    tripletTheta r a b / partialInvSum E (a + 1) b ≤ resReward E c := by
  dsimp only
  obtain ⟨ha, hrb, hbc, hcn⟩ := mem_setX1_bounds hmem
  obtain ⟨hgood, hSpos⟩ := setX1_good_and_invSum_pos hE hAnti hmem
  set b := min (tripletH r E a c) c with hb_def
  have hb_eq : min (tripletH r E a c) c = b := hb_def.symm
  rw [div_le_iff₀ hSpos]
  rcases eq_or_lt_of_le (show r + 1 ≤ c by omega) with hcr | hcgt
  · have hbeq : b = r + 1 := by omega
    subst hcr
    rw [hbeq] at hgood ⊢
    rw [isGoodTriplet_def] at hgood
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt ha) with halt | ha_eq
    · have hdel : tripletDelta r a (r + 1) (r + 1) = (r : ℝ) - (a : ℝ) := by
        rw [tripletDelta_def]; push_cast; ring
      have hth : tripletTheta r a (r + 1) = ((r : ℝ) - (a : ℝ)) / 2 + 1 := by
        rw [tripletTheta_def]; push_cast; ring
      have hra : (2 : ℝ) ≤ (r : ℝ) - (a : ℝ) := by
        have : (a : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast (show a + 2 ≤ r by omega)
        linarith
      linarith
    · have hr1 : 1 ≤ r := by omega
      have hsub : a + 1 = r := by omega
      have hle := hCandMax (candP0 n r) (candP0_mem_candidateSet r E)
      have hmin_r1 : min (tripletH r E (r - 1) (r + 1)) (r + 1) = r + 1 := by
        rw [← ha_eq]; exact hb_eq.trans hbeq
      have hdiff := obj_candP1_r_sub_one_sub_candP0 hE hr1 hmin_r1 (by omega) hcn
      rw [← ha_eq] at hdiff
      have hth : tripletTheta r a (r + 1) = 3 / 2 := by
        rw [ha_eq, tripletTheta_def, Nat.cast_sub hr1, Nat.cast_one]; push_cast; ring
      have hSr : 0 < partialInvSum E r (r + 1) := partialInvSum_pos hE hr1 (by omega) hcn
      have hEr : 0 < resReward E r := resReward_pos hE hr1 (by omega)
      have hEr1 : 0 < resReward E (r + 1) := resReward_pos hE (by omega) hcn
      have hSexpand : partialInvSum E r (r + 1) =
          1 / resReward E r + 1 / resReward E (r + 1) := by
        rw [partialInvSum_add_left E (by omega), partialInvSum_self]
      rw [hth] at hdiff
      rw [hsub, hth]
      have hmul : (resReward E r / 2) * partialInvSum E r (r + 1) ≤ 3 / 2 :=
        (le_div_iff₀ hSr).mp (by linarith)
      rw [hSexpand] at hmul ⊢
      have hEr_ne : resReward E r ≠ 0 := hEr.ne'
      have hEr1_ne : resReward E (r + 1) ≠ 0 := hEr1.ne'
      have h1 : resReward E r * resReward E (r + 1) + resReward E r ^ 2 ≤
          3 * resReward E r * resReward E (r + 1) := by
        have hp := mul_le_mul_of_nonneg_right hmul
          (show 0 ≤ 2 * resReward E r * resReward E (r + 1) by positivity)
        have h2 : (resReward E r / 2) * (1 / resReward E r + 1 / resReward E (r + 1)) *
            (2 * resReward E r * resReward E (r + 1)) =
            resReward E r * resReward E (r + 1) + resReward E r ^ 2 := by
          field_simp [hEr_ne, hEr1_ne]
        linarith
      have hEr_le : resReward E r ≤ 2 * resReward E (r + 1) :=
        le_of_mul_le_mul_left (by nlinarith) hEr
      have hgoal_mul : (3 / 2 : ℝ) * resReward E r ≤
          resReward E (r + 1) * (1 / resReward E r + 1 / resReward E (r + 1)) * resReward E r := by
        have : resReward E (r + 1) * (1 / resReward E r + 1 / resReward E (r + 1)) *
            resReward E r = resReward E (r + 1) + resReward E r := by
          field_simp [hEr_ne, hEr1_ne]
        linarith
      exact le_of_mul_le_mul_right hgoal_mul hEr
  · rcases eq_or_lt_of_le hbc with hbeq | hblt
    · by_cases hgood_sub : IsGoodTriplet r E a (c - 1) (c - 1)
      · have hHsub : c - 1 ≤ tripletH r E a (c - 1) :=
          le_tripletH_of_isGoodTriplet hE hAnti ha (by omega) (by omega) hgood_sub
        have hmem_sub : (a, c - 1) ∈ setX1 r E :=
          (mem_setX1_iff r E a (c - 1)).mpr ⟨ha, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        have hmin_sub : min (tripletH r E a (c - 1)) (c - 1) = c - 1 := Nat.min_eq_right hHsub
        have hc1 : c - 1 + 1 = c := by omega
        have hmin_c : min (tripletH r E a (c - 1 + 1)) (c - 1 + 1) = c - 1 + 1 := by
          rw [hc1]; exact hb_eq.trans hbeq
        have hle := hCandMax (candP1 r E a (c - 1)) (candP1_mem_candidateSet hmem_sub)
        have hdiff := obj_candP1_diag_step hE hmin_sub hmin_c ha (by omega) (by omega)
        rw [hc1] at hdiff
        have hSc1 : 0 < partialInvSum E (a + 1) (c - 1) :=
          partialInvSum_pos hE (by omega) (by omega) (by omega)
        have hSc : 0 < partialInvSum E (a + 1) c := hbeq ▸ hSpos
        have hEc : 0 < resReward E c := resReward_pos hE (by omega) hcn
        have hra : 0 < (r : ℝ) - (a : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr ha)
        have hprod_nonpos :
            ((r : ℝ) - (a : ℝ)) *
              (tripletTheta r a (c - 1) - resReward E c * partialInvSum E (a + 1) (c - 1)) ≤ 0 := by
          rw [← hdiff]
          have hsub_nonpos :
              twoPlayerLP1Obj r E (candP1 r E a (c - 1)) -
                twoPlayerLP1Obj r E (candP1 r E a c) ≤ 0 := by linarith
          exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg hsub_nonpos hSc1.le) hSc.le) hEc.le
        have hth_sub : tripletTheta r a (c - 1) = tripletTheta r a c - 1 := by
          rw [tripletTheta_def, tripletTheta_def, Nat.cast_sub (by omega), Nat.cast_one]; ring
        have hmul := mul_partialInvSum_eq_add_one hE (a := a + 1) (b := c) (by omega) (by omega) hcn
        rw [hbeq]
        nlinarith
      · rw [not_isGoodTriplet_iff_isBadTriplet] at hgood_sub
        have hgood_cc : IsGoodTriplet r E a c c := hbeq ▸ hgood
        have hgood_c1c : IsGoodTriplet r E a (c - 1) c :=
          hgood_cc.sub_one_mid hE hAnti ha hcgt hcn
        have he_eq : tripletE r E a (c - 1) = c :=
          (tripletE_eq_iff hcgt hcn).mpr ⟨hgood_c1c, hgood_sub⟩
        have hmem2 : (a, c - 1) ∈ setX2 r E :=
          (mem_setX2_iff r E a (c - 1)).mpr
            ⟨ha, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega⟩
        have hle := hCandMax (candP2 r E a (c - 1)) (candP2_mem_candidateSet hmem2)
        have hc1 : c - 1 + 1 = c := by omega
        have hmin_c : min (tripletH r E a (c - 1 + 1)) (c - 1 + 1) = c - 1 + 1 := by
          rw [hc1]; exact hb_eq.trans hbeq
        have he_eq' : tripletE r E a (c - 1) = c - 1 + 1 := by rw [hc1]; exact he_eq
        have hdiff := obj_candP1_sub_candP2_diag hE hmin_c he_eq' ha (by omega) (by omega)
        rw [hc1] at hdiff
        have hSc : 0 < partialInvSum E (a + 1) c := hbeq ▸ hSpos
        have hprod_nonneg :
            0 ≤ (resReward E c * partialInvSum E (a + 1) (c - 1) - tripletTheta r a (c - 1)) *
              (resReward E (c - 1) * partialInvSum E (a + 1) c - ((r : ℝ) - (a : ℝ))) := by
          rw [← hdiff]
          exact mul_nonneg (by linarith) hSc.le
        have hEc_le : resReward E c ≤ resReward E (c - 1) :=
          resReward_antitone hAnti (by omega) (by omega) hcn
        rw [isGoodTriplet_def] at hgood_cc
        have hdel_cc : tripletDelta r a c c = (r : ℝ) - (a : ℝ) := by rw [tripletDelta_def]; ring
        have hfactor_pos :
            0 < resReward E (c - 1) * partialInvSum E (a + 1) c - ((r : ℝ) - (a : ℝ)) := by
          linarith [mul_le_mul_of_nonneg_right hEc_le hSc.le]
        have hth_sub : tripletTheta r a (c - 1) = tripletTheta r a c - 1 := by
          rw [tripletTheta_def, tripletTheta_def, Nat.cast_sub (by omega), Nat.cast_one]; ring
        have hmul := mul_partialInvSum_eq_add_one hE (a := a + 1) (b := c) (by omega) (by omega) hcn
        rw [hbeq]
        nlinarith
    · by_cases hgood_sub : IsGoodTriplet r E a b (c - 1)
      · have hbad_b1c : IsBadTriplet r E a (b + 1) c :=
          isBadTriplet_add_one_of_mem_setX1 hE hAnti hmem (by rw [hb_eq]; exact hblt)
        have hbad_sub : IsBadTriplet r E a (b + 1) (c - 1) := hbad_b1c.sub_one_right (by omega)
        have hHsub : tripletH r E a (c - 1) = b :=
          (tripletH_eq_iff hE hAnti ha (by omega) (by omega)).mpr ⟨hgood_sub, hbad_sub⟩
        have hmem_sub : (a, c - 1) ∈ setX1 r E :=
          (mem_setX1_iff r E a (c - 1)).mpr ⟨ha, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        have hmin_sub : min (tripletH r E a (c - 1)) (c - 1) = b := by
          rw [hHsub]; exact Nat.min_eq_left (by omega)
        have hc1 : c - 1 + 1 = c := by omega
        have hmin_c : min (tripletH r E a (c - 1 + 1)) (c - 1 + 1) = b := by rw [hc1]
        have hle := hCandMax (candP1 r E a (c - 1)) (candP1_mem_candidateSet hmem_sub)
        have hdiff := obj_candP1_same_b_step_c hE hmin_sub hmin_c ha hrb (by omega) (by omega)
        rw [hc1] at hdiff
        have hdiv : tripletTheta r a b / partialInvSum E (a + 1) b ≤ resReward E c := by linarith
        exact (div_le_iff₀ hSpos).mp hdiv
      · rw [not_isGoodTriplet_iff_isBadTriplet] at hgood_sub
        have he_eq : tripletE r E a b = c := (tripletE_eq_iff hcgt hcn).mpr ⟨hgood, hgood_sub⟩
        have hmem2 : (a, b) ∈ setX2 r E :=
          (mem_setX2_iff r E a b).mpr ⟨ha, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            by omega, by omega⟩
        have hle := hCandMax (candP2 r E a b) (candP2_mem_candidateSet hmem2)
        have hdiff := obj_candP1_sub_candP2_same hE hb_eq he_eq ha hrb hblt hcn
        have hprod_nonneg :
            0 ≤ (resReward E c * partialInvSum E (a + 1) b - tripletTheta r a b) *
              (resReward E b * partialInvSum E (a + 1) b - tripletDelta r a b c) := by
          rw [← hdiff]
          exact mul_nonneg (by linarith) hSpos.le
        rw [isGoodTriplet_def] at hgood
        nlinarith

/-- **Lemma 17, Part 2**: if $(a, c) \in \mathcal{X}_1$ and $\vec{p}^{1,a,c}$ maximizes $z$ over
$\mathcal{A}$, then $\frac{E_{a+1}}{2} \le \frac{\theta}{S_{a+1,b}}$ under Assumption **A2**. -/
theorem candP1_max_resReward_add_one_div_two_le {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) (hA2 : SatisfiesA2 r E) {a c : ℕ} (hmem : (a, c) ∈ setX1 r E)
    (hCandMax :
      ∀ q ∈ candidateSet r E, twoPlayerLP1Obj r E q ≤ twoPlayerLP1Obj r E (candP1 r E a c)) :
    let b := min (tripletH r E a c) c
    resReward E (a + 1) / 2 ≤ tripletTheta r a b / partialInvSum E (a + 1) b := by
  dsimp only
  obtain ⟨ha, hrb, hbc, hcn⟩ := mem_setX1_bounds hmem
  have hgood : IsGoodTriplet r E a (min (tripletH r E a c) c) c :=
    isGoodTriplet_of_mem_setX1 hE hAnti hmem
  have hdel_pos : 0 < tripletDelta r a (min (tripletH r E a c) c) c :=
    tripletDelta_pos_of_mem_setX1 hE hAnti hmem
  set b := min (tripletH r E a c) c with hb_def
  have hb_eq : min (tripletH r E a c) c = b := hb_def.symm
  have hSpos : 0 < partialInvSum E (a + 1) b :=
    partialInvSum_pos hE (by omega) (by omega) (by omega)
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt ha) with ha_eq | halt
  · -- Case 1: a = r - 1 (Note δ = 1 + b - c > 0 forces b = c)
    have hbeq : b = c := by
      by_contra hne
      have hlt : b + 1 ≤ c := by omega
      have hdel_le : tripletDelta r a b c ≤ 0 := by
        rw [ha_eq, tripletDelta_def, Nat.cast_sub (by omega), Nat.cast_one]
        have : (b : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast hlt
        linarith
      linarith
    have hr1 : 1 ≤ r := by omega
    have hsub : a + 1 = r := by omega
    have hle := hCandMax (candP0 n r) (candP0_mem_candidateSet r E)
    have hmin_c : min (tripletH r E (r - 1) c) c = c := by
      rw [← ha_eq]; exact hb_eq.trans hbeq
    have hdiff := obj_candP1_r_sub_one_sub_candP0 hE hr1 hmin_c (by omega) hcn
    rw [← ha_eq] at hdiff
    rw [hsub, hbeq]
    linarith
  · -- a < r - 1
    rw [le_div_iff₀ hSpos]
    have hgood_a1 : IsGoodTriplet r E (a + 1) b c :=
      hgood.add_one_left hE hAnti halt (by omega) (by omega)
    have handle_same_b (hmin_a1 : min (tripletH r E (a + 1) c) c = b)
        (hmem_a1 : (a + 1, c) ∈ setX1 r E) :
        (resReward E (a + 1) / 2) * partialInvSum E (a + 1) b ≤ tripletTheta r a b := by
      have hle := hCandMax (candP1 r E (a + 1) c) (candP1_mem_candidateSet hmem_a1)
      have hdiff := obj_candP1_step_a hE hb_eq hmin_a1 (by omega) hrb hcn
      have hS2 : 0 < partialInvSum E (a + 2) b :=
        partialInvSum_pos hE (by omega) (by omega) (by omega)
      have hEa1 : 0 < resReward E (a + 1) := resReward_pos hE (by omega) (by omega)
      have hprod_nonneg :
          0 ≤ (tripletTheta r a b - (resReward E (a + 1) / 2) * partialInvSum E (a + 1) b) *
            (resReward E (a + 1) * partialInvSum E (a + 1) b - tripletDelta r a b c) := by
        rw [← hdiff]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hSpos.le) hS2.le) hEa1.le
      have hEb_le : resReward E b ≤ resReward E (a + 1) :=
        resReward_antitone hAnti (by omega) (by omega) (by omega)
      rw [isGoodTriplet_def] at hgood
      have hfactor_pos :
          0 < resReward E (a + 1) * partialInvSum E (a + 1) b - tripletDelta r a b c := by
        linarith [mul_le_mul_of_nonneg_right hEb_le hSpos.le]
      nlinarith
    rcases eq_or_lt_of_le hbc with hbeq | hblt
    · -- Case 2: a < r - 1 and b = c
      have hHa1 : b ≤ tripletH r E (a + 1) c :=
        le_tripletH_of_isGoodTriplet hE hAnti (by omega) (by omega) (by omega) hgood_a1
      have hmem_a1 : (a + 1, c) ∈ setX1 r E :=
        (mem_setX1_iff r E (a + 1) c).mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, hcn⟩, by omega⟩
      have hmin_a1 : min (tripletH r E (a + 1) c) c = b := by
        rw [hbeq]; exact Nat.min_eq_right (hbeq ▸ hHa1)
      exact handle_same_b hmin_a1 hmem_a1
    · by_cases hgood_shift : IsGoodTriplet r E (a + 1) (b + 1) c
      · -- Case 4: a < r - 1, b < c, and (a + 1, b + 1, c) is a good-triplet
        have hbad_b1c : IsBadTriplet r E a (b + 1) c :=
          isBadTriplet_add_one_of_mem_setX1 hE hAnti hmem (by rw [hb_eq]; exact hblt)
        have hg_eq : tripletG r E (b + 1) c = a + 1 :=
          (tripletG_eq_iff hE hAnti (by omega) (by omega) (by omega) (by omega)).mpr
            ⟨hgood_shift, by simpa using hbad_b1c⟩
        have hmem3 : (b + 1, c) ∈ setX3 r E :=
          (mem_setX3_iff r E (b + 1) c).mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, hcn⟩,
              by omega, by omega, by omega⟩
        have hle := hCandMax (candP3 r E (b + 1) c) (candP3_mem_candidateSet hmem3)
        have hdiff := obj_candP1_sub_candP3_shift hE hb_eq hg_eq (by omega) hrb (by omega) hcn
        have hprod_nonneg :
            0 ≤ ((resReward E (a + 1) / 2) * partialInvSum E (a + 1) b - tripletTheta r a b) *
              (resReward E (b + 1) * partialInvSum E (a + 1) b - tripletDelta r a b c) := by
          rw [← hdiff]
          exact mul_nonneg (by linarith) hSpos.le
        have hlt_del : resReward E (b + 1) * partialInvSum E (a + 1) b < tripletDelta r a b c :=
          mul_partialInvSum_lt_tripletDelta_of_mem_setX1 hE hAnti hA2 hmem
            (by rw [hb_eq]; exact hblt)
        nlinarith
      · -- Case 3: a < r - 1, b < c, and (a + 1, b + 1, c) is a bad-triplet
        rw [not_isGoodTriplet_iff_isBadTriplet] at hgood_shift
        have hHa1 : tripletH r E (a + 1) c = b :=
          (tripletH_eq_iff hE hAnti (by omega) (by omega) (by omega)).mpr ⟨hgood_a1, hgood_shift⟩
        have hmem_a1 : (a + 1, c) ∈ setX1 r E :=
          (mem_setX1_iff r E (a + 1) c).mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, hcn⟩, by omega⟩
        have hmin_a1 : min (tripletH r E (a + 1) c) c = b := by
          rw [hHa1]; exact Nat.min_eq_left hblt.le
        exact handle_same_b hmin_a1 hmem_a1

/-- **Lemma 17, Part 3**: if $(a, c) \in \mathcal{X}_1$, $a > 0$, and $\vec{p}^{1,a,c}$ maximizes
$z$ over $\mathcal{A}$, then $\frac{\theta}{S_{a+1,b}} \le \frac{E_a}{2}$. -/
theorem candP1_max_div_le_resReward_div_two {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {a c : ℕ} (hmem : (a, c) ∈ setX1 r E) (ha0 : 0 < a)
    (hCandMax :
      ∀ q ∈ candidateSet r E, twoPlayerLP1Obj r E q ≤ twoPlayerLP1Obj r E (candP1 r E a c)) :
    let b := min (tripletH r E a c) c
    tripletTheta r a b / partialInvSum E (a + 1) b ≤ resReward E a / 2 := by
  dsimp only
  obtain ⟨ha, hrb, hbc, hcn⟩ := mem_setX1_bounds hmem
  obtain ⟨hgood, hSpos⟩ := setX1_good_and_invSum_pos hE hAnti hmem
  set b := min (tripletH r E a c) c with hb_def
  have hb_eq : min (tripletH r E a c) c = b := hb_def.symm
  rw [div_le_iff₀ hSpos]
  by_cases hgood_sub : IsGoodTriplet r E (a - 1) b c
  · -- Case 1: (a - 1, b, c) is a good-triplet
    have hHsub : b ≤ tripletH r E (a - 1) c :=
      le_tripletH_of_isGoodTriplet hE hAnti (by omega) (by omega) (by omega) hgood_sub
    have hmem_sub : (a - 1, c) ∈ setX1 r E :=
      (mem_setX1_iff r E (a - 1) c).mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, hcn⟩, by omega⟩
    have hmin_sub : min (tripletH r E (a - 1) c) c = b := by
      rcases eq_or_lt_of_le hbc with hbeq | hblt
      · rw [hbeq]; exact Nat.min_eq_right (hbeq ▸ hHsub)
      · have hbad_b1c : IsBadTriplet r E a (b + 1) c :=
          isBadTriplet_add_one_of_mem_setX1 hE hAnti hmem (by rw [hb_eq]; exact hblt)
        have hbad_sub := hbad_b1c.sub_one_left hE hAnti ha0 ha (by omega) (by omega)
        have hHeq := (tripletH_eq_iff hE hAnti (by omega) (by omega) (by omega)).mpr
          ⟨hgood_sub, hbad_sub⟩
        rw [hHeq]; exact Nat.min_eq_left hblt.le
    have ha1 : a - 1 + 1 = a := by omega
    have hmin_a : min (tripletH r E (a - 1 + 1) c) c = b := by rw [ha1]
    have hle := hCandMax (candP1 r E (a - 1) c) (candP1_mem_candidateSet hmem_sub)
    have hdiff := obj_candP1_step_a hE hmin_sub hmin_a (by omega) hrb hcn
    rw [ha1] at hdiff
    have ha2 : a - 1 + 2 = a + 1 := by omega
    rw [ha2] at hdiff
    have hSab : 0 < partialInvSum E a b := partialInvSum_pos hE ha0 (by omega) (by omega)
    have hEa : 0 < resReward E a := resReward_pos hE ha0 (by omega)
    have hprod_nonpos :
        (tripletTheta r (a - 1) b - (resReward E a / 2) * partialInvSum E a b) *
          (resReward E a * partialInvSum E a b - tripletDelta r (a - 1) b c) ≤ 0 := by
      rw [← hdiff]
      have hsub_nonpos :
          twoPlayerLP1Obj r E (candP1 r E (a - 1) c) -
            twoPlayerLP1Obj r E (candP1 r E a c) ≤ 0 := by linarith
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hsub_nonpos hSab.le) hSpos.le) hEa.le
    have hSstep : resReward E a * partialInvSum E a b =
        1 + resReward E a * partialInvSum E (a + 1) b := by
      rw [partialInvSum_add_left E (a := a) (b := b) (by omega), mul_add,
        mul_one_div_cancel hEa.ne']
    have hth_sub : tripletTheta r (a - 1) b = tripletTheta r a b + 1 / 2 := by
      rw [tripletTheta_def, tripletTheta_def, Nat.cast_sub ha0, Nat.cast_one]; ring
    have hdel_sub : tripletDelta r (a - 1) b c = tripletDelta r a b c + 1 := by
      rw [tripletDelta_def, tripletDelta_def, Nat.cast_sub ha0, Nat.cast_one]; ring
    have hEb_le : resReward E b ≤ resReward E a :=
      resReward_antitone hAnti ha0 (by omega) (by omega)
    rw [isGoodTriplet_def] at hgood
    have hfactor_pos :
        0 < resReward E a * partialInvSum E a b - tripletDelta r (a - 1) b c := by
      linarith [mul_le_mul_of_nonneg_right hEb_le hSpos.le]
    nlinarith
  · -- Case 2: (a - 1, b, c) is a bad-triplet
    rw [not_isGoodTriplet_iff_isBadTriplet] at hgood_sub
    have hg_eq : tripletG r E b c = a :=
      (tripletG_eq_iff hE hAnti ha0 ha (by omega) (by omega)).mpr ⟨hgood, hgood_sub⟩
    have hmem3 : (b, c) ∈ setX3 r E :=
      (mem_setX3_iff r E b c).mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, hcn⟩,
          hbc, by omega, by omega⟩
    have hle := hCandMax (candP3 r E b c) (candP3_mem_candidateSet hmem3)
    have hdiff := obj_candP1_sub_candP3_same hE hb_eq hg_eq ha0 ha hrb hbc hcn
    have hprod_nonneg :
        0 ≤ ((resReward E a / 2) * partialInvSum E (a + 1) b - tripletTheta r a b) *
          (resReward E b * partialInvSum E (a + 1) b - tripletDelta r a b c) := by
      rw [← hdiff]
      exact mul_nonneg (by linarith) hSpos.le
    rw [isGoodTriplet_def] at hgood
    nlinarith

/-- **Lemma 17, Part 4**: if $(a, c) \in \mathcal{X}_1$, $c < n$, and $\vec{p}^{1,a,c}$ maximizes
$z$ over $\mathcal{A}$, then $E_{c+1} \le \frac{\theta}{S_{a+1,b}}$ under Assumption **A2**. -/
theorem candP1_max_resReward_add_one_le_div {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) (hA2 : SatisfiesA2 r E) {a c : ℕ} (hmem : (a, c) ∈ setX1 r E)
    (hcn_lt : c < n)
    (hCandMax :
      ∀ q ∈ candidateSet r E, twoPlayerLP1Obj r E q ≤ twoPlayerLP1Obj r E (candP1 r E a c)) :
    let b := min (tripletH r E a c) c
    resReward E (c + 1) ≤ tripletTheta r a b / partialInvSum E (a + 1) b := by
  dsimp only
  obtain ⟨ha, hrb, hbc, _⟩ := mem_setX1_bounds hmem
  obtain ⟨hgood, hSpos⟩ := setX1_good_and_invSum_pos hE hAnti hmem
  set b := min (tripletH r E a c) c with hb_def
  have hb_eq : min (tripletH r E a c) c = b := hb_def.symm
  by_cases hgood_shift : IsGoodTriplet r E a (b + 1) (c + 1)
  · rcases eq_or_lt_of_le hbc with hbeq | hblt
    · -- Case 2: b = c and (a, b + 1, c + 1) is a good-triplet
      rw [le_div_iff₀ hSpos]
      have hgood_cc1 : IsGoodTriplet r E a (c + 1) (c + 1) := hbeq ▸ hgood_shift
      have hHc1 : c + 1 ≤ tripletH r E a (c + 1) :=
        le_tripletH_of_isGoodTriplet hE hAnti ha (by omega) (by omega) hgood_cc1
      have hmem_c1 : (a, c + 1) ∈ setX1 r E :=
        (mem_setX1_iff r E a (c + 1)).mpr ⟨ha, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      have hmin_c1 : min (tripletH r E a (c + 1)) (c + 1) = c + 1 := Nat.min_eq_right hHc1
      have hmin_c : min (tripletH r E a c) c = c := hb_eq.trans hbeq
      have hle := hCandMax (candP1 r E a (c + 1)) (candP1_mem_candidateSet hmem_c1)
      have hdiff := obj_candP1_diag_step hE hmin_c hmin_c1 ha (by omega) (by omega)
      have hSc : 0 < partialInvSum E (a + 1) c := hbeq ▸ hSpos
      have hSc1 : 0 < partialInvSum E (a + 1) (c + 1) :=
        partialInvSum_pos hE (by omega) (by omega) (by omega)
      have hEc1 : 0 < resReward E (c + 1) := resReward_pos hE (by omega) (by omega)
      have hra : 0 < (r : ℝ) - (a : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr ha)
      have hprod_nonneg :
          0 ≤ ((r : ℝ) - (a : ℝ)) *
            (tripletTheta r a c - resReward E (c + 1) * partialInvSum E (a + 1) c) := by
        rw [← hdiff]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hSc.le) hSc1.le) hEc1.le
      rw [hbeq]
      nlinarith
    · -- Case 3: b < c and (a, b + 1, c + 1) is a good-triplet
      rw [le_div_iff₀ hSpos]
      have hbad_b1c : IsBadTriplet r E a (b + 1) c :=
        isBadTriplet_add_one_of_mem_setX1 hE hAnti hmem (by rw [hb_eq]; exact hblt)
      have he_eq : tripletE r E a (b + 1) = c + 1 :=
        (tripletE_eq_iff (by omega) (by omega)).mpr ⟨hgood_shift, by simpa using hbad_b1c⟩
      have hmem2 : (a, b + 1) ∈ setX2 r E :=
        (mem_setX2_iff r E a (b + 1)).mpr
          ⟨ha, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega⟩
      have hle := hCandMax (candP2 r E a (b + 1)) (candP2_mem_candidateSet hmem2)
      have hdiff := obj_candP1_sub_candP2_shift hE hb_eq he_eq ha hrb hblt (by omega)
      have hprod_nonneg :
          0 ≤ (resReward E (c + 1) * partialInvSum E (a + 1) b - tripletTheta r a b) *
            (resReward E (b + 1) * partialInvSum E (a + 1) b - tripletDelta r a b c) := by
        rw [← hdiff]
        exact mul_nonneg (by linarith) hSpos.le
      have hlt_del : resReward E (b + 1) * partialInvSum E (a + 1) b < tripletDelta r a b c :=
        mul_partialInvSum_lt_tripletDelta_of_mem_setX1 hE hAnti hA2 hmem
          (by rw [hb_eq]; exact hblt)
      nlinarith
  · -- Case 1: (a, b + 1, c + 1) is a bad-triplet
    rw [not_isGoodTriplet_iff_isBadTriplet] at hgood_shift
    have hHc1 : tripletH r E a (c + 1) = b :=
      (tripletH_eq_iff hE hAnti ha (by omega) (by omega)).mpr
        ⟨hgood.add_one_right, hgood_shift⟩
    have hmem_c1 : (a, c + 1) ∈ setX1 r E :=
      (mem_setX1_iff r E a (c + 1)).mpr ⟨ha, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    have hmin_c1 : min (tripletH r E a (c + 1)) (c + 1) = b := by
      rw [hHc1]; exact Nat.min_eq_left (by omega)
    have hle := hCandMax (candP1 r E a (c + 1)) (candP1_mem_candidateSet hmem_c1)
    have hdiff := obj_candP1_same_b_step_c hE hb_eq hmin_c1 ha hrb hbc (by omega)
    linarith

/-- **Lemma 17** (combined dominance bounds for Case 1, $\vec{p}^{1,a,c}$ maximizes $z$ over
$\mathcal{A}$): for $(a, c) \in \mathcal{X}_1$, $b = \min\{h(a, c), c\}$, and
$\theta = \frac{r - a}{2} + b - r$, we have $\frac{\theta}{S_{a+1,b}} \le E_c$,
$\frac{E_{a+1}}{2} \le \frac{\theta}{S_{a+1,b}}$, $\frac{\theta}{S_{a+1,b}} \le \frac{E_a}{2}$
when $a > 0$, and $E_{c+1} \le \frac{\theta}{S_{a+1,b}}$ when $c < n$. -/
theorem candP1_dominance_bounds {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) (hA2 : SatisfiesA2 r E) {a c : ℕ} (hmem : (a, c) ∈ setX1 r E)
    (hCandMax :
      ∀ q ∈ candidateSet r E, twoPlayerLP1Obj r E q ≤ twoPlayerLP1Obj r E (candP1 r E a c)) :
    let b := min (tripletH r E a c) c
    let θ := tripletTheta r a b
    θ / partialInvSum E (a + 1) b ≤ resReward E c ∧
      resReward E (a + 1) / 2 ≤ θ / partialInvSum E (a + 1) b ∧
      (0 < a → θ / partialInvSum E (a + 1) b ≤ resReward E a / 2) ∧
      (c < n → resReward E (c + 1) ≤ θ / partialInvSum E (a + 1) b) :=
  ⟨candP1_max_div_le_resReward_right hE hAnti hmem hCandMax,
    candP1_max_resReward_add_one_div_two_le hE hAnti hA2 hmem hCandMax,
    fun ha0 ↦ candP1_max_div_le_resReward_div_two hE hAnti hmem ha0 hCandMax,
    fun hcn ↦ candP1_max_resReward_add_one_le_div hE hAnti hA2 hmem hcn hCandMax⟩

/-- `IsMaxOn` wrapper for **Lemma 17**. -/
theorem candP1_dominance_bounds_of_isMaxOn {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) (hA2 : SatisfiesA2 r E) {a c : ℕ} (hmem : (a, c) ∈ setX1 r E)
    (hMax : IsMaxOn (twoPlayerLP1Obj r E) (candidateSet r E) (candP1 r E a c)) :
    let b := min (tripletH r E a c) c
    let θ := tripletTheta r a b
    θ / partialInvSum E (a + 1) b ≤ resReward E c ∧
      resReward E (a + 1) / 2 ≤ θ / partialInvSum E (a + 1) b ∧
      (0 < a → θ / partialInvSum E (a + 1) b ≤ resReward E a / 2) ∧
      (c < n → resReward E (c + 1) ≤ θ / partialInvSum E (a + 1) b) :=
  candP1_dominance_bounds hE hAnti hA2 hmem hMax

/-! ### Lemma 20: Dominance inequality when best candidate is $\vec{p}^0$ -/

/-- **Lemma 20**: if $1 \le r$, $r + 1 \le n$, and $\vec{p}^0$ maximizes $z$ over $\mathcal{A}$,
then $E_{r+1} \le \frac{E_r}{2}$. -/
theorem candP0_max_resReward_add_one_le {n r : ℕ} {E : Fin n → ℝ} (hr : 1 ≤ r)
    (hrn : r + 1 ≤ n) (hE : IsPosReward E) (hAnti : Antitone E)
    (hCandMax : ∀ q ∈ candidateSet r E, twoPlayerLP1Obj r E q ≤ twoPlayerLP1Obj r E (candP0 n r)) :
    resReward E (r + 1) ≤ resReward E r / 2 := by
  have hEr : 0 < resReward E r := resReward_pos hE hr (by omega)
  have hEr1 : 0 < resReward E (r + 1) := resReward_pos hE (by omega) hrn
  have hsub : r - 1 + 1 = r := by omega
  have hSexpand : partialInvSum E r (r + 1) = 1 / resReward E r + 1 / resReward E (r + 1) := by
    rw [partialInvSum_add_left E (by omega), partialInvSum_self]
  have hgood : IsGoodTriplet r E (r - 1) (r + 1) (r + 1) := by
    rw [isGoodTriplet_def, hsub, hSexpand, tripletDelta_def, Nat.cast_sub hr, Nat.cast_one]
    have hmul : resReward E (r + 1) * (1 / resReward E r + 1 / resReward E (r + 1)) =
        resReward E (r + 1) / resReward E r + 1 := by
      rw [mul_add, mul_one_div_cancel hEr1.ne']; ring
    have hquot : 0 < resReward E (r + 1) / resReward E r := div_pos hEr1 hEr
    linarith
  have hH : r + 1 ≤ tripletH r E (r - 1) (r + 1) :=
    le_tripletH_of_isGoodTriplet hE hAnti (by omega) le_rfl hrn hgood
  have hmem1 : (r - 1, r + 1) ∈ setX1 r E :=
    (mem_setX1_iff r E (r - 1) (r + 1)).mpr ⟨by omega, Finset.mem_Icc.mpr ⟨le_rfl, hrn⟩, by omega⟩
  have hmin : min (tripletH r E (r - 1) (r + 1)) (r + 1) = r + 1 := Nat.min_eq_right hH
  have hle := hCandMax (candP1 r E (r - 1) (r + 1)) (candP1_mem_candidateSet hmem1)
  have hdiff := obj_candP1_r_sub_one_sub_candP0 hE hr hmin (by omega) hrn
  have hth : tripletTheta r (r - 1) (r + 1) = 3 / 2 := by
    rw [tripletTheta_def, Nat.cast_sub hr, Nat.cast_one]; push_cast; ring
  have hSr : 0 < partialInvSum E r (r + 1) := partialInvSum_pos hE hr (by omega) hrn
  rw [hth] at hdiff
  have hdiv : (3 / 2 : ℝ) / partialInvSum E r (r + 1) ≤ resReward E r / 2 := by linarith
  have hmul : 3 / 2 ≤ (resReward E r / 2) * partialInvSum E r (r + 1) :=
    (div_le_iff₀ hSr).mp hdiv
  rw [hSexpand] at hmul
  have hEr_ne : resReward E r ≠ 0 := hEr.ne'
  have hEr1_ne : resReward E (r + 1) ≠ 0 := hEr1.ne'
  have hprod : 3 / 2 * (2 * resReward E (r + 1)) ≤
      (resReward E r / 2) * (1 / resReward E r + 1 / resReward E (r + 1)) *
        (2 * resReward E (r + 1)) :=
    mul_le_mul_of_nonneg_right hmul (by positivity)
  have hsimp : (resReward E r / 2) * (1 / resReward E r + 1 / resReward E (r + 1)) *
      (2 * resReward E (r + 1)) = resReward E (r + 1) + resReward E r := by
    field_simp [hEr_ne, hEr1_ne]
  linarith

/-- `IsMaxOn` wrapper for **Lemma 20**. -/
theorem candP0_max_resReward_add_one_le_of_isMaxOn {n r : ℕ} {E : Fin n → ℝ} (hr : 1 ≤ r)
    (hrn : r + 1 ≤ n) (hE : IsPosReward E) (hAnti : Antitone E)
    (hMax : IsMaxOn (twoPlayerLP1Obj r E) (candidateSet r E) (candP0 n r)) :
    resReward E (r + 1) ≤ resReward E r / 2 :=
  candP0_max_resReward_add_one_le hr hrn hE hAnti hMax

end Papers.arxiv_2402_05300

end
