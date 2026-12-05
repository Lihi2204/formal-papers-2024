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

public import Papers.arxiv_2402_05300.TwoPlayerDominance

/-!
# Two-Player General-$r$ Dominance Cases 2–3 and Theorem 3 Solution of $(\text{P-}1,\dots,r)$

Formalization of Appendix E Dominance Lemmas 18 and 19 and Section III-C Theorem 3
(`\label{lemma:a0b0explicit_1}`,
Appendix E `\label{app:a0b0explicit_1}`) proving hypersimplex validity, primal feasibility, and
global LP optimality of the candidate family $\mathcal{A}$ for $(\text{P-}1, 2, \dots, r)$ in
Mevan Wijewardena and Michael J. Neely, *Multi-Player Resource-Sharing Games with Fair Reward
Allocation* (`arXiv:2402.05300v4`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_05300.candP2_dominance_bounds`,
  `Papers.arxiv_2402_05300.candP3_dominance_bounds`: dominance bounds for $\mathcal{A}_2$,
  $\mathcal{A}_3$.
- `Papers.arxiv_2402_05300.candP0_mem_hypersimplex`–`candP3_mem_hypersimplex`,
  `Papers.arxiv_2402_05300.candidateSet_subset_hypersimplex`: hypersimplex validity.
- `Papers.arxiv_2402_05300.twoPlayerLP1FeasibleSet`,
  `Papers.arxiv_2402_05300.candP1_mem_twoPlayerLP1FeasibleSet`–
  `Papers.arxiv_2402_05300.candP0_mem_twoPlayerLP1FeasibleSet`: primal feasibility.
- `Papers.arxiv_2402_05300.exists_isMaxOn_twoPlayerLP1FeasibleSet_of_mem_candidateSet`,
  `Papers.arxiv_2402_05300.exists_candidateSet_isMaxOn_twoPlayerLP1FeasibleSet`: LP optimality.

## Source correspondence

- Section III-C Theorem 3 (`\label{lemma:a0b0explicit_1}`, `main.tex:1206-1282`) and Appendix E,
  Lemma 18 (`\label{lemma:comes_from_A2}`, `main.tex:1883-2012`),
  and Lemma 19 (`\label{lemma:comes_from_A3}`, `main.tex:2049-2159`) of `arXiv:2402.05300v4`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2402_05300

/-! ### Coordinate equations, finite interval sums, and factored objective differences -/

private theorem candP0Coord_eq (r k : ℕ) :
    candP0Coord r k = if 1 ≤ k ∧ k ≤ r then 1 else 0 := rfl
private theorem candP1Coord_eq {n r : ℕ} {E : Fin n → ℝ} {a b c : ℕ}
    (hb : min (tripletH r E a c) c = b) (k : ℕ) :
    candP1Coord r E a c k = if 1 ≤ k ∧ k ≤ a then 1 else if a + 1 ≤ k ∧ k ≤ b then
      tripletDelta r a b c / (resReward E k * partialInvSum E (a + 1) b) else
      if b + 1 ≤ k ∧ k ≤ c then 1 else 0 := by subst hb; rfl
private theorem candP2Coord_eq {n r : ℕ} {E : Fin n → ℝ} {a b c : ℕ}
    (hc : tripletE r E a b = c) (k : ℕ) :
    candP2Coord r E a b k = if 1 ≤ k ∧ k ≤ a then 1 else if a + 1 ≤ k ∧ k ≤ b then
      resReward E b / resReward E k else if b + 1 ≤ k ∧ k ≤ c - 1 then 1 else if k = c then
      tripletDelta r a b c - resReward E b * partialInvSum E (a + 1) (b - 1) else 0 := by
  subst hc; rfl
private theorem candP3Coord_eq {n r : ℕ} {E : Fin n → ℝ} {a b c : ℕ}
    (ha : tripletG r E b c = a) (k : ℕ) :
    candP3Coord r E b c k = if 1 ≤ k ∧ k ≤ a - 1 then 1 else if k = a then
      tripletDelta r a b c - resReward E b * partialInvSum E (a + 1) (b - 1) else
      if a + 1 ≤ k ∧ k ≤ b then resReward E b / resReward E k else
      if b + 1 ≤ k ∧ k ≤ c then 1 else 0 := by subst ha; rfl
private theorem resR_anti {n : ℕ} {E : Fin n → ℝ} (hA : Antitone E) (i j : ℕ) (h1 : 1 ≤ i)
    (hij : i ≤ j) (hjn : j ≤ n) : resReward E j ≤ resReward E i :=
  resReward_antitone hA h1 hij hjn
private theorem sum_Icc_split' (g : ℕ → ℝ) {u v w : ℕ} (huv : u ≤ v + 1) (hvw : v ≤ w) :
    (∑ i ∈ Finset.Icc u w, g i) =
      (∑ i ∈ Finset.Icc u v, g i) + (∑ i ∈ Finset.Icc (v + 1) w, g i) := by
  rw [show Finset.Icc u w = Finset.Icc u v ∪ Finset.Icc (v + 1) w from by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1 h2; omega)]
private theorem sum_Icc_sub_right' (f : ℕ → ℝ) {u v : ℕ} (hv : 1 ≤ v) (huv : u ≤ v) :
    (∑ i ∈ Finset.Icc u v, f i) = (∑ i ∈ Finset.Icc u (v - 1), f i) + f v := by
  rw [sum_Icc_split' f (u := u) (v := v - 1) (w := v) (by omega) (by omega),
    show v - 1 + 1 = v by omega, Finset.Icc_self, Finset.sum_singleton]
private theorem sum_Icc_add_left' (f : ℕ → ℝ) {u v : ℕ} (huv : u ≤ v) :
    (∑ i ∈ Finset.Icc u v, f i) = f u + ∑ i ∈ Finset.Icc (u + 1) v, f i := by
  rw [sum_Icc_split' f (u := u) (v := u) (w := v) (by omega) huv, Finset.Icc_self,
    Finset.sum_singleton]
private theorem sum_Icc_const_sub' {u v : ℕ} (huv : u ≤ v) (x : ℝ) :
    (∑ _i ∈ Finset.Icc (u + 1) v, x) = ((v : ℝ) - (u : ℝ)) * x := by
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show v + 1 - (u + 1) = v - u by omega,
    Nat.cast_sub huv]
private theorem sum_Icc_linear {n : ℕ} (E : Fin n → ℝ) {f : ℕ → ℝ} {u v : ℕ} (huv : u ≤ v)
    (α β : ℝ) (hf : ∀ i, u + 1 ≤ i → i ≤ v → f i = α + β * (1 / resReward E i)) :
    (∑ i ∈ Finset.Icc (u + 1) v, f i) = ((v : ℝ) - (u : ℝ)) * α + β * partialInvSum E (u + 1) v :=
  by rw [← sum_Icc_const_sub' huv α, partialInvSum_eq_sum_Icc, Finset.mul_sum,
    ← Finset.sum_add_distrib]
     exact Finset.sum_congr rfl fun i hi ↦ hf i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
private theorem sum_Icc_zero' {f : ℕ → ℝ} {u v : ℕ} (hf : ∀ i, u ≤ i → i ≤ v → f i = 0) :
    (∑ i ∈ Finset.Icc u v, f i) = 0 :=
  Finset.sum_eq_zero fun i hi ↦ hf i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
private theorem sum_Icc_one' {f : ℕ → ℝ} {u v : ℕ} (huv : u ≤ v)
    (hf : ∀ i, u + 1 ≤ i → i ≤ v → f i = 1) :
    (∑ i ∈ Finset.Icc (u + 1) v, f i) = (v : ℝ) - (u : ℝ) := by
  rw [Finset.sum_congr rfl fun i hi ↦ hf i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2,
    sum_Icc_const_sub' huv 1, mul_one]
private theorem sum_Icc_one_1' {f : ℕ → ℝ} (v : ℕ) (hf : ∀ i, 1 ≤ i → i ≤ v → f i = 1) :
    (∑ i ∈ Finset.Icc 1 v, f i) = (v : ℝ) := by
  simpa [Nat.cast_zero, sub_zero] using sum_Icc_one' (u := 0) (v := v) (Nat.zero_le v) hf
private theorem le_of_setX1 {n r : ℕ} {E : Fin n → ℝ} {q : EuclideanSpace ℝ (Fin n)}
    (hM : ∀ p ∈ candidateSet r E, twoPlayerLP1Obj r E p ≤ twoPlayerLP1Obj r E q)
    (a c : ℕ) (ha : a < r) (hc1 : r + 1 ≤ c) (hcn : c ≤ n) (hH : r < tripletH r E a c) :
    twoPlayerLP1Obj r E (candP1 r E a c) ≤ twoPlayerLP1Obj r E q :=
  hM _ (candP1_mem_candidateSet ((mem_setX1_iff r E a c).mpr
    ⟨ha, Finset.mem_Icc.mpr ⟨hc1, hcn⟩, hH⟩))
private theorem le_of_setX2 {n r : ℕ} {E : Fin n → ℝ} {q : EuclideanSpace ℝ (Fin n)}
    (hM : ∀ p ∈ candidateSet r E, twoPlayerLP1Obj r E p ≤ twoPlayerLP1Obj r E q) (a b : ℕ)
    (ha : a < r) (hb1 : r + 1 ≤ b) (hbn : b ≤ n) (hbc : b < tripletE r E a b)
    (hEn : tripletE r E a b ≤ n) : twoPlayerLP1Obj r E (candP2 r E a b) ≤ twoPlayerLP1Obj r E q :=
  hM _ (candP2_mem_candidateSet ((mem_setX2_iff r E a b).mpr
    ⟨ha, Finset.mem_Icc.mpr ⟨hb1, hbn⟩, hbc, hEn⟩))
private theorem le_of_setX3 {n r : ℕ} {E : Fin n → ℝ} {q : EuclideanSpace ℝ (Fin n)}
    (hM : ∀ p ∈ candidateSet r E, twoPlayerLP1Obj r E p ≤ twoPlayerLP1Obj r E q) (b c : ℕ)
    (hb1 : r + 1 ≤ b) (hbn : b ≤ n) (hc1 : r + 1 ≤ c) (hcn : c ≤ n) (hbc : b ≤ c)
    (ha0 : 0 < tripletG r E b c) (har : tripletG r E b c < r) :
    twoPlayerLP1Obj r E (candP3 r E b c) ≤ twoPlayerLP1Obj r E q :=
  hM _ (candP3_mem_candidateSet ((mem_setX3_iff r E b c).mpr
    ⟨Finset.mem_Icc.mpr ⟨hb1, hbn⟩, Finset.mem_Icc.mpr ⟨hc1, hcn⟩, hbc, ha0, har⟩))
private theorem nonpos_sub_mul {x y s : ℝ} (hxy : x ≤ y) (hs : 0 ≤ s) : (x - y) * s ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxy) hs
private theorem le_mul_sub_partialInvSum {n : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    {a b : ℕ} (hab : a < b) (hbn : b ≤ n) {D θ : ℝ} (h : D * partialInvSum E (a + 1) b ≤ θ) :
    D ≤ resReward E b * (θ - D * partialInvSum E (a + 1) (b - 1)) := by
  have hEb : 0 < resReward E b := resReward_pos hE (by omega) hbn
  have hexp : resReward E b * (θ - D * partialInvSum E (a + 1) (b - 1)) - D =
      resReward E b * (θ - D * partialInvSum E (a + 1) b) := by
    rw [partialInvSum_sub_right E (a := a + 1) (b := b) (by omega) (by omega)]
    field_simp [hEb.ne']; ring
  nlinarith
private theorem theta_le_of_b_eq_r_add_one {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    {a b : ℕ} (ha : a ≤ r) (hb : r + 1 = b) (hrn : r ≤ n) {D : ℝ}
    (hD : ∀ i, a + 1 ≤ i → i ≤ r → resReward E i / 2 ≤ D) :
    tripletTheta r a b ≤ D * partialInvSum E (a + 1) (b - 1) + 1 := by
  rw [← hb, Nat.add_sub_cancel, tripletTheta_def, partialInvSum_eq_sum_Icc, Finset.mul_sum]
  have h1 : ((r : ℝ) - (a : ℝ)) * (1 / 2 : ℝ) ≤
      ∑ i ∈ Finset.Icc (a + 1) r, D * (1 / resReward E i) := by
    rw [← sum_Icc_const_sub' ha (1 / 2)]; refine Finset.sum_le_sum fun i hi ↦ ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
    rw [mul_one_div, le_div_iff₀ (resReward_pos hE (by omega) (by omega))]; linarith [hD i h1 h2]
  push_cast; linarith
private theorem obj_candP2_step_a {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E) {a b c : ℕ}
    (hc1 : tripletE r E a b = c) (hc2 : tripletE r E (a + 1) b = c) (ha : a + 1 < r) (hrb : r < b)
    (hbc : b < c) (hcn : c ≤ n) :
    (twoPlayerLP1Obj r E (candP2 r E a b) - twoPlayerLP1Obj r E (candP2 r E (a + 1) b)) *
        resReward E (a + 1) =
      (resReward E c - resReward E (a + 1) / 2) * (resReward E (a + 1) - resReward E b) := by
  have hSstep : partialInvSum E (a + 2) (b - 1) =
      partialInvSum E (a + 1) (b - 1) - 1 / resReward E (a + 1) := by
    linarith [partialInvSum_add_left E (a := a + 1) (b := b - 1) (by omega)]
  rw [twoPlayerLP1Obj_candP2_eq hE hc1 (by omega) hrb hbc hcn,
    twoPlayerLP1Obj_candP2_eq hE hc2 ha hrb hbc hcn,
    sum_Icc_sub_right' _ (u := 1) (v := a + 1) (by omega) (by omega), Nat.add_sub_cancel,
    hSstep, tripletTheta_def, tripletTheta_def, tripletDelta_def, tripletDelta_def]
  push_cast; field_simp [resReward_ne_zero hE (by omega : 1 ≤ a + 1) (by omega)]; ring
private theorem obj_candP2_sub_candP3_shift_c {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    {a b c : ℕ} (hc : tripletE r E a b = c) (hg : tripletG r E b (c - 1) = a + 1)
    (ha : a + 1 < r) (hrb : r < b) (hbc : b < c) (hcn : c ≤ n) :
    twoPlayerLP1Obj r E (candP2 r E a b) - twoPlayerLP1Obj r E (candP3 r E b (c - 1)) =
      (resReward E c - resReward E (a + 1) / 2) *
        (tripletDelta r a b c + 1 - resReward E b * partialInvSum E (a + 1) b) := by
  have hSstep : partialInvSum E (a + 2) (b - 1) =
      partialInvSum E (a + 1) (b - 1) - 1 / resReward E (a + 1) := by
    linarith [partialInvSum_add_left E (a := a + 1) (b := b - 1) (by omega)]
  rw [twoPlayerLP1Obj_candP2_eq hE hc (by omega) hrb hbc hcn,
    twoPlayerLP1Obj_candP3_eq hE hg (by omega) ha hrb (by omega) (by omega),
    show a + 1 - 1 = a by omega, hSstep,
    mul_partialInvSum_eq_add_one hE (a := a + 1) (b := b) (by omega) (by omega) (by omega),
    tripletTheta_def, tripletTheta_def, tripletDelta_def, tripletDelta_def,
    Nat.cast_sub (show 1 ≤ c by omega)]
  push_cast; field_simp [resReward_ne_zero hE (by omega : 1 ≤ a + 1) (by omega)]; ring
private theorem obj_candP2_sub_candP3_same {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    {a b c : ℕ} (hc : tripletE r E a b = c) (hg : tripletG r E b c = a) (ha0 : 0 < a)
    (har : a < r) (hrb : r < b) (hbc : b < c) (hcn : c ≤ n) :
    twoPlayerLP1Obj r E (candP2 r E a b) - twoPlayerLP1Obj r E (candP3 r E b c) =
      (resReward E c - resReward E a / 2) *
        (tripletDelta r a b c - resReward E b * partialInvSum E (a + 1) b) := by
  rw [twoPlayerLP1Obj_candP2_eq hE hc har hrb hbc hcn,
    twoPlayerLP1Obj_candP3_eq hE hg ha0 har hrb hbc.le hcn, sum_Icc_sub_right' _ ha0 ha0,
    sum_Icc_sub_right' _ (u := b + 1) (v := c) (by omega) (by omega),
    ← mul_partialInvSum_sub_one hE (a := a + 1) (b := b) (by omega) (by omega) (by omega)]; ring
private theorem obj_candP2_step_b {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E) {a b c : ℕ}
    (hc1 : tripletE r E a b = c) (hc2 : tripletE r E a (b + 1) = c) (ha : a < r) (hrb : r < b)
    (hbc : b + 1 < c) (hcn : c ≤ n) :
    twoPlayerLP1Obj r E (candP2 r E a b) - twoPlayerLP1Obj r E (candP2 r E a (b + 1)) =
      (resReward E b - resReward E (b + 1)) *
        (tripletTheta r a b - resReward E c * partialInvSum E (a + 1) b) := by
  rw [twoPlayerLP1Obj_candP2_eq hE hc1 ha hrb (by omega) hcn,
    twoPlayerLP1Obj_candP2_eq hE hc2 ha (by omega) hbc hcn, Nat.add_sub_cancel,
    sum_Icc_add_left' _ (u := b + 1) (v := c - 1) (by omega),
    ← mul_partialInvSum_sub_one hE (a := a + 1) (b := b) (by omega) (by omega) (by omega),
    tripletTheta_def, tripletTheta_def, tripletDelta_def, tripletDelta_def]; push_cast; ring
private theorem obj_candP3_step_b {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E) {a b c : ℕ}
    (hg1 : tripletG r E b c = a) (hg2 : tripletG r E (b + 1) c = a) (ha0 : 0 < a) (har : a < r)
    (hrb : r < b) (hbc : b + 1 ≤ c) (hcn : c ≤ n) :
    twoPlayerLP1Obj r E (candP3 r E b c) - twoPlayerLP1Obj r E (candP3 r E (b + 1) c) =
      (resReward E b - resReward E (b + 1)) *
        (tripletTheta r a b - (resReward E a / 2) * partialInvSum E (a + 1) b) := by
  rw [twoPlayerLP1Obj_candP3_eq hE hg1 ha0 har hrb (by omega) hcn,
    twoPlayerLP1Obj_candP3_eq hE hg2 ha0 har (by omega) hbc hcn, Nat.add_sub_cancel,
    sum_Icc_add_left' _ (u := b + 1) (v := c) hbc,
    ← mul_partialInvSum_sub_one hE (a := a + 1) (b := b) (by omega) (by omega) (by omega),
    tripletTheta_def, tripletTheta_def, tripletDelta_def, tripletDelta_def]; push_cast; ring

/-! ### Lemma 18 and Lemma 19: Dominance bounds for $\mathcal{A}_2$ and $\mathcal{A}_3$ -/

/-- Dominance bounds when $\vec{p}^{2,a,b}$ with $(a, b) \in \mathcal{X}_2$ maximizes $z$ over
$\mathcal{A}$ under Assumptions **A1** and **A2**. -/
theorem candP2_dominance_bounds {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) (hA1 : SatisfiesA1 E) (hA2 : SatisfiesA2 r E) {a b : ℕ}
    (hmem : (a, b) ∈ setX2 r E) (hCandMax :
      ∀ q ∈ candidateSet r E, twoPlayerLP1Obj r E q ≤ twoPlayerLP1Obj r E (candP2 r E a b)) :
    let c := tripletE r E a b; let θ := tripletTheta r a b
    (1 / 2 ≤ resReward E c / resReward E (a + 1) ∧ resReward E (a + 1) / 2 ≤ resReward E c) ∧
      (0 < a → resReward E c / resReward E a ≤ 1 / 2 ∧ resReward E c ≤ resReward E a / 2) ∧
      θ ≤ resReward E c * partialInvSum E (a + 1) (b - 1) + 1 ∧
      resReward E c * partialInvSum E (a + 1) b ≤ θ ∧
      resReward E c ≤ resReward E b * (θ - resReward E c * partialInvSum E (a + 1) (b - 1)) := by
  dsimp only; obtain ⟨ha, hbIcc, hbc, hcn⟩ := (mem_setX2_iff r E a b).mp hmem
  obtain ⟨hb1, hbn⟩ := Finset.mem_Icc.mp hbIcc; have halt := mem_setX2_lt_sub_one hE hmem
  have hdel_bds := tripletDelta_bounds_of_mem_setX2 hA2 hmem; dsimp only at hdel_bds
  have hgood := isGoodTriplet_tripletE (r := r) (E := E) (a := a) (b := b) hcn
  have hbad := isBadTriplet_tripletE_sub_one (r := r) (E := E) (a := a) (b := b) (by omega)
  set c := tripletE r E a b with hc_def; have hc_eq := hc_def.symm
  have hp1 : resReward E (a + 1) / 2 ≤ resReward E c := by
    by_cases hgs : IsGoodTriplet r E (a + 1) b (c - 1)
    · have hg : tripletG r E b (c - 1) = a + 1 :=
        (tripletG_eq_iff hE hAnti (by omega) (by omega) hb1 hbn).mpr ⟨hgs, by simpa using hbad⟩
      nlinarith [obj_candP2_sub_candP3_shift_c hE hc_eq hg (by omega) (by omega) hbc hcn,
        le_of_setX3 hCandMax b (c - 1) hb1 hbn (by omega) (by omega) (by omega)
          (by rw [hg]; omega) (by rw [hg]; omega), hdel_bds.1]
    · rw [not_isGoodTriplet_iff_isBadTriplet] at hgs
      have hc2 : tripletE r E (a + 1) b = c :=
        (tripletE_eq_iff (by omega) hcn).mpr ⟨hgood.add_one_left hE hAnti halt hb1 hbn, hgs⟩
      nlinarith [obj_candP2_step_a hE hc_eq hc2 (by omega) (by omega) hbc hcn,
        resReward_strictAnti hAnti hA1 (by omega : 1 ≤ a + 1) (by omega : a + 1 < b) hbn,
        nonpos_sub_mul (le_of_setX2 hCandMax (a + 1) b (Nat.add_lt_of_lt_sub halt) hb1 hbn
          (by rw [hc2]; exact hbc) (by rw [hc2]; exact hcn))
          (resReward_pos hE (Nat.le_add_left 1 a) (by omega)).le]
  have hp2 (ha0 : 0 < a) : resReward E c ≤ resReward E a / 2 := by
    by_cases hgs : IsGoodTriplet r E (a - 1) b c
    · have hc_sub : tripletE r E (a - 1) b = c := (tripletE_eq_iff (by omega) hcn).mpr
        ⟨hgs, hbad.sub_one_left hE hAnti ha0 ha hb1 hbn⟩
      have ha1 : a - 1 + 1 = a := by omega
      have hdiff := obj_candP2_step_a hE hc_sub (by rw [ha1]) (by omega) (by omega) hbc hcn
      rw [ha1] at hdiff; nlinarith [resReward_strictAnti hAnti hA1 ha0 (by omega : a < b) hbn,
        nonpos_sub_mul (le_of_setX2 hCandMax (a - 1) b (by omega) hb1 hbn
          (by rw [hc_sub]; exact hbc) (by rw [hc_sub]; exact hcn))
          (resReward_pos hE ha0 (by omega)).le]
    · rw [not_isGoodTriplet_iff_isBadTriplet] at hgs
      have hg : tripletG r E b c = a := (tripletG_eq_iff hE hAnti ha0 ha hb1 hbn).mpr ⟨hgood, hgs⟩
      nlinarith [obj_candP2_sub_candP3_same hE hc_eq hg ha0 ha (by omega) hbc hcn,
        le_of_setX3 hCandMax b c hb1 hbn (by omega) hcn hbc.le
          (by rw [hg]; exact ha0) (by rw [hg]; exact ha), hdel_bds.2]
  have hp3 : tripletTheta r a b ≤ resReward E c * partialInvSum E (a + 1) (b - 1) + 1 := by
    rcases eq_or_lt_of_le hb1 with hbeq | hblt
    · exact theta_le_of_b_eq_r_add_one hE ha.le hbeq (by omega) fun i hi1 _ ↦ by
        linarith [resR_anti hAnti (a + 1) i (by omega) hi1 (by omega)]
    · have hb_add : b - 1 + 1 = b := by omega
      have hth : tripletTheta r a (b - 1) = tripletTheta r a b - 1 := by
        rw [tripletTheta_def, tripletTheta_def, Nat.cast_sub (by omega), Nat.cast_one]; ring
      by_cases hgs : IsGoodTriplet r E a (b - 1) (c - 1)
      · have hH : tripletH r E a (c - 1) = b - 1 :=
          (tripletH_eq_iff hE hAnti ha (by omega) (by omega)).mpr
            ⟨hgs, by simpa [hb_add] using hbad⟩
        have hc_add : c - 1 + 1 = c := by omega
        have hdiff := obj_candP1_sub_candP2_shift hE (b := b - 1) (c := c - 1)
          (by rw [hH]; exact Nat.min_eq_left (by omega)) (by rw [hb_add, hc_add]) ha
          (by omega) (by omega) (by omega)
        rw [hb_add, hc_add] at hdiff
        have hdel : tripletDelta r a (b - 1) (c - 1) = tripletDelta r a b c := by
          rw [tripletDelta_def, tripletDelta_def, Nat.cast_sub (by omega),
            Nat.cast_sub (by omega)]; ring
        have hmul := mul_partialInvSum_sub_one hE (a := a + 1) (b := b) (by omega) (by omega) hbn
        nlinarith [nonpos_sub_mul (le_of_setX1 hCandMax a (c - 1) ha (by omega) (by omega)
          (by rw [hH]; omega)) (partialInvSum_pos hE (a := a + 1) (b := b - 1)
          (by omega) (by omega) (by omega)).le]
      · rw [not_isGoodTriplet_iff_isBadTriplet] at hgs
        have hc_sub : tripletE r E a (b - 1) = c := (tripletE_eq_iff (by omega) hcn).mpr
          ⟨hgood.sub_one_mid hE hAnti ha hblt hbn, hgs⟩
        have hdiff := obj_candP2_step_b hE hc_sub (by rw [hb_add]) ha (by omega) (by omega) hcn
        rw [hb_add, hth] at hdiff; nlinarith [le_of_setX2 hCandMax a (b - 1) ha (by omega)
          (by omega) (by rw [hc_sub]; omega) (by rw [hc_sub]; exact hcn),
          resReward_strictAnti hAnti hA1 (by omega : 1 ≤ b - 1) (by omega : b - 1 < b) hbn]
  have hp4 : resReward E c * partialInvSum E (a + 1) b ≤ tripletTheta r a b := by
    by_cases hgb1 : IsGoodTriplet r E a (b + 1) c
    · rcases eq_or_lt_of_le (show b + 1 ≤ c by omega) with hbeq | hblt
      · have hH : b + 1 ≤ tripletH r E a (b + 1) :=
          le_tripletH_of_isGoodTriplet hE hAnti ha (by omega) (by omega) (hbeq.symm ▸ hgb1)
        have hdiff := obj_candP1_sub_candP2_diag hE (Nat.min_eq_right hH)
          (hc_eq.trans hbeq.symm) ha (by omega) (by omega)
        have hS1 :=
          partialInvSum_pos hE (a := a + 1) (b := b + 1) (by omega) (by omega) (by omega)
        have hdel : tripletDelta r a b c = (r : ℝ) - (a : ℝ) - 1 := by
          rw [← hbeq, tripletDelta_def]; push_cast; ring
        have hquot : 1 ≤ resReward E b * (1 / resReward E (b + 1)) := by
          rw [mul_one_div, one_le_div (resReward_pos hE (by omega) (by omega))]
          exact resR_anti hAnti b (b + 1) (by omega) (by omega) (by omega)
        have hSstep : resReward E b * partialInvSum E (a + 1) (b + 1) =
            resReward E b * partialInvSum E (a + 1) b +
              resReward E b * (1 / resReward E (b + 1)) :=
          by rw [partialInvSum_add_right E (a := a + 1) (b := b) (by omega), mul_add]
        have h := nonpos_sub_mul (le_of_setX1 hCandMax a (b + 1) ha (by omega) (by omega)
          (by omega)) hS1.le
        rw [← hbeq]; nlinarith
      · have hc2 : tripletE r E a (b + 1) = c :=
          (tripletE_eq_iff (by omega) hcn).mpr ⟨hgb1, hbad.add_one_mid hE hAnti ha hb1 (by omega)⟩
        nlinarith [obj_candP2_step_b hE hc_eq hc2 ha (by omega) hblt hcn,
          le_of_setX2 hCandMax a (b + 1) ha (by omega) (by omega) (by rw [hc2]; exact hblt)
            (by rw [hc2]; exact hcn),
          resReward_strictAnti hAnti hA1 (by omega : 1 ≤ b) (by omega : b < b + 1) (by omega)]
    · rw [not_isGoodTriplet_iff_isBadTriplet] at hgb1
      have hH : tripletH r E a c = b :=
        (tripletH_eq_iff hE hAnti ha hb1 (by omega)).mpr ⟨hgood, hgb1⟩
      have hdiff := obj_candP1_sub_candP2_same hE (b := b)
        (by rw [hH]; exact Nat.min_eq_left hbc.le) hc_eq ha (by omega) hbc hcn
      nlinarith [nonpos_sub_mul (le_of_setX1 hCandMax a c ha (by omega) hcn (by rw [hH]; omega))
        (partialInvSum_pos hE (a := a + 1) (b := b) (by omega) (by omega) hbn).le]
  refine ⟨⟨(le_div_iff₀ (resReward_pos hE (by omega) (by omega))).mpr (by linarith), hp1⟩,
    fun ha0 ↦ ⟨(div_le_iff₀ (resReward_pos hE ha0 (by omega))).mpr (by linarith [hp2 ha0]),
      hp2 ha0⟩, hp3, hp4, le_mul_sub_partialInvSum hE (by omega) hbn hp4⟩

/-- Dominance bounds when $\vec{p}^{3,b,c}$ with $(b, c) \in \mathcal{X}_3$ maximizes $z$ over
$\mathcal{A}$ under Assumptions **A1** and **A2**. -/
theorem candP3_dominance_bounds {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) (hA1 : SatisfiesA1 E) (hA2 : SatisfiesA2 r E) {b c : ℕ}
    (hmem : (b, c) ∈ setX3 r E) (hCandMax :
      ∀ q ∈ candidateSet r E, twoPlayerLP1Obj r E q ≤ twoPlayerLP1Obj r E (candP3 r E b c)) :
    let a := tripletG r E b c; let θ := tripletTheta r a b
    (c < n → resReward E (c + 1) ≤ resReward E a / 2) ∧
      θ ≤ (resReward E a / 2) * partialInvSum E (a + 1) (b - 1) + 1 ∧
      (resReward E a / 2) * partialInvSum E (a + 1) b ≤ θ ∧
      resReward E a / 2 ≤
        resReward E b * (θ - (resReward E a / 2) * partialInvSum E (a + 1) (b - 1)) ∧
      resReward E a ≤ 2 * resReward E c := by
  dsimp only; obtain ⟨hbIcc, hcIcc, hbc, ha0, har⟩ := (mem_setX3_iff r E b c).mp hmem
  obtain ⟨hb1, hbn⟩ := Finset.mem_Icc.mp hbIcc; obtain ⟨hc1, hcn⟩ := Finset.mem_Icc.mp hcIcc
  have hdel_bds := tripletDelta_bounds_of_mem_setX3 hE hAnti hA2 hmem; dsimp only at hdel_bds
  have hgood := isGoodTriplet_tripletG hE hAnti hb1 hbn har
  have hbad := isBadTriplet_tripletG_sub_one hE hAnti hb1 hbn ha0
  set a := tripletG r E b c with ha_def; have ha_eq := ha_def.symm
  have hp1 (hcn_lt : c < n) : resReward E (c + 1) ≤ resReward E a / 2 := by
    have hc_eq : tripletE r E (a - 1) b = c + 1 := (tripletE_eq_iff (by omega) (by omega)).mpr
      ⟨hgood.sub_one_left_add_one_right hE ha0 (by omega) hbn, by simpa using hbad⟩
    have ha1 : a - 1 + 1 = a := by omega
    have hdiff := obj_candP2_sub_candP3_shift_c hE hc_eq (by simp [ha1, ha_eq])
      (by omega) (by omega) (by omega) (by omega)
    simp only [Nat.add_sub_cancel, ha1] at hdiff
    have hdel_eq : tripletDelta r (a - 1) b (c + 1) = tripletDelta r a b c := by
      rw [tripletDelta_def, tripletDelta_def, Nat.cast_sub ha0]; push_cast; ring
    rw [hdel_eq] at hdiff; nlinarith [le_of_setX2 hCandMax (a - 1) b (by omega) hb1 hbn
      (by rw [hc_eq]; omega) (by rw [hc_eq]; omega), hdel_bds.1]
  have hp2 : tripletTheta r a b ≤ (resReward E a / 2) * partialInvSum E (a + 1) (b - 1) + 1 := by
    rcases eq_or_lt_of_le hb1 with hbeq | hblt
    · exact theta_le_of_b_eq_r_add_one hE har.le hbeq (by omega) fun i hi1 _ ↦ by
        linarith [resR_anti hAnti a i ha0 (by omega) (by omega)]
    · have hb_add : b - 1 + 1 = b := by omega
      by_cases hgs : IsGoodTriplet r E (a - 1) (b - 1) c
      · have hH : tripletH r E (a - 1) c = b - 1 :=
          (tripletH_eq_iff hE hAnti (by omega) (by omega) (by omega)).mpr
            ⟨hgs, by simpa [hb_add] using hbad⟩
        have ha1 : a - 1 + 1 = a := by omega
        have hdiff := obj_candP1_sub_candP3_shift hE (a := a - 1) (b := b - 1) (c := c)
          (by rw [hH]; exact Nat.min_eq_left (by omega)) (by rw [hb_add, ha1])
          (by omega) (by omega) (by omega) hcn
        rw [ha1, hb_add] at hdiff
        have hth : tripletTheta r (a - 1) (b - 1) = tripletTheta r a b - 1 / 2 := by
          rw [tripletTheta_def, tripletTheta_def, Nat.cast_sub ha0,
            Nat.cast_sub (by omega), Nat.cast_one]; ring
        have hdel : tripletDelta r (a - 1) (b - 1) c = tripletDelta r a b c := by
          rw [tripletDelta_def, tripletDelta_def, Nat.cast_sub ha0, Nat.cast_sub (by omega)]; ring
        have hSstep : (resReward E a / 2) * partialInvSum E a (b - 1) =
            1 / 2 + (resReward E a / 2) * partialInvSum E (a + 1) (b - 1) := by
          rw [partialInvSum_add_left E (a := a) (b := b - 1) (by omega), mul_add]
          field_simp [resReward_ne_zero hE ha0 (by omega)]
        have hmul := mul_partialInvSum_sub_one hE (a := a) (b := b) ha0 (by omega) hbn
        nlinarith [nonpos_sub_mul (le_of_setX1 hCandMax (a - 1) c (by omega) hc1 hcn
          (by rw [hH]; omega)) (partialInvSum_pos hE (a := a) (b := b - 1) ha0
          (by omega) (by omega)).le]
      · rw [not_isGoodTriplet_iff_isBadTriplet] at hgs
        have hg_sub : tripletG r E (b - 1) c = a :=
          (tripletG_eq_iff hE hAnti ha0 har (by omega) (by omega)).mpr
            ⟨hgood.sub_one_mid hE hAnti har hblt hbn, hgs⟩
        have hth_b : tripletTheta r a (b - 1) = tripletTheta r a b - 1 := by
          rw [tripletTheta_def, tripletTheta_def, Nat.cast_sub (by omega), Nat.cast_one]; ring
        have hdiff := obj_candP3_step_b hE hg_sub (by rw [hb_add]) ha0 har
          (by omega) (by omega) hcn
        rw [hb_add, hth_b] at hdiff; nlinarith [le_of_setX3 hCandMax (b - 1) c (by omega)
          (by omega) hc1 hcn (by omega) (by rw [hg_sub]; exact ha0) (by rw [hg_sub]; exact har),
          resReward_strictAnti hAnti hA1 (by omega : 1 ≤ b - 1) (by omega : b - 1 < b) hbn]
  have hp3 : (resReward E a / 2) * partialInvSum E (a + 1) b ≤ tripletTheta r a b := by
    have handle_p1 (hmin : min (tripletH r E a c) c = b) (hH : r < tripletH r E a c) :
        (resReward E a / 2) * partialInvSum E (a + 1) b ≤ tripletTheta r a b := by
      have hdiff := obj_candP1_sub_candP3_same hE hmin ha_eq ha0 har (by omega) hbc hcn
      nlinarith [nonpos_sub_mul (le_of_setX1 hCandMax a c har hc1 hcn hH)
        (partialInvSum_pos hE (a := a + 1) (b := b) (by omega) (by omega) hbn).le]
    rcases eq_or_lt_of_le hbc with hbeq | hblt
    · have hH := le_tripletH_of_isGoodTriplet hE hAnti har hb1 hbn hgood
      exact handle_p1 (by rw [hbeq]; exact Nat.min_eq_right (hbeq ▸ hH)) (by omega)
    · by_cases hgb1 : IsGoodTriplet r E a (b + 1) c
      · have hg2 : tripletG r E (b + 1) c = a :=
          (tripletG_eq_iff hE hAnti ha0 har (by omega) (by omega)).mpr
            ⟨hgb1, hbad.add_one_mid hE hAnti (by omega) hb1 (by omega)⟩
        nlinarith [obj_candP3_step_b hE ha_eq hg2 ha0 har (by omega) hblt hcn,
          le_of_setX3 hCandMax (b + 1) c (by omega) (by omega) hc1 hcn hblt
            (by rw [hg2]; exact ha0) (by rw [hg2]; exact har),
          resReward_strictAnti hAnti hA1 (by omega : 1 ≤ b) (by omega : b < b + 1) (by omega)]
      · rw [not_isGoodTriplet_iff_isBadTriplet] at hgb1
        have hH : tripletH r E a c = b :=
          (tripletH_eq_iff hE hAnti har hb1 (by omega)).mpr ⟨hgood, hgb1⟩
        exact handle_p1 (by rw [hH]; exact Nat.min_eq_left hblt.le) (by omega)
  have hp3' := le_mul_sub_partialInvSum hE (by omega) hbn hp3
  refine ⟨hp1, hp2, hp3, hp3', ?_⟩; rcases eq_or_lt_of_le hbc with hbeq | hblt
  · subst hbeq; nlinarith [resReward_pos hE (by omega) hbn, hp2, hp3']
  · have hc_eq : tripletE r E a b = c := (tripletE_eq_iff (by omega) hcn).mpr ⟨hgood, by
      simpa [Nat.sub_add_cancel ha0] using
        hbad.add_one_left_sub_one_right hE (by omega) hb1 hbn (by omega)⟩
    nlinarith [obj_candP2_sub_candP3_same hE hc_eq ha_eq ha0 har (by omega) hblt hcn,
      le_of_setX2 hCandMax a b har hb1 hbn (by rw [hc_eq]; exact hblt) (by rw [hc_eq]; exact hcn),
      hdel_bds.2]

/-! ### Theorem 3, Part 1: Hypersimplex validity of candidate vectors -/

private theorem toLp_mem_hypersimplex {n r : ℕ} {f : ℕ → ℝ}
    (hbounds : ∀ i, 1 ≤ i → i ≤ n → 0 ≤ f i ∧ f i ≤ 1)
    (hsum : ∑ i ∈ Finset.Icc 1 n, f i = (r : ℝ)) :
    WithLp.toLp 2 (fun k : Fin n ↦ f (k.1 + 1)) ∈ hypersimplex n (r : ℝ) := by
  rw [mem_hypersimplex_iff]; refine ⟨fun k ↦ hbounds (k.1 + 1) (by omega) (by omega), ?_⟩
  change (∑ k : Fin n, f (k.1 + 1)) = (r : ℝ); rw [sum_fin_eq_sum_Icc, hsum]
private theorem div_resR_mem_unit {n : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {i b : ℕ} (hi : 1 ≤ i) (hib : i ≤ b) (hbn : b ≤ n) :
    0 ≤ resReward E b / resReward E i ∧ resReward E b / resReward E i ≤ 1 :=
  have hEi : 0 < resReward E i := resReward_pos hE hi (by omega)
  ⟨div_nonneg (resReward_pos hE (by omega) hbn).le hEi.le,
    (div_le_one hEi).mpr (resR_anti hAnti i b hi hib hbn)⟩
private theorem cand_sum_eq_r {n r a b c : ℕ} {f : ℕ → ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hcn : c ≤ n) (fa fb fc : ℝ) (h1 : (∑ i ∈ Finset.Icc 1 a, f i) = fa)
    (h2 : (∑ i ∈ Finset.Icc (a + 1) b, f i) = fb)
    (h3 : (∑ i ∈ Finset.Icc (b + 1) c, f i) = fc)
    (h4 : ∀ i, c + 1 ≤ i → i ≤ n → f i = 0) (hr : fa + fb + fc = (r : ℝ)) :
    (∑ i ∈ Finset.Icc 1 n, f i) = (r : ℝ) := by
  rw [sum_Icc_split' f (u := 1) (v := a) (w := n) (by omega) (le_trans hab (le_trans hbc hcn)),
    sum_Icc_split' f (u := a + 1) (v := b) (w := n) (by omega) (le_trans hbc hcn),
    sum_Icc_split' f (u := b + 1) (v := c) (w := n) (by omega) hcn, h1, h2, h3, sum_Icc_zero' h4]
  linarith

/-- Membership of the prefix candidate vector $\vec{p}^0$ in the hypersimplex $\mathcal{I}$. -/
theorem candP0_mem_hypersimplex {n r : ℕ} (hr : r ≤ n) : candP0 n r ∈ hypersimplex n (r : ℝ) := by
  refine toLp_mem_hypersimplex (fun i _ _ ↦ by rw [candP0Coord_eq]; split_ifs <;> norm_num) ?_
  rw [sum_Icc_split' _ (u := 1) (v := r) (w := n) (by omega) hr,
    sum_Icc_one_1' r (fun i _ _ ↦ by rw [candP0Coord_eq]; split_ifs <;> first | omega | rfl),
    sum_Icc_zero' (fun i _ _ ↦ by rw [candP0Coord_eq]; split_ifs <;> first | omega | rfl),
    add_zero]

/-- Membership of $\vec{p}^{1,a,c}$ in the hypersimplex $\mathcal{I}$ for
$(a, c) \in \mathcal{X}_1$. -/
theorem candP1_mem_hypersimplex {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {a c : ℕ} (hmem : (a, c) ∈ setX1 r E) :
    candP1 r E a c ∈ hypersimplex n (r : ℝ) := by
  obtain ⟨ha, hrb, hbc, hcn⟩ := mem_setX1_bounds hmem
  have hgood := isGoodTriplet_of_mem_setX1 hE hAnti hmem
  have hdel_pos := tripletDelta_pos_of_mem_setX1 hE hAnti hmem; dsimp only at hdel_pos
  set b := min (tripletH r E a c) c with hb_def; have hC := candP1Coord_eq hb_def.symm
  have hSpos := partialInvSum_pos hE (a := a + 1) (b := b) (by omega) (by omega) (by omega)
  rw [isGoodTriplet_def] at hgood; refine toLp_mem_hypersimplex (fun i _ hin ↦ ?_) ?_
  · rw [hC]; split_ifs with h1 h2 h3 <;> try norm_num
    have hEi : 0 < resReward E i := resReward_pos hE (by omega) hin
    exact ⟨div_nonneg hdel_pos.le (mul_pos hEi hSpos).le, (div_le_one (mul_pos hEi hSpos)).mpr (by
      linarith [mul_le_mul_of_nonneg_right (resR_anti hAnti i b (by omega) h2.2 (by omega))
        hSpos.le])⟩
  · refine cand_sum_eq_r (by omega : a ≤ b) hbc hcn (a : ℝ) (tripletDelta r a b c)
      ((c : ℝ) - (b : ℝ))
      (sum_Icc_one_1' a (fun i _ _ ↦ by rw [hC]; split_ifs <;> first | omega | rfl))
      (by rw [sum_Icc_linear E (by omega : a ≤ b) 0
          (tripletDelta r a b c / partialInvSum E (a + 1) b)
          (fun i _ _ ↦ by rw [hC]; split_ifs <;> first | omega | ring),
          mul_zero, zero_add, div_mul_cancel₀ _ hSpos.ne'])
      (sum_Icc_one' hbc (fun i _ _ ↦ by rw [hC]; split_ifs <;> first | omega | rfl))
      (fun i _ _ ↦ by rw [hC]; split_ifs <;> first | omega | rfl) (by rw [tripletDelta_def]; ring)

/-- Membership of $\vec{p}^{2,a,b}$ in the hypersimplex $\mathcal{I}$ for
$(a, b) \in \mathcal{X}_2$. -/
theorem candP2_mem_hypersimplex {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {a b : ℕ} (hmem : (a, b) ∈ setX2 r E) :
    candP2 r E a b ∈ hypersimplex n (r : ℝ) := by
  obtain ⟨ha, hbIcc, hbc, hcn⟩ := (mem_setX2_iff r E a b).mp hmem
  obtain ⟨hb1, hbn⟩ := Finset.mem_Icc.mp hbIcc
  have hgood := isGoodTriplet_tripletE (r := r) (E := E) (a := a) (b := b) hcn
  have hbad := isBadTriplet_tripletE_sub_one (r := r) (E := E) (a := a) (b := b) (by omega)
  set c := tripletE r E a b with hc_def; have hC := candP2Coord_eq hc_def.symm
  rw [isGoodTriplet_def] at hgood; rw [isBadTriplet_def] at hbad
  have hdel_sub : tripletDelta r a b (c - 1) = tripletDelta r a b c + 1 := by
    rw [tripletDelta_def, tripletDelta_def, Nat.cast_sub (by omega), Nat.cast_one]; ring
  have hmul := mul_partialInvSum_sub_one hE (a := a + 1) (b := b) (by omega) (by omega) hbn
  refine toLp_mem_hypersimplex (fun i _ _ ↦ ?_) ?_
  · rw [hC]; split_ifs with h1 h2 h3 h4 <;> try norm_num
    · exact div_resR_mem_unit hE hAnti (by omega) h2.2 hbn
    · constructor <;> linarith
  · refine cand_sum_eq_r (by omega : a ≤ b) hbc.le hcn (a : ℝ)
      (resReward E b * partialInvSum E (a + 1) b) ((((c - 1 : ℕ) : ℝ) - (b : ℝ)) +
        (tripletDelta r a b c - resReward E b * partialInvSum E (a + 1) (b - 1)))
      (sum_Icc_one_1' a (fun i _ _ ↦ by rw [hC]; split_ifs <;> first | omega | rfl))
      (by rw [sum_Icc_linear E (by omega : a ≤ b) 0 (resReward E b)
          (fun i _ _ ↦ by rw [hC]; split_ifs <;> first | omega | ring), mul_zero, zero_add])
      (by rw [sum_Icc_sub_right' _ (u := b + 1) (v := c) (by omega) (by omega),
          sum_Icc_one' (show b ≤ c - 1 by omega)
            (fun i _ _ ↦ by rw [hC]; split_ifs <;> first | omega | rfl),
          show candP2Coord r E a b c =
              tripletDelta r a b c - resReward E b * partialInvSum E (a + 1) (b - 1) by
            rw [hC]; split_ifs <;> first | omega | rfl])
      (fun i _ _ ↦ by rw [hC]; split_ifs <;> first | omega | rfl)
      (by rw [Nat.cast_sub (show 1 ≤ c by omega), ← hmul, tripletDelta_def]; push_cast; ring)

private theorem candP3_mid_bounds {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {b c : ℕ} (hmem : (b, c) ∈ setX3 r E) :
    let a := tripletG r E b c
    let x := tripletDelta r a b c - resReward E b * partialInvSum E (a + 1) (b - 1)
    resReward E b / resReward E a ≤ x ∧ x ≤ 1 := by
  dsimp only; obtain ⟨hbIcc, _, _, ha0, har⟩ := (mem_setX3_iff r E b c).mp hmem
  obtain ⟨hb1, hbn⟩ := Finset.mem_Icc.mp hbIcc
  have hgood := isGoodTriplet_tripletG hE hAnti hb1 hbn har
  have hbad := isBadTriplet_tripletG_sub_one hE hAnti hb1 hbn ha0; set a := tripletG r E b c
  rw [isGoodTriplet_def] at hgood; rw [isBadTriplet_def, show a - 1 + 1 = a by omega] at hbad
  have hdel_sub : tripletDelta r (a - 1) b c = tripletDelta r a b c + 1 := by
    rw [tripletDelta_def, tripletDelta_def, Nat.cast_sub ha0, Nat.cast_one]; ring
  have hmul := mul_partialInvSum_sub_one hE (a := a + 1) (b := b) (by omega) (by omega) hbn
  have hSleft : resReward E b * partialInvSum E a b =
      resReward E b / resReward E a + resReward E b * partialInvSum E (a + 1) b := by
    rw [partialInvSum_add_left E (a := a) (b := b) (by omega), mul_add, mul_one_div]
  exact ⟨by linarith, by linarith⟩

/-- Membership of $\vec{p}^{3,b,c}$ in the hypersimplex $\mathcal{I}$ for
$(b, c) \in \mathcal{X}_3$. -/
theorem candP3_mem_hypersimplex {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {b c : ℕ} (hmem : (b, c) ∈ setX3 r E) :
    candP3 r E b c ∈ hypersimplex n (r : ℝ) := by
  obtain ⟨hbIcc, hcIcc, hbc, ha0, har⟩ := (mem_setX3_iff r E b c).mp hmem
  obtain ⟨hb1, hbn⟩ := Finset.mem_Icc.mp hbIcc; have hcn : c ≤ n := (Finset.mem_Icc.mp hcIcc).2
  have hmid := candP3_mid_bounds hE hAnti hmem; dsimp only at hmid
  set a := tripletG r E b c with ha_def; have hC := candP3Coord_eq ha_def.symm
  have hq0 : 0 ≤ resReward E b / resReward E a :=
    div_nonneg (resReward_pos hE (by omega) hbn).le (resReward_pos hE ha0 (by omega)).le
  have hmul := mul_partialInvSum_sub_one hE (a := a + 1) (b := b) (by omega) (by omega) hbn
  refine toLp_mem_hypersimplex (fun i _ _ ↦ ?_) ?_
  · rw [hC]; split_ifs with h1 h2 h3 h4 <;> try norm_num
    · constructor <;> linarith
    · exact div_resR_mem_unit hE hAnti (by omega) h3.2 hbn
  · refine cand_sum_eq_r (by omega : a ≤ b) hbc hcn (((a - 1 : ℕ) : ℝ) +
        (tripletDelta r a b c - resReward E b * partialInvSum E (a + 1) (b - 1)))
      (resReward E b * partialInvSum E (a + 1) b) ((c : ℝ) - (b : ℝ))
      (by rw [sum_Icc_sub_right' _ ha0 ha0,
          sum_Icc_one_1' (a - 1) (fun i _ _ ↦ by rw [hC]; split_ifs <;> first | omega | rfl),
          show candP3Coord r E b c a =
              tripletDelta r a b c - resReward E b * partialInvSum E (a + 1) (b - 1) by
            rw [hC]; split_ifs <;> first | omega | rfl])
      (by rw [sum_Icc_linear E (by omega : a ≤ b) 0 (resReward E b)
          (fun i _ _ ↦ by rw [hC]; split_ifs <;> first | omega | ring), mul_zero, zero_add])
      (sum_Icc_one' hbc (fun i _ _ ↦ by rw [hC]; split_ifs <;> first | omega | rfl))
      (fun i _ _ ↦ by rw [hC]; split_ifs <;> first | omega | rfl)
      (by rw [Nat.cast_sub ha0, ← hmul, tripletDelta_def]; push_cast; ring)

/-- Every vector in the candidate family $\mathcal{A}$ belongs to the hypersimplex
$\mathcal{I}$. -/
theorem candidateSet_subset_hypersimplex {n r : ℕ} (hr : r ≤ n) {E : Fin n → ℝ}
    (hE : IsPosReward E) (hAnti : Antitone E) : candidateSet r E ⊆ hypersimplex n (r : ℝ) := by
  rintro q (((rfl | ⟨⟨a, c⟩, h1, rfl⟩) | ⟨⟨a, b⟩, h2, rfl⟩) | ⟨⟨b, c⟩, h3, rfl⟩)
  exacts [candP0_mem_hypersimplex hr, candP1_mem_hypersimplex hE hAnti h1,
    candP2_mem_hypersimplex hE hAnti h2, candP3_mem_hypersimplex hE hAnti h3]

/-! ### Theorem 3, Part 2: Primal feasibility for $(\text{P-}1, 2, \dots, r)$ -/

/-- Feasible set of the linear program $(\text{P-}1, 2, \dots, r)$. -/
def twoPlayerLP1FeasibleSet {n : ℕ} (r : ℕ) (E : Fin n → ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  {qγ | qγ.1 ∈ hypersimplex n (r : ℝ) ∧ (∀ j : Fin n, j.1 + 1 ≤ r → qγ.2 ≤ qγ.1 j * E j) ∧
    (∀ t : Fin n, r < t.1 + 1 → qγ.1 t * E t ≤ qγ.2)}

/-- Membership characterization for `twoPlayerLP1FeasibleSet`. -/
@[simp, grind =]
theorem mem_twoPlayerLP1FeasibleSet_iff {n r : ℕ} {E : Fin n → ℝ}
    {qγ : EuclideanSpace ℝ (Fin n) × ℝ} :
    qγ ∈ twoPlayerLP1FeasibleSet r E ↔ qγ.1 ∈ hypersimplex n (r : ℝ) ∧
      (∀ j : Fin n, j.1 + 1 ≤ r → qγ.2 ≤ qγ.1 j * E j) ∧
      (∀ t : Fin n, r < t.1 + 1 → qγ.1 t * E t ≤ qγ.2) := Iff.rfl

/-- Primal feasibility of $(\vec{p}^{1,a,c}, \frac{\delta}{S_{a+1,b}})$ when
$(a, c) \in \mathcal{X}_1$ and $b = \min\{h(a, c), c\}$. -/
theorem candP1_mem_twoPlayerLP1FeasibleSet {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {a c : ℕ} (hmem : (a, c) ∈ setX1 r E) :
    let b := min (tripletH r E a c) c
    (candP1 r E a c, tripletDelta r a b c / partialInvSum E (a + 1) b) ∈
      twoPlayerLP1FeasibleSet r E := by
  dsimp only; obtain ⟨ha, hrb, hbc, hcn⟩ := mem_setX1_bounds hmem
  have hgood := isGoodTriplet_of_mem_setX1 hE hAnti hmem
  have hdel_pos := tripletDelta_pos_of_mem_setX1 hE hAnti hmem; dsimp only at hdel_pos
  set b := min (tripletH r E a c) c with hb_def; have hb_eq := hb_def.symm
  have hSpos := partialInvSum_pos hE (a := a + 1) (b := b) (by omega) (by omega) (by omega)
  rw [isGoodTriplet_def] at hgood
  refine ⟨candP1_mem_hypersimplex hE hAnti hmem, fun j hj ↦ ?_, fun t ht ↦ ?_⟩
  · dsimp only; rw [candP1_apply, candP1Coord_eq hb_eq, ← resReward_coe_add_one E j]
    have hEj := resReward_ne_zero hE (by omega : 1 ≤ j.1 + 1) (by omega)
    split_ifs with h1 h2
    · rw [one_mul, div_le_iff₀ hSpos]
      linarith [mul_le_mul_of_nonneg_right
        (resR_anti hAnti (j.1 + 1) b (by omega) (by omega) (by omega)) hSpos.le]
    · field_simp [hEj, hSpos.ne']; exact le_rfl
    all_goals omega
  · dsimp only; rw [candP1_apply, candP1Coord_eq hb_eq, ← resReward_coe_add_one E t]
    have hEt := resReward_ne_zero hE (by omega : 1 ≤ t.1 + 1) (by omega)
    split_ifs with h1 h2 h3
    · omega
    · field_simp [hEt, hSpos.ne']; exact le_rfl
    · rw [one_mul, le_div_iff₀ hSpos]
      have hbad := isBadTriplet_add_one_of_mem_setX1 hE hAnti hmem (by rw [hb_eq]; omega)
      rw [isBadTriplet_def] at hbad
      have hmul := mul_partialInvSum_eq_add_one hE (a := a + 1) (b := b + 1)
        (by omega) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hmul
      have hdel : tripletDelta r a (b + 1) c = tripletDelta r a b c + 1 := by
        rw [tripletDelta_def, tripletDelta_def]; push_cast; ring
      linarith [mul_le_mul_of_nonneg_right
        (resR_anti hAnti (b + 1) (t.1 + 1) (by omega) h3.1 (by omega)) hSpos.le]
    · rw [zero_mul]; exact div_nonneg hdel_pos.le hSpos.le

private theorem mem_lp1Feasible_of_resReward_b {n r b : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ hypersimplex n (r : ℝ))
    (hb1 : r + 1 ≤ b)
    (hj : ∀ j : Fin n, j.1 + 1 ≤ r → resReward E b ≤ q j * resReward E (j.1 + 1))
    (ht : ∀ t : Fin n, r < t.1 + 1 → t.1 + 1 ≤ b →
      q t = resReward E b / resReward E (t.1 + 1)) :
    (q, resReward E b) ∈ twoPlayerLP1FeasibleSet r E := by
  refine ⟨hq, fun j hjr ↦ ?_, fun t htr ↦ ?_⟩
  · dsimp only; rw [← resReward_coe_add_one E j]; exact hj j hjr
  · by_cases htb : t.1 + 1 ≤ b
    · dsimp only; rw [ht t htr htb, ← resReward_coe_add_one E t,
        div_mul_cancel₀ _ (resReward_ne_zero hE (by omega) (by omega))]
    · refine le_trans
        (mul_le_mul_of_nonneg_right ((mem_hypersimplex_iff.mp hq).1 t).2 (hE t).le) ?_
      rw [one_mul, ← resReward_coe_add_one E t]
      exact resR_anti hAnti b (t.1 + 1) (by omega) (by omega) (by omega)

/-- Primal feasibility of $(\vec{p}^{2,a,b}, E_b)$ when $(a, b) \in \mathcal{X}_2$. -/
theorem candP2_mem_twoPlayerLP1FeasibleSet {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {a b : ℕ} (hmem : (a, b) ∈ setX2 r E) :
    (candP2 r E a b, resReward E b) ∈ twoPlayerLP1FeasibleSet r E := by
  obtain ⟨ha, hbIcc, _, _⟩ := (mem_setX2_iff r E a b).mp hmem
  obtain ⟨hb1, hbn⟩ := Finset.mem_Icc.mp hbIcc
  refine mem_lp1Feasible_of_resReward_b hE hAnti (candP2_mem_hypersimplex hE hAnti hmem) hb1
    (fun j hj ↦ ?_) (fun t ht htb ↦ ?_)
  · rw [candP2_apply, candP2Coord_eq rfl]; split_ifs
    · rw [one_mul]; exact resR_anti hAnti (j.1 + 1) b (by omega) (by omega) hbn
    · rw [div_mul_cancel₀ _ (resReward_ne_zero hE (by omega) (by omega))]
    all_goals omega
  · rw [candP2_apply, candP2Coord_eq rfl]; split_ifs <;> first | omega | rfl

/-- Primal feasibility of $(\vec{p}^{3,b,c}, E_b)$ when $(b, c) \in \mathcal{X}_3$. -/
theorem candP3_mem_twoPlayerLP1FeasibleSet {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {b c : ℕ} (hmem : (b, c) ∈ setX3 r E) :
    (candP3 r E b c, resReward E b) ∈ twoPlayerLP1FeasibleSet r E := by
  obtain ⟨hbIcc, _, _, ha0, har⟩ := (mem_setX3_iff r E b c).mp hmem
  obtain ⟨hb1, hbn⟩ := Finset.mem_Icc.mp hbIcc
  have hmid := candP3_mid_bounds hE hAnti hmem; dsimp only at hmid
  set a := tripletG r E b c with ha_def; have ha_eq := ha_def.symm
  refine mem_lp1Feasible_of_resReward_b hE hAnti (candP3_mem_hypersimplex hE hAnti hmem) hb1
    (fun j hj ↦ ?_) (fun t ht htb ↦ ?_)
  · rw [candP3_apply, candP3Coord_eq ha_eq]; split_ifs with h1 h2 h3
    · rw [one_mul]; exact resR_anti hAnti (j.1 + 1) b (by omega) (by omega) hbn
    · rw [h2]; exact (div_le_iff₀ (resReward_pos hE ha0 (by omega))).mp hmid.1
    · rw [div_mul_cancel₀ _ (resReward_ne_zero hE (by omega) (by omega))]
    all_goals omega
  · rw [candP3_apply, candP3Coord_eq ha_eq]; split_ifs <;> first | omega | rfl

/-- Primal feasibility of $(\vec{p}^0, E_{r+1})$ when $r + 1 \le n$. -/
theorem candP0_mem_twoPlayerLP1FeasibleSet {n r : ℕ} (hrn : r + 1 ≤ n) {E : Fin n → ℝ}
    (hE : IsPosReward E) (hAnti : Antitone E) :
    (candP0 n r, resReward E (r + 1)) ∈ twoPlayerLP1FeasibleSet r E := by
  refine ⟨candP0_mem_hypersimplex (by omega), fun j hj ↦ ?_, fun t ht ↦ ?_⟩
  · dsimp only; rw [candP0_apply, candP0Coord_eq, ← resReward_coe_add_one E j]; split_ifs
    · rw [one_mul]; exact resR_anti hAnti (j.1 + 1) (r + 1) (by omega) (by omega) hrn
    · omega
  · dsimp only; rw [candP0_apply, candP0Coord_eq]; split_ifs
    · omega
    · rw [zero_mul]; exact (resReward_pos hE (by omega) hrn).le

/-! ### Theorem 3, Part 3: Global LP optimality over `twoPlayerLP1FeasibleSet` -/

private def lp1Constraint {n : ℕ} (r : ℕ) (E : Fin n → ℝ) (k : Fin n)
    (qγ : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  if k.1 + 1 ≤ r then qγ.1 k * E k - qγ.2 else qγ.2 - qγ.1 k * E k
private noncomputable def lp1Weight {n : ℕ} (r : ℕ) (E : Fin n → ℝ)
    (μCoord : ℕ → ℝ) (i : ℕ) : ℝ :=
  (if i ≤ r then 1 / 2 + μCoord i else 1 - μCoord i) * resReward E i
private theorem lp1Constraint_nonneg {n r : ℕ} {E : Fin n → ℝ} {qγ : EuclideanSpace ℝ (Fin n) × ℝ}
    (h : qγ ∈ twoPlayerLP1FeasibleSet r E) (k : Fin n) : 0 ≤ lp1Constraint r E k qγ := by
  unfold lp1Constraint; split_ifs with hk
  exacts [sub_nonneg.mpr (h.2.1 k hk), sub_nonneg.mpr (h.2.2 k (by omega))]
private theorem lp1Constraint_eq_zero_of_div {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    {p : EuclideanSpace ℝ (Fin n)} {γ : ℝ} {k : Fin n}
    (hp : p k = γ / resReward E (k.1 + 1)) : lp1Constraint r E k (p, γ) = 0 := by
  have hEk := resReward_ne_zero hE (by omega : 1 ≤ k.1 + 1) (by omega)
  unfold lp1Constraint; dsimp only; rw [hp, ← resReward_coe_add_one E k]
  split_ifs <;> (field_simp [hEk]; ring)
private theorem isMaxOn_twoPlayerLP1FeasibleSet_of_mu {n r : ℕ} (hr : r ≤ n) {E : Fin n → ℝ}
    {pStar : EuclideanSpace ℝ (Fin n)} {γStar : ℝ}
    (hfeas : (pStar, γStar) ∈ twoPlayerLP1FeasibleSet r E) (μCoord : ℕ → ℝ) (C : ℝ)
    (hμ_nn : ∀ i, 1 ≤ i → i ≤ n → 0 ≤ μCoord i)
    (hμ_bal : (∑ i ∈ Finset.Icc (r + 1) n, μCoord i) = ∑ i ∈ Finset.Icc 1 r, μCoord i)
    (hcompl : ∀ k : Fin n, 0 < μCoord (k.1 + 1) → lp1Constraint r E k (pStar, γStar) = 0)
    (hw : ∀ k : Fin n, let w := lp1Weight r E μCoord (k.1 + 1)
      (pStar k = 1 ∧ C ≤ w) ∨ (pStar k = 0 ∧ w ≤ C) ∨ w = C) :
    IsMaxOn (fun qγ : EuclideanSpace ℝ (Fin n) × ℝ ↦ twoPlayerLP1Obj r E qγ.1)
      (twoPlayerLP1FeasibleSet r E) (pStar, γStar) := by
  have hlag (qγ : EuclideanSpace ℝ (Fin n) × ℝ) :
      twoPlayerLP1Obj r E qγ.1 + (∑ k : Fin n, μCoord (k.1 + 1) * lp1Constraint r E k qγ) =
        ∑ k : Fin n, qγ.1 k * lp1Weight r E μCoord (k.1 + 1) := by
    have hobj : twoPlayerLP1Obj r E qγ.1 =
        ∑ k : Fin n, qγ.1 k * ((if k.1 + 1 ≤ r then (1 / 2 : ℝ) else 1) * E k) := by
      rw [twoPlayerLP1Obj_def, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    have hγ0 :
        ∑ k : Fin n, (if k.1 + 1 ≤ r then -μCoord (k.1 + 1) else μCoord (k.1 + 1)) = 0 := by
      rw [sum_fin_eq_sum_Icc (fun i ↦ if i ≤ r then -μCoord i else μCoord i),
        sum_Icc_split' _ (u := 1) (v := r) (w := n) (by omega) hr,
        Finset.sum_congr rfl (fun i hi ↦ ite_eq_left_iff.mpr fun h ↦
          absurd (Finset.mem_Icc.mp hi).2 h), Finset.sum_neg_distrib,
        Finset.sum_congr rfl (fun i hi ↦ ite_eq_right_iff.mpr fun h ↦
          by have := (Finset.mem_Icc.mp hi).1; omega), hμ_bal, neg_add_cancel]
    rw [hobj, show (∑ k : Fin n, μCoord (k.1 + 1) * lp1Constraint r E k qγ) =
        (∑ k : Fin n, qγ.1 k *
          ((if k.1 + 1 ≤ r then μCoord (k.1 + 1) else -μCoord (k.1 + 1)) * E k)) +
        qγ.2 * ∑ k : Fin n, (if k.1 + 1 ≤ r then -μCoord (k.1 + 1) else μCoord (k.1 + 1)) by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by unfold lp1Constraint; split_ifs <;> ring,
      hγ0, mul_zero, add_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      unfold lp1Weight; rw [resReward_coe_add_one]; split_ifs <;> ring
  have hmax_set : IsMaxOn (fun qγ : EuclideanSpace ℝ (Fin n) × ℝ ↦ twoPlayerLP1Obj r E qγ.1)
      {qγ ∈ {qγ | qγ.1 ∈ hypersimplex n (r : ℝ)} | ∀ k ∈ Finset.univ, 0 ≤ lp1Constraint r E k qγ}
      (pStar, γStar) := by
    refine isMaxOn_of_lagrange_multiplier (fun k _ ↦ hμ_nn (k.1 + 1) (by omega) (by omega))
      (fun qγ hq ↦ ?_) (fun k _ ↦ lp1Constraint_nonneg hfeas k) (fun k _ hk ↦ hcompl k hk)
    rw [hlag qγ, hlag (pStar, γStar)]
    obtain ⟨hq_bds, hq_sum⟩ := mem_hypersimplex_iff.mp hq
    obtain ⟨_, hp_sum⟩ := mem_hypersimplex_iff.mp hfeas.1
    have hle : (∑ k : Fin n, (qγ.1 k - pStar k) * (lp1Weight r E μCoord (k.1 + 1) - C)) ≤ 0 :=
      Finset.sum_nonpos fun k _ ↦ by
        rcases hw k with ⟨hp1, hCw⟩ | ⟨hp0, hwC⟩ | hweq
        · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(hq_bds k).2]) (by linarith)
        · exact mul_nonpos_of_nonneg_of_nonpos (by linarith [(hq_bds k).1]) (by linarith)
        · rw [hweq, sub_self, mul_zero]
    have hexp : (∑ k : Fin n, (qγ.1 k - pStar k) * (lp1Weight r E μCoord (k.1 + 1) - C)) =
        (∑ k : Fin n, qγ.1 k * lp1Weight r E μCoord (k.1 + 1)) -
          (∑ k : Fin n, pStar k * lp1Weight r E μCoord (k.1 + 1)) -
          C * ((∑ k : Fin n, qγ.1 k) - ∑ k : Fin n, pStar k) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hq_sum, hp_sum, sub_self, mul_zero, sub_zero] at hexp; linarith
  exact fun qγ hqγ ↦ hmax_set ⟨hqγ.1, fun k _ ↦ lp1Constraint_nonneg hqγ k⟩
private noncomputable def lagrangeMu23 {n : ℕ} (r : ℕ) (E : Fin n → ℝ) (a b : ℕ) (D : ℝ) (i : ℕ) :
    ℝ :=
  if a + 1 ≤ i ∧ i ≤ r then D / resReward E i - 1 / 2
  else if r + 1 ≤ i ∧ i ≤ b - 1 then 1 - D / resReward E i
  else if i = b then D * partialInvSum E (a + 1) (b - 1) + 1 - tripletTheta r a b else 0
private theorem isMaxOn_of_lagrangeMu23 {n r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {pStar : EuclideanSpace ℝ (Fin n)} {γStar D : ℝ} {a b c : ℕ}
    (ha : a < r) (hrb : r < b) (hbc : b ≤ c) (hcn : c ≤ n)
    (hfeas : (pStar, γStar) ∈ twoPlayerLP1FeasibleSet r E)
    (h1 : resReward E (a + 1) / 2 ≤ D) (h2 : D ≤ resReward E c)
    (h3 : tripletTheta r a b ≤ D * partialInvSum E (a + 1) (b - 1) + 1)
    (hdiv : ∀ k : Fin n, a + 1 ≤ k.1 + 1 ∧ k.1 + 1 ≤ b → pStar k = γStar / resReward E (k.1 + 1))
    (hw : ∀ k : Fin n, let w := (if k.1 + 1 ≤ a then resReward E (k.1 + 1) / 2
        else if k.1 + 1 ≤ b - 1 then D
        else if k.1 + 1 = b then
          resReward E b * (tripletTheta r a b - D * partialInvSum E (a + 1) (b - 1))
        else resReward E (k.1 + 1))
      (pStar k = 1 ∧ D ≤ w) ∨ (pStar k = 0 ∧ w ≤ D) ∨ w = D) :
    IsMaxOn (fun qγ : EuclideanSpace ℝ (Fin n) × ℝ ↦ twoPlayerLP1Obj r E qγ.1)
      (twoPlayerLP1FeasibleSet r E) (pStar, γStar) := by
  have hbal : (∑ i ∈ Finset.Icc (r + 1) n, lagrangeMu23 r E a b D i) =
      ∑ i ∈ Finset.Icc 1 r, lagrangeMu23 r E a b D i := by
    rw [sum_Icc_split' _ (u := r + 1) (v := b) (w := n) (by omega) (by omega),
      sum_Icc_sub_right' _ (u := r + 1) (v := b) (by omega) (by omega),
      sum_Icc_linear E (show r ≤ b - 1 by omega) 1 (-D)
        (fun i _ _ ↦ by unfold lagrangeMu23; split_ifs <;> first | omega | ring),
      show lagrangeMu23 r E a b D b =
          D * partialInvSum E (a + 1) (b - 1) + 1 - tripletTheta r a b by
        unfold lagrangeMu23; split_ifs <;> first | omega | rfl,
      sum_Icc_zero' (fun i _ _ ↦ by unfold lagrangeMu23; split_ifs <;> first | omega | rfl),
      sum_Icc_split' _ (u := 1) (v := a) (w := r) (by omega) ha.le,
      sum_Icc_zero' (fun i _ _ ↦ by unfold lagrangeMu23; split_ifs <;> first | omega | rfl),
      sum_Icc_linear E ha.le (-1 / 2) D
        (fun i _ _ ↦ by unfold lagrangeMu23; split_ifs <;> first | omega | ring),
      partialInvSum_eq_sum_Icc, partialInvSum_eq_sum_Icc, partialInvSum_eq_sum_Icc,
      sum_Icc_split' _ (u := a + 1) (v := r) (w := b - 1) (by omega) (by omega),
      tripletTheta_def, Nat.cast_sub (show 1 ≤ b by omega), Nat.cast_one]; ring
  refine isMaxOn_twoPlayerLP1FeasibleSet_of_mu (by omega) hfeas (lagrangeMu23 r E a b D) D
    (fun i hi1 hin ↦ ?_) hbal (fun k hk ↦ ?_) (fun k ↦ ?_)
  · unfold lagrangeMu23; split_ifs with ha_r hr_b hb_eq
    · rw [sub_nonneg, le_div_iff₀ (resReward_pos hE hi1 hin)]
      linarith [resR_anti hAnti (a + 1) i (by omega) ha_r.1 hin]
    · rw [sub_nonneg, div_le_one (resReward_pos hE hi1 hin)]
      linarith [resR_anti hAnti i c hi1 (by omega) hcn]
    · linarith
    · exact le_rfl
  · refine lp1Constraint_eq_zero_of_div hE (hdiv k ?_)
    by_contra hnot; unfold lagrangeMu23 at hk; split_ifs at hk <;> first | omega | linarith
  · have hwt : lp1Weight r E (lagrangeMu23 r E a b D) (k.1 + 1) =
        if k.1 + 1 ≤ a then resReward E (k.1 + 1) / 2
        else if k.1 + 1 ≤ b - 1 then D
        else if k.1 + 1 = b then
          resReward E b * (tripletTheta r a b - D * partialInvSum E (a + 1) (b - 1))
        else resReward E (k.1 + 1) := by
      have hEk := resReward_ne_zero hE (by omega : 1 ≤ k.1 + 1) (by omega)
      unfold lp1Weight lagrangeMu23; by_cases hkb : k.1 + 1 = b
      · rw [hkb]; split_ifs <;> first | omega | ring
      · split_ifs <;> first | omega | (field_simp [hEk]; ring)
    dsimp only; rw [hwt]; exact hw k

/-- Every maximizer $\vec{p}^* \in \mathcal{A}$ of $z$ over $\mathcal{A}$ admits an explicit
threshold $\gamma^*$ such that $(\vec{p}^*, \gamma^*)$ is feasible and globally maximizes $z$ over
`twoPlayerLP1FeasibleSet r E` under Assumptions **A1** and **A2**. -/
theorem exists_isMaxOn_twoPlayerLP1FeasibleSet_of_mem_candidateSet {n r : ℕ} (hr : 1 ≤ r)
    (hrn : r + 1 ≤ n) {E : Fin n → ℝ} (hE : IsPosReward E) (hAnti : Antitone E)
    (hA1 : SatisfiesA1 E) (hA2 : SatisfiesA2 r E) {pStar : EuclideanSpace ℝ (Fin n)}
    (hpStar : pStar ∈ candidateSet r E)
    (hMax : IsMaxOn (twoPlayerLP1Obj r E) (candidateSet r E) pStar) :
    ∃ γStar : ℝ, (pStar, γStar) ∈ twoPlayerLP1FeasibleSet r E ∧
      IsMaxOn (fun qγ : EuclideanSpace ℝ (Fin n) × ℝ ↦ twoPlayerLP1Obj r E qγ.1)
        (twoPlayerLP1FeasibleSet r E) (pStar, γStar) := by
  rcases hpStar with ((rfl | ⟨⟨a, c⟩, hmem1, rfl⟩) | ⟨⟨a, b⟩, hmem2, rfl⟩) | ⟨⟨b, c⟩, hmem3, rfl⟩
  · have hdom := candP0_max_resReward_add_one_le hr hrn hE hAnti hMax
    have hfeas := candP0_mem_twoPlayerLP1FeasibleSet hrn hE hAnti
    refine ⟨resReward E (r + 1), hfeas,
      isMaxOn_twoPlayerLP1FeasibleSet_of_mu (by omega) hfeas (fun _ ↦ 0) (resReward E (r + 1))
        (fun _ _ _ ↦ le_rfl) (by simp) (fun _ h ↦ (lt_irrefl 0 h).elim) fun k ↦ ?_⟩
    unfold lp1Weight; dsimp only; rw [candP0_apply, candP0Coord_eq]; split_ifs <;> try omega
    · exact Or.inl ⟨rfl, by
        linarith [resR_anti hAnti (k.1 + 1) r (by omega) (by omega) (by omega)]⟩
    · exact Or.inr (Or.inl ⟨rfl, by
        linarith [resR_anti hAnti (r + 1) (k.1 + 1) (by omega) (by omega) (by omega)]⟩)
  · obtain ⟨ha, hrb, hbc, hcn⟩ := mem_setX1_bounds hmem1
    have hdom := candP1_dominance_bounds hE hAnti hA2 hmem1 hMax
    have hfeas := candP1_mem_twoPlayerLP1FeasibleSet hE hAnti hmem1; dsimp only at hdom hfeas
    set b := min (tripletH r E a c) c with hb_def; have hb_eq := hb_def.symm
    let C := tripletTheta r a b / partialInvSum E (a + 1) b
    have hSpos := partialInvSum_pos hE (a := a + 1) (b := b) (by omega) (by omega) (by omega)
    have hEb := resReward_pos hE (by omega : 1 ≤ b) (by omega)
    have hwb :
        resReward E b * (tripletTheta r a b - C * partialInvSum E (a + 1) (b - 1)) = C := by
      rw [show tripletTheta r a b = C * partialInvSum E (a + 1) b from
          (div_mul_cancel₀ _ hSpos.ne').symm,
        partialInvSum_sub_right E (a := a + 1) (b := b) (by omega) (by omega)]
      field_simp [hEb.ne']; ring
    have hthC : tripletTheta r a b ≤ C * partialInvSum E (a + 1) (b - 1) + 1 := by
      nlinarith [hwb, hEb, le_trans hdom.1 (resR_anti hAnti b c (by omega) hbc hcn)]
    refine ⟨tripletDelta r a b c / partialInvSum E (a + 1) b, hfeas,
      isMaxOn_of_lagrangeMu23 hE hAnti ha hrb hbc hcn hfeas hdom.2.1 hdom.1 hthC
        (fun k _ ↦ by
          rw [candP1_apply, candP1Coord_eq hb_eq]; split_ifs <;> first | omega | ring)
        fun k ↦ ?_⟩
    dsimp only; rw [hwb, candP1_apply, candP1Coord_eq hb_eq]
    split_ifs <;> try (first | omega | exact Or.inr (Or.inr rfl))
    · exact Or.inl ⟨rfl, by
        linarith [hdom.2.2.1 (by omega),
          resR_anti hAnti (k.1 + 1) a (by omega) (by omega) (by omega)]⟩
    · exact Or.inl ⟨rfl, by
        linarith [hdom.1, resR_anti hAnti (k.1 + 1) c (by omega) (by omega) hcn]⟩
    · exact Or.inr (Or.inl ⟨rfl, by
        linarith [hdom.2.2.2 (by omega),
          resR_anti hAnti (c + 1) (k.1 + 1) (by omega) (by omega) (by omega)]⟩)
  · obtain ⟨ha, hbIcc, hbc, hcn⟩ := (mem_setX2_iff r E a b).mp hmem2
    obtain ⟨hb1, hbn⟩ := Finset.mem_Icc.mp hbIcc
    have hdom := candP2_dominance_bounds hE hAnti hA1 hA2 hmem2 hMax
    have hfeas := candP2_mem_twoPlayerLP1FeasibleSet hE hAnti hmem2; dsimp only at hdom
    set c := tripletE r E a b with hc_def; have hc_eq := hc_def.symm
    refine ⟨resReward E b, hfeas,
      isMaxOn_of_lagrangeMu23 hE hAnti ha (by omega) hbc.le hcn hfeas hdom.1.2 le_rfl hdom.2.2.1
        (fun k _ ↦ by rw [candP2_apply, candP2Coord_eq hc_eq]; split_ifs <;> first | omega | rfl)
        fun k ↦ ?_⟩
    dsimp only; rw [candP2_apply, candP2Coord_eq hc_eq]
    split_ifs <;> try (first | omega | exact Or.inr (Or.inr rfl))
    · exact Or.inl ⟨rfl, by
        linarith [(hdom.2.1 (by omega)).2,
          resR_anti hAnti (k.1 + 1) a (by omega) (by omega) (by omega)]⟩
    · exact Or.inl ⟨by rw [show k.1 + 1 = b by omega,
        div_self (resReward_ne_zero hE (by omega) hbn)], hdom.2.2.2.2⟩
    · exact Or.inl ⟨rfl, resR_anti hAnti (k.1 + 1) c (by omega) (by omega) hcn⟩
    · exact Or.inr (Or.inr (by rw [show k.1 + 1 = c by omega]))
    · exact Or.inr (Or.inl ⟨rfl, resR_anti hAnti c (k.1 + 1) (by omega) (by omega) (by omega)⟩)
  · obtain ⟨hbIcc, hcIcc, hbc, ha0, har⟩ := (mem_setX3_iff r E b c).mp hmem3
    obtain ⟨hb1, hbn⟩ := Finset.mem_Icc.mp hbIcc; have hcn : c ≤ n := (Finset.mem_Icc.mp hcIcc).2
    have hdom := candP3_dominance_bounds hE hAnti hA1 hA2 hmem3 hMax
    have hfeas := candP3_mem_twoPlayerLP1FeasibleSet hE hAnti hmem3; dsimp only at hdom
    set a := tripletG r E b c with ha_def; have ha_eq := ha_def.symm
    refine ⟨resReward E b, hfeas,
      isMaxOn_of_lagrangeMu23 hE hAnti har (by omega) hbc hcn hfeas
        (by linarith [resR_anti hAnti a (a + 1) ha0 (by omega) (by omega)])
        (by linarith [hdom.2.2.2.2]) hdom.2.1
        (fun k _ ↦ by
          rw [candP3_apply, candP3Coord_eq ha_eq]; split_ifs <;> first | omega | rfl)
        fun k ↦ ?_⟩
    dsimp only; rw [candP3_apply, candP3Coord_eq ha_eq]
    split_ifs <;> try (first | omega | exact Or.inr (Or.inr rfl))
    · exact Or.inl ⟨rfl, by
        linarith [resR_anti hAnti (k.1 + 1) a (by omega) (by omega) (by omega)]⟩
    · exact Or.inr (Or.inr (by rw [show k.1 + 1 = a by omega]))
    · exact Or.inl ⟨by rw [show k.1 + 1 = b by omega,
        div_self (resReward_ne_zero hE (by omega) hbn)], hdom.2.2.2.1⟩
    · exact Or.inl ⟨rfl, by
        linarith [hdom.2.2.2.2, resR_anti hAnti (k.1 + 1) c (by omega) (by omega) hcn]⟩
    · exact Or.inr (Or.inl ⟨rfl, by
        linarith [hdom.1 (by omega),
          resR_anti hAnti (c + 1) (k.1 + 1) (by omega) (by omega) (by omega)]⟩)

/-- Existence of a finite-candidate global solution $(\vec{p}^*, \gamma^*)$ to
$(\text{P-}1, 2, \dots, r)$ with $\vec{p}^* \in \mathcal{A}$ maximizing $z$ over $\mathcal{A}$
and $(\vec{p}^*, \gamma^*)$ maximizing $z$ over `twoPlayerLP1FeasibleSet r E` under Assumptions
**A1** and **A2**. -/
theorem exists_candidateSet_isMaxOn_twoPlayerLP1FeasibleSet {n r : ℕ} (hr : 1 ≤ r)
    (hrn : r + 1 ≤ n) {E : Fin n → ℝ} (hE : IsPosReward E) (hAnti : Antitone E)
    (hA1 : SatisfiesA1 E) (hA2 : SatisfiesA2 r E) :
    ∃ pStar ∈ candidateSet r E, ∃ γStar : ℝ,
      IsMaxOn (twoPlayerLP1Obj r E) (candidateSet r E) pStar ∧
      (pStar, γStar) ∈ twoPlayerLP1FeasibleSet r E ∧
      IsMaxOn (fun qγ : EuclideanSpace ℝ (Fin n) × ℝ ↦ twoPlayerLP1Obj r E qγ.1)
        (twoPlayerLP1FeasibleSet r E) (pStar, γStar) := by
  obtain ⟨pStar, hp_fin, hmax_fin⟩ := Finset.exists_max_image (candidateFinset r E)
    (twoPlayerLP1Obj r E) ⟨candP0 n r, (mem_candidateFinset_iff r E _).mpr
      (candP0_mem_candidateSet r E)⟩
  have hpStar : pStar ∈ candidateSet r E := (mem_candidateFinset_iff r E pStar).mp hp_fin
  have hMax : IsMaxOn (twoPlayerLP1Obj r E) (candidateSet r E) pStar :=
    fun q hq ↦ hmax_fin q ((mem_candidateFinset_iff r E q).mpr hq)
  obtain ⟨γStar, hfeas, hLPMax⟩ :=
    exists_isMaxOn_twoPlayerLP1FeasibleSet_of_mem_candidateSet hr hrn hE hAnti hA1 hA2 hpStar hMax
  exact ⟨pStar, hpStar, γStar, hMax, hfeas, hLPMax⟩

end Papers.arxiv_2402_05300

end
