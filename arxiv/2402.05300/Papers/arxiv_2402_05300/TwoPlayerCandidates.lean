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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Two-Player General-$r$ Candidate Vectors and Triplet Monotonicity

Formalization of the candidate vector construction, good/bad triplet monotonicity, threshold
functions $h, e, g$, active index sets $\mathcal{X}_1, \mathcal{X}_2, \mathcal{X}_3$, and
closed-form objective evaluations for the two-player general-$r$ resource-sharing linear program
$(\text{P-}1, 2, \dots, r)$ from Section III-C (`main.tex:1136-1282`) and Appendices D–E of
Mevan Wijewardena and Michael J. Neely, *Multi-Player Resource-Sharing Games with Fair Reward
Allocation* (`arXiv:2402.05300v4`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_05300.resReward`: 1-based resource valuation lookup $E_i$ for $i \in [1:n]$.
- `Papers.arxiv_2402_05300.partialInvSum`: partial harmonic sums $S_{a,b} = \sum_{i=a}^b 1 / E_i$.
- `Papers.arxiv_2402_05300.IsPosReward`, `Papers.arxiv_2402_05300.SatisfiesA1`,
  `Papers.arxiv_2402_05300.SatisfiesA2`: positive rewards and assumptions **A1** and **A2**.
- `Papers.arxiv_2402_05300.IsGoodTriplet`, `Papers.arxiv_2402_05300.IsBadTriplet`: good and bad
  triplets $(a, b, c) \in [0:r-1] \times [r+1:n] \times [r+1:n]$ and the 8 monotonicity properties
  of Lemma 14 / Appendix D.
- `Papers.arxiv_2402_05300.tripletH`, `Papers.arxiv_2402_05300.tripletE`,
  `Papers.arxiv_2402_05300.tripletG`: threshold functions $h(a,c)$, $e(a,b)$, and $g(b,c)$ with
  their three-case characterizations.
- `Papers.arxiv_2402_05300.setX1`, `Papers.arxiv_2402_05300.setX2`,
  `Papers.arxiv_2402_05300.setX3`, `Papers.arxiv_2402_05300.mem_setX2_lt_sub_one`: active index
  sets $\mathcal{X}_1, \mathcal{X}_2, \mathcal{X}_3$ and the Appendix E Case 2 claim $a < r - 1$.
- `Papers.arxiv_2402_05300.candP1`, `Papers.arxiv_2402_05300.candP2`,
  `Papers.arxiv_2402_05300.candP3`, `Papers.arxiv_2402_05300.candP0`,
  `Papers.arxiv_2402_05300.candidateSet`: candidate solutions and candidate family $\mathcal{A}$.
- `Papers.arxiv_2402_05300.twoPlayerLP1Obj`, `Papers.arxiv_2402_05300.twoPlayerLP1Obj_candP0`,
  `Papers.arxiv_2402_05300.twoPlayerLP1Obj_candP1`,
  `Papers.arxiv_2402_05300.twoPlayerLP1Obj_candP2`,
  `Papers.arxiv_2402_05300.twoPlayerLP1Obj_candP3`: objective function $z(\vec{q})$ of
  $(\text{P-}1, 2, \dots, r)$ and its closed-form evaluations on $\mathcal{A}$.

## Source correspondence

- Section III-C, Lemma 14 (`\label{lemma:heg_def}`,
  `main.tex:1173-1194`), eqs.,,,: `partialInvSum`, `SatisfiesA1`, `SatisfiesA2`, `IsGoodTriplet`,
  `IsBadTriplet`, `tripletH`, `tripletE`, `tripletG`, `setX1`, `setX2`, `setX3`, `candP1`,
  `candP2`, `candP3`, `candP0`, `candidateSet`.
- Appendix D, Appendix E Claim (`main.tex:1873-1877`) and closed-form
  objective evaluations: `IsGoodTriplet.sub_one_mid`–`IsBadTriplet.add_one_left_sub_one_right`,
  `mem_setX2_lt_sub_one`, `twoPlayerLP1Obj_candP0`–`twoPlayerLP1Obj_candP3`.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_05300

/-! ### 1-based resource indexing and finite sum bridges -/

/-- 1-based lookup of resource reward $E_i$ for $i \in [1:n]$, returning $0$ outside $[1:n]$. -/
def resReward {n : ℕ} (E : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : 1 ≤ i ∧ i ≤ n then E ⟨i - 1, by omega⟩ else 0

theorem resReward_def {n : ℕ} (E : Fin n → ℝ) (i : ℕ) :
    resReward E i = if h : 1 ≤ i ∧ i ≤ n then E ⟨i - 1, by omega⟩ else 0 := rfl

@[simp, grind =]
theorem resReward_coe_add_one {n : ℕ} (E : Fin n → ℝ) (k : Fin n) :
    resReward E (k.1 + 1) = E k := by
  have hk : 1 ≤ k.1 + 1 ∧ k.1 + 1 ≤ n := ⟨by omega, by omega⟩
  simp [resReward, hk]

theorem resReward_of_lt_one {n : ℕ} (E : Fin n → ℝ) {i : ℕ} (hi : i < 1) :
    resReward E i = 0 := by
  have h : ¬(1 ≤ i ∧ i ≤ n) := by omega
  simp [resReward, h]

theorem resReward_of_gt {n : ℕ} (E : Fin n → ℝ) {i : ℕ} (hi : n < i) :
    resReward E i = 0 := by
  have h : ¬(1 ≤ i ∧ i ≤ n) := by omega
  simp [resReward, h]

/-- Positivity assumption on the resource reward vector $\vec{E}$: $E_k > 0$ for all $k$. -/
def IsPosReward {n : ℕ} (E : Fin n → ℝ) : Prop :=
  ∀ k : Fin n, 0 < E k

theorem isPosReward_def {n : ℕ} (E : Fin n → ℝ) :
    IsPosReward E ↔ ∀ k : Fin n, 0 < E k := Iff.rfl

theorem resReward_pos {n : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E) {i : ℕ}
    (h1 : 1 ≤ i) (hn : i ≤ n) : 0 < resReward E i := by
  have h : 1 ≤ i ∧ i ≤ n := ⟨h1, hn⟩
  simp only [resReward, h]
  exact hE ⟨i - 1, by omega⟩

theorem resReward_ne_zero {n : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E) {i : ℕ}
    (h1 : 1 ≤ i) (hn : i ≤ n) : resReward E i ≠ 0 :=
  (resReward_pos hE h1 hn).ne'

theorem resReward_antitone {n : ℕ} {E : Fin n → ℝ} (hAnti : Antitone E) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) : resReward E j ≤ resReward E i := by
  have hi' : 1 ≤ i ∧ i ≤ n := ⟨hi, le_trans hij hj⟩
  have hj' : 1 ≤ j ∧ j ≤ n := ⟨le_trans hi hij, hj⟩
  simp only [resReward, hi', hj']
  apply hAnti; change i - 1 ≤ j - 1; omega

/-- Assumption **A1**: the resource rewards $E_1, \dots, E_n$ are distinct real numbers. -/
def SatisfiesA1 {n : ℕ} (E : Fin n → ℝ) : Prop :=
  Function.Injective E

theorem satisfiesA1_def {n : ℕ} (E : Fin n → ℝ) :
    SatisfiesA1 E ↔ Function.Injective E := Iff.rfl

theorem strictAnti_of_antitone_satisfiesA1 {n : ℕ} {E : Fin n → ℝ}
    (hAnti : Antitone E) (hA1 : SatisfiesA1 E) : StrictAnti E :=
  hAnti.strictAnti_of_injective hA1

theorem resReward_strictAnti {n : ℕ} {E : Fin n → ℝ} (hAnti : Antitone E)
    (hA1 : SatisfiesA1 E) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    resReward E j < resReward E i := by
  have hi' : 1 ≤ i ∧ i ≤ n := ⟨hi, le_trans hij.le hj⟩
  have hj' : 1 ≤ j ∧ j ≤ n := ⟨le_trans hi hij.le, hj⟩
  simp only [resReward, hi', hj']
  apply strictAnti_of_antitone_satisfiesA1 hAnti hA1; change i - 1 < j - 1; omega

/-- Reindexing a sum over `Fin n` to a 1-based sum over `Finset.Icc 1 n`. -/
theorem sum_fin_eq_sum_Icc {n : ℕ} (f : ℕ → ℝ) :
    (∑ k : Fin n, f (k.1 + 1)) = ∑ i ∈ Finset.Icc 1 n, f i := by
  refine Finset.sum_bij (fun (k : Fin n) _ ↦ k.1 + 1) ?_ ?_ ?_ ?_
  · intro k _; rw [Finset.mem_Icc]; exact ⟨by omega, by omega⟩
  · intro k₁ _ k₂ _ _; ext; omega
  · intro i hi; rw [Finset.mem_Icc] at hi
    exact ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  · intro _ _; rfl

theorem sum_fin_filter_le_eq_sum_Icc {n : ℕ} (r : ℕ) (hr : r ≤ n) (f : ℕ → ℝ) :
    (∑ k : Fin n with k.1 + 1 ≤ r, f (k.1 + 1)) = ∑ i ∈ Finset.Icc 1 r, f i := by
  refine Finset.sum_bij (fun (k : Fin n) _ ↦ k.1 + 1) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_filter] at hk; rw [Finset.mem_Icc]; exact ⟨by omega, hk.2⟩
  · intro k₁ _ k₂ _ _; ext; omega
  · intro i hi; rw [Finset.mem_Icc] at hi
    refine ⟨⟨i - 1, by omega⟩, ?_, by dsimp; omega⟩
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp; omega⟩
  · intro _ _; rfl

/-! ### Partial harmonic sums $S_{a,b}$, Assumption A2, and Good/Bad Triplets -/

/-- Partial harmonic sum $S_{a,b} = \sum_{i=a}^b \frac{1}{E_i}$ if $a \le b$, and $0$ otherwise. -/
noncomputable def partialInvSum {n : ℕ} (E : Fin n → ℝ) (a b : ℕ) : ℝ :=
  if a ≤ b then ∑ i ∈ Finset.Icc a b, 1 / resReward E i else 0

theorem partialInvSum_def {n : ℕ} (E : Fin n → ℝ) (a b : ℕ) :
    partialInvSum E a b = if a ≤ b then ∑ i ∈ Finset.Icc a b, 1 / resReward E i else 0 := rfl

theorem partialInvSum_eq_sum_Icc {n : ℕ} (E : Fin n → ℝ) (a b : ℕ) :
    partialInvSum E a b = ∑ i ∈ Finset.Icc a b, 1 / resReward E i := by
  unfold partialInvSum; split_ifs with h
  · rfl
  · symm; apply Finset.sum_eq_zero; intro i hi; rw [Finset.mem_Icc] at hi; omega

theorem partialInvSum_of_gt {n : ℕ} (E : Fin n → ℝ) {a b : ℕ} (h : b < a) :
    partialInvSum E a b = 0 := by
  have hle : ¬(a ≤ b) := by omega
  simp [partialInvSum, hle]

@[simp]
theorem partialInvSum_self {n : ℕ} (E : Fin n → ℝ) (a : ℕ) :
    partialInvSum E a a = 1 / resReward E a := by
  rw [partialInvSum_eq_sum_Icc, Finset.Icc_self, Finset.sum_singleton]

theorem partialInvSum_add_right {n : ℕ} (E : Fin n → ℝ) {a b : ℕ} (hab : a ≤ b + 1) :
    partialInvSum E a (b + 1) = partialInvSum E a b + 1 / resReward E (b + 1) := by
  rw [partialInvSum_eq_sum_Icc, partialInvSum_eq_sum_Icc]
  have hIcc : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : b + 1 ∉ Finset.Icc a b := by rw [Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert hnotmem, add_comm]

theorem partialInvSum_sub_right {n : ℕ} (E : Fin n → ℝ) {a b : ℕ} (hb : 1 ≤ b) (hab : a ≤ b) :
    partialInvSum E a b = partialInvSum E a (b - 1) + 1 / resReward E b := by
  have h1 : b = b - 1 + 1 := by omega
  conv_lhs => rw [h1]
  rw [partialInvSum_add_right E (by omega), ← h1]

theorem partialInvSum_add_left {n : ℕ} (E : Fin n → ℝ) {a b : ℕ} (hab : a ≤ b) :
    partialInvSum E a b = 1 / resReward E a + partialInvSum E (a + 1) b := by
  rw [partialInvSum_eq_sum_Icc, partialInvSum_eq_sum_Icc]
  have hIcc : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : a ∉ Finset.Icc (a + 1) b := by rw [Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert hnotmem]

theorem partialInvSum_nonneg {n : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E) {a b : ℕ}
    (ha : 1 ≤ a) (hb : b ≤ n) : 0 ≤ partialInvSum E a b := by
  rw [partialInvSum_eq_sum_Icc]; apply Finset.sum_nonneg; intro i hi
  rw [Finset.mem_Icc] at hi
  have := resReward_pos hE (le_trans ha hi.1) (le_trans hi.2 hb); positivity

theorem partialInvSum_pos {n : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ n) : 0 < partialInvSum E a b := by
  rw [partialInvSum_add_left E hab]
  have h1 : 0 < 1 / resReward E a := by
    have := resReward_pos hE ha (le_trans hab hb); positivity
  linarith [partialInvSum_nonneg hE (a := a + 1) (b := b) (by omega) hb]

theorem mul_partialInvSum_eq_add_one {n : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ n) :
    resReward E b * partialInvSum E a b = resReward E b * partialInvSum E a (b - 1) + 1 := by
  rw [partialInvSum_sub_right E (le_trans ha hab) hab, mul_add,
    mul_one_div_cancel (resReward_ne_zero hE (le_trans ha hab) hb)]

theorem mul_partialInvSum_sub_one {n : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ n) :
    resReward E b * partialInvSum E a b - 1 = resReward E b * partialInvSum E a (b - 1) := by
  linarith [mul_partialInvSum_eq_add_one hE ha hab hb]

/-- Assumption **A2**: for all $a \in [1:r]$ and $b \in [r+1:n]$, $E_b S_{a,b}$ is not an
integer. -/
def SatisfiesA2 {n : ℕ} (r : ℕ) (E : Fin n → ℝ) : Prop :=
  ∀ a ∈ Finset.Icc 1 r, ∀ b ∈ Finset.Icc (r + 1) n, ∀ m : ℤ,
    resReward E b * partialInvSum E a b ≠ (m : ℝ)

theorem satisfiesA2_def {n : ℕ} (r : ℕ) (E : Fin n → ℝ) :
    SatisfiesA2 r E ↔
      ∀ a ∈ Finset.Icc 1 r, ∀ b ∈ Finset.Icc (r + 1) n, ∀ m : ℤ,
        resReward E b * partialInvSum E a b ≠ (m : ℝ) := Iff.rfl

/-- Domain condition $(a, b, c) \in [0:r-1] \times [r+1:n] \times [r+1:n]$ for a triplet index. -/
def IsTripletIndex (n r a b c : ℕ) : Prop :=
  a < r ∧ b ∈ Finset.Icc (r + 1) n ∧ c ∈ Finset.Icc (r + 1) n

theorem isTripletIndex_def (n r a b c : ℕ) :
    IsTripletIndex n r a b c ↔
      a < r ∧ b ∈ Finset.Icc (r + 1) n ∧ c ∈ Finset.Icc (r + 1) n := Iff.rfl

/-- Quantity $\delta = r - a + b - c$ associated with a triplet $(a, b, c)$. -/
def tripletDelta (r a b c : ℕ) : ℝ :=
  (r : ℝ) - (a : ℝ) + (b : ℝ) - (c : ℝ)

theorem tripletDelta_def (r a b c : ℕ) :
    tripletDelta r a b c = (r : ℝ) - (a : ℝ) + (b : ℝ) - (c : ℝ) := rfl

/-- A triplet $(a, b, c)$ is a *good-triplet* if $r - a + b - c < E_b S_{a+1, b}$. -/
def IsGoodTriplet {n : ℕ} (r : ℕ) (E : Fin n → ℝ) (a b c : ℕ) : Prop :=
  tripletDelta r a b c < resReward E b * partialInvSum E (a + 1) b

theorem isGoodTriplet_def {n : ℕ} (r : ℕ) (E : Fin n → ℝ) (a b c : ℕ) :
    IsGoodTriplet r E a b c ↔
      tripletDelta r a b c < resReward E b * partialInvSum E (a + 1) b := Iff.rfl

/-- A triplet $(a, b, c)$ is a *bad-triplet* if $E_b S_{a+1, b} \le r - a + b - c$. -/
def IsBadTriplet {n : ℕ} (r : ℕ) (E : Fin n → ℝ) (a b c : ℕ) : Prop :=
  resReward E b * partialInvSum E (a + 1) b ≤ tripletDelta r a b c

theorem isBadTriplet_def {n : ℕ} (r : ℕ) (E : Fin n → ℝ) (a b c : ℕ) :
    IsBadTriplet r E a b c ↔
      resReward E b * partialInvSum E (a + 1) b ≤ tripletDelta r a b c := Iff.rfl

@[simp]
theorem not_isGoodTriplet_iff_isBadTriplet {n : ℕ} (r : ℕ) (E : Fin n → ℝ) (a b c : ℕ) :
    ¬IsGoodTriplet r E a b c ↔ IsBadTriplet r E a b c := not_lt

@[simp]
theorem not_isBadTriplet_iff_isGoodTriplet {n : ℕ} (r : ℕ) (E : Fin n → ℝ) (a b c : ℕ) :
    ¬IsBadTriplet r E a b c ↔ IsGoodTriplet r E a b c := not_le

theorem isBadTriplet_iff_lt {n : ℕ} {r : ℕ} {E : Fin n → ℝ} (hA2 : SatisfiesA2 r E)
    {a b c : ℕ} (ha : a < r) (hb : b ∈ Finset.Icc (r + 1) n) :
    IsBadTriplet r E a b c ↔
      resReward E b * partialInvSum E (a + 1) b < tripletDelta r a b c := by
  rw [isBadTriplet_def, le_iff_lt_or_eq]
  refine ⟨fun h ↦ h.resolve_right ?_, Or.inl⟩
  have ha' : a + 1 ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  simpa [tripletDelta] using hA2 (a + 1) ha' b hb ((r : ℤ) - (a : ℤ) + (b : ℤ) - (c : ℤ))

/-! ### Triplet monotonicity (Lemma 14 and Appendix D) -/

/-- Part 1(a): if $(a, b, c)$ is a good-triplet and $b > r + 1$, then $(a, b - 1, c)$ is a
good-triplet. -/
theorem IsGoodTriplet.sub_one_mid {n : ℕ} {r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {a b c : ℕ} (ha : a < r) (hb : r + 1 < b) (hbn : b ≤ n)
    (hgood : IsGoodTriplet r E a b c) : IsGoodTriplet r E a (b - 1) c := by
  rw [isGoodTriplet_def] at hgood ⊢
  have hdelta : tripletDelta r a (b - 1) c = tripletDelta r a b c - 1 := by
    unfold tripletDelta; rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
  have hsub := mul_partialInvSum_sub_one hE (a := a + 1) (b := b) (by omega) (by omega) hbn
  have hle : resReward E b ≤ resReward E (b - 1) :=
    resReward_antitone hAnti (by omega) (by omega) hbn
  have hS : 0 ≤ partialInvSum E (a + 1) (b - 1) := partialInvSum_nonneg hE (by omega) (by omega)
  linarith [mul_le_mul_of_nonneg_right hle hS]

/-- Part 1(b): if $(a, b, c)$ is a good-triplet, then $(a, b, c + 1)$ is a good-triplet. -/
theorem IsGoodTriplet.add_one_right {n : ℕ} {r : ℕ} {E : Fin n → ℝ} {a b c : ℕ}
    (hgood : IsGoodTriplet r E a b c) : IsGoodTriplet r E a b (c + 1) := by
  rw [isGoodTriplet_def] at hgood ⊢
  have hdelta : tripletDelta r a b (c + 1) = tripletDelta r a b c - 1 := by
    unfold tripletDelta; push_cast; ring
  linarith

/-- Part 1(c): if $(a, b, c)$ is a good-triplet and $a < r - 1$, then $(a + 1, b, c)$ is a
good-triplet. -/
theorem IsGoodTriplet.add_one_left {n : ℕ} {r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {a b c : ℕ} (ha : a < r - 1) (hb : r + 1 ≤ b) (hbn : b ≤ n)
    (hgood : IsGoodTriplet r E a b c) : IsGoodTriplet r E (a + 1) b c := by
  rw [isGoodTriplet_def] at hgood ⊢
  have hdelta : tripletDelta r (a + 1) b c = tripletDelta r a b c - 1 := by
    unfold tripletDelta; push_cast; ring
  have hS1 := partialInvSum_add_left E (a := a + 1) (b := b) (by omega)
  have hS2 := partialInvSum_sub_right E (a := a + 1) (b := b) (by omega) (by omega)
  have hEb : 0 < resReward E b := resReward_pos hE (by omega) hbn
  have hdiv : 1 / resReward E (a + 1) ≤ 1 / resReward E b :=
    one_div_le_one_div_of_le hEb (resReward_antitone hAnti (by omega) (by omega) hbn)
  have hSle : partialInvSum E (a + 1) (b - 1) ≤ partialInvSum E (a + 2) b := by linarith
  have hsub := mul_partialInvSum_sub_one hE (a := a + 1) (b := b) (by omega) (by omega) hbn
  linarith [mul_le_mul_of_nonneg_left hSle hEb.le]

/-- Part 1(d): if $(a, b, c)$ is a good-triplet and $a > 0$, then $(a - 1, b, c + 1)$ is a
good-triplet. -/
theorem IsGoodTriplet.sub_one_left_add_one_right {n : ℕ} {r : ℕ} {E : Fin n → ℝ}
    (hE : IsPosReward E) {a b c : ℕ} (ha0 : 0 < a) (hab : a ≤ b) (hbn : b ≤ n)
    (hgood : IsGoodTriplet r E a b c) : IsGoodTriplet r E (a - 1) b (c + 1) := by
  rw [isGoodTriplet_def] at hgood ⊢
  have ha1 : a - 1 + 1 = a := by omega
  have hdelta : tripletDelta r (a - 1) b (c + 1) = tripletDelta r a b c := by
    unfold tripletDelta; rw [Nat.cast_sub ha0, Nat.cast_one]; push_cast; ring
  rw [ha1, hdelta, partialInvSum_add_left E hab, mul_add]
  have hEb : 0 < resReward E b := resReward_pos hE (le_trans ha0 hab) hbn
  have hEa : 0 < resReward E a := resReward_pos hE ha0 (le_trans hab hbn)
  have hpos : 0 < resReward E b * (1 / resReward E a) := by positivity
  linarith

/-- Part 2(a): if $(a, b, c)$ is a bad-triplet and $b < n$, then $(a, b + 1, c)$ is a
bad-triplet. -/
theorem IsBadTriplet.add_one_mid {n : ℕ} {r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {a b c : ℕ} (ha : a < r) (hb : r + 1 ≤ b) (hbn : b < n)
    (hbad : IsBadTriplet r E a b c) : IsBadTriplet r E a (b + 1) c := by
  rw [← not_isGoodTriplet_iff_isBadTriplet] at hbad ⊢
  exact fun hgood ↦ hbad (by simpa using hgood.sub_one_mid hE hAnti ha (by omega) (by omega))

/-- Part 2(b): if $(a, b, c)$ is a bad-triplet and $c > 0$, then $(a, b, c - 1)$ is a
bad-triplet. -/
theorem IsBadTriplet.sub_one_right {n : ℕ} {r : ℕ} {E : Fin n → ℝ} {a b c : ℕ}
    (hc : 0 < c) (hbad : IsBadTriplet r E a b c) : IsBadTriplet r E a b (c - 1) := by
  rw [← not_isGoodTriplet_iff_isBadTriplet] at hbad ⊢
  exact fun hgood ↦ hbad (by simpa [Nat.sub_add_cancel hc] using hgood.add_one_right)

/-- Part 2(c): if $(a, b, c)$ is a bad-triplet and $0 < a < r$, then $(a - 1, b, c)$ is a
bad-triplet. -/
theorem IsBadTriplet.sub_one_left {n : ℕ} {r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {a b c : ℕ} (ha0 : 0 < a) (ha : a < r) (hb : r + 1 ≤ b) (hbn : b ≤ n)
    (hbad : IsBadTriplet r E a b c) : IsBadTriplet r E (a - 1) b c := by
  rw [← not_isGoodTriplet_iff_isBadTriplet] at hbad ⊢
  exact fun hgood ↦ hbad
    (by simpa [Nat.sub_add_cancel ha0] using hgood.add_one_left hE hAnti (by omega) hb hbn)

/-- Part 2(d): if $(a, b, c)$ is a bad-triplet, $a < r - 1$, and $c > 0$, then
$(a + 1, b, c - 1)$ is a bad-triplet. -/
theorem IsBadTriplet.add_one_left_sub_one_right {n : ℕ} {r : ℕ} {E : Fin n → ℝ}
    (hE : IsPosReward E) {a b c : ℕ} (ha : a < r - 1) (hb : r + 1 ≤ b) (hbn : b ≤ n)
    (hc : 0 < c) (hbad : IsBadTriplet r E a b c) : IsBadTriplet r E (a + 1) b (c - 1) := by
  rw [← not_isGoodTriplet_iff_isBadTriplet] at hbad ⊢
  intro hgood; apply hbad
  have := hgood.sub_one_left_add_one_right hE (by omega) (by omega) hbn
  rwa [Nat.add_sub_cancel, Nat.sub_add_cancel hc] at this

/-- Multi-step downward monotonicity of good triplets in the middle index $b$. -/
theorem IsGoodTriplet.mono_mid {n : ℕ} {r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {a b' b c : ℕ} (ha : a < r) (hb' : r + 1 ≤ b') (hbb : b' ≤ b)
    (hbn : b ≤ n) (hgood : IsGoodTriplet r E a b c) : IsGoodTriplet r E a b' c := by
  induction b, hbb using Nat.le_induction with
  | base => exact hgood
  | succ k hbk ih =>
    exact ih (by omega) (by simpa using hgood.sub_one_mid hE hAnti ha (by omega) hbn)

/-- Multi-step upward monotonicity of good triplets in the right index $c$. -/
theorem IsGoodTriplet.mono_right {n : ℕ} {r : ℕ} {E : Fin n → ℝ} {a b c c' : ℕ}
    (hcc : c ≤ c') (hgood : IsGoodTriplet r E a b c) : IsGoodTriplet r E a b c' := by
  induction c', hcc using Nat.le_induction with
  | base => exact hgood
  | succ _ _ ih => exact ih.add_one_right

/-- Multi-step upward monotonicity of good triplets in the left index $a$. -/
theorem IsGoodTriplet.mono_left {n : ℕ} {r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {a a' b c : ℕ} (haa : a ≤ a') (ha' : a' < r) (hb : r + 1 ≤ b)
    (hbn : b ≤ n) (hgood : IsGoodTriplet r E a b c) : IsGoodTriplet r E a' b c := by
  induction a', haa using Nat.le_induction with
  | base => exact hgood
  | succ _ _ ih => exact (ih (by omega)).add_one_left hE hAnti (by omega) hb hbn

/-- Multi-step upward monotonicity of bad triplets in the middle index $b$. -/
theorem IsBadTriplet.mono_mid {n : ℕ} {r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {a b b' c : ℕ} (ha : a < r) (hb : r + 1 ≤ b) (hbb : b ≤ b')
    (hb'n : b' ≤ n) (hbad : IsBadTriplet r E a b c) : IsBadTriplet r E a b' c := by
  rw [← not_isGoodTriplet_iff_isBadTriplet] at hbad ⊢
  exact fun hgood ↦ hbad (hgood.mono_mid hE hAnti ha hb hbb hb'n)

/-- Multi-step downward monotonicity of bad triplets in the right index $c$. -/
theorem IsBadTriplet.mono_right {n : ℕ} {r : ℕ} {E : Fin n → ℝ} {a b c' c : ℕ}
    (hcc : c' ≤ c) (hbad : IsBadTriplet r E a b c) : IsBadTriplet r E a b c' := by
  rw [← not_isGoodTriplet_iff_isBadTriplet] at hbad ⊢
  exact fun hgood ↦ hbad (hgood.mono_right hcc)

/-- Multi-step downward monotonicity of bad triplets in the left index $a$. -/
theorem IsBadTriplet.mono_left {n : ℕ} {r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {a' a b c : ℕ} (haa : a' ≤ a) (ha : a < r) (hb : r + 1 ≤ b)
    (hbn : b ≤ n) (hbad : IsBadTriplet r E a b c) : IsBadTriplet r E a' b c := by
  rw [← not_isGoodTriplet_iff_isBadTriplet] at hbad ⊢
  exact fun hgood ↦ hbad (hgood.mono_left hE hAnti haa ha hb hbn)

/-! ### Threshold functions $h, e, g$ and sets $\mathcal{X}_1, \mathcal{X}_2, \mathcal{X}_3$ -/

/-- Threshold function $h(a, c)$ for $(a, c) \in [0:r-1] \times [r+1:n]$: equals $n$ if all
$b \in [r+1:n]$ form good triplets, $r$ if all form bad triplets, and otherwise the unique
$b \in [r+1:n-1]$ where $(a, b, c)$ is good and $(a, b + 1, c)$ is bad. -/
noncomputable def tripletH {n : ℕ} (r : ℕ) (E : Fin n → ℝ) (a c : ℕ) : ℕ := by
  classical
  exact r + ((Finset.Icc (r + 1) n).filter (fun b ↦ IsGoodTriplet r E a b c)).card

theorem tripletH_def {n : ℕ} (r : ℕ) (E : Fin n → ℝ) (a c : ℕ) :
    tripletH r E a c =
      by classical
      exact r + ((Finset.Icc (r + 1) n).filter (fun b ↦ IsGoodTriplet r E a b c)).card := rfl

theorem r_le_tripletH {n : ℕ} (r : ℕ) (E : Fin n → ℝ) (a c : ℕ) :
    r ≤ tripletH r E a c := Nat.le_add_right r _

theorem tripletH_le_n {n : ℕ} {r : ℕ} (hr : r ≤ n) (E : Fin n → ℝ) (a c : ℕ) :
    tripletH r E a c ≤ n := by
  classical
  unfold tripletH
  have hle := Finset.card_filter_le (Finset.Icc (r + 1) n) (fun b ↦ IsGoodTriplet r E a b c)
  rw [Nat.card_Icc] at hle; omega

theorem le_tripletH_of_isGoodTriplet {n : ℕ} {r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {a b c : ℕ} (ha : a < r) (hb : r + 1 ≤ b) (hbn : b ≤ n)
    (hgood : IsGoodTriplet r E a b c) : b ≤ tripletH r E a c := by
  classical
  unfold tripletH
  have hsub : Finset.Icc (r + 1) b ⊆
      (Finset.Icc (r + 1) n).filter (fun b' ↦ IsGoodTriplet r E a b' c) := by
    intro b' hb'; rw [Finset.mem_Icc] at hb'; rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hb'.1, le_trans hb'.2 hbn⟩, hgood.mono_mid hE hAnti ha hb'.1 hb'.2 hbn⟩
  have hcard := Finset.card_le_card hsub; rw [Nat.card_Icc] at hcard; omega

theorem tripletH_lt_of_isBadTriplet {n : ℕ} {r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {a b c : ℕ} (ha : a < r) (hb : r + 1 ≤ b)
    (hbad : IsBadTriplet r E a b c) : tripletH r E a c < b := by
  classical
  unfold tripletH
  have hsub : (Finset.Icc (r + 1) n).filter (fun b' ↦ IsGoodTriplet r E a b' c) ⊆
      Finset.Icc (r + 1) (b - 1) := by
    intro b' hb'; rw [Finset.mem_filter, Finset.mem_Icc] at hb'; rw [Finset.mem_Icc]
    refine ⟨hb'.1.1, ?_⟩
    by_contra hgt
    exact (not_isBadTriplet_iff_isGoodTriplet r E a b' c).mpr hb'.2
      (hbad.mono_mid hE hAnti ha hb (by omega) hb'.1.2)
  have hcard := Finset.card_le_card hsub; rw [Nat.card_Icc] at hcard; omega

theorem isGoodTriplet_tripletH {n : ℕ} {r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {a c : ℕ} (ha : a < r) (hgt : r < tripletH r E a c) :
    IsGoodTriplet r E a (tripletH r E a c) c := by
  by_contra hnot
  rw [not_isGoodTriplet_iff_isBadTriplet] at hnot
  have := tripletH_lt_of_isBadTriplet hE hAnti ha (by omega) hnot; omega

theorem isBadTriplet_tripletH_add_one {n : ℕ} {r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {a c : ℕ} (ha : a < r) (hlt : tripletH r E a c < n) :
    IsBadTriplet r E a (tripletH r E a c + 1) c := by
  by_contra hnot
  rw [not_isBadTriplet_iff_isGoodTriplet] at hnot
  have h1 : r + 1 ≤ tripletH r E a c + 1 := by have := r_le_tripletH r E a c; omega
  have := le_tripletH_of_isGoodTriplet hE hAnti ha h1 (by omega) hnot; omega

theorem tripletH_eq_iff {n : ℕ} {r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {a b c : ℕ} (ha : a < r) (hb : r + 1 ≤ b) (hbn : b < n) :
    tripletH r E a c = b ↔ IsGoodTriplet r E a b c ∧ IsBadTriplet r E a (b + 1) c := by
  refine ⟨?_, fun ⟨hgood, hbad⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨isGoodTriplet_tripletH hE hAnti ha (by omega),
      isBadTriplet_tripletH_add_one hE hAnti ha hbn⟩
  · have h1 := le_tripletH_of_isGoodTriplet hE hAnti ha hb hbn.le hgood
    have h2 := tripletH_lt_of_isBadTriplet hE hAnti ha (by omega) hbad
    omega

theorem tripletH_eq_n_iff {n : ℕ} {r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {a c : ℕ} (hr : r < n) (ha : a < r) :
    tripletH r E a c = n ↔ ∀ b ∈ Finset.Icc (r + 1) n, IsGoodTriplet r E a b c := by
  refine ⟨fun heq b hb ↦ ?_, fun hall ↦ ?_⟩
  · rw [Finset.mem_Icc] at hb
    have hgood := isGoodTriplet_tripletH hE hAnti ha (c := c) (by rw [heq]; exact hr)
    rw [heq] at hgood
    exact hgood.mono_mid hE hAnti ha hb.1 hb.2 le_rfl
  · have h1 := le_tripletH_of_isGoodTriplet hE hAnti ha (by omega) le_rfl
      (hall n (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
    have h2 := tripletH_le_n hr.le E a c; omega

theorem tripletH_eq_r_iff {n : ℕ} {r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {a c : ℕ} (hr : r ≤ n) (ha : a < r) :
    tripletH r E a c = r ↔ ∀ b ∈ Finset.Icc (r + 1) n, IsBadTriplet r E a b c := by
  refine ⟨fun heq b hb ↦ ?_, fun hall ↦ ?_⟩
  · rw [Finset.mem_Icc] at hb; by_contra hnot
    rw [not_isBadTriplet_iff_isGoodTriplet] at hnot
    have := le_tripletH_of_isGoodTriplet hE hAnti ha hb.1 hb.2 hnot; omega
  · by_contra hne
    have hgt : r < tripletH r E a c := by have := r_le_tripletH r E a c; omega
    have hgood := isGoodTriplet_tripletH hE hAnti ha hgt
    have hbad := hall (tripletH r E a c) (Finset.mem_Icc.mpr ⟨by omega, tripletH_le_n hr E a c⟩)
    exact (not_isBadTriplet_iff_isGoodTriplet r E a (tripletH r E a c) c).mpr hgood hbad

/-- Threshold function $e(a, b)$ for $(a, b) \in [0:r-1] \times [r+1:n]$: equals $r + 1$ if all
$c \in [r+1:n]$ form good triplets, $n + 1$ if all form bad triplets, and otherwise the unique
$c \in [r+2:n]$ where $(a, b, c)$ is good and $(a, b, c - 1)$ is bad. -/
noncomputable def tripletE {n : ℕ} (r : ℕ) (E : Fin n → ℝ) (a b : ℕ) : ℕ := by
  classical
  exact (r + 1) + ((Finset.Icc (r + 1) n).filter (fun c ↦ IsBadTriplet r E a b c)).card

theorem tripletE_def {n : ℕ} (r : ℕ) (E : Fin n → ℝ) (a b : ℕ) :
    tripletE r E a b =
      by classical
      exact (r + 1) + ((Finset.Icc (r + 1) n).filter (fun c ↦ IsBadTriplet r E a b c)).card := rfl

theorem r_add_one_le_tripletE {n : ℕ} (r : ℕ) (E : Fin n → ℝ) (a b : ℕ) :
    r + 1 ≤ tripletE r E a b := Nat.le_add_right (r + 1) _

theorem tripletE_le_n_add_one {n : ℕ} {r : ℕ} (hr : r ≤ n) (E : Fin n → ℝ) (a b : ℕ) :
    tripletE r E a b ≤ n + 1 := by
  classical
  unfold tripletE
  have hle := Finset.card_filter_le (Finset.Icc (r + 1) n) (fun c ↦ IsBadTriplet r E a b c)
  rw [Nat.card_Icc] at hle; omega

theorem tripletE_le_of_isGoodTriplet {n : ℕ} {r : ℕ} {E : Fin n → ℝ} {a b c : ℕ}
    (hc : r + 1 ≤ c) (hgood : IsGoodTriplet r E a b c) : tripletE r E a b ≤ c := by
  classical
  unfold tripletE
  have hsub : (Finset.Icc (r + 1) n).filter (fun c' ↦ IsBadTriplet r E a b c') ⊆
      Finset.Icc (r + 1) (c - 1) := by
    intro c' hc'; rw [Finset.mem_filter, Finset.mem_Icc] at hc'; rw [Finset.mem_Icc]
    refine ⟨hc'.1.1, ?_⟩; by_contra hgt
    exact (not_isBadTriplet_iff_isGoodTriplet r E a b c').mpr
      (hgood.mono_right (c' := c') (by omega)) hc'.2
  have hcard := Finset.card_le_card hsub; rw [Nat.card_Icc] at hcard; omega

theorem lt_tripletE_of_isBadTriplet {n : ℕ} {r : ℕ} {E : Fin n → ℝ} {a b c : ℕ}
    (hc : r + 1 ≤ c) (hcn : c ≤ n) (hbad : IsBadTriplet r E a b c) : c < tripletE r E a b := by
  classical
  unfold tripletE
  have hsub : Finset.Icc (r + 1) c ⊆
      (Finset.Icc (r + 1) n).filter (fun c' ↦ IsBadTriplet r E a b c') := by
    intro c' hc'; rw [Finset.mem_Icc] at hc'; rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hc'.1, le_trans hc'.2 hcn⟩, hbad.mono_right hc'.2⟩
  have hcard := Finset.card_le_card hsub; rw [Nat.card_Icc] at hcard; omega

theorem isGoodTriplet_tripletE {n : ℕ} {r : ℕ} {E : Fin n → ℝ} {a b : ℕ}
    (hle : tripletE r E a b ≤ n) : IsGoodTriplet r E a b (tripletE r E a b) := by
  by_contra hnot
  rw [not_isGoodTriplet_iff_isBadTriplet] at hnot
  have := lt_tripletE_of_isBadTriplet (r_add_one_le_tripletE r E a b) hle hnot; omega

theorem isBadTriplet_tripletE_sub_one {n : ℕ} {r : ℕ} {E : Fin n → ℝ} {a b : ℕ}
    (hgt : r + 1 < tripletE r E a b) : IsBadTriplet r E a b (tripletE r E a b - 1) := by
  by_contra hnot
  rw [not_isBadTriplet_iff_isGoodTriplet] at hnot
  have := tripletE_le_of_isGoodTriplet (by omega) hnot; omega

theorem tripletE_eq_iff {n : ℕ} {r : ℕ} {E : Fin n → ℝ} {a b c : ℕ}
    (hc : r + 1 < c) (hcn : c ≤ n) :
    tripletE r E a b = c ↔ IsGoodTriplet r E a b c ∧ IsBadTriplet r E a b (c - 1) := by
  refine ⟨?_, fun ⟨hgood, hbad⟩ ↦ ?_⟩
  · rintro rfl; exact ⟨isGoodTriplet_tripletE hcn, isBadTriplet_tripletE_sub_one hc⟩
  · have h1 := tripletE_le_of_isGoodTriplet (by omega) hgood
    have h2 := lt_tripletE_of_isBadTriplet (by omega) (by omega) hbad; omega

theorem tripletE_eq_r_add_one_iff {n : ℕ} {r : ℕ} {E : Fin n → ℝ} {a b : ℕ} :
    tripletE r E a b = r + 1 ↔ ∀ c ∈ Finset.Icc (r + 1) n, IsGoodTriplet r E a b c := by
  refine ⟨fun heq c hc ↦ ?_, fun hall ↦ ?_⟩
  · rw [Finset.mem_Icc] at hc; by_contra hnot
    rw [not_isGoodTriplet_iff_isBadTriplet] at hnot
    have := lt_tripletE_of_isBadTriplet hc.1 hc.2 hnot; omega
  · by_contra hne
    have hgt : r + 1 < tripletE r E a b := by have := r_add_one_le_tripletE r E a b; omega
    have hbad := isBadTriplet_tripletE_sub_one hgt
    have hle : tripletE r E a b - 1 ≤ n := by
      by_cases hr : r ≤ n
      · have := tripletE_le_n_add_one hr E a b; omega
      · exfalso; unfold tripletE at hgt
        rw [Finset.Icc_eq_empty (by omega)] at hgt; simp at hgt
    have hgood := hall (tripletE r E a b - 1) (Finset.mem_Icc.mpr ⟨by omega, hle⟩)
    exact (not_isBadTriplet_iff_isGoodTriplet r E a b (tripletE r E a b - 1)).mpr hgood hbad

/-- Threshold function $g(b, c)$ for $(b, c) \in [r+1:n] \times [r+1:n]$: equals $0$ if all
$a \in [0:r-1]$ form good triplets, $r$ if all form bad triplets, and otherwise the unique
$a \in [1:r-1]$ where $(a, b, c)$ is good and $(a - 1, b, c)$ is bad. -/
noncomputable def tripletG {n : ℕ} (r : ℕ) (E : Fin n → ℝ) (b c : ℕ) : ℕ := by
  classical
  exact ((Finset.Ico 0 r).filter (fun a ↦ IsBadTriplet r E a b c)).card

theorem tripletG_def {n : ℕ} (r : ℕ) (E : Fin n → ℝ) (b c : ℕ) :
    tripletG r E b c =
      by classical exact ((Finset.Ico 0 r).filter (fun a ↦ IsBadTriplet r E a b c)).card := rfl

theorem tripletG_le_r {n : ℕ} (r : ℕ) (E : Fin n → ℝ) (b c : ℕ) :
    tripletG r E b c ≤ r := by
  classical
  unfold tripletG
  have hle := Finset.card_filter_le (Finset.Ico 0 r) (fun a ↦ IsBadTriplet r E a b c)
  rw [Nat.card_Ico] at hle; omega

theorem tripletG_le_of_isGoodTriplet {n : ℕ} {r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {a b c : ℕ} (hb : r + 1 ≤ b) (hbn : b ≤ n)
    (hgood : IsGoodTriplet r E a b c) : tripletG r E b c ≤ a := by
  classical
  unfold tripletG
  have hsub : (Finset.Ico 0 r).filter (fun a' ↦ IsBadTriplet r E a' b c) ⊆
      Finset.Ico 0 a := by
    intro a' ha'; rw [Finset.mem_filter, Finset.mem_Ico] at ha'; rw [Finset.mem_Ico]
    refine ⟨Nat.zero_le _, ?_⟩; by_contra hge
    exact (not_isBadTriplet_iff_isGoodTriplet r E a' b c).mpr
      (hgood.mono_left hE hAnti (by omega) ha'.1.2 hb hbn) ha'.2
  have hcard := Finset.card_le_card hsub; rw [Nat.card_Ico] at hcard; omega

theorem lt_tripletG_of_isBadTriplet {n : ℕ} {r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {a b c : ℕ} (ha : a < r) (hb : r + 1 ≤ b) (hbn : b ≤ n)
    (hbad : IsBadTriplet r E a b c) : a < tripletG r E b c := by
  classical
  unfold tripletG
  have hsub : Finset.Ico 0 (a + 1) ⊆
      (Finset.Ico 0 r).filter (fun a' ↦ IsBadTriplet r E a' b c) := by
    intro a' ha'; rw [Finset.mem_Ico] at ha'; rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨Nat.zero_le _, by omega⟩, hbad.mono_left hE hAnti (by omega) ha hb hbn⟩
  have hcard := Finset.card_le_card hsub; rw [Nat.card_Ico] at hcard; omega

theorem isGoodTriplet_tripletG {n : ℕ} {r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {b c : ℕ} (hb : r + 1 ≤ b) (hbn : b ≤ n)
    (hlt : tripletG r E b c < r) : IsGoodTriplet r E (tripletG r E b c) b c := by
  by_contra hnot
  rw [not_isGoodTriplet_iff_isBadTriplet] at hnot
  have := lt_tripletG_of_isBadTriplet hE hAnti hlt hb hbn hnot; omega

theorem isBadTriplet_tripletG_sub_one {n : ℕ} {r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {b c : ℕ} (hb : r + 1 ≤ b) (hbn : b ≤ n)
    (hgt : 0 < tripletG r E b c) : IsBadTriplet r E (tripletG r E b c - 1) b c := by
  by_contra hnot
  rw [not_isBadTriplet_iff_isGoodTriplet] at hnot
  have := tripletG_le_of_isGoodTriplet hE hAnti hb hbn hnot; omega

theorem tripletG_eq_iff {n : ℕ} {r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    (hAnti : Antitone E) {a b c : ℕ} (ha0 : 0 < a) (ha : a < r) (hb : r + 1 ≤ b)
    (hbn : b ≤ n) :
    tripletG r E b c = a ↔ IsGoodTriplet r E a b c ∧ IsBadTriplet r E (a - 1) b c := by
  refine ⟨?_, fun ⟨hgood, hbad⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨isGoodTriplet_tripletG hE hAnti hb hbn ha,
      isBadTriplet_tripletG_sub_one hE hAnti hb hbn ha0⟩
  · have h1 := tripletG_le_of_isGoodTriplet hE hAnti hb hbn hgood
    have h2 := lt_tripletG_of_isBadTriplet hE hAnti (by omega) hb hbn hbad; omega

/-- Active index set $\mathcal{X}_1 = \{(a, c) \in [0:r-1] \times [r+1:n] \mid r < h(a, c)\}$. -/
def setX1 {n : ℕ} (r : ℕ) (E : Fin n → ℝ) : Set (ℕ × ℕ) :=
  {p | p.1 < r ∧ p.2 ∈ Finset.Icc (r + 1) n ∧ r < tripletH r E p.1 p.2}

theorem mem_setX1_iff {n : ℕ} (r : ℕ) (E : Fin n → ℝ) (a c : ℕ) :
    (a, c) ∈ setX1 r E ↔ a < r ∧ c ∈ Finset.Icc (r + 1) n ∧ r < tripletH r E a c := Iff.rfl

/-- Finite active index set $\mathcal{X}_1$ as a `Finset (ℕ × ℕ)`. -/
noncomputable def finsetX1 {n : ℕ} (r : ℕ) (E : Fin n → ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.Ico 0 r).product (Finset.Icc (r + 1) n)).filter
    (fun p ↦ r < tripletH r E p.1 p.2)

@[simp]
theorem mem_finsetX1_iff {n : ℕ} (r : ℕ) (E : Fin n → ℝ) (p : ℕ × ℕ) :
    p ∈ finsetX1 r E ↔ p ∈ setX1 r E := by
  classical simp [finsetX1, setX1, and_assoc]

/-- Active index set
$\mathcal{X}_2 = \{(a, b) \in [0:r-1] \times [r+1:n] \mid b < e(a, b) \le n\}$. -/
def setX2 {n : ℕ} (r : ℕ) (E : Fin n → ℝ) : Set (ℕ × ℕ) :=
  {p | p.1 < r ∧ p.2 ∈ Finset.Icc (r + 1) n ∧ p.2 < tripletE r E p.1 p.2 ∧
    tripletE r E p.1 p.2 ≤ n}

theorem mem_setX2_iff {n : ℕ} (r : ℕ) (E : Fin n → ℝ) (a b : ℕ) :
    (a, b) ∈ setX2 r E ↔
      a < r ∧ b ∈ Finset.Icc (r + 1) n ∧ b < tripletE r E a b ∧ tripletE r E a b ≤ n := Iff.rfl

/-- Finite active index set $\mathcal{X}_2$ as a `Finset (ℕ × ℕ)`. -/
noncomputable def finsetX2 {n : ℕ} (r : ℕ) (E : Fin n → ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.Ico 0 r).product (Finset.Icc (r + 1) n)).filter
    (fun p ↦ p.2 < tripletE r E p.1 p.2 ∧ tripletE r E p.1 p.2 ≤ n)

@[simp]
theorem mem_finsetX2_iff {n : ℕ} (r : ℕ) (E : Fin n → ℝ) (p : ℕ × ℕ) :
    p ∈ finsetX2 r E ↔ p ∈ setX2 r E := by
  classical simp [finsetX2, setX2, and_assoc]

/-- Active index set
$\mathcal{X}_3 = \{(b, c) \in [r+1:n] \times [r+1:n] \mid b \le c \land 0 < g(b, c) \le r - 1\}$. -/
def setX3 {n : ℕ} (r : ℕ) (E : Fin n → ℝ) : Set (ℕ × ℕ) :=
  {p | p.1 ∈ Finset.Icc (r + 1) n ∧ p.2 ∈ Finset.Icc (r + 1) n ∧ p.1 ≤ p.2 ∧
    0 < tripletG r E p.1 p.2 ∧ tripletG r E p.1 p.2 < r}

theorem mem_setX3_iff {n : ℕ} (r : ℕ) (E : Fin n → ℝ) (b c : ℕ) :
    (b, c) ∈ setX3 r E ↔
      b ∈ Finset.Icc (r + 1) n ∧ c ∈ Finset.Icc (r + 1) n ∧ b ≤ c ∧
        0 < tripletG r E b c ∧ tripletG r E b c < r := Iff.rfl

/-- Finite active index set $\mathcal{X}_3$ as a `Finset (ℕ × ℕ)`. -/
noncomputable def finsetX3 {n : ℕ} (r : ℕ) (E : Fin n → ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.Icc (r + 1) n).product (Finset.Icc (r + 1) n)).filter
    (fun p ↦ p.1 ≤ p.2 ∧ 0 < tripletG r E p.1 p.2 ∧ tripletG r E p.1 p.2 < r)

@[simp]
theorem mem_finsetX3_iff {n : ℕ} (r : ℕ) (E : Fin n → ℝ) (p : ℕ × ℕ) :
    p ∈ finsetX3 r E ↔ p ∈ setX3 r E := by
  classical simp [finsetX3, setX3, and_assoc]

/-- Claim in Appendix E Case 2: if $(a, b) \in \mathcal{X}_2$, then $a < r - 1$. -/
theorem mem_setX2_lt_sub_one {n : ℕ} {r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    {a b : ℕ} (hmem : (a, b) ∈ setX2 r E) : a < r - 1 := by
  rcases (mem_setX2_iff r E a b).mp hmem with ⟨ha, hbIcc, hbc, hcn⟩
  rw [Finset.mem_Icc] at hbIcc
  have hbad := isBadTriplet_tripletE_sub_one (r := r) (E := E) (a := a) (b := b) (by omega)
  rw [isBadTriplet_def] at hbad
  by_contra hge
  have ha1 : a + 1 = r := by omega
  rw [ha1] at hbad
  have hmul := mul_partialInvSum_eq_add_one hE (a := r) (b := b) (by omega) (by omega) hbIcc.2
  have hEb : 0 < resReward E b := resReward_pos hE (by omega) hbIcc.2
  have hS : 0 < partialInvSum E r (b - 1) := partialInvSum_pos hE (by omega) (by omega) (by omega)
  have hpos : 0 < resReward E b * partialInvSum E r (b - 1) := mul_pos hEb hS
  have hdelta : tripletDelta r a b (tripletE r E a b - 1) ≤ 1 := by
    unfold tripletDelta
    have h1 : (b : ℝ) ≤ ((tripletE r E a b - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    have h2 : (r : ℝ) - (a : ℝ) = 1 := by
      have : r = a + 1 := ha1.symm; rw [this]; push_cast; ring
    linarith
  linarith

/-! ### Candidate vectors and objective function $z(\vec{q})$ -/

/-- Quantity $\theta = \frac{r - a}{2} + b - r$ associated with $(r, a, b)$. -/
noncomputable def tripletTheta (r a b : ℕ) : ℝ :=
  ((r : ℝ) - (a : ℝ)) / 2 + (b : ℝ) - (r : ℝ)

theorem tripletTheta_def (r a b : ℕ) :
    tripletTheta r a b = ((r : ℝ) - (a : ℝ)) / 2 + (b : ℝ) - (r : ℝ) := rfl

/-- 1-based coordinate formula for candidate vector $\vec{p}^{1,a,c}$. -/
noncomputable def candP1Coord {n : ℕ} (r : ℕ) (E : Fin n → ℝ) (a c k : ℕ) : ℝ :=
  let b := min (tripletH r E a c) c
  if 1 ≤ k ∧ k ≤ a then 1
  else if a + 1 ≤ k ∧ k ≤ b then
    tripletDelta r a b c / (resReward E k * partialInvSum E (a + 1) b)
  else if b + 1 ≤ k ∧ k ≤ c then 1
  else 0

/-- Candidate vector $\vec{p}^{1,a,c} \in \mathbb{R}^n$ for $(a, c) \in \mathcal{X}_1$. -/
noncomputable def candP1 {n : ℕ} (r : ℕ) (E : Fin n → ℝ) (a c : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k : Fin n ↦ candP1Coord r E a c (k.1 + 1))

@[simp, grind =]
theorem candP1_apply {n : ℕ} (r : ℕ) (E : Fin n → ℝ) (a c : ℕ) (k : Fin n) :
    candP1 r E a c k = candP1Coord r E a c (k.1 + 1) := rfl

/-- 1-based coordinate formula for candidate vector $\vec{p}^{2,a,b}$. -/
noncomputable def candP2Coord {n : ℕ} (r : ℕ) (E : Fin n → ℝ) (a b k : ℕ) : ℝ :=
  let c := tripletE r E a b
  if 1 ≤ k ∧ k ≤ a then 1
  else if a + 1 ≤ k ∧ k ≤ b then resReward E b / resReward E k
  else if b + 1 ≤ k ∧ k ≤ c - 1 then 1
  else if k = c then tripletDelta r a b c - resReward E b * partialInvSum E (a + 1) (b - 1)
  else 0

/-- Candidate vector $\vec{p}^{2,a,b} \in \mathbb{R}^n$ for $(a, b) \in \mathcal{X}_2$. -/
noncomputable def candP2 {n : ℕ} (r : ℕ) (E : Fin n → ℝ) (a b : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k : Fin n ↦ candP2Coord r E a b (k.1 + 1))

@[simp, grind =]
theorem candP2_apply {n : ℕ} (r : ℕ) (E : Fin n → ℝ) (a b : ℕ) (k : Fin n) :
    candP2 r E a b k = candP2Coord r E a b (k.1 + 1) := rfl

/-- 1-based coordinate formula for candidate vector $\vec{p}^{3,b,c}$. -/
noncomputable def candP3Coord {n : ℕ} (r : ℕ) (E : Fin n → ℝ) (b c k : ℕ) : ℝ :=
  let a := tripletG r E b c
  if 1 ≤ k ∧ k ≤ a - 1 then 1
  else if k = a then tripletDelta r a b c - resReward E b * partialInvSum E (a + 1) (b - 1)
  else if a + 1 ≤ k ∧ k ≤ b then resReward E b / resReward E k
  else if b + 1 ≤ k ∧ k ≤ c then 1
  else 0

/-- Candidate vector $\vec{p}^{3,b,c} \in \mathbb{R}^n$ for $(b, c) \in \mathcal{X}_3$. -/
noncomputable def candP3 {n : ℕ} (r : ℕ) (E : Fin n → ℝ) (b c : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k : Fin n ↦ candP3Coord r E b c (k.1 + 1))

@[simp, grind =]
theorem candP3_apply {n : ℕ} (r : ℕ) (E : Fin n → ℝ) (b c : ℕ) (k : Fin n) :
    candP3 r E b c k = candP3Coord r E b c (k.1 + 1) := rfl

/-- 1-based coordinate formula for candidate vector $\vec{p}^0$. -/
def candP0Coord (r k : ℕ) : ℝ :=
  if 1 ≤ k ∧ k ≤ r then 1 else 0

/-- Candidate vector $\vec{p}^0 \in \mathbb{R}^n$ with $p^0_k = 1$ for $1 \le k \le r$ and $0$
otherwise. -/
noncomputable def candP0 (n r : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k : Fin n ↦ candP0Coord r (k.1 + 1))

@[simp, grind =]
theorem candP0_apply (n r : ℕ) (k : Fin n) :
    candP0 n r k = candP0Coord r (k.1 + 1) := rfl

/-- Candidate set $\mathcal{A} = \{\vec{p}^0\} \cup \mathcal{A}_1 \cup \mathcal{A}_2 \cup
\mathcal{A}_3$. -/
noncomputable def candidateSet {n : ℕ} (r : ℕ) (E : Fin n → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {candP0 n r} ∪
    (fun p : ℕ × ℕ ↦ candP1 r E p.1 p.2) '' setX1 r E ∪
    (fun p : ℕ × ℕ ↦ candP2 r E p.1 p.2) '' setX2 r E ∪
    (fun p : ℕ × ℕ ↦ candP3 r E p.1 p.2) '' setX3 r E

/-- Finite candidate set $\mathcal{A}$ as a `Finset (EuclideanSpace ℝ (Fin n))`. -/
noncomputable def candidateFinset {n : ℕ} (r : ℕ) (E : Fin n → ℝ) :
    Finset (EuclideanSpace ℝ (Fin n)) := by
  classical
  exact {candP0 n r} ∪
    (finsetX1 r E).image (fun p ↦ candP1 r E p.1 p.2) ∪
    (finsetX2 r E).image (fun p ↦ candP2 r E p.1 p.2) ∪
    (finsetX3 r E).image (fun p ↦ candP3 r E p.1 p.2)

@[simp]
theorem mem_candidateFinset_iff {n : ℕ} (r : ℕ) (E : Fin n → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) :
    q ∈ candidateFinset r E ↔ q ∈ candidateSet r E := by
  classical simp [candidateFinset, candidateSet, or_assoc]

theorem candP0_mem_candidateSet {n : ℕ} (r : ℕ) (E : Fin n → ℝ) :
    candP0 n r ∈ candidateSet r E := by simp [candidateSet]

theorem candP1_mem_candidateSet {n : ℕ} {r : ℕ} {E : Fin n → ℝ} {a c : ℕ}
    (h : (a, c) ∈ setX1 r E) : candP1 r E a c ∈ candidateSet r E := by
  simp only [candidateSet, Set.mem_union, Set.mem_image]
  exact Or.inl (Or.inl (Or.inr ⟨(a, c), h, rfl⟩))

theorem candP2_mem_candidateSet {n : ℕ} {r : ℕ} {E : Fin n → ℝ} {a b : ℕ}
    (h : (a, b) ∈ setX2 r E) : candP2 r E a b ∈ candidateSet r E := by
  simp only [candidateSet, Set.mem_union, Set.mem_image]
  exact Or.inl (Or.inr ⟨(a, b), h, rfl⟩)

theorem candP3_mem_candidateSet {n : ℕ} {r : ℕ} {E : Fin n → ℝ} {b c : ℕ}
    (h : (b, c) ∈ setX3 r E) : candP3 r E b c ∈ candidateSet r E := by
  simp only [candidateSet, Set.mem_union, Set.mem_image]
  exact Or.inr ⟨(b, c), h, rfl⟩

/-- Objective function $z(\vec{q}) = \sum_{j=1}^n q_j E_j - \frac{1}{2} \sum_{j=1}^r q_j E_j$
of $(\text{P-}1, 2, \dots, r)$. -/
noncomputable def twoPlayerLP1Obj {n : ℕ} (r : ℕ) (E : Fin n → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin n, q j * E j - (1 / 2 : ℝ) * ∑ j : Fin n with j.1 + 1 ≤ r, q j * E j

theorem twoPlayerLP1Obj_def {n : ℕ} (r : ℕ) (E : Fin n → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) :
    twoPlayerLP1Obj r E q =
      ∑ j : Fin n, q j * E j - (1 / 2 : ℝ) * ∑ j : Fin n with j.1 + 1 ≤ r, q j * E j := rfl

private theorem sum_Icc_split (g : ℕ → ℝ) {u v w : ℕ} (huv : u ≤ v + 1) (hvw : v ≤ w) :
    (∑ i ∈ Finset.Icc u w, g i) =
      (∑ i ∈ Finset.Icc u v, g i) + (∑ i ∈ Finset.Icc (v + 1) w, g i) := by
  have h1 : Finset.Icc u w = Finset.Icc u v ∪ Finset.Icc (v + 1) w := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have h2 : Disjoint (Finset.Icc u v) (Finset.Icc (v + 1) w) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Icc] at hx1 hx2; omega
  rw [h1, Finset.sum_union h2]

private theorem sum_Icc_const_sub {u v : ℕ} (huv : u ≤ v) (x : ℝ) :
    (∑ _i ∈ Finset.Icc (u + 1) v, x) = ((v : ℝ) - (u : ℝ)) * x := by
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have : v + 1 - (u + 1) = v - u := by omega
  rw [this, Nat.cast_sub huv]

theorem twoPlayerLP1Obj_of_coord {n : ℕ} {r : ℕ} (hr : r ≤ n) (E : Fin n → ℝ)
    (f : ℕ → ℝ) :
    twoPlayerLP1Obj r E (WithLp.toLp 2 (fun k : Fin n ↦ f (k.1 + 1))) =
      (∑ i ∈ Finset.Icc 1 r, f i * (resReward E i / 2)) +
        (∑ i ∈ Finset.Icc (r + 1) n, f i * resReward E i) := by
  unfold twoPlayerLP1Obj
  have h1 : (∑ j : Fin n, f (j.1 + 1) * E j) = ∑ i ∈ Finset.Icc 1 n, f i * resReward E i := by
    rw [← sum_fin_eq_sum_Icc (fun i ↦ f i * resReward E i)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [resReward_coe_add_one]
  have h2 : (∑ j : Fin n with j.1 + 1 ≤ r, f (j.1 + 1) * E j) =
      ∑ i ∈ Finset.Icc 1 r, f i * resReward E i := by
    rw [← sum_fin_filter_le_eq_sum_Icc r hr (fun i ↦ f i * resReward E i)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [resReward_coe_add_one]
  change (∑ j : Fin n, f (j.1 + 1) * E j) -
      (1 / 2 : ℝ) * (∑ j : Fin n with j.1 + 1 ≤ r, f (j.1 + 1) * E j) = _
  rw [h1, h2, sum_Icc_split (fun i ↦ f i * resReward E i) (by omega) hr]
  have h3 : (∑ i ∈ Finset.Icc 1 r, f i * resReward E i) -
      (1 / 2 : ℝ) * (∑ i ∈ Finset.Icc 1 r, f i * resReward E i) =
      ∑ i ∈ Finset.Icc 1 r, f i * (resReward E i / 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Closed-form evaluation of $z(\vec{p}^0) = \sum_{i=1}^r \frac{E_i}{2}$. -/
theorem twoPlayerLP1Obj_candP0 {n : ℕ} {r : ℕ} (hr : r ≤ n) (E : Fin n → ℝ) :
    twoPlayerLP1Obj r E (candP0 n r) = ∑ i ∈ Finset.Icc 1 r, resReward E i / 2 := by
  unfold candP0; rw [twoPlayerLP1Obj_of_coord hr E (candP0Coord r)]
  have h1 : (∑ i ∈ Finset.Icc 1 r, candP0Coord r i * (resReward E i / 2)) =
      ∑ i ∈ Finset.Icc 1 r, resReward E i / 2 :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; unfold candP0Coord; split_ifs <;> first | omega | ring
  have h2 : (∑ i ∈ Finset.Icc (r + 1) n, candP0Coord r i * resReward E i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; unfold candP0Coord; split_ifs <;> first | omega | ring
  rw [h1, h2, add_zero]

/-- Closed-form evaluation of $z(\vec{p}^{1,a,c})$ with explicit $b = \min\{h(a,c), c\}$. -/
theorem twoPlayerLP1Obj_candP1_eq {n : ℕ} {r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    {a b c : ℕ} (hb : min (tripletH r E a c) c = b) (ha : a < r) (hrb : r < b) (hcn : c ≤ n) :
    twoPlayerLP1Obj r E (candP1 r E a c) =
      (∑ i ∈ Finset.Icc 1 a, resReward E i / 2) +
        tripletTheta r a b * tripletDelta r a b c / partialInvSum E (a + 1) b +
        (∑ i ∈ Finset.Icc (b + 1) c, resReward E i) := by
  have hbc : b ≤ c := by rw [← hb]; exact Nat.min_le_right _ _
  unfold candP1; rw [twoPlayerLP1Obj_of_coord (by omega) E (candP1Coord r E a c)]
  rw [sum_Icc_split _ (u := 1) (v := a) (w := r) (by omega) (by omega)]
  rw [sum_Icc_split _ (u := r + 1) (v := b) (w := n) (by omega) (by omega)]
  rw [sum_Icc_split _ (u := b + 1) (v := c) (w := n) (by omega) hcn]
  have hS1 : (∑ i ∈ Finset.Icc 1 a, candP1Coord r E a c i * (resReward E i / 2)) =
      ∑ i ∈ Finset.Icc 1 a, resReward E i / 2 :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; unfold candP1Coord; dsimp only; rw [hb]
      split_ifs <;> first | omega | ring
  have hS2 : (∑ i ∈ Finset.Icc (a + 1) r, candP1Coord r E a c i * (resReward E i / 2)) =
      (((r : ℝ) - (a : ℝ)) / 2) * (tripletDelta r a b c / partialInvSum E (a + 1) b) := by
    rw [Finset.sum_congr rfl fun i hi ↦ show candP1Coord r E a c i * (resReward E i / 2) =
        (1 / 2 : ℝ) * (tripletDelta r a b c / partialInvSum E (a + 1) b) by
      rw [Finset.mem_Icc] at hi
      have hEi : resReward E i ≠ 0 := resReward_ne_zero hE (by omega) (by omega)
      unfold candP1Coord; dsimp only; rw [hb]; split_ifs <;> first | omega | field_simp [hEi]]
    rw [sum_Icc_const_sub (by omega)]; ring
  have hS3 : (∑ i ∈ Finset.Icc (r + 1) b, candP1Coord r E a c i * resReward E i) =
      ((b : ℝ) - (r : ℝ)) * (tripletDelta r a b c / partialInvSum E (a + 1) b) := by
    rw [Finset.sum_congr rfl fun i hi ↦ show candP1Coord r E a c i * resReward E i =
        tripletDelta r a b c / partialInvSum E (a + 1) b by
      rw [Finset.mem_Icc] at hi
      have hEi : resReward E i ≠ 0 := resReward_ne_zero hE (by omega) (by omega)
      unfold candP1Coord; dsimp only; rw [hb]; split_ifs <;> first | omega | field_simp [hEi]]
    exact sum_Icc_const_sub (by omega) _
  have hS4 : (∑ i ∈ Finset.Icc (b + 1) c, candP1Coord r E a c i * resReward E i) =
      ∑ i ∈ Finset.Icc (b + 1) c, resReward E i :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; unfold candP1Coord; dsimp only; rw [hb]
      split_ifs <;> first | omega | ring
  have hS5 : (∑ i ∈ Finset.Icc (c + 1) n, candP1Coord r E a c i * resReward E i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; unfold candP1Coord; dsimp only; rw [hb]
      split_ifs <;> first | omega | ring
  rw [hS1, hS2, hS3, hS4, hS5]; unfold tripletTheta; ring

/-- Closed-form evaluation of $z(\vec{p}^{1,a,c})$ (Eq. (74)). -/
theorem twoPlayerLP1Obj_candP1 {n : ℕ} {r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    {a c : ℕ} (ha : a < r) (hrb : r < min (tripletH r E a c) c) (hcn : c ≤ n) :
    let b := min (tripletH r E a c) c
    twoPlayerLP1Obj r E (candP1 r E a c) =
      (∑ i ∈ Finset.Icc 1 a, resReward E i / 2) +
        tripletTheta r a b * tripletDelta r a b c / partialInvSum E (a + 1) b +
        (∑ i ∈ Finset.Icc (b + 1) c, resReward E i) :=
  twoPlayerLP1Obj_candP1_eq hE rfl ha hrb hcn

/-- Closed-form evaluation of $z(\vec{p}^{2,a,b})$ with explicit $c = e(a,b)$. -/
theorem twoPlayerLP1Obj_candP2_eq {n : ℕ} {r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    {a b c : ℕ} (hc : tripletE r E a b = c) (ha : a < r) (hrb : r < b) (hbc : b < c)
    (hcn : c ≤ n) :
    twoPlayerLP1Obj r E (candP2 r E a b) =
      (∑ i ∈ Finset.Icc 1 a, resReward E i / 2) +
        resReward E b * tripletTheta r a b +
        (∑ i ∈ Finset.Icc (b + 1) (c - 1), resReward E i) +
        resReward E c *
          (tripletDelta r a b c - resReward E b * partialInvSum E (a + 1) (b - 1)) := by
  unfold candP2; rw [twoPlayerLP1Obj_of_coord (by omega) E (candP2Coord r E a b)]
  rw [sum_Icc_split _ (u := 1) (v := a) (w := r) (by omega) (by omega)]
  rw [sum_Icc_split _ (u := r + 1) (v := b) (w := n) (by omega) (by omega)]
  rw [sum_Icc_split _ (u := b + 1) (v := c) (w := n) (by omega) hcn]
  rw [sum_Icc_split _ (u := b + 1) (v := c - 1) (w := c) (by omega) (by omega)]
  have hcc : Finset.Icc (c - 1 + 1) c = {c} := by
    have : c - 1 + 1 = c := by omega
    rw [this, Finset.Icc_self]
  rw [hcc, Finset.sum_singleton]
  have hS1 : (∑ i ∈ Finset.Icc 1 a, candP2Coord r E a b i * (resReward E i / 2)) =
      ∑ i ∈ Finset.Icc 1 a, resReward E i / 2 :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; unfold candP2Coord; dsimp only; rw [hc]
      split_ifs <;> first | omega | ring
  have hS2 : (∑ i ∈ Finset.Icc (a + 1) r, candP2Coord r E a b i * (resReward E i / 2)) =
      (((r : ℝ) - (a : ℝ)) / 2) * resReward E b := by
    rw [Finset.sum_congr rfl fun i hi ↦ show candP2Coord r E a b i * (resReward E i / 2) =
        (1 / 2 : ℝ) * resReward E b by
      rw [Finset.mem_Icc] at hi
      have hEi : resReward E i ≠ 0 := resReward_ne_zero hE (by omega) (by omega)
      unfold candP2Coord; dsimp only; rw [hc]; split_ifs <;> first | omega | field_simp [hEi]]
    rw [sum_Icc_const_sub (by omega)]; ring
  have hS3 : (∑ i ∈ Finset.Icc (r + 1) b, candP2Coord r E a b i * resReward E i) =
      ((b : ℝ) - (r : ℝ)) * resReward E b := by
    rw [Finset.sum_congr rfl fun i hi ↦ show candP2Coord r E a b i * resReward E i =
        resReward E b by
      rw [Finset.mem_Icc] at hi
      have hEi : resReward E i ≠ 0 := resReward_ne_zero hE (by omega) (by omega)
      unfold candP2Coord; dsimp only; rw [hc]; split_ifs <;> first | omega | field_simp [hEi]]
    exact sum_Icc_const_sub (by omega) _
  have hS4 : (∑ i ∈ Finset.Icc (b + 1) (c - 1), candP2Coord r E a b i * resReward E i) =
      ∑ i ∈ Finset.Icc (b + 1) (c - 1), resReward E i :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; unfold candP2Coord; dsimp only; rw [hc]
      split_ifs <;> first | omega | ring
  have hSc : candP2Coord r E a b c * resReward E c =
      resReward E c *
        (tripletDelta r a b c - resReward E b * partialInvSum E (a + 1) (b - 1)) := by
    unfold candP2Coord; dsimp only; rw [hc]; split_ifs <;> first | omega | ring
  have hS5 : (∑ i ∈ Finset.Icc (c + 1) n, candP2Coord r E a b i * resReward E i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; unfold candP2Coord; dsimp only; rw [hc]
      split_ifs <;> first | omega | ring
  rw [hS1, hS2, hS3, hS4, hSc, hS5]; unfold tripletTheta; ring

/-- Closed-form evaluation of $z(\vec{p}^{2,a,b})$. -/
theorem twoPlayerLP1Obj_candP2 {n : ℕ} {r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    {a b : ℕ} (ha : a < r) (hrb : r < b) (hbc : b < tripletE r E a b)
    (hcn : tripletE r E a b ≤ n) :
    let c := tripletE r E a b
    twoPlayerLP1Obj r E (candP2 r E a b) =
      (∑ i ∈ Finset.Icc 1 a, resReward E i / 2) +
        resReward E b * tripletTheta r a b +
        (∑ i ∈ Finset.Icc (b + 1) (c - 1), resReward E i) +
        resReward E c *
          (tripletDelta r a b c - resReward E b * partialInvSum E (a + 1) (b - 1)) :=
  twoPlayerLP1Obj_candP2_eq hE rfl ha hrb hbc hcn

/-- Closed-form evaluation of $z(\vec{p}^{3,b,c})$ with explicit $a = g(b,c)$. -/
theorem twoPlayerLP1Obj_candP3_eq {n : ℕ} {r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    {a b c : ℕ} (ha : tripletG r E b c = a) (ha0 : 0 < a) (har : a < r)
    (hrb : r < b) (hbc : b ≤ c) (hcn : c ≤ n) :
    twoPlayerLP1Obj r E (candP3 r E b c) =
      (∑ i ∈ Finset.Icc 1 (a - 1), resReward E i / 2) +
        (resReward E a / 2) *
          (tripletDelta r a b c - resReward E b * partialInvSum E (a + 1) (b - 1)) +
        resReward E b * tripletTheta r a b +
        (∑ i ∈ Finset.Icc (b + 1) c, resReward E i) := by
  unfold candP3; rw [twoPlayerLP1Obj_of_coord (by omega) E (candP3Coord r E b c)]
  rw [sum_Icc_split _ (u := 1) (v := a) (w := r) (by omega) (by omega)]
  rw [sum_Icc_split _ (u := 1) (v := a - 1) (w := a) (by omega) (by omega)]
  have haa : Finset.Icc (a - 1 + 1) a = {a} := by
    have : a - 1 + 1 = a := by omega
    rw [this, Finset.Icc_self]
  rw [haa, Finset.sum_singleton]
  rw [sum_Icc_split _ (u := r + 1) (v := b) (w := n) (by omega) (by omega)]
  rw [sum_Icc_split _ (u := b + 1) (v := c) (w := n) (by omega) hcn]
  have hS1 : (∑ i ∈ Finset.Icc 1 (a - 1), candP3Coord r E b c i * (resReward E i / 2)) =
      ∑ i ∈ Finset.Icc 1 (a - 1), resReward E i / 2 :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; unfold candP3Coord; dsimp only; rw [ha]
      split_ifs <;> first | omega | ring
  have hSa : candP3Coord r E b c a * (resReward E a / 2) =
      (resReward E a / 2) *
        (tripletDelta r a b c - resReward E b * partialInvSum E (a + 1) (b - 1)) := by
    unfold candP3Coord; dsimp only; rw [ha]; split_ifs <;> first | omega | ring
  have hS2 : (∑ i ∈ Finset.Icc (a + 1) r, candP3Coord r E b c i * (resReward E i / 2)) =
      (((r : ℝ) - (a : ℝ)) / 2) * resReward E b := by
    rw [Finset.sum_congr rfl fun i hi ↦ show candP3Coord r E b c i * (resReward E i / 2) =
        (1 / 2 : ℝ) * resReward E b by
      rw [Finset.mem_Icc] at hi
      have hEi : resReward E i ≠ 0 := resReward_ne_zero hE (by omega) (by omega)
      unfold candP3Coord; dsimp only; rw [ha]; split_ifs <;> first | omega | field_simp [hEi]]
    rw [sum_Icc_const_sub (by omega)]; ring
  have hS3 : (∑ i ∈ Finset.Icc (r + 1) b, candP3Coord r E b c i * resReward E i) =
      ((b : ℝ) - (r : ℝ)) * resReward E b := by
    rw [Finset.sum_congr rfl fun i hi ↦ show candP3Coord r E b c i * resReward E i =
        resReward E b by
      rw [Finset.mem_Icc] at hi
      have hEi : resReward E i ≠ 0 := resReward_ne_zero hE (by omega) (by omega)
      unfold candP3Coord; dsimp only; rw [ha]; split_ifs <;> first | omega | field_simp [hEi]]
    exact sum_Icc_const_sub (by omega) _
  have hS4 : (∑ i ∈ Finset.Icc (b + 1) c, candP3Coord r E b c i * resReward E i) =
      ∑ i ∈ Finset.Icc (b + 1) c, resReward E i :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; unfold candP3Coord; dsimp only; rw [ha]
      split_ifs <;> first | omega | ring
  have hS5 : (∑ i ∈ Finset.Icc (c + 1) n, candP3Coord r E b c i * resReward E i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; unfold candP3Coord; dsimp only; rw [ha]
      split_ifs <;> first | omega | ring
  rw [hS1, hSa, hS2, hS3, hS4, hS5]; unfold tripletTheta; ring

/-- Closed-form evaluation of $z(\vec{p}^{3,b,c})$. -/
theorem twoPlayerLP1Obj_candP3 {n : ℕ} {r : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E)
    {b c : ℕ} (ha0 : 0 < tripletG r E b c) (har : tripletG r E b c < r)
    (hrb : r < b) (hbc : b ≤ c) (hcn : c ≤ n) :
    let a := tripletG r E b c
    twoPlayerLP1Obj r E (candP3 r E b c) =
      (∑ i ∈ Finset.Icc 1 (a - 1), resReward E i / 2) +
        (resReward E a / 2) *
          (tripletDelta r a b c - resReward E b * partialInvSum E (a + 1) (b - 1)) +
        resReward E b * tripletTheta r a b +
        (∑ i ∈ Finset.Icc (b + 1) c, resReward E i) :=
  twoPlayerLP1Obj_candP3_eq hE rfl ha0 har hrb hbc hcn


end Papers.arxiv_2402_05300

end
