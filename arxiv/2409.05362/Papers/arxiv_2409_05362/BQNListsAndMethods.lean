module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Imoto, Tetsuo Deguchi, "Exact Bethe
   quantum numbers of the massive XXZ chain in the two down-spin sector", arXiv:2409.05362 (v1),
   https://arxiv.org/abs/2409.05362. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05362.Defs
public import Papers.arxiv_2409_05362.XXXLimit
public import Mathlib.Data.Finset.Card

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Order.IntermediateValue

/-!
# Complete Bethe Quantum Number Lists, Worked Example, and Boundary Solution

Formalization of Section 9 (`sec:completeness`, Figs. 6–10) and the boundary complex solution of
Imoto and Deguchi (`arXiv:2409.05362v1`):
- **Section 9.2**: Exact `Finset (ℝ × ℝ)` BQN families for even $N \ge 4$, $\zeta > 0$, and
  $\binom{N}{2}$ completeness (`completeness_bqn_card`). Here `cutoffM` matches $K$ in Figs. 6–7
  while fixing the caption when $J_{\mathrm{crit}} \in ((N-1)/2, N/2)$, `complexBQNSet` and
  `realBQNSet` are summed separately as pairs like $((N-3)/2, (N-1)/2)$ lie in both, and
  `erratum_unstable_minus_rhs_pos` refutes the omitted minus sign in `eq:unstable_minus`.
- **Section 9.3**: Worked example $N = 8, \zeta = 3/5$: $J_{\mathrm{crit}} \in (3, 7/2)$,
  `cutoffM 8 (3/5) = 2`, explicit Finsets, and total count $5 + 23 = 28$.
- **Boundary complex solution**: Existence of $(\pi/2 + i y, \pi/2 - i y)$ with $y > \zeta/2$
  solving `SatisfiesMultBAE` for all $N \ge 3$ and $\zeta > 0$.
-/

public section

namespace Papers.arxiv_2409_05362

/-! ## Section 9.2: Half-Integer Lattice and Regime Cutoff -/

/-- Half-integer real value $m + 1/2$ indexed by $m \in \mathbb{Z}$. -/
noncomputable def halfInt (m : ℤ) : ℝ := (m : ℝ) + 1 / 2
/-- Evaluation of `halfInt`. -/
@[simp] lemma halfInt_apply (m : ℤ) : halfInt m = (m : ℝ) + 1 / 2 := by rfl
/-- `halfInt` is injective. -/
lemma halfInt_injective : Function.Injective halfInt := fun _ _ h ↦ by
  simp only [halfInt_apply] at h; exact Int.cast_injective (by linarith : (_ : ℝ) = _)
/-- Equality of half-integers iff equality of integer indices. -/
lemma halfInt_inj {m n : ℤ} : halfInt m = halfInt n ↔ m = n := halfInt_injective.eq_iff
/-- Strict order on half-integers matches strict order on integer indices. -/
lemma halfInt_lt_halfInt_iff {m n : ℤ} : halfInt m < halfInt n ↔ m < n := by
  simp only [halfInt_apply, add_lt_add_iff_right, Int.cast_lt]
/-- Negation of a half-integer shifts the index: $-(m + 1/2) = (-m - 1) + 1/2$. -/
lemma halfInt_neg (m : ℤ) : -halfInt m = halfInt (-m - 1) := by
  simp only [halfInt_apply, Int.cast_sub, Int.cast_neg, Int.cast_one]; ring
/-- Every `halfInt m` is a valid Bethe quantum number when $N$ is even. -/
lemma isValidBQN_halfInt {N : ℕ} (hN : Even N) (m : ℤ) : IsValidBQN N (halfInt m) :=
  (isValidBQN_even_iff hN (halfInt m)).mpr ⟨m, halfInt_apply m⟩

private lemma isValidBQN_neg_of_even {N : ℕ} (hN : Even N) {J : ℝ} (hJ : IsValidBQN N J) :
    IsValidBQN N (-J) := by
  rcases (isValidBQN_even_iff hN J).mp hJ with ⟨m, rfl⟩
  rw [show -((m : ℝ) + 1 / 2) = -halfInt m by rfl, halfInt_neg]; exact isValidBQN_halfInt hN _

private lemma isValidBQN_pair {N : ℕ} (hN : Even N) (a b : ℤ) :
    IsValidBQN N (halfInt a) ∧ IsValidBQN N (halfInt b) :=
  ⟨isValidBQN_halfInt hN a, isValidBQN_halfInt hN b⟩

private lemma isValidBQN_negPair {N : ℕ} (hN : Even N) (a b : ℤ) :
    IsValidBQN N (-halfInt a) ∧ IsValidBQN N (-halfInt b) :=
  ⟨isValidBQN_neg_of_even hN (isValidBQN_halfInt hN a),
    isValidBQN_neg_of_even hN (isValidBQN_halfInt hN b)⟩

/-- Extra two-string condition: the critical threshold exceeds $(N-1)/2$. -/
def IsExtraTwoString (N : ℕ) (ζ : ℝ) : Prop := ((N : ℝ) - 1) / 2 < critThreshold N ζ
/-- Definitional characterization of `IsExtraTwoString`. -/
@[simp] lemma isExtraTwoString_iff (N : ℕ) (ζ : ℝ) :
    IsExtraTwoString N ζ ↔ ((N : ℝ) - 1) / 2 < critThreshold N ζ := by rfl

/-- Discrete integer cutoff bounding the positive narrow complex pairs for even $N$. -/
noncomputable def cutoffM (N : ℕ) (ζ : ℝ) : ℤ :=
  @ite ℤ (IsStableRegime N ζ) (Classical.propDecidable _)
    ((N / 2 : ℤ) - 1) (⌈critThreshold N ζ - 1 / 2⌉ - 1)
/-- Definitional expansion of `cutoffM`. -/
lemma cutoffM_def (N : ℕ) (ζ : ℝ) : cutoffM N ζ =
    @ite ℤ (IsStableRegime N ζ) (Classical.propDecidable _)
      ((N / 2 : ℤ) - 1) (⌈critThreshold N ζ - 1 / 2⌉ - 1) := by rfl
/-- Value of `cutoffM` in the stable regime. -/
lemma cutoffM_of_stable {N : ℕ} {ζ : ℝ} (hs : IsStableRegime N ζ) :
    cutoffM N ζ = (N / 2 : ℤ) - 1 := by
  classical
  rw [cutoffM_def, ite_eq_left_iff.mpr fun h ↦ absurd hs h]
/-- Value of `cutoffM` in the unstable regime. -/
lemma cutoffM_of_unstable {N : ℕ} {ζ : ℝ} (hu : IsUnstableRegime N ζ) :
    cutoffM N ζ = ⌈critThreshold N ζ - 1 / 2⌉ - 1 := by
  classical
  rw [cutoffM_def, ite_eq_right_iff.mpr fun hs ↦ absurd hs ((not_isStableRegime_iff N ζ).mpr hu)]

private lemma even_ge_four_cases {N : ℕ} (hN : Even N) (hN4 : 4 ≤ N) :
    ∃ n : ℕ, 1 ≤ n ∧ (N = 4 * n ∨ N = 4 * n + 2) := by
  rcases hN with ⟨k, rfl⟩; rcases Nat.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · exact ⟨n, by omega, Or.inl (by omega)⟩
  · exact ⟨n, by omega, Or.inr (by omega)⟩

/-- Upper bound on `cutoffM` for even $N \ge 4$ and $\zeta > 0$. -/
lemma cutoffM_le_half_sub_one {N : ℕ} (hN : Even N) (hN4 : 4 ≤ N) {ζ : ℝ} (hζ : 0 < ζ) :
    cutoffM N ζ ≤ (N / 2 : ℤ) - 1 := by
  by_cases hs : IsStableRegime N ζ
  · rw [cutoffM_of_stable hs]
  · have hu := (not_isStableRegime_iff N ζ).mp hs; rw [cutoffM_of_unstable hu]
    have hc := (critThreshold_mem_Ioo (by omega : 3 ≤ N) hζ hu).2; rcases hN with ⟨k, rfl⟩
    have : ⌈critThreshold (k + k) ζ - 1 / 2⌉ ≤ (k : ℤ) := by
      rw [Int.ceil_le, show ((k : ℤ) : ℝ) = ((k + k : ℕ) : ℝ) / 2 by push_cast; ring]; linarith
    omega

/-- Lower bound on `cutoffM` ensuring valid narrow and collapsed index intervals. -/
lemma quarter_adj_sub_one_le_cutoffM {N : ℕ} (hN : Even N) (hN4 : 4 ≤ N) {ζ : ℝ}
    (hζ : 0 < ζ) : (N / 4 : ℤ) + (if 4 ∣ N then 0 else 1) - 1 ≤ cutoffM N ζ := by
  by_cases hs : IsStableRegime N ζ
  · rw [cutoffM_of_stable hs]; split_ifs <;> omega
  · have hu := (not_isStableRegime_iff N ζ).mp hs; rw [cutoffM_of_unstable hu]
    have hc := (critThreshold_mem_Ioo (by omega : 3 ≤ N) hζ hu).1
    have hle : (((N / 4 : ℤ) + (if 4 ∣ N then 0 else 1) - 1 : ℤ) : ℝ) ≤ (N : ℝ) / 4 - 1 / 2 := by
      rcases even_ge_four_cases hN hN4 with ⟨n, _, rfl | rfl⟩
      · have h4 : 4 ∣ 4 * n := ⟨n, rfl⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h4 h,
          show ((4 * n : ℕ) : ℤ) / 4 = (n : ℤ) by omega]; push_cast; linarith
      · have h4 : ¬ 4 ∣ 4 * n + 2 := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h4,
          show ((4 * n + 2 : ℕ) : ℤ) / 4 = (n : ℤ) by omega]; push_cast; linarith
    have := Int.lt_ceil.mpr (by linarith :
      (((N / 4 : ℤ) + (if 4 ∣ N then 0 else 1) - 1 : ℤ) : ℝ) < critThreshold N ζ - 1 / 2)
    omega

/-- In the unstable regime, `cutoffM` reaches $N/2 - 1$ iff `IsExtraTwoString` holds. -/
lemma cutoffM_eq_half_sub_one_iff {N : ℕ} (hN : Even N) (hN4 : 4 ≤ N) {ζ : ℝ} (hζ : 0 < ζ)
    (hu : IsUnstableRegime N ζ) : cutoffM N ζ = (N / 2 : ℤ) - 1 ↔ IsExtraTwoString N ζ := by
  have hle := cutoffM_le_half_sub_one hN hN4 hζ
  rw [cutoffM_of_unstable hu] at hle ⊢; rw [isExtraTwoString_iff]
  rcases hN with ⟨k, rfl⟩; rw [show ((k + k : ℕ) : ℤ) / 2 = (k : ℤ) by omega] at hle ⊢
  rw [show (((k + k : ℕ) : ℝ) - 1) / 2 = ((k - 1 : ℤ) : ℝ) + 1 / 2 by push_cast; ring]
  constructor <;> intro h
  · linarith [Int.lt_ceil.mp (by omega : (k - 1 : ℤ) < ⌈critThreshold (k + k) ζ - 1 / 2⌉)]
  · have : (k - 1 : ℤ) < ⌈critThreshold (k + k) ζ - 1 / 2⌉ := by rw [Int.lt_ceil]; linarith
    omega

/-- In the unstable regime, `halfInt (cutoffM N ζ)` lies strictly below `critThreshold N ζ`. -/
lemma halfInt_cutoffM_lt_critThreshold {N : ℕ} {ζ : ℝ} (hu : IsUnstableRegime N ζ) :
    halfInt (cutoffM N ζ) < critThreshold N ζ := by
  rw [cutoffM_of_unstable hu, halfInt_apply]
  have := Int.ceil_lt_add_one (critThreshold N ζ - 1 / 2); push_cast; linarith

/-- Refutation of the missing minus sign on the right-hand side of Section 9.2
(`eq:unstable_minus`): for all $N \ge 3$ and $\zeta > 0$ in `IsUnstableRegime N ζ`,
$0 < N/4 < \mathrm{critThreshold}\,N\,\zeta$, so $-N/4 < \mathrm{critThreshold}\,N\,\zeta$
and $-N/4 > J_1 > \mathrm{critThreshold}\,N\,\zeta$ is empty. -/
theorem erratum_unstable_minus_rhs_pos {N : ℕ} (hN : 3 ≤ N) {ζ : ℝ} (hζ : 0 < ζ)
    (hu : IsUnstableRegime N ζ) :
    0 < (N : ℝ) / 4 ∧ (N : ℝ) / 4 < critThreshold N ζ ∧
      -(N : ℝ) / 4 < critThreshold N ζ ∧
      ¬ ∃ J₁ : ℝ, -(N : ℝ) / 4 > J₁ ∧ J₁ > critThreshold N ζ := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hc := (critThreshold_mem_Ioo hN hζ hu).1
  exact ⟨by linarith, hc, by linarith, fun ⟨J₁, h1, h2⟩ ↦ by linarith⟩

/-! ## Section 9.2: Exact BQN Families and $\binom{N}{2}$ Completeness -/

private noncomputable def widePosEmb : ℤ ↪ ℝ × ℝ :=
  ⟨fun m ↦ (halfInt m, halfInt (m + 1)), fun _ _ h ↦ halfInt_injective (congrArg Prod.fst h)⟩
private def negSwapEmb : ℝ × ℝ ↪ ℝ × ℝ :=
  ⟨fun p ↦ (-p.2, -p.1),
    fun _ _ h ↦ Prod.ext (neg_inj.mp (congrArg Prod.snd h)) (neg_inj.mp (congrArg Prod.fst h))⟩
private noncomputable def diagEmb : ℤ ↪ ℝ × ℝ :=
  ⟨fun m ↦ (halfInt m, halfInt m), fun _ _ h ↦ halfInt_injective (congrArg Prod.fst h)⟩
private noncomputable def pairHalfEmb : ℤ × ℤ ↪ ℝ × ℝ :=
  ⟨fun p ↦ (halfInt p.1, halfInt p.2), fun _ _ h ↦
    Prod.ext (halfInt_injective (congrArg Prod.fst h)) (halfInt_injective (congrArg Prod.snd h))⟩
private noncomputable def infPosEmb (N : ℕ) : ℤ ↪ ℝ × ℝ :=
  ⟨fun m ↦ (halfInt m, ((N : ℝ) - 1) / 2), fun _ _ h ↦ halfInt_injective (congrArg Prod.fst h)⟩
private noncomputable def infNegEmb (N : ℕ) : ℤ ↪ ℝ × ℝ :=
  ⟨fun m ↦ (-(((N : ℝ) - 1) / 2), -halfInt m),
    fun _ _ h ↦ halfInt_injective (neg_inj.mp (congrArg Prod.snd h))⟩

/-- Positive wide complex pairs $(J_1, J_1 + 1)$ with $J_1 \in (N/4 - 1/2, (N-1)/2)$. -/
noncomputable def widePairsPos (N : ℕ) : Finset (ℝ × ℝ) :=
  (Finset.Ico (N / 4 : ℤ) ((N / 2 : ℤ) - 1)).map widePosEmb
/-- Negative wide complex pairs obtained by negating and swapping `widePairsPos`. -/
noncomputable def widePairsNeg (N : ℕ) : Finset (ℝ × ℝ) := (widePairsPos N).map negSwapEmb
/-- Positive singular complex pair for $4 \mid N$ and $4 \nmid N$. -/
noncomputable def singularPairPos (N : ℕ) : ℝ × ℝ :=
  if 4 ∣ N then (halfInt ((N / 4 : ℤ) - 1), halfInt (N / 4 : ℤ))
  else (halfInt (N / 4 : ℤ), halfInt (N / 4 : ℤ))
/-- Negative singular complex pair obtained by negating and swapping `singularPairPos`. -/
noncomputable def singularPairNeg (N : ℕ) : ℝ × ℝ :=
  (-(singularPairPos N).2, -(singularPairPos N).1)
/-- Positive narrow complex pairs $(J_1, J_1)$ bounded above by `cutoffM N ζ`. -/
noncomputable def narrowPairsPos (N : ℕ) (ζ : ℝ) : Finset (ℝ × ℝ) :=
  (Finset.Icc ((N / 4 : ℤ) + (if 4 ∣ N then 0 else 1)) (cutoffM N ζ)).map diagEmb
/-- Negative narrow complex pairs obtained by negating `narrowPairsPos`. -/
noncomputable def narrowPairsNeg (N : ℕ) (ζ : ℝ) : Finset (ℝ × ℝ) :=
  (narrowPairsPos N ζ).map negSwapEmb
/-- Standard real one-string pairs $(J_1, J_2)$ with $-(N-1)/2 < J_1 < J_2 < (N-1)/2$. -/
noncomputable def standardRealPairs (N : ℕ) : Finset (ℝ × ℝ) :=
  let s := Finset.Icc (-(N / 2 : ℤ) + 1) ((N / 2 : ℤ) - 2)
  ((s ×ˢ s).filter fun p ↦ p.1 < p.2).map pairHalfEmb
/-- Positive collapsed real diagonal pairs $(J_1, J_1)$ above `cutoffM` and below $(N-1)/2$. -/
noncomputable def collapsedRealPairsPos (N : ℕ) (ζ : ℝ) : Finset (ℝ × ℝ) :=
  (Finset.Ico (cutoffM N ζ + 1) ((N / 2 : ℤ) - 1)).map diagEmb
/-- Negative collapsed real diagonal pairs obtained by negating `collapsedRealPairsPos`. -/
noncomputable def collapsedRealPairsNeg (N : ℕ) (ζ : ℝ) : Finset (ℝ × ℝ) :=
  (collapsedRealPairsPos N ζ).map negSwapEmb
/-- Positive infinite real pairs $(m + 1/2, (N-1)/2)$ for $0 \le m \le N/2 - 2$. -/
noncomputable def infiniteRealPairsPos (N : ℕ) : Finset (ℝ × ℝ) :=
  (Finset.Icc (0 : ℤ) ((N / 2 : ℤ) - 2)).map (infPosEmb N)
/-- Negative infinite real pairs $(-(N-1)/2, -(m + 1/2))$ for $0 \le m \le N/2 - 2$. -/
noncomputable def infiniteRealPairsNeg (N : ℕ) : Finset (ℝ × ℝ) :=
  (Finset.Icc (0 : ℤ) ((N / 2 : ℤ) - 2)).map (infNegEmb N)
/-- Boundary diagonal real pairs $(\pm (N-1)/2, \pm (N-1)/2)$ when no extra two-string
emerges. -/
noncomputable def extraDiagRealPairs (N : ℕ) (ζ : ℝ) : Finset (ℝ × ℝ) :=
  if (N / 2 : ℤ) - 1 ≤ cutoffM N ζ then ∅
  else {(((N : ℝ) - 1) / 2, ((N : ℝ) - 1) / 2),
    (-(((N : ℝ) - 1) / 2), -(((N : ℝ) - 1) / 2))}
/-- Union of all complex BQN pairs, counting the two singular pairs as one physical state. -/
noncomputable def complexBQNSet (N : ℕ) (ζ : ℝ) : Finset (ℝ × ℝ) :=
  widePairsPos N ∪ widePairsNeg N ∪ {singularPairPos N} ∪
    narrowPairsPos N ζ ∪ narrowPairsNeg N ζ
/-- Union of all real BQN pairs (standard, collapsed, infinite, and boundary diagonal). -/
noncomputable def realBQNSet (N : ℕ) (ζ : ℝ) : Finset (ℝ × ℝ) :=
  standardRealPairs N ∪ collapsedRealPairsPos N ζ ∪ collapsedRealPairsNeg N ζ ∪
    infiniteRealPairsPos N ∪ infiniteRealPairsNeg N ∪ extraDiagRealPairs N ζ

private lemma half_sub_one_halfInt {N : ℕ} (hN : Even N) :
    ((N : ℝ) - 1) / 2 = halfInt ((N / 2 : ℤ) - 1) := by
  rcases hN with ⟨k, rfl⟩; rw [show ((k + k : ℕ) : ℤ) / 2 = (k : ℤ) by omega, halfInt_apply]
  push_cast; ring

/-- Every pair in `complexBQNSet` has valid Bethe quantum numbers for even $N$. -/
theorem isValidBQN_of_mem_complexBQNSet {N : ℕ} (hN : Even N) {ζ : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ complexBQNSet N ζ) : IsValidBQN N p.1 ∧ IsValidBQN N p.2 := by
  simp only [complexBQNSet, Finset.mem_union, Finset.mem_singleton] at hp
  rcases hp with (((hp | hp) | rfl) | hp) | hp
  · rcases Finset.mem_map.mp hp with ⟨m, _, rfl⟩; exact isValidBQN_pair hN m (m + 1)
  · rcases Finset.mem_map.mp hp with ⟨_, hq, rfl⟩; rcases Finset.mem_map.mp hq with ⟨m, _, rfl⟩
    exact isValidBQN_negPair hN (m + 1) m
  · rw [singularPairPos]; split_ifs <;> exact isValidBQN_pair hN _ _
  · rcases Finset.mem_map.mp hp with ⟨m, _, rfl⟩; exact isValidBQN_pair hN m m
  · rcases Finset.mem_map.mp hp with ⟨_, hq, rfl⟩; rcases Finset.mem_map.mp hq with ⟨m, _, rfl⟩
    exact isValidBQN_negPair hN m m

/-- The negative singular pair also has valid Bethe quantum numbers for even $N$. -/
theorem isValidBQN_singularPairNeg {N : ℕ} (hN : Even N) :
    IsValidBQN N (singularPairNeg N).1 ∧ IsValidBQN N (singularPairNeg N).2 := by
  rw [singularPairNeg, singularPairPos]; split_ifs <;> exact isValidBQN_negPair hN _ _

/-- Every pair in `realBQNSet` has valid Bethe quantum numbers for even $N$. -/
theorem isValidBQN_of_mem_realBQNSet {N : ℕ} (hN : Even N) {ζ : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ realBQNSet N ζ) : IsValidBQN N p.1 ∧ IsValidBQN N p.2 := by
  simp only [realBQNSet, Finset.mem_union] at hp
  rcases hp with ((((hp | hp) | hp) | hp) | hp) | hp
  · rcases Finset.mem_map.mp hp with ⟨⟨a, b⟩, _, rfl⟩; exact isValidBQN_pair hN a b
  · rcases Finset.mem_map.mp hp with ⟨m, _, rfl⟩; exact isValidBQN_pair hN m m
  · rcases Finset.mem_map.mp hp with ⟨_, hq, rfl⟩; rcases Finset.mem_map.mp hq with ⟨m, _, rfl⟩
    exact isValidBQN_negPair hN m m
  · rcases Finset.mem_map.mp hp with ⟨m, _, rfl⟩
    change IsValidBQN N (halfInt m) ∧ IsValidBQN N (((N : ℝ) - 1) / 2)
    rw [half_sub_one_halfInt hN]; exact isValidBQN_pair hN m _
  · rcases Finset.mem_map.mp hp with ⟨m, _, rfl⟩
    change IsValidBQN N (-(((N : ℝ) - 1) / 2)) ∧ IsValidBQN N (-halfInt m)
    rw [half_sub_one_halfInt hN]; exact isValidBQN_negPair hN _ m
  · rw [extraDiagRealPairs] at hp; split_ifs at hp
    · simp at hp
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rw [half_sub_one_halfInt hN] at hp
      rcases hp with rfl | rfl <;> [exact isValidBQN_pair hN _ _; exact isValidBQN_negPair hN _ _]

/-- Cardinality of `widePairsPos`. -/
theorem widePairsPos_card {N : ℕ} (hN : Even N) (hN4 : 4 ≤ N) :
    (widePairsPos N).card = if 4 ∣ N then N / 4 - 1 else N / 4 := by
  rw [widePairsPos, Finset.card_map, Int.card_Ico]
  rcases even_ge_four_cases hN hN4 with ⟨n, _, rfl | rfl⟩
  · have h4 : 4 ∣ 4 * n := ⟨n, rfl⟩; rw [ite_eq_left_iff.mpr fun h ↦ absurd h4 h]; omega
  · have h4 : ¬ 4 ∣ 4 * n + 2 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h4]; omega

/-- Cardinality of `widePairsNeg`. -/
theorem widePairsNeg_card {N : ℕ} (hN : Even N) (hN4 : 4 ≤ N) :
    (widePairsNeg N).card = if 4 ∣ N then N / 4 - 1 else N / 4 := by
  rw [widePairsNeg, Finset.card_map, widePairsPos_card hN hN4]

/-- Cardinality of `narrowPairsPos`. -/
theorem narrowPairsPos_card {N : ℕ} (hN : Even N) (hN4 : 4 ≤ N) {ζ : ℝ} (hζ : 0 < ζ) :
    ((narrowPairsPos N ζ).card : ℤ) =
      cutoffM N ζ + 1 - ((N / 4 : ℤ) + (if 4 ∣ N then 0 else 1)) := by
  rw [narrowPairsPos, Finset.card_map, Int.card_Icc]
  have := quarter_adj_sub_one_le_cutoffM hN hN4 hζ; omega

/-- Cardinality of `narrowPairsNeg`. -/
theorem narrowPairsNeg_card {N : ℕ} (hN : Even N) (hN4 : 4 ≤ N) {ζ : ℝ} (hζ : 0 < ζ) :
    ((narrowPairsNeg N ζ).card : ℤ) =
      cutoffM N ζ + 1 - ((N / 4 : ℤ) + (if 4 ∣ N then 0 else 1)) := by
  rw [narrowPairsNeg, Finset.card_map, narrowPairsPos_card hN hN4 hζ]

/-- Cardinality of `standardRealPairs` equals $\binom{N-2}{2}$. -/
theorem standardRealPairs_card {N : ℕ} (hN : Even N) (hN4 : 4 ≤ N) :
    (standardRealPairs N).card = (N - 2).choose 2 := by
  rw [standardRealPairs, Finset.card_map]
  set s := Finset.Icc (-(N / 2 : ℤ) + 1) ((N / 2 : ℤ) - 2)
  set P := (s ×ˢ s).filter fun p ↦ p.1 < p.2; set Q := (s ×ˢ s).filter fun p ↦ p.2 < p.1
  have hdisj : Disjoint P Q := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [P, Q, Finset.mem_filter] at h1 h2; omega
  have hunion : P ∪ Q = s.offDiag := by
    ext ⟨a, b⟩; simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_offDiag]
    refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact ⟨h.1, h.2, by omega⟩, fun ⟨h1, h2, h⟩ ↦ ?_⟩
    rcases lt_or_gt_of_ne h with h | h <;> [exact Or.inl ⟨⟨h1, h2⟩, h⟩; exact Or.inr ⟨⟨h1, h2⟩, h⟩]
  have hPQ : Q = P.map ⟨Prod.swap, Prod.swap_injective⟩ := by
    ext ⟨a, b⟩; simp only [P, Q, Finset.mem_map, Finset.mem_filter, Finset.mem_product,
      Function.Embedding.coeFn_mk, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    exact ⟨fun ⟨h, hlt⟩ ↦ ⟨b, a, ⟨⟨h.2, h.1⟩, hlt⟩, rfl, rfl⟩,
      fun ⟨_, _, ⟨h, hlt⟩, rfl, rfl⟩ ↦ ⟨⟨h.2, h.1⟩, hlt⟩⟩
  have hsum : 2 * P.card = s.card * s.card - s.card := by
    rw [← Finset.offDiag_card, ← hunion, Finset.card_union_of_disjoint hdisj, hPQ,
      Finset.card_map, two_mul]
  have hscard : s.card = N - 2 := by
    rcases hN with ⟨k, rfl⟩; dsimp [s]
    rw [show ((k : ℤ) + (k : ℤ)) / 2 = (k : ℤ) by omega, Int.card_Icc]; omega
  have hmul : (N - 2) * (N - 2) - (N - 2) = (N - 2) * (N - 2 - 1) := by
    zify [Nat.le_mul_self (N - 2), show 1 ≤ N - 2 by omega]; ring
  rw [hscard, hmul] at hsum; rw [Nat.choose_two_right, ← hsum]; omega

/-- Cardinality of `collapsedRealPairsPos`. -/
theorem collapsedRealPairsPos_card {N : ℕ} (hN : Even N) (hN4 : 4 ≤ N) {ζ : ℝ} (hζ : 0 < ζ) :
    ((collapsedRealPairsPos N ζ).card : ℤ) = (N / 2 : ℤ) - 1 - cutoffM N ζ -
      if (N / 2 : ℤ) - 1 ≤ cutoffM N ζ then 0 else 1 := by
  rw [collapsedRealPairsPos, Finset.card_map, Int.card_Ico]
  have := cutoffM_le_half_sub_one hN hN4 hζ; split_ifs <;> omega

/-- Cardinality of `collapsedRealPairsNeg`. -/
theorem collapsedRealPairsNeg_card {N : ℕ} (hN : Even N) (hN4 : 4 ≤ N) {ζ : ℝ} (hζ : 0 < ζ) :
    ((collapsedRealPairsNeg N ζ).card : ℤ) = (N / 2 : ℤ) - 1 - cutoffM N ζ -
      if (N / 2 : ℤ) - 1 ≤ cutoffM N ζ then 0 else 1 := by
  rw [collapsedRealPairsNeg, Finset.card_map, collapsedRealPairsPos_card hN hN4 hζ]

/-- Cardinality of `infiniteRealPairsPos`. -/
theorem infiniteRealPairsPos_card {N : ℕ} (hN : Even N) (hN4 : 4 ≤ N) :
    (infiniteRealPairsPos N).card = N / 2 - 1 := by
  rw [infiniteRealPairsPos, Finset.card_map, Int.card_Icc]; rcases hN with ⟨k, rfl⟩; omega

/-- Cardinality of `infiniteRealPairsNeg`. -/
theorem infiniteRealPairsNeg_card {N : ℕ} (hN : Even N) (hN4 : 4 ≤ N) :
    (infiniteRealPairsNeg N).card = N / 2 - 1 := by
  rw [infiniteRealPairsNeg, Finset.card_map, Int.card_Icc]; rcases hN with ⟨k, rfl⟩; omega

/-- Cardinality of `extraDiagRealPairs`. -/
theorem extraDiagRealPairs_card {N : ℕ} (hN4 : 4 ≤ N) (ζ : ℝ) :
    (extraDiagRealPairs N ζ).card = if (N / 2 : ℤ) - 1 ≤ cutoffM N ζ then 0 else 2 := by
  rw [extraDiagRealPairs]; split_ifs
  · exact Finset.card_empty
  · have : (0 : ℝ) < ((N : ℝ) - 1) / 2 := by
      have : (4 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN4; linarith
    exact Finset.card_pair fun heq ↦ by linarith [congrArg Prod.fst heq]

private lemma disjoint_of_prop {α : Type*} {A B : Finset α} {P Q : α → Prop}
    (hA : ∀ x ∈ A, P x) (hB : ∀ x ∈ B, Q x) (h : ∀ x, P x → Q x → False) : Disjoint A B :=
  Finset.disjoint_left.mpr fun x hx hy ↦ h x (hA x hx) (hB x hy)

private lemma halfInt_pos_of_nonneg {m : ℤ} (hm : 0 ≤ m) : 0 < halfInt m := by
  have : (0 : ℝ) ≤ m := by exact_mod_cast hm
  rw [halfInt_apply]; linarith

/-- The five component sets of `complexBQNSet` are pairwise disjoint and give its exact
cardinality. -/
theorem complexBQNSet_card {N : ℕ} (hN4 : 4 ≤ N) (ζ : ℝ) :
    (complexBQNSet N ζ).card =
      (widePairsPos N).card + (widePairsNeg N).card + 1 +
        (narrowPairsPos N ζ).card + (narrowPairsNeg N ζ).card := by
  have hwp : ∀ p ∈ widePairsPos N, 0 < p.1 ∧ p.1 < p.2 := fun p hp ↦ by
    rcases Finset.mem_map.mp hp with ⟨m, hm, rfl⟩; rw [Finset.mem_Ico] at hm
    exact ⟨halfInt_pos_of_nonneg (by omega), halfInt_lt_halfInt_iff.mpr (by omega)⟩
  have hwn : ∀ p ∈ widePairsNeg N, p.1 < p.2 ∧ p.2 < 0 := fun p hp ↦ by
    rcases Finset.mem_map.mp hp with ⟨q, hq, rfl⟩; rcases hwp q hq with ⟨_, _⟩
    exact ⟨by change -q.2 < -q.1; linarith, by change -q.1 < 0; linarith⟩
  have hnp : ∀ p ∈ narrowPairsPos N ζ, 0 < p.1 ∧ p.1 = p.2 := fun p hp ↦ by
    rcases Finset.mem_map.mp hp with ⟨m, hm, rfl⟩; rw [Finset.mem_Icc] at hm
    exact ⟨halfInt_pos_of_nonneg (by omega), rfl⟩
  have hnn : ∀ p ∈ narrowPairsNeg N ζ, p.1 = p.2 ∧ p.2 < 0 := fun p hp ↦ by
    rcases Finset.mem_map.mp hp with ⟨q, hq, rfl⟩; rcases hnp q hq with ⟨_, _⟩
    exact ⟨by change -q.2 = -q.1; linarith, by change -q.1 < 0; linarith⟩
  have hsp : 0 < (singularPairPos N).1 := by
    rw [singularPairPos]; split_ifs <;> exact halfInt_pos_of_nonneg (by omega)
  have hs1 : singularPairPos N ∉ widePairsPos N := by
    by_cases h4 : 4 ∣ N
    · intro hm; rcases Finset.mem_map.mp hm with ⟨m, hm, heq⟩; rw [Finset.mem_Ico] at hm
      rw [singularPairPos, ite_eq_left_iff.mpr fun h ↦ absurd h4 h] at heq
      exact absurd (halfInt_injective (congrArg Prod.fst heq)) (by omega)
    · intro hm; rw [singularPairPos, ite_eq_right_iff.mpr fun h ↦ absurd h h4] at hm
      linarith [(hwp _ hm).2]
  have hs3 : singularPairPos N ∉ narrowPairsPos N ζ := by
    by_cases h4 : 4 ∣ N
    · intro hm; rw [singularPairPos, ite_eq_left_iff.mpr fun h ↦ absurd h4 h] at hm
      linarith [(hnp _ hm).2,
        halfInt_lt_halfInt_iff.mpr (by omega : (N / 4 : ℤ) - 1 < (N / 4 : ℤ))]
    · intro hm; rcases Finset.mem_map.mp hm with ⟨m, hm, heq⟩
      rw [Finset.mem_Icc, ite_eq_right_iff.mpr fun h ↦ absurd h h4] at hm
      rw [singularPairPos, ite_eq_right_iff.mpr fun h ↦ absurd h h4] at heq
      exact absurd (halfInt_injective (congrArg Prod.fst heq)) (by omega)
  rw [complexBQNSet,
    Finset.card_union_of_disjoint (by
      simp only [Finset.disjoint_union_left, Finset.disjoint_singleton_left]
      exact ⟨⟨⟨disjoint_of_prop hwp hnn fun _ _ _ ↦ by linarith,
        disjoint_of_prop hwn hnn fun _ _ _ ↦ by linarith⟩,
        fun hm ↦ by linarith [hsp, (hnn _ hm).1, (hnn _ hm).2]⟩,
        disjoint_of_prop hnp hnn fun _ _ _ ↦ by linarith⟩),
    Finset.card_union_of_disjoint (by
      simp only [Finset.disjoint_union_left, Finset.disjoint_singleton_left]
      exact ⟨⟨disjoint_of_prop hwp hnp fun _ _ _ ↦ by linarith,
        disjoint_of_prop hwn hnp fun _ _ _ ↦ by linarith⟩, hs3⟩),
    Finset.card_union_of_disjoint (by
      simp only [Finset.disjoint_singleton_right, Finset.mem_union, not_or]
      exact ⟨hs1, fun hm ↦ by linarith [hsp, (hwn _ hm).1, (hwn _ hm).2]⟩),
    Finset.card_union_of_disjoint (disjoint_of_prop hwp hwn fun _ _ _ ↦ by linarith),
    Finset.card_singleton]

/-- The six component sets of `realBQNSet` are pairwise disjoint and give its exact
cardinality. -/
theorem realBQNSet_card {N : ℕ} (hN : Even N) (hN4 : 4 ≤ N) {ζ : ℝ} (hζ : 0 < ζ) :
    (realBQNSet N ζ).card =
      (standardRealPairs N).card + (collapsedRealPairsPos N ζ).card +
        (collapsedRealPairsNeg N ζ).card + (infiniteRealPairsPos N).card +
        (infiniteRealPairsNeg N).card + (extraDiagRealPairs N ζ).card := by
  set M : ℝ := ((N : ℝ) - 1) / 2
  have hbd : ∀ p ∈ standardRealPairs N, -M < p.1 ∧ p.1 < p.2 ∧ p.2 < M := fun p hp ↦ by
    rcases Finset.mem_map.mp hp with ⟨⟨a, b⟩, hab, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab
    change -M < halfInt a ∧ halfInt a < halfInt b ∧ halfInt b < M
    dsimp [M]; rw [half_sub_one_halfInt hN, halfInt_neg]
    simp only [halfInt_lt_halfInt_iff]; omega
  have hcp : ∀ p ∈ collapsedRealPairsPos N ζ, 0 < p.1 ∧ p.1 = p.2 ∧ p.2 < M := fun p hp ↦ by
    rcases Finset.mem_map.mp hp with ⟨m, hm, rfl⟩; rw [Finset.mem_Ico] at hm
    have hlow := quarter_adj_sub_one_le_cutoffM hN hN4 hζ
    change 0 < halfInt m ∧ halfInt m = halfInt m ∧ halfInt m < M
    dsimp [M]; rw [half_sub_one_halfInt hN, halfInt_lt_halfInt_iff]
    exact ⟨halfInt_pos_of_nonneg (by split_ifs at hlow <;> omega), rfl, hm.2⟩
  have hcn : ∀ p ∈ collapsedRealPairsNeg N ζ, -M < p.1 ∧ p.1 = p.2 ∧ p.2 < 0 := fun p hp ↦ by
    rcases Finset.mem_map.mp hp with ⟨q, hq, rfl⟩; rcases hcp q hq with ⟨_, _, _⟩
    exact ⟨by change -M < -q.2; linarith,
      by change -q.2 = -q.1; linarith, by change -q.1 < 0; linarith⟩
  have hip : ∀ p ∈ infiniteRealPairsPos N, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 = M := fun p hp ↦ by
    rcases Finset.mem_map.mp hp with ⟨m, hm, rfl⟩; rw [Finset.mem_Icc] at hm
    change 0 < halfInt m ∧ halfInt m < M ∧ M = M
    dsimp [M]; rw [half_sub_one_halfInt hN, halfInt_lt_halfInt_iff]
    exact ⟨halfInt_pos_of_nonneg hm.1, by omega, rfl⟩
  have hin : ∀ p ∈ infiniteRealPairsNeg N, p.1 = -M ∧ p.1 < p.2 ∧ p.2 < 0 := fun p hp ↦ by
    rcases Finset.mem_map.mp hp with ⟨m, hm, rfl⟩; rw [Finset.mem_Icc] at hm
    change -M = -M ∧ -M < -halfInt m ∧ -halfInt m < 0
    refine ⟨rfl, ?_, neg_lt_zero.mpr (halfInt_pos_of_nonneg hm.1)⟩
    dsimp [M]; rw [half_sub_one_halfInt hN, neg_lt_neg_iff, halfInt_lt_halfInt_iff]; omega
  have hext : ∀ p ∈ extraDiagRealPairs N ζ, p.1 = p.2 ∧ (p.1 = M ∨ p.1 = -M) := fun p hp ↦ by
    rw [extraDiagRealPairs] at hp; split_ifs at hp
    · simp at hp
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp [M]
  rw [realBQNSet,
    Finset.card_union_of_disjoint (by
      simp only [Finset.disjoint_union_left]
      exact ⟨⟨⟨⟨disjoint_of_prop hbd hext fun _ _ _ ↦ by linarith,
        disjoint_of_prop hcp hext fun _ _ h ↦ by rcases h.2 with h0 | h0 <;> linarith⟩,
        disjoint_of_prop hcn hext fun _ _ h ↦ by rcases h.2 with h0 | h0 <;> linarith⟩,
        disjoint_of_prop hip hext fun _ _ _ ↦ by linarith⟩,
        disjoint_of_prop hin hext fun _ _ _ ↦ by linarith⟩),
    Finset.card_union_of_disjoint (by
      simp only [Finset.disjoint_union_left]
      exact ⟨⟨⟨disjoint_of_prop hbd hin fun _ _ _ ↦ by linarith,
        disjoint_of_prop hcp hin fun _ _ _ ↦ by linarith⟩,
        disjoint_of_prop hcn hin fun _ _ _ ↦ by linarith⟩,
        disjoint_of_prop hip hin fun _ _ _ ↦ by linarith⟩),
    Finset.card_union_of_disjoint (by
      simp only [Finset.disjoint_union_left]
      exact ⟨⟨disjoint_of_prop hbd hip fun _ _ _ ↦ by linarith,
        disjoint_of_prop hcp hip fun _ _ _ ↦ by linarith⟩,
        disjoint_of_prop hcn hip fun _ _ _ ↦ by linarith⟩),
    Finset.card_union_of_disjoint (by
      simp only [Finset.disjoint_union_left]
      exact ⟨disjoint_of_prop hbd hcn fun _ _ _ ↦ by linarith,
        disjoint_of_prop hcp hcn fun _ _ _ ↦ by linarith⟩),
    Finset.card_union_of_disjoint (disjoint_of_prop hbd hcp fun _ _ _ ↦ by linarith)]

/-- For all even $N \ge 4$ and $\zeta > 0$, the total number of complex and real Bethe quantum
number pairs in the two down-spin sector equals $\binom{N}{2}$. -/
theorem completeness_bqn_card {N : ℕ} (hN : Even N) (hN4 : 4 ≤ N) {ζ : ℝ} (hζ : 0 < ζ) :
    (complexBQNSet N ζ).card + (realBQNSet N ζ).card = N.choose 2 := by
  rw [complexBQNSet_card hN4 ζ, realBQNSet_card hN hN4 hζ]
  have hchoose : (N - 2).choose 2 + (N - 2) + (N - 1) = N.choose 2 := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 2 := ⟨N - 2, by omega⟩
    have h1 : (m + 1).choose 2 = m.choose 2 + m := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    have h2 : (m + 2).choose 2 = (m + 1).choose 2 + (m + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    simp only [Nat.add_sub_cancel]; omega
  have hZ : (((widePairsPos N).card + (widePairsNeg N).card + 1 +
      (narrowPairsPos N ζ).card + (narrowPairsNeg N ζ).card +
      ((standardRealPairs N).card + (collapsedRealPairsPos N ζ).card +
        (collapsedRealPairsNeg N ζ).card + (infiniteRealPairsPos N).card +
        (infiniteRealPairsNeg N).card + (extraDiagRealPairs N ζ).card) : ℕ) : ℤ) =
      (((N - 2).choose 2 + (N - 2) + (N - 1) : ℕ) : ℤ) := by
    have hwp : ((widePairsPos N).card : ℤ) =
        if 4 ∣ N then (N / 4 : ℤ) - 1 else (N / 4 : ℤ) := by
      rw [widePairsPos_card hN hN4]; split_ifs <;> omega
    have hwn : ((widePairsNeg N).card : ℤ) =
        if 4 ∣ N then (N / 4 : ℤ) - 1 else (N / 4 : ℤ) := by
      rw [widePairsNeg_card hN hN4]; split_ifs <;> omega
    have hex : ((extraDiagRealPairs N ζ).card : ℤ) =
        if (N / 2 : ℤ) - 1 ≤ cutoffM N ζ then 0 else 2 := by
      rw [extraDiagRealPairs_card hN4 ζ]; split_ifs <;> norm_num
    push_cast
    rw [hwp, hwn, narrowPairsPos_card hN hN4 hζ, narrowPairsNeg_card hN hN4 hζ,
      standardRealPairs_card hN hN4, collapsedRealPairsPos_card hN hN4 hζ,
      collapsedRealPairsNeg_card hN hN4 hζ,
      show ((infiniteRealPairsPos N).card : ℤ) = (N / 2 : ℤ) - 1 by
        rw [infiniteRealPairsPos_card hN hN4]; omega,
      show ((infiniteRealPairsNeg N).card : ℤ) = (N / 2 : ℤ) - 1 by
        rw [infiniteRealPairsNeg_card hN hN4]; omega, hex]
    rcases even_ge_four_cases hN hN4 with ⟨n, _, rfl | rfl⟩
    · have h4 : 4 ∣ 4 * n := ⟨n, rfl⟩
      simp only [h4, ↓reduceIte, show ((4 * n : ℕ) : ℤ) / 4 = (n : ℤ) by omega,
        show ((4 * n : ℕ) : ℤ) / 2 = 2 * (n : ℤ) by omega]; split_ifs <;> omega
    · have h4 : ¬ 4 ∣ 4 * n + 2 := by omega
      simp only [h4, ↓reduceIte, show ((4 * n + 2 : ℕ) : ℤ) / 4 = (n : ℤ) by omega,
        show ((4 * n + 2 : ℕ) : ℤ) / 2 = 2 * (n : ℤ) + 1 by omega]; split_ifs <;> omega
  exact (Int.ofNat.inj hZ).trans hchoose

/-! ## Section 9.3: Proved Concrete Example ($N = 8, \zeta = 3/5$) -/

private lemma tanh_three_tenths_bounds :
    0 < Real.tanh (3 / 10 : ℝ) ∧ Real.tanh (3 / 10 : ℝ) < 3 / 10 := by
  have hexp_gt : 1 < Real.exp (3 / 5 : ℝ) := Real.one_lt_exp_iff.mpr (by norm_num)
  have hexp_le : Real.exp (3 / 5 : ℝ) ≤ 1828 / 1000 := by
    have hb :=
      Real.exp_bound' (x := (3 / 5 : ℝ)) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial] at hb; linarith
  have htanh : Real.tanh (3 / 10 : ℝ) =
      (Real.exp (3 / 5 : ℝ) - 1) / (Real.exp (3 / 5 : ℝ) + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    have hmul : Real.exp (3 / 10 : ℝ) ^ 2 = Real.exp (3 / 5 : ℝ) := by
      rw [sq, ← Real.exp_add]; norm_num
    field_simp [(Real.exp_pos _).ne', (by linarith : Real.exp (3 / 5 : ℝ) + 1 ≠ 0)]
    rw [hmul]; ring
  rw [htanh]
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩

/-- The parameters $N = 8, \zeta = 3/5$ lie in the unstable regime. -/
theorem isUnstableRegime_eight_three_fifths : IsUnstableRegime 8 (3 / 5) := by
  rw [isUnstableRegime_iff, show ((3 / 5 : ℝ) / 2) = 3 / 10 by norm_num]
  nlinarith [tanh_three_tenths_bounds.1, tanh_three_tenths_bounds.2]

private lemma tan_pos_of_Ioo {x : ℝ} (h1 : 0 < x) (h2 : x < Real.pi / 2) : 0 < Real.tan x := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi h1 (by linarith))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩)

private lemma tan_pi_div_eight_eq : Real.tan (Real.pi / 8) = Real.sqrt 2 - 1 := by
  have h2 : 1 = 2 * Real.tan (Real.pi / 8) / (1 - Real.tan (Real.pi / 8) ^ 2) := by
    have h := Real.tan_two_mul (x := Real.pi / 8)
    rwa [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.tan_pi_div_four] at h
  have hne : 1 - Real.tan (Real.pi / 8) ^ 2 ≠ 0 := fun h0 ↦ by
    rw [h0, div_zero] at h2; norm_num at h2
  have hsq : (Real.tan (Real.pi / 8) + 1) ^ 2 = 2 := by
    have := (eq_div_iff hne).mp h2; linarith [sq (Real.tan (Real.pi / 8) + 1)]
  have hpos := tan_pos_of_Ioo (x := Real.pi / 8) (by positivity) (by linarith [Real.pi_pos])
  linarith [Real.sqrt_sq (by linarith : 0 ≤ Real.tan (Real.pi / 8) + 1),
    show Real.sqrt ((Real.tan (Real.pi / 8) + 1) ^ 2) = Real.sqrt 2 by rw [hsq]]

private lemma tan_pi_div_sixteen_lt : Real.tan (Real.pi / 16) < 1 / 5 := by
  have hlt1 : Real.tan (Real.pi / 16) < 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
  have h2 : Real.sqrt 2 - 1 =
      2 * Real.tan (Real.pi / 16) / (1 - Real.tan (Real.pi / 16) ^ 2) := by
    have h := Real.tan_two_mul (x := Real.pi / 16)
    rwa [show 2 * (Real.pi / 16) = Real.pi / 8 by ring, tan_pi_div_eight_eq] at h
  by_contra hge; push Not at hge
  have hden_pos : 0 < 1 - Real.tan (Real.pi / 16) ^ 2 := by nlinarith
  have hmul := (eq_div_iff hden_pos.ne').mp h2
  have : 1 < Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hsqrt_ge : 17 / 12 ≤ Real.sqrt 2 := by nlinarith
  have hsq : (17 / 12 : ℝ) ^ 2 ≤ 2 :=
    (pow_le_pow_left₀ (by norm_num) hsqrt_ge 2).trans_eq (Real.sq_sqrt (by norm_num))
  norm_num at hsq

/-- For $N = 8, \zeta = 3/5$, the critical threshold lies strictly between $3$ and $7/2$. -/
theorem critThreshold_eight_three_fifths_mem_Ioo :
    critThreshold 8 (3 / 5) ∈ Set.Ioo (3 : ℝ) (7 / 2) := by
  rw [critThreshold_def]; set t := Real.tanh ((3 / 5 : ℝ) / 2)
  have ht1 : 0 < t := by
    dsimp [t]; rw [show (3 / 5 : ℝ) / 2 = 3 / 10 by norm_num]; exact tanh_three_tenths_bounds.1
  have ht2 : t < 3 / 10 := by
    dsimp [t]; rw [show (3 / 5 : ℝ) / 2 = 3 / 10 by norm_num]; exact tanh_three_tenths_bounds.2
  have hden : 0 < 1 - ((8 : ℝ) - 1) * t ^ 2 := by nlinarith
  set rad := ((8 : ℝ) - (1 + t ^ 2)) / (1 - ((8 : ℝ) - 1) * t ^ 2)
  have hrad : 0 < rad := div_pos (by nlinarith) hden
  have hr_gt : Real.sqrt 7 < Real.sqrt rad := Real.sqrt_lt_sqrt (by norm_num)
    ((lt_div_iff₀ hden).mpr (by nlinarith [sq_pos_of_pos ht1]))
  have hrad25 : rad < 25 := by dsimp [rad]; exact (div_lt_iff₀ hden).mpr (by nlinarith)
  have hr_lt : Real.sqrt rad < 5 := by
    have hlt := Real.sqrt_lt_sqrt hrad.le hrad25
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hlt; exact hlt
  have htan3 : Real.tan (3 * Real.pi / 8) < Real.sqrt 7 := by
    have hprod : (Real.sqrt 2 + 1) * (Real.sqrt 2 - 1) = 1 := by
      rw [show (Real.sqrt 2 + 1) * (Real.sqrt 2 - 1) = Real.sqrt 2 ^ 2 - 1 by ring,
        Real.sq_sqrt (by norm_num)]; norm_num
    rw [show 3 * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 by ring, Real.tan_pi_div_two_sub,
      tan_pi_div_eight_eq, inv_eq_of_mul_eq_one_left hprod]
    have hlt2 : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt_sqrt zero_le_two
      (by norm_num : (2 : ℝ) < (3 / 2) ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
    have hlt7 : (5 / 2 : ℝ) < Real.sqrt 7 :=
      (Real.sqrt_sq (by norm_num)).symm.trans_lt (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    linarith
  have htan7 : 5 < Real.tan (7 * Real.pi / 16) := by
    rw [show 7 * Real.pi / 16 = Real.pi / 2 - Real.pi / 16 by ring, Real.tan_pi_div_two_sub]
    exact (lt_inv_comm₀ (by norm_num)
      (tan_pos_of_Ioo (x := Real.pi / 16) (by positivity) (by linarith [Real.pi_pos]))).mpr
      (by linarith [tan_pi_div_sixteen_lt])
  have harc_gt : 3 * Real.pi / 8 < Real.arctan (Real.sqrt rad) := by
    rw [← Real.arctan_tan (x := 3 * Real.pi / 8)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    exact Real.arctan_strictMono (lt_trans htan3 hr_gt)
  have harc_lt : Real.arctan (Real.sqrt rad) < 7 * Real.pi / 16 := by
    rw [← Real.arctan_tan (x := 7 * Real.pi / 16)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    exact Real.arctan_strictMono (lt_trans hr_lt htan7)
  have hpi := Real.pi_pos
  exact ⟨(show (3 : ℝ) = 8 / Real.pi * (3 * Real.pi / 8) by field_simp [hpi.ne']).trans_lt
      (mul_lt_mul_of_pos_left harc_gt (div_pos (by norm_num) hpi)),
    (mul_lt_mul_of_pos_left harc_lt (div_pos (by norm_num) hpi)).trans_eq
      (by field_simp [hpi.ne']; ring)⟩

/-- For $N = 8, \zeta = 3/5$, the discrete cutoff `cutoffM` equals $2$. -/
theorem cutoffM_eight_three_fifths : cutoffM 8 (3 / 5) = 2 := by
  rw [cutoffM_of_unstable isUnstableRegime_eight_three_fifths]
  have hm := critThreshold_eight_three_fifths_mem_Ioo
  have hc : ⌈critThreshold 8 (3 / 5) - 1 / 2⌉ = 3 := by
    rw [Int.ceil_eq_iff]; push_cast; exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  rw [hc]; norm_num

/-- Explicit positive wide pair for $N = 8$. -/
theorem widePairsPos_eight_eq : widePairsPos 8 = {(5 / 2, 7 / 2)} := by
  rw [widePairsPos, show Finset.Ico (((8 : ℕ) : ℤ) / 4) (((8 : ℕ) : ℤ) / 2 - 1) = {2} by decide,
    Finset.map_singleton]
  simp only [widePosEmb, Function.Embedding.coeFn_mk, halfInt_apply]; norm_num

/-- Explicit negative wide pair for $N = 8$. -/
theorem widePairsNeg_eight_eq : widePairsNeg 8 = {(-7 / 2, -5 / 2)} := by
  rw [widePairsNeg, widePairsPos_eight_eq, Finset.map_singleton, Finset.singleton_inj]
  change (-(7 / 2 : ℝ), -(5 / 2 : ℝ)) = (-7 / 2, -5 / 2); norm_num

/-- Explicit positive singular pair for $N = 8$. -/
theorem singularPairPos_eight_eq : singularPairPos 8 = (3 / 2, 5 / 2) := by
  rw [singularPairPos]; split_ifs with h
  · simp only [halfInt_apply]; norm_num
  · exact absurd (by decide : 4 ∣ 8) h

/-- Explicit negative singular pair for $N = 8$. -/
theorem singularPairNeg_eight_eq : singularPairNeg 8 = (-5 / 2, -3 / 2) := by
  rw [singularPairNeg, singularPairPos_eight_eq]; norm_num

/-- Explicit positive narrow pair for $N = 8, \zeta = 3/5$. -/
theorem narrowPairsPos_eight_three_fifths_eq : narrowPairsPos 8 (3 / 5) = {(5 / 2, 5 / 2)} := by
  rw [narrowPairsPos, cutoffM_eight_three_fifths,
    show Finset.Icc ((((8 : ℕ) : ℤ) / 4) + (if 4 ∣ 8 then 0 else 1)) 2 = {2} by decide,
    Finset.map_singleton]
  simp only [diagEmb, Function.Embedding.coeFn_mk, halfInt_apply]; norm_num

/-- Explicit negative narrow pair for $N = 8, \zeta = 3/5$. -/
theorem narrowPairsNeg_eight_three_fifths_eq : narrowPairsNeg 8 (3 / 5) = {(-5 / 2, -5 / 2)} := by
  rw [narrowPairsNeg, narrowPairsPos_eight_three_fifths_eq, Finset.map_singleton,
    Finset.singleton_inj]
  change (-(5 / 2 : ℝ), -(5 / 2 : ℝ)) = (-5 / 2, -5 / 2); norm_num

/-- Explicit collapsed real diagonal set for $N = 8, \zeta = 3/5$ is empty. -/
theorem collapsedRealPairsPos_eight_three_fifths_eq :
    collapsedRealPairsPos 8 (3 / 5) = ∅ := by
  rw [collapsedRealPairsPos, cutoffM_eight_three_fifths,
    show Finset.Ico (2 + 1 : ℤ) (((8 : ℕ) : ℤ) / 2 - 1) = ∅ by decide, Finset.map_empty]

/-- Explicit negative collapsed real diagonal set for $N = 8, \zeta = 3/5$ is empty. -/
theorem collapsedRealPairsNeg_eight_three_fifths_eq :
    collapsedRealPairsNeg 8 (3 / 5) = ∅ := by
  rw [collapsedRealPairsNeg, collapsedRealPairsPos_eight_three_fifths_eq, Finset.map_empty]

/-- Explicit positive infinite real pairs for $N = 8$. -/
theorem infiniteRealPairsPos_eight_eq :
    infiniteRealPairsPos 8 = {(1 / 2, 7 / 2), (3 / 2, 7 / 2), (5 / 2, 7 / 2)} := by
  rw [infiniteRealPairsPos, show Finset.Icc (0 : ℤ) (((8 : ℕ) : ℤ) / 2 - 2) = {0, 1, 2} by decide]
  ext p
  simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, infPosEmb,
    Function.Embedding.coeFn_mk, halfInt_apply, exists_eq_or_imp, exists_eq_left]
  norm_num; tauto

/-- Explicit negative infinite real pairs for $N = 8$. -/
theorem infiniteRealPairsNeg_eight_eq :
    infiniteRealPairsNeg 8 = {(-7 / 2, -1 / 2), (-7 / 2, -3 / 2), (-7 / 2, -5 / 2)} := by
  rw [infiniteRealPairsNeg, show Finset.Icc (0 : ℤ) (((8 : ℕ) : ℤ) / 2 - 2) = {0, 1, 2} by decide]
  ext p
  simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, infNegEmb,
    Function.Embedding.coeFn_mk, halfInt_apply, exists_eq_or_imp, exists_eq_left]
  norm_num; tauto

/-- Explicit boundary diagonal real pairs for $N = 8, \zeta = 3/5$. -/
theorem extraDiagRealPairs_eight_three_fifths_eq :
    extraDiagRealPairs 8 (3 / 5) = {(7 / 2, 7 / 2), (-7 / 2, -7 / 2)} := by
  rw [extraDiagRealPairs, cutoffM_eight_three_fifths]; split_ifs <;> [omega; norm_num]

/-- Exact BQN counts for $N = 8, \zeta = 3/5$: $5$ complex, $23$ real, total $28$. -/
theorem completeness_eight_three_fifths :
    (complexBQNSet 8 (3 / 5)).card = 5 ∧ (realBQNSet 8 (3 / 5)).card = 23 ∧
      (complexBQNSet 8 (3 / 5)).card + (realBQNSet 8 (3 / 5)).card = 28 := by
  have hE : Even 8 := ⟨4, rfl⟩
  have hc : (complexBQNSet 8 (3 / 5)).card = 5 := by
    rw [complexBQNSet_card (by omega) (3 / 5), widePairsPos_card hE (by omega),
      widePairsNeg_card hE (by omega),
      show (narrowPairsPos 8 (3 / 5)).card = 1 by
        rw [narrowPairsPos_eight_three_fifths_eq, Finset.card_singleton],
      show (narrowPairsNeg 8 (3 / 5)).card = 1 by
        rw [narrowPairsNeg, Finset.card_map, narrowPairsPos_eight_three_fifths_eq,
          Finset.card_singleton]]
    norm_num
  have htot := completeness_bqn_card hE (by omega) (by norm_num : (0 : ℝ) < 3 / 5)
  rw [hc, show Nat.choose 8 2 = 28 by decide] at htot; exact ⟨hc, by omega, by omega⟩

/-- Concrete unstable-regime instance ($N = 8, \zeta = 3/5$) of `erratum_unstable_minus_rhs_pos`:
$-8/4 < 3 < J_{\mathrm{crit}}(8, 3/5)$, refuting the sign-less lower bound in
`eq:unstable_minus`. -/
theorem erratum_unstable_minus_eight_three_fifths :
    -(8 : ℝ) / 4 < critThreshold 8 (3 / 5) ∧
      ¬ ∃ J₁ : ℝ, -(8 : ℝ) / 4 > J₁ ∧ J₁ > critThreshold 8 (3 / 5) :=
  let h := erratum_unstable_minus_rhs_pos (by omega : 3 ≤ 8) (by norm_num)
    isUnstableRegime_eight_three_fifths
  ⟨by simpa using h.2.2.1, by simpa using h.2.2.2⟩

/-! ## Boundary Complex Solution $(\pi/2 + i y, \pi/2 - i y)$ -/

/-- For every $N \ge 3$ and $\zeta > 0$, there exists $y > \zeta/2$ such that the boundary
complex rapidity pair $(\pi/2 + i y, \pi/2 - i y)$ solves `SatisfiesMultBAE`. -/
theorem exists_boundaryComplexSol {N : ℕ} (hN : 3 ≤ N) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ y > ζ / 2, SatisfiesMultBAE N ζ
      (((Real.pi / 2 : ℝ) : ℂ) + Complex.I * (y : ℂ))
      (((Real.pi / 2 : ℝ) : ℂ) - Complex.I * (y : ℂ)) := by
  let g : ℝ → ℝ := fun y ↦
    Real.cosh (y + ζ / 2) ^ N * Real.sinh (2 * y - ζ) -
      Real.cosh (y - ζ / 2) ^ N * Real.sinh (2 * y + ζ)
  have hsinh_pos : ∀ u : ℝ, 0 < u → 0 < Real.sinh u := fun u hu ↦ by
    rw [Real.sinh_eq]
    linarith [Real.one_lt_exp_iff.mpr hu, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)]
  have hg_lo : g (ζ / 2) < 0 := by
    dsimp [g]; rw [show 2 * (ζ / 2) - ζ = 0 by ring, show ζ / 2 - ζ / 2 = 0 by ring,
      show 2 * (ζ / 2) + ζ = 2 * ζ by ring, Real.sinh_zero, Real.cosh_zero, mul_zero,
      one_pow, one_mul, zero_sub]; exact neg_lt_zero.mpr (hsinh_pos (2 * ζ) (by linarith))
  set M := max (2 : ℝ) (((N : ℝ) + 2) / ζ)
  have hM2 : 2 ≤ M := le_max_left _ _; have hMζ : ((N : ℝ) + 2) / ζ ≤ M := le_max_right _ _
  set b := ζ / 2 + Real.log M
  have hb_gt : ζ / 2 < b := by dsimp [b]; linarith [Real.log_pos (by linarith : 1 < M)]
  have hg_hi : 0 < g b := by
    set a := Real.exp ζ; set u := (M ^ 2)⁻¹
    have hM_exp : Real.exp (b - ζ / 2) = M := by
      dsimp [b]; rw [add_sub_cancel_left, Real.exp_log (by linarith)]
    have hM2_exp : Real.exp (2 * b - ζ) = M ^ 2 := by
      rw [show 2 * b - ζ = (2 : ℕ) * (b - ζ / 2) by ring, Real.exp_nat_mul, hM_exp]
    have ha_pos : 0 < a := Real.exp_pos _; have hu_pos : 0 < u := inv_pos.mpr (by positivity)
    have hu_le : u ≤ 1 / 4 := by rw [inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith
    have hu_sq : u ^ 2 ≤ 1 / 16 := by nlinarith
    have h1u_pos : 0 < 1 - u ^ 2 := by linarith
    have hpow_le : (1 + u) ^ N ≤ Real.exp ((N : ℝ) * u) :=
      (pow_le_pow_left₀ (b := Real.exp u) (by linarith)
        (by linarith [Real.add_one_le_exp u]) N).trans_eq (by rw [← Real.exp_nat_mul])
    have hinv1 : (1 - u ^ 2)⁻¹ ≤ 1 + 2 * u ^ 2 :=
      (inv_le_iff_one_le_mul₀ h1u_pos).mpr (by nlinarith)
    have hinv_le : (1 - u ^ 2)⁻¹ ≤ Real.exp (2 * u ^ 2) :=
      hinv1.trans (by linarith [Real.add_one_le_exp (2 * u ^ 2)])
    have hexp_lt : Real.exp ((N : ℝ) * u + 2 * u ^ 2) < a ^ (N - 2) := by
      dsimp [a]; rw [← Real.exp_nat_mul]; apply Real.exp_lt_exp.mpr
      have hM_mul : (N : ℝ) + 2 ≤ M * ζ := (div_le_iff₀ hζ).mp hMζ
      have hu_ζ : ((N : ℝ) + 2) * u ≤ ζ / 2 := by
        dsimp [u]; rw [mul_inv_le_iff₀ (by positivity)]; nlinarith
      have hN3 : (3 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
      rw [Nat.cast_sub (by omega : 2 ≤ N)]; push_cast; nlinarith
    have hratio : (1 + u) ^ N / (1 - u ^ 2) < a ^ (N - 2) :=
      ((div_eq_mul_inv _ _).trans_le ((mul_le_mul hpow_le hinv_le (inv_nonneg.mpr h1u_pos.le)
        (Real.exp_pos _).le).trans_eq (Real.exp_add _ _).symm)).trans_lt hexp_lt
    have hc1 : M * a / 2 < Real.cosh (b + ζ / 2) := by
      rw [Real.cosh_eq, show b + ζ / 2 = (b - ζ / 2) + ζ by ring, Real.exp_add, hM_exp]
      dsimp [a]; linarith [Real.exp_pos (-((b - ζ / 2) + ζ))]
    have hc2 : Real.cosh (b - ζ / 2) = M / 2 * (1 + u) := by
      rw [Real.cosh_eq, Real.exp_neg, hM_exp,
        show M⁻¹ = M * u by dsimp [u]; field_simp [show M ≠ 0 by linarith]]; ring
    have hs1 : Real.sinh (2 * b + ζ) < (M * a) ^ 2 / 2 := by
      rw [Real.sinh_eq, show 2 * b + ζ = (2 * b - ζ) + 2 * ζ by ring, Real.exp_add, hM2_exp,
        show Real.exp (2 * ζ) = a ^ 2 by dsimp [a]; rw [← Real.exp_nat_mul]; push_cast; ring_nf]
      linarith [Real.exp_pos (-((2 * b - ζ) + 2 * ζ))]
    have hs2 : Real.sinh (2 * b - ζ) = M ^ 2 / 2 * (1 - u ^ 2) := by
      rw [Real.sinh_eq, Real.exp_neg, hM2_exp,
        show (M ^ 2)⁻¹ = M ^ 2 * u ^ 2 by dsimp [u]; field_simp [show M ≠ 0 by linarith]]; ring
    have hc1N : (M * a / 2) ^ N < Real.cosh (b + ζ / 2) ^ N :=
      pow_lt_pow_left₀ hc1 (by positivity) (by omega)
    have hmain : (M / 2 * (1 + u)) ^ N * ((M * a) ^ 2 / 2) <
        (M * a / 2) ^ N * (M ^ 2 / 2 * (1 - u ^ 2)) := by
      rw [show (M / 2 * (1 + u)) ^ N * ((M * a) ^ 2 / 2) =
          (M / 2) ^ N * (M ^ 2 / 2) * (a ^ 2 * (1 + u) ^ N) by rw [mul_pow]; ring,
        show (M * a / 2) ^ N * (M ^ 2 / 2 * (1 - u ^ 2)) =
          (M / 2) ^ N * (M ^ 2 / 2) * (a ^ N * (1 - u ^ 2)) by
          rw [show M * a / 2 = M / 2 * a by ring, mul_pow]; ring]
      refine mul_lt_mul_of_pos_left ?_ (by positivity)
      rw [show a ^ N = a ^ 2 * a ^ (N - 2) by rw [← pow_add, show 2 + (N - 2) = N by omega],
        mul_assoc]
      exact mul_lt_mul_of_pos_left ((div_lt_iff₀ h1u_pos).mp hratio) (pow_pos ha_pos 2)
    dsimp [g]; rw [hc2, hs2]
    nlinarith [pow_pos (show 0 < M / 2 * (1 + u) by positivity) N,
      show 0 < M ^ 2 / 2 * (1 - u ^ 2) by positivity]
  rcases intermediate_value_Icc hb_gt.le (by fun_prop : Continuous g).continuousOn
      ⟨hg_lo.le, hg_hi.le⟩ with ⟨y, hy_mem, hy0⟩
  have hy_gt : ζ / 2 < y := lt_of_le_of_ne hy_mem.1 (fun h ↦ by rw [← h] at hy0; linarith)
  refine ⟨y, hy_gt, ?_⟩
  have hchy : Real.cosh (y - ζ / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hshy : Real.sinh (2 * y - ζ) ≠ 0 := (hsinh_pos (2 * y - ζ) (by linarith)).ne'
  have hreal_eq : (Real.cosh (y + ζ / 2) / Real.cosh (y - ζ / 2)) ^ N =
      Real.sinh (2 * y + ζ) / Real.sinh (2 * y - ζ) := by
    set c1 := Real.cosh (y + ζ / 2); set c2 := Real.cosh (y - ζ / 2)
    set s1 := Real.sinh (2 * y + ζ); set s2 := Real.sinh (2 * y - ζ)
    have h0 : c1 ^ N * s2 - c2 ^ N * s1 = 0 := hy0
    rw [div_pow]; field_simp [pow_ne_zero N hchy, hshy]; linarith
  have hsin_add : ∀ r : ℝ, Complex.sin (((Real.pi / 2 : ℝ) : ℂ) + Complex.I * (r : ℂ)) =
      (Real.cosh r : ℂ) := fun r ↦ by
    rw [add_comm, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.sin_add_pi_div_two,
      mul_comm, Complex.cos_mul_I, Complex.ofReal_cosh]
  have hsin_sub : ∀ r : ℝ, Complex.sin (((Real.pi / 2 : ℝ) : ℂ) - Complex.I * (r : ℂ)) =
      (Real.cosh r : ℂ) := fun r ↦ by
    rw [sub_eq_add_neg, add_comm, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.sin_add_pi_div_two, Complex.cos_neg, mul_comm, Complex.cos_mul_I,
      Complex.ofReal_cosh]
  rw [satisfiesMultBAE_iff]; refine ⟨?_, ?_⟩
  · rw [show ((Real.pi / 2 : ℝ) : ℂ) + Complex.I * (y : ℂ) + Complex.I * (ζ / 2 : ℂ) =
        ((Real.pi / 2 : ℝ) : ℂ) + Complex.I * ((y + ζ / 2 : ℝ) : ℂ) by push_cast; ring,
      show ((Real.pi / 2 : ℝ) : ℂ) + Complex.I * (y : ℂ) - Complex.I * (ζ / 2 : ℂ) =
        ((Real.pi / 2 : ℝ) : ℂ) + Complex.I * ((y - ζ / 2 : ℝ) : ℂ) by push_cast; ring,
      show (((Real.pi / 2 : ℝ) : ℂ) + Complex.I * (y : ℂ)) -
        (((Real.pi / 2 : ℝ) : ℂ) - Complex.I * (y : ℂ)) + Complex.I * (ζ : ℂ) =
        ((2 * y + ζ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show (((Real.pi / 2 : ℝ) : ℂ) + Complex.I * (y : ℂ)) -
        (((Real.pi / 2 : ℝ) : ℂ) - Complex.I * (y : ℂ)) - Complex.I * (ζ : ℂ) =
        ((2 * y - ζ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      hsin_add, hsin_add, Complex.sin_mul_I, Complex.sin_mul_I, ← Complex.ofReal_sinh,
      ← Complex.ofReal_sinh, mul_div_mul_right _ _ Complex.I_ne_zero]
    exact_mod_cast hreal_eq
  · rw [show ((Real.pi / 2 : ℝ) : ℂ) - Complex.I * (y : ℂ) + Complex.I * (ζ / 2 : ℂ) =
        ((Real.pi / 2 : ℝ) : ℂ) - Complex.I * ((y - ζ / 2 : ℝ) : ℂ) by push_cast; ring,
      show ((Real.pi / 2 : ℝ) : ℂ) - Complex.I * (y : ℂ) - Complex.I * (ζ / 2 : ℂ) =
        ((Real.pi / 2 : ℝ) : ℂ) - Complex.I * ((y + ζ / 2 : ℝ) : ℂ) by push_cast; ring,
      show (((Real.pi / 2 : ℝ) : ℂ) - Complex.I * (y : ℂ)) -
        (((Real.pi / 2 : ℝ) : ℂ) + Complex.I * (y : ℂ)) + Complex.I * (ζ : ℂ) =
        -((2 * y - ζ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show (((Real.pi / 2 : ℝ) : ℂ) - Complex.I * (y : ℂ)) -
        (((Real.pi / 2 : ℝ) : ℂ) + Complex.I * (y : ℂ)) - Complex.I * (ζ : ℂ) =
        -((2 * y + ζ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      hsin_sub, hsin_sub, neg_mul, neg_mul, Complex.sin_neg, Complex.sin_neg, neg_div_neg_eq,
      Complex.sin_mul_I, Complex.sin_mul_I, ← Complex.ofReal_sinh, ← Complex.ofReal_sinh,
      mul_div_mul_right _ _ Complex.I_ne_zero,
      show (Real.cosh (y - ζ / 2) / Real.cosh (y + ζ / 2) : ℂ) ^ N =
        ((((Real.cosh (y + ζ / 2) / Real.cosh (y - ζ / 2)) ^ N)⁻¹ : ℝ) : ℂ) by
        push_cast; rw [← inv_pow, inv_div],
      hreal_eq, inv_div, Complex.ofReal_div]

/-- Complete odd-$N$ infinite-solution decomposition (`arxiv_ver1.tex:1548, 1733-1740`): for every
odd $N \ge 3$, the $N = (N - 1)/2 + (N - 1)/2 + 1$ diverging solutions as $\zeta \to 0^+$ consist
of $(N - 1)/2$ positive real diverging solutions (`1 ≤ J₂ ≤ (N - 1)/2`), $(N - 1)/2$ negative real
diverging solutions (`-(N - 1)/2 ≤ J₂ ≤ -1`), and $1$ boundary complex diverging pair
$(\pi/2 + i y, \pi/2 - i y)$ with `reducedRapidity ζ (π/2) → +∞` (replacing the nonexistent
$(\pm(N - 1)/2, 0)$ pair refuted in `erratum_odd_top_zero_no_sol`). -/
theorem odd_infinite_boundary_complex_diverging {N : ℕ} (hN : 3 ≤ N) (hNodd : Odd N) :
    (N - 1) / 2 + (N - 1) / 2 + 1 = N ∧
      (∀ ζ > 0, ∃ y : ℝ, y > ζ / 2 ∧ SatisfiesMultBAE N ζ
        (((Real.pi / 2 : ℝ) : ℂ) + Complex.I * (y : ℂ))
        (((Real.pi / 2 : ℝ) : ℂ) - Complex.I * (y : ℂ))) ∧
      Filter.Tendsto (fun ζ ↦ reducedRapidity ζ (Real.pi / 2)) (nhdsWithin 0 (Set.Ioi 0))
        Filter.atTop :=
  ⟨odd_infinite_bqn_count hN hNodd, fun _ hζ ↦ exists_boundaryComplexSol hN hζ,
    tendsto_reducedRapidity_atTop_of_mem_Ico
      (Filter.Eventually.of_forall fun _ ↦ by linarith [Real.pi_pos])⟩

end Papers.arxiv_2409_05362
