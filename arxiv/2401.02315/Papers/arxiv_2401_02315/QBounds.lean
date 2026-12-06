module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xandru Mifsud, "Flip colouring of graphs II", arXiv:2401.02315, https://arxiv.org/abs/2401.02315.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2401_02315.Defs
import Papers.arxiv_2401_02315.CayleySumset
import Papers.arxiv_2401_02315.FlippingIntervals
import Papers.arxiv_2401_02315.GapProduct
import Papers.arxiv_2401_02315.NewFlipOrderBound
import Papers.arxiv_2401_02315.QUpperBound

/-!
# Lower and Combined Bounds on `q(k)` and Concluding Open Problems

Formalizes the constructive lower bounds on unbounded flip prefixes (Lemma 4.3 `GapsProp`,
Theorem 1.4 `arbitraryGapsThm_h_1`, and Theorem 4.4 `qKLowerBound`), the combined lower and
upper bounds on `q(k) = maxUnboundedFlipPrefix k` (Equation (1) `qKBound`), and the
Section 5 concluding results and open problems (`PolyBoundedFlipOrderPrefixProblem`,
`IsThetaSumTwoFlipOrderRange`, `LinearTwoFlipRangeProblem`, `maxLinearTwoFlipRed`) of
`arXiv:2401.02315v3`, together with supplementary extremal bounds on `maxSumFreeInvClosedCard`.
All declarations live inside `namespace Papers.arxiv_2401_02315` and hold under standard Lean
axioms.

## Main declarations

- **Gap amplification and `q = 1` unconditional theorem**: `gapsProp`, `arbitraryGapsThm_h_1`,
  `isUnboundedFlipPrefix_one`.
- **Lower and combined bounds on `q(k)`**: `qKLowerBound`, `isUnboundedFlipPrefix_of_lt_quarter`,
  `le_maxUnboundedFlipPrefix_of_lt_quarter`, `ceilDiv_four_eq`, `natCeil_div_four_eq_ceilDiv`,
  `ceilDiv_four_sub_one_mul_four_lt`, `maxUnboundedFlipPrefix_ge_max_one_ceilDiv_four`,
  `maxUnboundedFlipPrefix_ge_ceilDiv_four_sub_one`, `qKBound`, `qKBound_literal`,
  `qKBound_natCeil`, `maxUnboundedFlipPrefix_four`, `maxUnboundedFlipPrefix_six`,
  `maxUnboundedFlipPrefix_nine`.
- **Section 5 consequences and open problems**: `not_poly_bounded_minFlipOrder_of_lt_quarter`,
  `IsPolyBoundedFlipPrefix`, `not_isPolyBoundedFlipPrefix_of_isUnboundedFlipPrefix`,
  `not_isPolyBoundedFlipPrefix_of_lt_quarter`, `isPolyBoundedFlipPrefix_two_one`,
  `PolyBoundedFlipOrderPrefixProblem`, `IsThetaSumTwoFlipOrderRange`,
  `IsThetaSumTwoFlipOrderAt`, `maxLinearTwoFlipRed`, `LinearTwoFlipRangeProblem`,
  `add_lt_minFlipOrder_twoFlip`, `minFlipOrder_twoFlip_le_fourteen_mul_add`,
  `isThetaSumTwoFlipOrderRange_newBound`, `newBound_le_maxLinearTwoFlipRed`.
- **Supplementary extremal sum-free inverse-closed bounds**: `maxSumFreeInvClosedCard`,
  `exists_isSumFree_invClosed_ncard_eq`, `ncard_le_maxSumFreeInvClosedCard`,
  `two_mul_maxSumFreeInvClosedCard_le_card`, `zmod_maxSumFreeInvClosedCard_ge`.

## Source correspondence

Sections 1, 4.2, and 5 of `arXiv:2401.02315v3`:
- Theorem 1.4 (`arbitraryGapsThm_h_1`, `sections/section1.tex:68`): `arbitraryGapsThm_h_1`,
  `isUnboundedFlipPrefix_one`.
- Lemma 4.3 (`GapsProp`, `sections/section4.tex:48`): `gapsProp`.
- Theorem 4.4 (`qKLowerBound`, `sections/section4.tex:99`): `qKLowerBound`,
  `isUnboundedFlipPrefix_of_lt_quarter`.
- Equation (1) (`qKBound`, `sections/section1.tex:74`, `sections/section4.tex:4`): `qKBound`,
  `qKBound_natCeil`, and the weaker `min`-variant `qKBound_literal`.
- Section 5 (`sections/section5.tex:1-15`): `not_poly_bounded_minFlipOrder_of_lt_quarter`,
  `IsPolyBoundedFlipPrefix`, `PolyBoundedFlipOrderPrefixProblem`, `IsThetaSumTwoFlipOrderRange`,
  `IsThetaSumTwoFlipOrderAt`, `maxLinearTwoFlipRed`, `LinearTwoFlipRangeProblem`,
  `isThetaSumTwoFlipOrderRange_newBound`, `newBound_le_maxLinearTwoFlipRed`.

-/

public section

namespace Papers.arxiv_2401_02315

open _root_.SimpleGraph
open scoped Pointwise

section Helpers

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_one_sub_one]
      ring

private lemma sum_fin_sub_val (n : ℕ) :
    (∑ i : Fin n, (n - i.1)) = (n + 1).choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    rw [ih, Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right, add_comm]

private lemma sum_fin_sub_one_val (n : ℕ) :
    (∑ i : Fin n, (n - 1 - i.1)) = n.choose 2 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, add_zero]
    exact sum_fin_sub_val n

private lemma closed_le_add_step_sup {q : ℕ} (hq : 0 < q) (D : Fin q → ℕ) :
    let xi := Finset.univ.sup fun j : Fin (q - 1) ↦ D ⟨j.1, by omega⟩ - D ⟨j.1 + 1, by omega⟩
    ∀ (m : ℕ) (i : Fin q), i.1 + m = q - 1 → D i ≤ D ⟨q - 1, by omega⟩ + m * xi := by
  intro xi m
  induction m with
  | zero =>
    intro i hi
    have hieq : i = ⟨q - 1, by omega⟩ := Fin.ext (by omega)
    rw [hieq]
    exact Nat.le_add_right _ _
  | succ m ih =>
    intro i hi
    let i' : Fin q := ⟨i.1 + 1, by omega⟩
    have hih : D i' ≤ D ⟨q - 1, by omega⟩ + m * xi := ih i' (by dsimp [i']; omega)
    let j : Fin (q - 1) := ⟨i.1, by omega⟩
    have hsup : D ⟨j.1, by omega⟩ - D ⟨j.1 + 1, by omega⟩ ≤ xi :=
      Finset.le_sup (f := fun t : Fin (q - 1) ↦ D ⟨t.1, by omega⟩ - D ⟨t.1 + 1, by omega⟩)
        (Finset.mem_univ j)
    have h1 : D ⟨j.1, by omega⟩ = D i := congrArg D (Fin.ext rfl)
    have h2 : D ⟨j.1 + 1, by omega⟩ = D i' := congrArg D (Fin.ext rfl)
    rw [h1, h2] at hsup
    rw [Nat.succ_mul]
    omega

end Helpers

/-! ### 1. Gap Amplification (`gapsProp`) and Unbounded Colour-1 Gaps -/

section GapBounds

/-- Gap-amplification lemma: given `1 < q` with `4 * q < k` and a `q`-flip graph `F` whose
closed-neighbourhood colour counts are vertex-independent constants `D j` satisfying
`1 + xi * q * (q - 1) + 5 * (k - q).choose 2 < D ⟨q - 1, _⟩ * (k - 4 * q)`, where `xi` is the
maximum consecutive difference `D j - D (j + 1)`, every `N : ℕ` admits a `k`-flip sequence
extending `a` with last degree strictly exceeding `N`. -/
theorem gapsProp {V_F : Type*} {F : SimpleGraph V_F} {q k : ℕ}
    (hq : 1 < q) (hk : 4 * q < k) (a D : Fin q → ℕ)
    (hD_gap :
      let xi := Finset.univ.sup fun j : Fin (q - 1) ↦
        D ⟨j.1, by omega⟩ - D ⟨j.1 + 1, by omega⟩
      1 + xi * q * (q - 1) + 5 * (k - q).choose 2 < D ⟨q - 1, by omega⟩ * (k - 4 * q))
    (hF : IsFlipGraph F a)
    (hF_closed : ∃ C : F.EdgeLabeling (Fin q),
      IsFlipColoring C a ∧ ∀ v j, closedNbhdColorCount C v j = D j)
    (N : ℕ) :
    ∃ a' : Fin k → ℕ, IsFlipSeq a' ∧
      (∀ j : Fin q, a' ⟨j.1, by omega⟩ = a j) ∧
      N < a' ⟨k - 1, by omega⟩ := by
  dsimp only at hD_gap
  set xi := Finset.univ.sup fun j : Fin (q - 1) ↦ D ⟨j.1, by omega⟩ - D ⟨j.1 + 1, by omega⟩
  rw [isFlipGraph_iff] at hF
  rcases hF with ⟨_, ha_mono, ha_pos, hfin, hne, _⟩
  have hft : Fintype V_F := Fintype.ofFinite V_F
  have : Nonempty V_F := hne
  obtain ⟨C, hC, hClosed⟩ := hF_closed
  rw [isFlipColoring_iff] at hC
  obtain ⟨v₀⟩ := hne
  have hD_anti : StrictAnti D := fun i j hij ↦ by
    have hlt := hC.2 v₀ hij
    dsimp only at hlt
    rwa [hClosed v₀ i, hClosed v₀ j] at hlt
  have ha_le_Dq : ∀ i : Fin q, a i ≤ D ⟨q - 1, by omega⟩ := fun i ↦ by
    have h1 : a i ≤ a ⟨q - 1, by omega⟩ :=
      ha_mono.monotone (by change i.1 ≤ q - 1; omega)
    have h2 : a ⟨q - 1, by omega⟩ = labelDegree C ⟨q - 1, by omega⟩ v₀ :=
      (hC.1 ⟨q - 1, by omega⟩ v₀).symm
    have h3 : labelDegree C ⟨q - 1, by omega⟩ v₀ ≤ closedNbhdColorCount C v₀ ⟨q - 1, by omega⟩ :=
      labelDegree_le_closedNbhdColorCount C ⟨q - 1, by omega⟩ v₀
    rw [hClosed v₀ ⟨q - 1, by omega⟩] at h3
    omega
  have hsum_a : (∑ i : Fin q, a i) ≤ q * D ⟨q - 1, by omega⟩ := by
    calc
      (∑ i : Fin q, a i) ≤ ∑ _i : Fin q, D ⟨q - 1, by omega⟩ :=
        Finset.sum_le_sum fun i _ ↦ ha_le_Dq i
      _ = q * D ⟨q - 1, by omega⟩ := by simp
  have hD_step := closed_le_add_step_sup (by omega : 0 < q) D
  have hsum_D : (∑ i : Fin q, D i) ≤ q * D ⟨q - 1, by omega⟩ + q.choose 2 * xi := by
    have hpt : ∀ i : Fin q, D i ≤ D ⟨q - 1, by omega⟩ + (q - 1 - i.1) * xi := fun i ↦
      hD_step (q - 1 - i.1) i (by omega)
    calc
      (∑ i : Fin q, D i) ≤ ∑ i : Fin q, (D ⟨q - 1, by omega⟩ + (q - 1 - i.1) * xi) :=
        Finset.sum_le_sum fun i _ ↦ hpt i
      _ = (∑ _i : Fin q, D ⟨q - 1, by omega⟩) + (∑ i : Fin q, (q - 1 - i.1)) * xi := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ = q * D ⟨q - 1, by omega⟩ + q.choose 2 * xi := by
        rw [sum_fin_sub_one_val, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have h2_sum_D : 2 * (∑ i : Fin q, D i) ≤ 2 * q * D ⟨q - 1, by omega⟩ + xi * q * (q - 1) := by
    have hch_q : 2 * (q.choose 2 * xi) = xi * q * (q - 1) := by
      calc
        2 * (q.choose 2 * xi) = (2 * q.choose 2) * xi := by ring
        _ = (q * (q - 1)) * xi := by rw [two_mul_choose_two]
        _ = xi * q * (q - 1) := by ring
    linarith [Nat.mul_le_mul_left 2 hsum_D]
  have hch_kq : 2 * (k - q).choose 2 = (k - q) * (k - q - 1) :=
    two_mul_choose_two (k - q)
  have hmul_split : D ⟨q - 1, by omega⟩ * (k - q) =
      D ⟨q - 1, by omega⟩ * (k - 4 * q) + 3 * q * D ⟨q - 1, by omega⟩ := by
    rw [show k - q = (k - 4 * q) + 3 * q by omega, mul_add]
    ring
  have hcomb :
      1 + (∑ i : Fin q, a i + (k - q).choose 2) +
          2 * (∑ i : Fin q, D i + (k - q).choose 2) + (k - q - 1) * (k - q) <
        D ⟨q - 1, by omega⟩ * (k - q) := by
    have h5 : (k - q).choose 2 + 2 * (k - q).choose 2 + (k - q - 1) * (k - q) =
        5 * (k - q).choose 2 := by
      linarith [hch_kq]
    calc
      1 + (∑ i : Fin q, a i + (k - q).choose 2) +
          2 * (∑ i : Fin q, D i + (k - q).choose 2) + (k - q - 1) * (k - q)
        = 1 + (∑ i : Fin q, a i) + 2 * (∑ i : Fin q, D i) +
            ((k - q).choose 2 + 2 * (k - q).choose 2 + (k - q - 1) * (k - q)) := by ring
      _ = 1 + (∑ i : Fin q, a i) + 2 * (∑ i : Fin q, D i) + 5 * (k - q).choose 2 := by rw [h5]
      _ ≤ 1 + q * D ⟨q - 1, by omega⟩ + (2 * q * D ⟨q - 1, by omega⟩ + xi * q * (q - 1)) +
            5 * (k - q).choose 2 := by omega
      _ = (1 + xi * q * (q - 1) + 5 * (k - q).choose 2) + 3 * q * D ⟨q - 1, by omega⟩ := by ring
      _ < D ⟨q - 1, by omega⟩ * (k - 4 * q) + 3 * q * D ⟨q - 1, by omega⟩ := by omega
      _ = D ⟨q - 1, by omega⟩ * (k - q) := hmul_split.symm
  have hk_sub_lt : k - q - 1 < D ⟨q - 1, by omega⟩ := by
    have hlt_mul : (k - q - 1) * (k - q) < D ⟨q - 1, by omega⟩ * (k - q) := by omega
    exact (Nat.mul_lt_mul_right (by omega : 0 < k - q)).mp hlt_mul
  have hGap : 1 + (∑ i : Fin q, a i + (k - q).choose 2) +
      2 * (∑ i : Fin q, D i + (k - q).choose 2) <
      (D ⟨q - 1, by omega⟩ - (k - q - 1)) * (k - q) := by
    have hsub_add : (D ⟨q - 1, by omega⟩ - (k - q - 1)) * (k - q) + (k - q - 1) * (k - q) =
        D ⟨q - 1, by omega⟩ * (k - q) := by
      rw [← add_mul, Nat.sub_add_cancel hk_sub_lt.le]
    omega
  exact exists_kFlipSeq_of_gap_base (by omega) (by omega) C a D ha_mono ha_pos hC.1 hClosed
    hD_anti hGap N

/-- For every `k > 3`, there exists a constant `m` such that for every `N : ℕ`, there is a
`k`-flip sequence starting with `a 0 = m` and ending with `N < a (k - 1)`. -/
theorem arbitraryGapsThm_h_1 {k : ℕ} (hk : 3 < k) :
    ∃ m : ℕ, ∀ N : ℕ, ∃ a : Fin k → ℕ, IsFlipSeq a ∧
      a ⟨0, by omega⟩ = m ∧ N < a ⟨k - 1, by omega⟩ := by
  let c : ℕ := (k - 1).choose 2
  let m : ℕ := 5 * c + 4
  let d : ℕ := (m + 1).choose 2
  refine ⟨m, fun N ↦ ?_⟩
  let F : SimpleGraph (Fin (m + 1)) := ⊤
  let C_F : F.EdgeLabeling (Fin 1) := monochromaticLabeling F (0 : Fin 1)
  let a₁ : Fin 1 → ℕ := fun _ ↦ m
  let D₁ : Fin 1 → ℕ := fun _ ↦ d
  have hc_ge : 3 ≤ c := by
    have h3 : 3 ≤ k - 1 := by omega
    simpa [c] using Nat.choose_le_choose 2 h3
  have hm_ge : 19 ≤ m := by dsimp [m]; omega
  have h2c : 2 * c = (k - 1) * (k - 2) := by
    simpa [c, show k - 1 - 1 = k - 2 by omega] using two_mul_choose_two (k - 1)
  have h2d : 2 * d = (m + 1) * m := by
    simpa [d, Nat.add_sub_cancel] using two_mul_choose_two (m + 1)
  have h10c : 10 * c ≤ 2 * m := by dsimp [m]; omega
  have h2d_gt : 2 + 4 * m < (m + 1) * m := by nlinarith
  have hd_gt : 1 + m + 5 * c < d := by omega
  have hk2_le_c : k - 2 ≤ c := by
    have h3mul : 3 * (k - 2) ≤ (k - 1) * (k - 2) := Nat.mul_le_mul_right (k - 2) (by omega)
    omega
  have hk2_le_d : k - 2 ≤ d := by omega
  have hGap : 1 + (∑ i : Fin 1, a₁ i + (k - 1).choose 2) +
      2 * (∑ i : Fin 1, D₁ i + (k - 1).choose 2) <
      (D₁ ⟨1 - 1, by omega⟩ - (k - 1 - 1)) * (k - 1) := by
    simp only [Fin.sum_univ_one, a₁, D₁]
    have hsub_mul : (d - (k - 2)) * (k - 1) + (k - 2) * (k - 1) = d * (k - 1) := by
      rw [← add_mul, Nat.sub_add_cancel hk2_le_d]
    have hd_mul : 3 * d ≤ d * (k - 1) := by
      rw [mul_comm 3 d]
      exact Nat.mul_le_mul_left d (by omega)
    have h2c_comm : (k - 2) * (k - 1) = 2 * c := by rw [mul_comm]; exact h2c.symm
    change 1 + (m + c) + 2 * (d + c) < (d - (k - 1 - 1)) * (k - 1)
    rw [show k - 1 - 1 = k - 2 by omega]
    omega
  have hMono : StrictMono a₁ := fun x y h ↦ absurd (Subsingleton.elim x y ▸ h) (lt_irrefl _)
  have hAnti : StrictAnti D₁ := fun x y h ↦ absurd (Subsingleton.elim x y ▸ h) (lt_irrefl _)
  have hPos : ∀ j : Fin 1, 0 < a₁ j := fun _ ↦ by dsimp [a₁]; omega
  have hDeg : ∀ (j : Fin 1) (v : Fin (m + 1)), labelDegree C_F j v = a₁ j := fun j v ↦ by
    fin_cases j
    exact labelDegree_monochromatic_top (0 : Fin 1) v
  have hClosed : ∀ (v : Fin (m + 1)) (j : Fin 1), closedNbhdColorCount C_F v j = D₁ j :=
    fun v j ↦ by
      fin_cases j
      exact closedNbhdColorCount_monochromatic_top (0 : Fin 1) v
  obtain ⟨a', ha'_flip, ha'_pref, ha'_gt⟩ :=
    exists_kFlipSeq_of_gap_base (by omega : 1 ≤ 1) (by omega : 1 + 2 ≤ k) C_F a₁ D₁
      hMono hPos hDeg hClosed hAnti hGap N
  exact ⟨a', ha'_flip, ha'_pref ⟨0, by omega⟩, ha'_gt⟩

/-- For every `k > 3`, `q = 1` is an unbounded flip prefix in length `k`. -/
theorem isUnboundedFlipPrefix_one {k : ℕ} (hk : 3 < k) : IsUnboundedFlipPrefix k 1 := by
  obtain ⟨m, hm⟩ := arbitraryGapsThm_h_1 hk
  rw [isUnboundedFlipPrefix_iff]
  refine ⟨le_rfl, by omega, m, fun N ↦ ?_⟩
  obtain ⟨a, ha, ha0, hagt⟩ := hm N
  exact ⟨a, by omega, by omega, ha, ha0, hagt⟩

end GapBounds

/-! ### 2. Lower and Combined Bounds on `q(k)` -/

section QBounds

/-- Constructive lower bound on unbounded flip prefixes: for any `k > 3` and `q ≥ 1` with
`q = 1` or `4 * q < k`, there exists a fixed prefix `a : Fin q → ℕ` extending to `k`-flip
sequences with arbitrarily large final colour degree `a'_{k-1}`. -/
theorem qKLowerBound {k q : ℕ} (hk : 3 < k) (hq1 : 1 ≤ q) (hq : q = 1 ∨ 4 * q < k) :
    ∃ a : Fin q → ℕ, ∀ N : ℕ, ∃ a' : Fin k → ℕ, IsFlipSeq a' ∧
      (∀ j : Fin q, a' ⟨j.1, by omega⟩ = a j) ∧
      N < a' ⟨k - 1, by omega⟩ := by
  rcases hq with rfl | hq4
  · obtain ⟨m, hm⟩ := arbitraryGapsThm_h_1 hk
    refine ⟨fun _ ↦ m, fun N ↦ ?_⟩
    obtain ⟨a', ha', ha0, hagt⟩ := hm N
    refine ⟨a', ha', fun j ↦ ?_, hagt⟩
    have hj : j.1 < 1 := j.2
    have hj0 : (⟨j.1, by omega⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext (by change j.1 = 0; omega)
    rw [hj0, ha0]
  · rcases eq_or_lt_of_le hq1 with rfl | hqgt
    · obtain ⟨m, hm⟩ := arbitraryGapsThm_h_1 hk
      refine ⟨fun _ ↦ m, fun N ↦ ?_⟩
      obtain ⟨a', ha', ha0, hagt⟩ := hm N
      refine ⟨a', ha', fun j ↦ ?_, hagt⟩
      have hj : j.1 < 1 := j.2
      have hj0 : (⟨j.1, by omega⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext (by change j.1 = 0; omega)
      rw [hj0, ha0]
    · obtain ⟨b, hb101, hfloor, hbig⟩ := exists_large_b_flippingInterval q k hqgt hq4
      obtain ⟨V, _, _, G, C, D, hG, hC, hClosed, hdiff, hbD⟩ :=
        exists_flippingInterval_const_closedNbhd hqgt hb101 hfloor
      let a : Fin q → ℕ := fun j ↦ b + j.1
      set xi := Finset.univ.sup fun j : Fin (q - 1) ↦
        D ⟨j.1, by omega⟩ - D ⟨j.1 + 1, by omega⟩
      have hxi_le : xi ≤ 1 := by
        refine Finset.sup_le fun j _ ↦ ?_
        have hj : j.1 < q - 1 := j.2
        exact le_of_eq (hdiff ⟨j.1, by omega⟩ (by change j.1 + 1 < q; omega))
      have hD_gap :
          1 + xi * q * (q - 1) + 5 * (k - q).choose 2 <
            D ⟨q - 1, by omega⟩ * (k - 4 * q) := by
        have hxi_mul : xi * q * (q - 1) ≤ q * (q - 1) := by
          calc
            xi * q * (q - 1) ≤ 1 * q * (q - 1) := by gcongr
            _ = q * (q - 1) := by ring
        have hbD_mul : b * (k - 4 * q) ≤ D ⟨q - 1, by omega⟩ * (k - 4 * q) :=
          Nat.mul_le_mul_right (k - 4 * q) hbD
        omega
      exact ⟨a, fun N ↦ gapsProp hqgt hq4 a D hD_gap hG ⟨C, hC, hClosed⟩ N⟩

/-- Any `q ≥ 1` with `q = 1` or `4 * q < k` (for `k > 3`) is an unbounded flip prefix in length
`k`. -/
theorem isUnboundedFlipPrefix_of_lt_quarter {k q : ℕ} (hk : 3 < k) (hq1 : 1 ≤ q)
    (hq : q = 1 ∨ 4 * q < k) : IsUnboundedFlipPrefix k q := by
  have hqk : q < k := by rcases hq with rfl | hq4 <;> omega
  obtain ⟨a, ha⟩ := qKLowerBound hk hq1 hq
  rw [isUnboundedFlipPrefix_iff]
  refine ⟨hq1, hqk, a ⟨q - 1, by omega⟩, fun N ↦ ?_⟩
  obtain ⟨a', ha'_flip, ha'_pref, ha'_gt⟩ := ha N
  exact ⟨a', by omega, by omega, ha'_flip, ha'_pref ⟨q - 1, by omega⟩, ha'_gt⟩

/-- Any `q ≥ 1` with `q = 1` or `4 * q < k` (for `k > 3`) satisfies
`q ≤ maxUnboundedFlipPrefix k`. -/
theorem le_maxUnboundedFlipPrefix_of_lt_quarter {k q : ℕ} (hk : 3 < k) (hq1 : 1 ≤ q)
    (hq : q = 1 ∨ 4 * q < k) : q ≤ maxUnboundedFlipPrefix k :=
  le_maxUnboundedFlipPrefix (isUnboundedFlipPrefix_of_lt_quarter hk hq1 hq)

/-- Ceiling division of `k : ℕ` by `4` equals `(k + 3) / 4`. -/
theorem ceilDiv_four_eq (k : ℕ) : k ⌈/⌉ 4 = (k + 3) / 4 := by
  rw [Nat.ceilDiv_eq_add_pred_div]
  rfl

/-- Natural ceiling `⌈(k : ℝ) / 4⌉₊` equals ceiling division `k ⌈/⌉ 4`. -/
theorem natCeil_div_four_eq_ceilDiv (k : ℕ) : ⌈(k : ℝ) / 4⌉₊ = k ⌈/⌉ 4 := by
  rw [ceilDiv_four_eq]
  cases k with
  | zero => simp
  | succ n =>
    set t := (n + 1 + 3) / 4
    have ht_pos : 0 < t := by omega
    have hlow : ((t - 1 : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) / 4 := by
      have h1 : ((4 * (t - 1) : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      have h2 : ((4 * (t - 1) : ℕ) : ℝ) = 4 * ((t - 1 : ℕ) : ℝ) := by push_cast; rfl
      linarith
    have hhigh : ((n + 1 : ℕ) : ℝ) / 4 ≤ (t : ℝ) := by
      have h1 : ((n + 1 : ℕ) : ℝ) ≤ ((4 * t : ℕ) : ℝ) := by exact_mod_cast (by omega)
      have h2 : ((4 * t : ℕ) : ℝ) = 4 * (t : ℝ) := by push_cast; rfl
      linarith
    rw [Nat.ceil_eq_iff ht_pos.ne']
    exact ⟨hlow, hhigh⟩

/-- For `k > 4`, `q = k ⌈/⌉ 4 - 1` satisfies `4 * q < k`. -/
theorem ceilDiv_four_sub_one_mul_four_lt {k : ℕ} (hk : 4 < k) :
    4 * (k ⌈/⌉ 4 - 1) < k := by
  rw [ceilDiv_four_eq]
  omega

/-- Sharp lower bound on `q(k)` for `k > 3`: `max 1 (k ⌈/⌉ 4 - 1) ≤ maxUnboundedFlipPrefix k`. -/
theorem maxUnboundedFlipPrefix_ge_max_one_ceilDiv_four {k : ℕ} (hk : 3 < k) :
    max 1 (k ⌈/⌉ 4 - 1) ≤ maxUnboundedFlipPrefix k := by
  rcases eq_or_lt_of_le (by omega : 4 ≤ k) with rfl | hk4
  · rw [show max 1 (4 ⌈/⌉ 4 - 1) = 1 by rw [ceilDiv_four_eq]; norm_num]
    exact le_maxUnboundedFlipPrefix (isUnboundedFlipPrefix_one (by decide))
  · have hq1 : 1 ≤ k ⌈/⌉ 4 - 1 := by rw [ceilDiv_four_eq]; omega
    have hmax : max 1 (k ⌈/⌉ 4 - 1) = k ⌈/⌉ 4 - 1 := max_eq_right hq1
    rw [hmax]
    exact le_maxUnboundedFlipPrefix_of_lt_quarter hk hq1
      (Or.inr (ceilDiv_four_sub_one_mul_four_lt hk4))

/-- Lower bound on `q(k)` for `k > 4`: `k ⌈/⌉ 4 - 1 ≤ maxUnboundedFlipPrefix k`. -/
theorem maxUnboundedFlipPrefix_ge_ceilDiv_four_sub_one {k : ℕ} (hk : 4 < k) :
    k ⌈/⌉ 4 - 1 ≤ maxUnboundedFlipPrefix k := by
  have h1 : 1 ≤ k ⌈/⌉ 4 - 1 := by rw [ceilDiv_four_eq]; omega
  simpa [max_eq_right h1] using maxUnboundedFlipPrefix_ge_max_one_ceilDiv_four (by omega : 3 < k)

/-- Combined sharp lower and upper bounds on `q(k) = maxUnboundedFlipPrefix k` for `k > 3`,
matching Equation (1) (`qKBound`, `sections/section1.tex:74`, `sections/section4.tex:4`):
`max 1 (k ⌈/⌉ 4 - 1) ≤ q(k) < if k % 3 = 0 then k / 3 else k ⌈/⌉ 2`. -/
theorem qKBound {k : ℕ} (hk : 3 < k) :
    max 1 (k ⌈/⌉ 4 - 1) ≤ maxUnboundedFlipPrefix k ∧
      maxUnboundedFlipPrefix k < if k % 3 = 0 then k / 3 else k ⌈/⌉ 2 :=
  ⟨maxUnboundedFlipPrefix_ge_max_one_ceilDiv_four hk, qKUpperBound (by omega)⟩

/-- Weaker `min`-lower-bound corollary of `qKBound` for `k > 3`:
`min 1 (k ⌈/⌉ 4 - 1) ≤ q(k) < if k % 3 = 0 then k / 3 else k ⌈/⌉ 2`.
(Note that `arXiv:2401.02315v3` Equation `(1)` states `max 1 (⌈k / 4⌉ - 1)`, formalized in
`qKBound`.) -/
theorem qKBound_literal {k : ℕ} (hk : 3 < k) :
    min 1 (k ⌈/⌉ 4 - 1) ≤ maxUnboundedFlipPrefix k ∧
      maxUnboundedFlipPrefix k < if k % 3 = 0 then k / 3 else k ⌈/⌉ 2 :=
  ⟨le_trans (min_le_max) (maxUnboundedFlipPrefix_ge_max_one_ceilDiv_four hk),
    qKUpperBound (by omega)⟩

/-- Real-ceiling version of `qKBound` for `k > 4`:
`⌈(k : ℝ) / 4⌉₊ - 1 ≤ q(k) < if k % 3 = 0 then k / 3 else ⌈(k : ℝ) / 2⌉₊`. -/
theorem qKBound_natCeil {k : ℕ} (hk : 4 < k) :
    ⌈(k : ℝ) / 4⌉₊ - 1 ≤ maxUnboundedFlipPrefix k ∧
      maxUnboundedFlipPrefix k < if k % 3 = 0 then k / 3 else ⌈(k : ℝ) / 2⌉₊ := by
  rw [natCeil_div_four_eq_ceilDiv, natCeil_half_eq_ceilDiv]
  exact ⟨maxUnboundedFlipPrefix_ge_ceilDiv_four_sub_one hk, qKUpperBound (by omega)⟩

/-- For `k = 4`, `q(4) = 1`. -/
theorem maxUnboundedFlipPrefix_four : maxUnboundedFlipPrefix 4 = 1 := by
  obtain ⟨hlo, hhi⟩ := qKBound (k := 4) (by decide)
  rw [ceilDiv_four_eq] at hlo
  rw [ceilDiv_two_eq] at hhi
  norm_num at hlo hhi
  omega

/-- For `k = 6`, `q(6) = 1`. -/
theorem maxUnboundedFlipPrefix_six : maxUnboundedFlipPrefix 6 = 1 := by
  obtain ⟨hlo, hhi⟩ := qKBound (k := 6) (by decide)
  rw [ceilDiv_four_eq] at hlo
  norm_num at hlo hhi
  omega

/-- For `k = 9`, `q(9) = 2`. -/
theorem maxUnboundedFlipPrefix_nine : maxUnboundedFlipPrefix 9 = 2 := by
  obtain ⟨hlo, hhi⟩ := qKBound (k := 9) (by decide)
  rw [ceilDiv_four_eq] at hlo
  norm_num at hlo hhi
  omega

end QBounds

/-! ### 3. Concluding Consequences and Section 5 Open Problems -/

section ConcludingRemarks

open scoped Polynomial

/-- Whenever `IsUnboundedFlipPrefix k q`, there is a fixed prefix `a₀ : Fin q → ℕ` such that for
every index `i : Fin q` and every polynomial `P : ℕ[X]`, there exists a `k`-flip sequence `a`
extending `a₀` with `P.eval (a₀ i) < minFlipOrder a`. -/
theorem not_poly_bounded_minFlipOrder_of_isUnboundedFlipPrefix {k q : ℕ}
    (hq : IsUnboundedFlipPrefix k q) :
    ∃ a₀ : Fin q → ℕ, ∀ (i : Fin q) (P : ℕ[X]),
      ∃ a : Fin k → ℕ, IsFlipSeq a ∧
        (∀ j : Fin q, ∃ hj : j.1 < k, a ⟨j.1, hj⟩ = a₀ j) ∧
        P.eval (a₀ i) < minFlipOrder a := by
  obtain ⟨_, hqk, a₀, ha₀⟩ := isUnboundedFlipPrefix_iff_exists_prefix.mp hq
  refine ⟨a₀, fun i P ↦ ?_⟩
  obtain ⟨a, hk, hflip, hpref, hgt⟩ := ha₀ (P.eval (a₀ i))
  have hlt_min : a ⟨k - 1, hk⟩ < minFlipOrder a := last_lt_minFlipOrder hflip (by omega)
  exact ⟨a, hflip, hpref, lt_trans hgt hlt_min⟩

/-- For `k > 3` and `q ≥ 1` with `q = 1` or `4 * q < k`, `minFlipOrder a` is not polynomially
bounded in `a_i` (`i < q`). -/
theorem not_poly_bounded_minFlipOrder_of_lt_quarter {k q : ℕ} (hk : 3 < k) (hq1 : 1 ≤ q)
    (hq : q = 1 ∨ 4 * q < k) :
    ∃ a₀ : Fin q → ℕ, ∀ (i : Fin q) (P : ℕ[X]),
      ∃ a : Fin k → ℕ, IsFlipSeq a ∧
        (∀ j : Fin q, ∃ hj : j.1 < k, a ⟨j.1, hj⟩ = a₀ j) ∧
        P.eval (a₀ i) < minFlipOrder a :=
  not_poly_bounded_minFlipOrder_of_isUnboundedFlipPrefix
    (isUnboundedFlipPrefix_of_lt_quarter hk hq1 hq)

/-- Predicate stating that `minFlipOrder a` on `k`-flip sequences `a` is bounded above by a
polynomial in the `p`-th colour degree `a (p - 1)` (with `1 ≤ p ≤ k`). -/
@[nolint defsWithUnderscore]
def IsPolyBoundedFlipPrefix (k p : ℕ) : Prop :=
  ∃ hp : 1 ≤ p ∧ p ≤ k, ∃ P : ℕ[X], ∀ a : Fin k → ℕ, IsFlipSeq a →
    minFlipOrder a ≤ P.eval (a ⟨p - 1, by omega⟩)

lemma isPolyBoundedFlipPrefix_def (k p : ℕ) :
    IsPolyBoundedFlipPrefix k p =
      (∃ hp : 1 ≤ p ∧ p ≤ k, ∃ P : ℕ[X], ∀ a : Fin k → ℕ, IsFlipSeq a →
        minFlipOrder a ≤ P.eval (a ⟨p - 1, by omega⟩)) := by
  rfl

/-- An unbounded flip prefix `q` cannot witness polynomial boundedness of `minFlipOrder`. -/
theorem not_isPolyBoundedFlipPrefix_of_isUnboundedFlipPrefix {k q : ℕ}
    (hq : IsUnboundedFlipPrefix k q) : ¬ IsPolyBoundedFlipPrefix k q := by
  rintro ⟨_, P, hP⟩
  rw [isUnboundedFlipPrefix_iff] at hq
  rcases hq with ⟨_, hqk, m, hm⟩
  obtain ⟨a, hk', hq', hflip, hqm, hgt⟩ := hm (P.eval m)
  have hle := hP a hflip
  have hlt := last_lt_minFlipOrder hflip (by omega)
  have hqeq : a ⟨q - 1, by omega⟩ = m := hqm
  rw [hqeq] at hle
  omega

/-- For `k > 3` and `q ≥ 1` with `q = 1` or `4 * q < k`, `¬ IsPolyBoundedFlipPrefix k q`. -/
theorem not_isPolyBoundedFlipPrefix_of_lt_quarter {k q : ℕ} (hk : 3 < k) (hq1 : 1 ≤ q)
    (hq : q = 1 ∨ 4 * q < k) : ¬ IsPolyBoundedFlipPrefix k q :=
  not_isPolyBoundedFlipPrefix_of_isUnboundedFlipPrefix
    (isUnboundedFlipPrefix_of_lt_quarter hk hq1 hq)

private lemma floor_oldBound_t_le {b r : ℕ} (hb : b ≤ r) :
    Nat.floor ((5 + Real.sqrt (1 + 8 * ((r : ℝ) - b))) / 2) ≤ 3 + 2 * (r - b) := by
  have hdiff : (0 : ℝ) ≤ (r : ℝ) - b := sub_nonneg.mpr (by exact_mod_cast hb)
  have hsqrt : Real.sqrt (1 + 8 * ((r : ℝ) - b)) ≤ 1 + 4 * ((r : ℝ) - b) := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    have hsq : 0 ≤ ((r : ℝ) - b) ^ 2 := sq_nonneg _
    linarith
  have hcast : (((r - b : ℕ) : ℝ)) = (r : ℝ) - b := by
    rw [Nat.cast_sub hb]
  refine Nat.floor_le_of_le ?_
  push_cast
  linarith

/-- For `k = 2`, the minimum flip order `h(a₀, a₁)` is polynomially bounded in `a₀`. -/
theorem isPolyBoundedFlipPrefix_two_one : IsPolyBoundedFlipPrefix 2 1 := by
  refine ⟨⟨le_rfl, by decide⟩,
    2 * ((Polynomial.X + 1) ^ 2 + Polynomial.X + 1) * (Polynomial.C 3 + 2 * (Polynomial.X + 1) ^ 2),
    fun a ha ↦ ?_⟩
  have ha_eq : a = ![a 0, a 1] := by
    ext i
    fin_cases i <;> rfl
  have hbounds : 3 ≤ a 0 ∧ a 0 < a 1 ∧ a 1 ≤ (a 0 + 1).choose 2 - 1 := by
    have ha' : IsFlipSeq ![a 0, a 1] := ha_eq ▸ ha
    exact bounds_of_isTwoFlipSeq ha'
  have hold := minFlipOrder_twoFlip_le_oldBound hbounds.1 hbounds.2.1 hbounds.2.2
  rw [← ha_eq] at hold
  set t := Nat.floor ((5 + Real.sqrt (1 + 8 * (((a 1 : ℝ)) - a 0))) / 2)
  have ht_le : t ≤ 3 + 2 * (a 1 - a 0) := floor_oldBound_t_le hbounds.2.1.le
  have hch_le : (a 0 + 1).choose 2 ≤ (a 0 + 1) ^ 2 := by
    have h2 : 2 * (a 0 + 1).choose 2 = (a 0 + 1) * a 0 := by
      simpa [Nat.add_sub_cancel] using two_mul_choose_two (a 0 + 1)
    nlinarith
  have ha1_le : a 1 ≤ (a 0 + 1) ^ 2 := by omega
  have ht_le' : t ≤ 3 + 2 * (a 0 + 1) ^ 2 := by omega
  have hsub_le : a 1 + a 0 + 1 - t ≤ (a 0 + 1) ^ 2 + a 0 + 1 := by omega
  have hmul_le : 2 * (a 1 + a 0 + 1 - t) * t ≤
      2 * ((a 0 + 1) ^ 2 + a 0 + 1) * (3 + 2 * (a 0 + 1) ^ 2) := by
    gcongr
  have heval :
      (2 * ((Polynomial.X + 1) ^ 2 + Polynomial.X + 1) *
        (Polynomial.C 3 + 2 * (Polynomial.X + 1) ^ 2)).eval (a ⟨1 - 1, by decide⟩) =
        2 * ((a 0 + 1) ^ 2 + a 0 + 1) * (3 + 2 * (a 0 + 1) ^ 2) := by
    have h2nat : ((2 : ℕ[X])).eval (a 0) = 2 := by
      rw [show (2 : ℕ[X]) = Polynomial.C 2 from rfl, Polynomial.eval_C]
    simp only [Nat.sub_self, Fin.zero_eta, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
      h2nat]
  rw [heval]
  exact hold.trans hmul_le

/-- First Section 5 open problem: for a given `k ≥ 4`, whether there exists a smallest integer
`p` with `k / 4 ≤ p ≤ k` (i.e. `k ≤ 4 * p` and `p ≤ k`) such that `minFlipOrder a` is
polynomially bounded in `a (p - 1)` on `k`-flip sequences. -/
@[nolint defsWithUnderscore]
def PolyBoundedFlipOrderPrefixProblem (k : ℕ) : Prop :=
  ∃ p : ℕ, k ≤ 4 * p ∧ p ≤ k ∧ IsPolyBoundedFlipPrefix k p ∧
    ∀ p' : ℕ, k ≤ 4 * p' → p' ≤ k → IsPolyBoundedFlipPrefix k p' → p ≤ p'

lemma polyBoundedFlipOrderPrefixProblem_def (k : ℕ) :
    PolyBoundedFlipOrderPrefixProblem k =
      (∃ p : ℕ, k ≤ 4 * p ∧ p ≤ k ∧ IsPolyBoundedFlipPrefix k p ∧
        ∀ p' : ℕ, k ≤ 4 * p' → p' ≤ k → IsPolyBoundedFlipPrefix k p' → p ≤ p') := by
  rfl

/-- Second Section 5 open problem setup (`sections/section5.tex`): predicate stating that a
threshold function `R : ℕ → ℕ` lies in the admissible `2`-flip range
`b < R b ≤ (b + 1).choose 2 - 1` for all sufficiently large `b ≥ 3` and satisfies
`h(b, r) = Θ(b + r)` uniformly across `b < r ≤ R b`. -/
@[nolint defsWithUnderscore]
def IsThetaSumTwoFlipOrderRange (R : ℕ → ℕ) : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ b₀ : ℕ, 3 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b →
    b < R b ∧ R b ≤ (b + 1).choose 2 - 1 ∧
    ∀ r : ℕ, b < r → r ≤ R b →
      c₁ * ((b + r : ℕ) : ℝ) ≤ (minFlipOrder ![b, r] : ℝ) ∧
      (minFlipOrder ![b, r] : ℝ) ≤ c₂ * ((b + r : ℕ) : ℝ)

lemma isThetaSumTwoFlipOrderRange_def (R : ℕ → ℕ) :
    IsThetaSumTwoFlipOrderRange R =
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ b₀ : ℕ, 3 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b →
        b < R b ∧ R b ≤ (b + 1).choose 2 - 1 ∧
        ∀ r : ℕ, b < r → r ≤ R b →
          c₁ * ((b + r : ℕ) : ℝ) ≤ (minFlipOrder ![b, r] : ℝ) ∧
          (minFlipOrder ![b, r] : ℝ) ≤ c₂ * ((b + r : ℕ) : ℝ)) := by
  rfl

/-- Pointwise threshold predicate for Section 5 Problem 2 (`sections/section5.tex`):
`b < R b ≤ (b + 1).choose 2 - 1` and `h(b, R b) = Θ(b + R b)` for all sufficiently large `b ≥ 3`. -/
@[nolint defsWithUnderscore]
def IsThetaSumTwoFlipOrderAt (R : ℕ → ℕ) : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ b₀ : ℕ, 3 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b →
    b < R b ∧ R b ≤ (b + 1).choose 2 - 1 ∧
    c₁ * ((b + R b : ℕ) : ℝ) ≤ (minFlipOrder ![b, R b] : ℝ) ∧
    (minFlipOrder ![b, R b] : ℝ) ≤ c₂ * ((b + R b : ℕ) : ℝ)

lemma isThetaSumTwoFlipOrderAt_def (R : ℕ → ℕ) :
    IsThetaSumTwoFlipOrderAt R =
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ b₀ : ℕ, 3 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b →
        b < R b ∧ R b ≤ (b + 1).choose 2 - 1 ∧
        c₁ * ((b + R b : ℕ) : ℝ) ≤ (minFlipOrder ![b, R b] : ℝ) ∧
        (minFlipOrder ![b, R b] : ℝ) ≤ c₂ * ((b + R b : ℕ) : ℝ)) := by
  rfl

theorem IsThetaSumTwoFlipOrderRange.to_at {R : ℕ → ℕ} (h : IsThetaSumTwoFlipOrderRange R) :
    IsThetaSumTwoFlipOrderAt R := by
  rcases h with ⟨c₁, c₂, hc₁, hc₂, b₀, hb₀, hR⟩
  refine ⟨c₁, c₂, hc₁, hc₂, b₀, hb₀, fun b hb ↦ ?_⟩
  obtain ⟨hgt, hle, hrange⟩ := hR b hb
  exact ⟨hgt, hle, hrange (R b) hgt le_rfl⟩

/-- For a linear upper-bound constant `C : ℝ` and blue degree `b : ℕ`, the largest admissible
red degree `r` (`b < r ≤ (b + 1).choose 2 - 1`) realizing `h(b, r) ≤ C * (b + r)`
(and `0` if no such `r` exists). -/
@[nolint defsWithUnderscore]
noncomputable def maxLinearTwoFlipRed (C : ℝ) (b : ℕ) : ℕ :=
  sSup {r : ℕ | b < r ∧ r ≤ (b + 1).choose 2 - 1 ∧
    (minFlipOrder ![b, r] : ℝ) ≤ C * ((b + r : ℕ) : ℝ)}

lemma maxLinearTwoFlipRed_def (C : ℝ) (b : ℕ) :
    maxLinearTwoFlipRed C b =
      sSup {r : ℕ | b < r ∧ r ≤ (b + 1).choose 2 - 1 ∧
        (minFlipOrder ![b, r] : ℝ) ≤ C * ((b + r : ℕ) : ℝ)} := by
  rfl

/-- Second Section 5 open problem (`sections/section5.tex`): characterizes `R : ℕ → ℕ` as the
asymptotically largest admissible threshold function for which `h(b, r) = Θ(b + r)` across
`3 ≤ b < r ≤ R b`. -/
@[nolint defsWithUnderscore]
def LinearTwoFlipRangeProblem (R : ℕ → ℕ) : Prop :=
  IsThetaSumTwoFlipOrderRange R ∧
    ∀ R' : ℕ → ℕ, IsThetaSumTwoFlipOrderRange R' → ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → R' b ≤ R b

lemma linearTwoFlipRangeProblem_def (R : ℕ → ℕ) :
    LinearTwoFlipRangeProblem R =
      (IsThetaSumTwoFlipOrderRange R ∧
        ∀ R' : ℕ → ℕ, IsThetaSumTwoFlipOrderRange R' → ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → R' b ≤ R b) := by
  rfl

/-- Unconditional linear lower bound `b + r < h(b, r)` for every admissible `2`-flip pair
`3 ≤ b < r ≤ (b + 1).choose 2 - 1`. -/
theorem add_lt_minFlipOrder_twoFlip {b r : ℕ} (hb : 3 ≤ b) (hbr : b < r)
    (hr : r ≤ (b + 1).choose 2 - 1) : b + r < minFlipOrder ![b, r] := by
  have hseq : IsFlipSeq ![b, r] := exists_twoFlipGraph_of_bounds hb hbr hr
  simpa [Fin.sum_univ_two] using lt_minFlipOrder hseq

/-- Linear upper bound `h(b, r) ≤ 14 * (b + r)` deduced from Theorem 3.1 (`newBound`,
`sections/section3.tex:5`) for all `4 ≤ b < r < b + 2 * ((b + 2) / 6) ^ 2`. -/
theorem minFlipOrder_twoFlip_le_fourteen_mul_add {b r : ℕ} (hb : 4 ≤ b) (hbr : b < r)
    (hr : r < b + 2 * ((b + 2) / 6) ^ 2) : minFlipOrder ![b, r] ≤ 14 * (b + r) := by
  have hnew := minFlipOrder_twoFlip_le_newBound hb hbr hr
  dsimp only at hnew
  have hlam : max 1 (b % 2 + r % 2) ≤ 2 := by omega
  have hterm : 2 + r / 2 + (b + 2) / 2 - 2 * ((b + 2) / 6) ≤ 3 + r / 2 + b / 2 := by omega
  have hmul : 8 * max 1 (b % 2 + r % 2) *
      (2 + r / 2 + (b + 2) / 2 - 2 * ((b + 2) / 6)) ≤ 8 * 2 * (3 + r / 2 + b / 2) := by
    gcongr
  omega

/-- For `b ≥ 4`, the Theorem 3.1 (`newBound`) upper endpoint `b + 2 * ((b + 2) / 6) ^ 2 - 1`
lies strictly above `b` and at most `(b + 1).choose 2 - 1`. -/
theorem newBound_range_le_choose_sub_one {b : ℕ} (hb : 4 ≤ b) :
    b < b + 2 * ((b + 2) / 6) ^ 2 - 1 ∧
      b + 2 * ((b + 2) / 6) ^ 2 - 1 ≤ (b + 1).choose 2 - 1 := by
  have hq : 1 ≤ (b + 2) / 6 := by omega
  have hsq : 1 ≤ ((b + 2) / 6) ^ 2 := by nlinarith
  have h6 : 6 * ((b + 2) / 6) ≤ b + 2 := Nat.mul_div_le (b + 2) 6
  have h36 : 36 * ((b + 2) / 6) ^ 2 ≤ (b + 2) ^ 2 := by nlinarith
  have hch : 2 * (b + 1).choose 2 = (b + 1) * b := by
    simpa [Nat.add_sub_cancel] using two_mul_choose_two (b + 1)
  have hquad : 18 * b + (b + 2) ^ 2 ≤ 9 * ((b + 1) * b) := by nlinarith
  have hbound : 2 * ((b + 2) / 6) ^ 2 ≤ (b + 1).choose 2 - b := by omega
  omega

/-- Theorem 3.1 (`newBound`, `sections/section3.tex:5`) witnesses `IsThetaSumTwoFlipOrderRange`
up to `b + 2 * ((b + 2) / 6) ^ 2 - 1`. -/
theorem isThetaSumTwoFlipOrderRange_newBound :
    IsThetaSumTwoFlipOrderRange (fun b ↦ b + 2 * ((b + 2) / 6) ^ 2 - 1) := by
  refine ⟨1, 14, by norm_num, by norm_num, 4, by omega, fun b hb ↦ ?_⟩
  obtain ⟨hgt, hle_ch⟩ := newBound_range_le_choose_sub_one hb
  refine ⟨hgt, hle_ch, fun r hbr hr ↦ ⟨?_, ?_⟩⟩
  · have hlt : b + r < minFlipOrder ![b, r] :=
      add_lt_minFlipOrder_twoFlip (by omega) hbr (hr.trans hle_ch)
    have hle_real : ((b + r : ℕ) : ℝ) ≤ (minFlipOrder ![b, r] : ℝ) := by exact_mod_cast hlt.le
    simpa using hle_real
  · dsimp only at hr
    have hle_nat : minFlipOrder ![b, r] ≤ 14 * (b + r) :=
      minFlipOrder_twoFlip_le_fourteen_mul_add hb hbr (by omega)
    have hle_real : (minFlipOrder ![b, r] : ℝ) ≤ ((14 * (b + r) : ℕ) : ℝ) := by
      exact_mod_cast hle_nat
    simpa [Nat.cast_mul] using hle_real

/-- `maxLinearTwoFlipRed C b` never exceeds `(b + 1).choose 2 - 1`. -/
theorem maxLinearTwoFlipRed_le_choose (C : ℝ) (b : ℕ) :
    maxLinearTwoFlipRed C b ≤ (b + 1).choose 2 - 1 := by
  rw [maxLinearTwoFlipRed_def]
  exact csSup_le' fun r hr ↦ hr.2.1

/-- Any admissible `r` satisfying `minFlipOrder ![b, r] ≤ C * (b + r)` satisfies
`r ≤ maxLinearTwoFlipRed C b`. -/
theorem le_maxLinearTwoFlipRed {C : ℝ} {b r : ℕ} (hbr : b < r)
    (hr : r ≤ (b + 1).choose 2 - 1)
    (hlin : (minFlipOrder ![b, r] : ℝ) ≤ C * ((b + r : ℕ) : ℝ)) :
    r ≤ maxLinearTwoFlipRed C b := by
  rw [maxLinearTwoFlipRed_def]
  exact le_csSup ⟨(b + 1).choose 2 - 1, fun _ hx ↦ hx.2.1⟩ ⟨hbr, hr, hlin⟩

/-- For any `C ≥ 14` and `b ≥ 4`, `maxLinearTwoFlipRed C b` is at least
`b + 2 * ((b + 2) / 6) ^ 2 - 1`. -/
theorem newBound_le_maxLinearTwoFlipRed {C : ℝ} (hC : 14 ≤ C) {b : ℕ} (hb : 4 ≤ b) :
    b + 2 * ((b + 2) / 6) ^ 2 - 1 ≤ maxLinearTwoFlipRed C b := by
  obtain ⟨hgt, hle_ch⟩ := newBound_range_le_choose_sub_one hb
  set r := b + 2 * ((b + 2) / 6) ^ 2 - 1
  refine le_maxLinearTwoFlipRed hgt hle_ch ?_
  have hle14 : minFlipOrder ![b, r] ≤ 14 * (b + r) :=
    minFlipOrder_twoFlip_le_fourteen_mul_add hb hgt (by dsimp [r]; omega)
  have hle_real : (minFlipOrder ![b, r] : ℝ) ≤ 14 * ((b + r : ℕ) : ℝ) := by
    have h1 : (minFlipOrder ![b, r] : ℝ) ≤ ((14 * (b + r) : ℕ) : ℝ) := by exact_mod_cast hle14
    simpa [Nat.cast_mul] using h1
  exact hle_real.trans (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _))

/-- Supplementary extremal invariant (motivating the abelian Cayley constructions in Section 3
and the Section 5 remark on non-Abelian sum-free sets): the maximum cardinality of a subset
`S ⊆ Γ` of a finite abelian group `Γ` that is both sum-free and inverse-closed. -/
@[nolint defsWithUnderscore]
noncomputable def maxSumFreeInvClosedCard (Γ : Type*) [AddCommGroup Γ] [Finite Γ] : ℕ :=
  let _ : Fintype Γ := Fintype.ofFinite Γ
  have _ := Classical.propDecidable
  Finset.univ.sup fun S : Finset Γ ↦
    if (S : Set Γ).IsSumFree ∧ -(S : Set Γ) = S then S.card else 0

lemma maxSumFreeInvClosedCard_def (Γ : Type*) [AddCommGroup Γ] [Finite Γ] :
    maxSumFreeInvClosedCard Γ =
      let _ : Fintype Γ := Fintype.ofFinite Γ
      have _ := Classical.propDecidable
      Finset.univ.sup fun S : Finset Γ ↦
        if (S : Set Γ).IsSumFree ∧ -(S : Set Γ) = S then S.card else 0 := by
  rfl

/-- Any sum-free inverse-closed subset `S ⊆ Γ` satisfies `S.ncard ≤ maxSumFreeInvClosedCard Γ`. -/
theorem ncard_le_maxSumFreeInvClosedCard {Γ : Type*} [AddCommGroup Γ] [Finite Γ]
    {S : Set Γ} (hS : S.IsSumFree) (hneg : -S = S) :
    S.ncard ≤ maxSumFreeInvClosedCard Γ := by
  let _ : Fintype Γ := Fintype.ofFinite Γ
  let S_fin : Finset Γ := S.toFinite.toFinset
  have hcoe : (S_fin : Set Γ) = S := S.toFinite.coe_toFinset
  have hcard : S.ncard = S_fin.card := by
    rw [← hcoe, Set.ncard_coe_finset]
  rw [hcard, maxSumFreeInvClosedCard_def]
  have hle := Finset.le_sup (f := fun T : Finset Γ ↦
    @ite _ ((T : Set Γ).IsSumFree ∧ -(T : Set Γ) = T) (Classical.propDecidable _) T.card 0)
    (Finset.mem_univ S_fin)
  split_ifs at hle with hcond
  · exact hle
  · exact absurd ⟨hcoe.symm ▸ hS, by simpa [hcoe] using hneg⟩ hcond

/-- Every finite abelian group admits a sum-free inverse-closed subset realizing
`maxSumFreeInvClosedCard Γ`. -/
theorem exists_isSumFree_invClosed_ncard_eq (Γ : Type*) [AddCommGroup Γ] [Finite Γ] :
    ∃ S : Set Γ, S.IsSumFree ∧ -S = S ∧ S.ncard = maxSumFreeInvClosedCard Γ := by
  let _ : Fintype Γ := Fintype.ofFinite Γ
  obtain ⟨S_fin, _, heq⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (Finset Γ)) Finset.univ_nonempty
    (fun T : Finset Γ ↦
      @ite _ ((T : Set Γ).IsSumFree ∧ -(T : Set Γ) = T) (Classical.propDecidable _) T.card 0)
  rw [maxSumFreeInvClosedCard_def]
  dsimp only
  rw [heq]
  split_ifs with hcond
  · exact ⟨(S_fin : Set Γ), hcond.1, hcond.2, Set.ncard_coe_finset S_fin⟩
  · exact ⟨∅, Set.isSumFree_empty, by simp, Set.ncard_empty _⟩

/-- In every finite abelian group `Γ`, every sum-free subset `S` satisfies
`2 * S.ncard ≤ Nat.card Γ`, and hence `2 * maxSumFreeInvClosedCard Γ ≤ Nat.card Γ`. -/
theorem two_mul_maxSumFreeInvClosedCard_le_card (Γ : Type*) [AddCommGroup Γ] [Finite Γ] :
    2 * maxSumFreeInvClosedCard Γ ≤ Nat.card Γ := by
  obtain ⟨S, hS, _, hcard⟩ := exists_isSumFree_invClosed_ncard_eq Γ
  rw [← hcard]
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have hdisj : Disjoint S ((x + ·) '' S) := by
      rw [Set.disjoint_left]
      rintro y hy ⟨z, hz, rfl⟩
      exact hS hx hz hy
    have himg : ((x + ·) '' S).ncard = S.ncard :=
      Set.ncard_image_of_injective S (add_right_injective x)
    have hunion : (S ∪ (x + ·) '' S).ncard = 2 * S.ncard := by
      rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), himg, two_mul]
    have hle : (S ∪ (x + ·) '' S).ncard ≤ Nat.card Γ := by
      rw [← Set.ncard_univ Γ]
      exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
    omega

/-- Explicit sum-free inverse-closed interval construction in `ZMod n` (`n ≥ 5`) giving a linear
lower bound on `maxSumFreeInvClosedCard (ZMod n)`. -/
theorem zmod_maxSumFreeInvClosedCard_ge {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    2 * ((n - 1) / 3 - (n - 1) / 6) ≤ maxSumFreeInvClosedCard (ZMod n) := by
  let m : ℕ := (n - 1) / 6 + 1
  let l : ℕ := (n - 1) / 3
  have hm0 : 0 < m := by dsimp [m]; omega
  have hml : m ≤ l := by dsimp [m, l]; omega
  have hl2m : l < 2 * m := by dsimp [m, l]; omega
  have h3ln : 3 * l < n := by dsimp [l]; omega
  have hsf : (natInterval n m l ∪ -natInterval n m l).IsSumFree :=
    isSumFree_natInterval_union_neg hl2m h3ln
  have hneg : -(natInterval n m l ∪ -natInterval n m l) =
      natInterval n m l ∪ -natInterval n m l :=
    neg_natInterval_union_neg n m l
  have hcard : (natInterval n m l ∪ -natInterval n m l).ncard = 2 * (l - m + 1) := by
    rw [ncard_natInterval_union_neg hm0 (by omega), ncard_natInterval hml (by omega)]
  have hle := ncard_le_maxSumFreeInvClosedCard hsf hneg
  rw [hcard] at hle
  have hsub : l - m + 1 = (n - 1) / 3 - (n - 1) / 6 := by
    dsimp [m, l]
    omega
  rwa [hsub] at hle

end ConcludingRemarks

end Papers.arxiv_2401_02315
