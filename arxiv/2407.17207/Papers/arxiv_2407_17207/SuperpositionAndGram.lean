module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kapil Goswami, Gagan Anekonda Veereshi,
   Peter Schmelcher, Rick Mukherjee, "Solving The Travelling Salesman Problem Using A Single
   Qubit", arXiv:2407.17207v1, https://arxiv.org/abs/2407.17207, DOI:
   https://doi.org/10.1088/2058-9565/ae1e9a. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17207.BlochEncoding
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Superposition Expansion, Routing-Chart Counts, and Gram System Analysis

Formalizes Section 2.3 Step III(b) of *Solving The Travelling Salesman Problem Using A Single
Qubit* (`arXiv:2407.17207v1`, `main.tex:223–316`), including the exact combinatorial count of
independent rotation operators, the layer-`L₁` superposition identity, and rigorous analysis
(both positive and negative) of the deviation states `|P_{22}^j⟩` and penultimate-layer Gram
system `ℰ X = K`.

## Main results

* `layer1_superposition_eq`: exact linear expansion of the layer-`L₁` superposition state
  `(∑ α_{1j} U^u_{11-1j}) |P_{11}⟩ = ∑ α_{1j} |P_{1j}⟩` (`main.tex:228–241`, Eq. `g1`).
* `card_upOperatorIndex`, `card_routingOpIndex`: exact counts `(N - 1)(2 + (N - 2)²)` of up
  operators and `2(N - 1)(2 + (N - 2)²)` of all independent rotation operators (`main.tex:275`,
  `36` for `N = 4`, `88` for `N = 5`, `408` up-operators for `N = 9`).
* `down_rotation_maps_P12_to_P22`, `down_rotation_off_meridian`: proves that the geodesic down
  rotation `U^d_{12-22}` sends `|P_{12}⟩` to `|P_{22}⟩`, while for `s_{1j} ≠ s_{12}` and
  `0 < s_{12} < π/2` the rotated state `U^d_{12-22} |P_{1j}⟩` does **not** lie on the meridian
  `P_{22} - P_0` (formalizing a discrepancy in `main.tex:257–265`, Eq. (12)).
* `penultimateGramMatrix_isHermitian`, `penultimateGramMatrix_posSemidef`,
  `penultimateGramMatrix_mulVec_of_eq`, `eq_of_penultimateGramMatrix_mulVec`: Hermitian
  positive-semidefinite Gram structure and exact equivalence between `ℰ X = K` and
  `∑ X_k |P_{k1}⟩ = |g⟩`.
* `gram_invertible_three_cities`, `cityState_northPole_of_pi_div_two`,
  `gram_degenerate_at_north_pole`, `overcomplete_span_ge_four`: for `N = 3`, `{|P_{21}⟩, |P_{31}⟩}`
  is a basis of `ℂ²` and `ℰ` is invertible (sharp at `π/2`); for `N ≥ 4`,
  `{|P_{21}⟩, ..., |P_{N1}⟩}` spans `ℂ²`.
* `penultimateGramMatrix_rank_le_two`, `det_penultimateGramMatrix_eq_zero`,
  `gram_system_nonunique_ge_four`, `gram_ordering_not_determined`: for **every** `N ≥ 4`,
  `rank(ℰ) ≤ 2`, `det(ℰ) = 0` unconditionally, `ℰ X = K` has infinitely many solutions, and
  for any generic state `|g⟩` the descending order of `|X_j|²` is not determined by `ℰ X = K`
  (formalizing a discrepancy in `main.tex:309–312`).
-/

public section

open Matrix Complex
open scoped ComplexConjugate ComplexOrder InnerProductSpace

namespace Papers.arxiv_2407_17207

/-! ### Layer-`L₁` Superposition Expansion (Eq. `g1`) -/

/-- Exact superposition expansion at layer `L₁`: applying `∑_{j ≠ i} α_j U^u_{ii-ij}` to the
equator city state `|P_{ii}⟩` yields `∑_{j ≠ i} α_j |P_{ij}⟩` (`main.tex:228–241`, Eq. `g1`). -/
theorem layer1_superposition_eq {N : ℕ} (B : Fin N → Fin N → ℝ) (i : Fin N) (α : Fin N → ℂ) :
    WithLp.toLp 2
      ((∑ j ∈ Finset.univ.erase i,
          α j • pauliRotOp (B i j) (meridianAxis (equatorAzimuth N i))) *ᵥ
        (cityState B i i).ofLp) =
      ∑ j ∈ Finset.univ.erase i, α j • cityState B i j := by
  have hsum :
      ((∑ j ∈ Finset.univ.erase i,
          α j • pauliRotOp (B i j) (meridianAxis (equatorAzimuth N i))) *ᵥ
        (cityState B i i).ofLp) =
        ∑ j ∈ Finset.univ.erase i,
          α j • (pauliRotOp (B i j) (meridianAxis (equatorAzimuth N i)) *ᵥ
            (cityState B i i).ofLp) := by
    rw [Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mulVec]
  rw [hsum]
  ext a
  have hmap :
      (WithLp.toLp 2 (∑ j ∈ Finset.univ.erase i,
          α j • (pauliRotOp (B i j) (meridianAxis (equatorAzimuth N i)) *ᵥ
            (cityState B i i).ofLp))).ofLp a =
        ∑ j ∈ Finset.univ.erase i,
          (α j • WithLp.toLp 2 (pauliRotOp (B i j) (meridianAxis (equatorAzimuth N i)) *ᵥ
            (cityState B i i).ofLp)).ofLp a := by
    simp
  rw [hmap]
  have hmap2 :
      (∑ j ∈ Finset.univ.erase i, α j • cityState B i j).ofLp a =
        ∑ j ∈ Finset.univ.erase i, (α j • cityState B i j).ofLp a := by
    simp
  rw [hmap2]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : i ≠ j := (Finset.mem_erase.1 hj).1.symm
  rw [pauliRotOp_up_cityState B hne]

/-! ### Routing Chart Operator Counts (`main.tex:275, 367, 416`) -/

/-- Explicit equivalence exhibiting the finite cardinality of `UpOperatorIndex N`. -/
def upOperatorIndexEquiv (N : ℕ) :
    UpOperatorIndex N ≃
      (Fin (N - 1) ⊕ (Fin (N - 2) × Fin (N - 1) × Fin (N - 2)) ⊕ Fin (N - 1)) where
  toFun
    | .initial j => Sum.inl j
    | .middle l i j => Sum.inr (Sum.inl (l, i, j))
    | .final j => Sum.inr (Sum.inr j)
  invFun
    | Sum.inl j => .initial j
    | Sum.inr (Sum.inl (l, i, j)) => .middle l i j
    | Sum.inr (Sum.inr j) => .final j
  left_inv
    | .initial _ => rfl
    | .middle _ _ _ => rfl
    | .final _ => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr (Sum.inl (_, _, _)) => rfl
    | Sum.inr (Sum.inr _) => rfl

/-- Canonical `Fintype` instance on `UpOperatorIndex N`. -/
instance instFintypeUpOperatorIndex (N : ℕ) : Fintype (UpOperatorIndex N) :=
  Fintype.ofEquiv _ (upOperatorIndexEquiv N).symm

/-- Exact count of independent up-rotation operators `U^u` in the `N`-city routing chart:
`(N - 1)(2 + (N - 2)²)` (`main.tex:275, 367, 416`). -/
theorem card_upOperatorIndex (N : ℕ) :
    Fintype.card (UpOperatorIndex N) = (N - 1) * (2 + (N - 2) ^ 2) := by
  rw [Fintype.card_congr (upOperatorIndexEquiv N)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Exact count of all independent rotation operators (`U^u` and `U^d`) in the `N`-city routing
chart: `2(N - 1)(2 + (N - 2)²)` (`main.tex:275`). -/
theorem card_routingOpIndex (N : ℕ) :
    Fintype.card (RoutingOpIndex N) = 2 * (N - 1) * (2 + (N - 2) ^ 2) := by
  simp only [Fintype.card_prod, Fintype.card_bool, card_upOperatorIndex]
  ring

/-- Concrete routing-chart operator counts stated in the paper (`main.tex:275, 367, 416`):
36 total operators for `N = 4`, 88 total (44 up) for `N = 5`, and 408 up-operators for `N = 9`. -/
theorem routingOp_paper_counts :
    Fintype.card (RoutingOpIndex 4) = 36 ∧
      Fintype.card (RoutingOpIndex 5) = 88 ∧
      Fintype.card (UpOperatorIndex 5) = 44 ∧
      Fintype.card (UpOperatorIndex 9) = 408 := by
  simp [card_upOperatorIndex]

/-! ### Deviation States `|P_{22}^j⟩` and Down-Rotation Analysis (`main.tex:257–265`) -/

/-- For a 4-city equidistant equator encoding (`φ_0 = 0`, `φ_1 = π/2`), the geodesic down-rotation
axis from `P_{12}` to `P_{22}` is `(-sin s_{12}, 0, cos s_{12})`, which is a unit vector. -/
theorem downAxis4_dot_self (s : ℝ) :
    (![-Real.sin s, 0, Real.cos s] : Fin 3 → ℝ) ⬝ᵥ ![-Real.sin s, 0, Real.cos s] = 1 := by
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, add_zero, neg_mul, mul_neg, neg_neg]
  have h := Real.cos_sq_add_sin_sq s
  nlinarith

/-- For a 4-city equidistant encoding, the down-rotation `U(π/2, n_{12-22})` maps the Bloch
vector of `|P_{12}⟩` (`cityState B 0 1`) exactly to `|P_{22}⟩` (`cityState B 1 1`). -/
theorem down_rotation_maps_P12_to_P22 (B : Fin 4 → Fin 4 → ℝ) :
    blochVector (WithLp.toLp 2
      (pauliRotOp (Real.pi / 2) ![-Real.sin (B 0 1), 0, Real.cos (B 0 1)] *ᵥ
        (cityState B 0 1).ofLp)) =
      blochVector (cityState B 1 1) := by
  have hnorm : ‖cityState B 0 1‖ = 1 := by
    rw [cityState_ne B (by decide : (0 : Fin 4) ≠ 1)]
    exact norm_blochState _ _
  rw [blochVector_pauliRotOp_mulVec (Real.pi / 2) (downAxis4_dot_self _) hnorm,
    blochVector_cityState_ne B (by decide : (0 : Fin 4) ≠ 1),
    blochVector_cityState_self]
  have hφ0 : equatorAzimuth 4 0 = 0 := by simp [equatorAzimuth_eq]
  have hφ1 : equatorAzimuth 4 1 = Real.pi / 2 := by
    simp [equatorAzimuth_eq]
    ring
  rw [hφ0, hφ1]
  ext k
  fin_cases k
  · simp only [Real.cos_pi_div_two, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Real.cos_zero,
      mul_one, Real.sin_zero, mul_zero, zero_smul, Real.sin_pi_div_two, one_smul, zero_add,
      sub_zero, dotProduct_cons, head_cons, neg_mul, tail_cons, dotProduct_of_isEmpty, add_zero,
      one_mul, smul_cons, smul_eq_mul, mul_neg, smul_empty, Fin.zero_eta, Pi.add_apply,
      cons_val_zero, crossProduct, LinearMap.mk₂_apply, cons_val_one, cons_val]
    ring
  · simp [crossProduct, dotProduct, Fin.sum_univ_three, Real.cos_pi_div_two,
      Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero]
    have h := Real.cos_sq_add_sin_sq (B 0 1)
    nlinarith
  · simp only [Real.cos_pi_div_two, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Real.cos_zero,
      mul_one, Real.sin_zero, mul_zero, zero_smul, Real.sin_pi_div_two, one_smul, zero_add,
      sub_zero, dotProduct_cons, head_cons, neg_mul, tail_cons, dotProduct_of_isEmpty, add_zero,
      one_mul, smul_cons, smul_eq_mul, mul_neg, smul_empty, Fin.reduceFinMk, Pi.add_apply,
      cons_val_zero, cons_val_one, cons_val, crossProduct, LinearMap.mk₂_apply]
    ring

/-- Exact Bloch vector of `U^d_{12-22} |P_{1j}⟩` in the 4-city equidistant encoding (`j ≠ 0`). -/
theorem down_rotation_P1j_blochVector (B : Fin 4 → Fin 4 → ℝ) {j : Fin 4} (hj : (0 : Fin 4) ≠ j) :
    blochVector (WithLp.toLp 2
      (pauliRotOp (Real.pi / 2) ![-Real.sin (B 0 1), 0, Real.cos (B 0 1)] *ᵥ
        (cityState B 0 j).ofLp)) =
      ![-Real.sin (B 0 j - B 0 1) * Real.sin (B 0 1),
        Real.cos (B 0 j - B 0 1),
        Real.sin (B 0 j - B 0 1) * Real.cos (B 0 1)] := by
  have hnorm : ‖cityState B 0 j‖ = 1 := by
    rw [cityState_ne B hj]
    exact norm_blochState _ _
  rw [blochVector_pauliRotOp_mulVec (Real.pi / 2) (downAxis4_dot_self _) hnorm,
    blochVector_cityState_ne B hj]
  have hφ0 : equatorAzimuth 4 0 = 0 := by simp [equatorAzimuth_eq]
  rw [hφ0]
  ext k
  fin_cases k
  · have hk : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
    rw [hk]
    simp [crossProduct, dotProduct, Fin.sum_univ_three, Real.cos_pi_div_two,
      Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero, Real.sin_sub]
    ring
  · have hk : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
    rw [hk]
    simp [crossProduct, dotProduct, Fin.sum_univ_three, Real.cos_pi_div_two,
      Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero, Real.cos_sub]
    ring
  · have hk : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    rw [hk]
    simp only [Real.cos_pi_div_two, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Real.cos_zero,
      mul_one, Real.sin_zero, mul_zero, zero_smul, Real.sin_pi_div_two, one_smul, zero_add,
      sub_zero, dotProduct_cons, head_cons, neg_mul, tail_cons, dotProduct_of_isEmpty, add_zero,
      one_mul, smul_cons, smul_eq_mul, mul_neg, smul_empty, Pi.add_apply, cons_val_zero,
      cons_val_one, cons_val, Real.sin_sub, crossProduct, LinearMap.mk₂_apply]
    ring

/-- **Formalization note (`main.tex:257–265`, Eq. (12))**: in the 4-city equidistant encoding,
whenever `0 < B 0 1 < π/2` and `0 ≤ B 0 j ≤ π/2` with `B 0 j ≠ B 0 1`, the rotated state
`U^d_{12-22} |P_{1j}⟩` has nonzero `x`-coordinate `-sin(B 0 j - B 0 1) sin(B 0 1) ≠ 0`, so it
does **not** lie on the meridian connecting `P_{22}` (`φ = π/2`) to the pole `P_0` (which has
`x = 0` identically). -/
theorem down_rotation_off_meridian (B : Fin 4 → Fin 4 → ℝ) {j : Fin 4} (hj : (0 : Fin 4) ≠ j)
    (hs12_pos : 0 < B 0 1) (hs12_lt : B 0 1 < Real.pi / 2)
    (hs1j_lo : 0 ≤ B 0 j) (hs1j_hi : B 0 j ≤ Real.pi / 2) (hne : B 0 j ≠ B 0 1) :
    ∀ ξ : ℝ,
      blochVector (WithLp.toLp 2
        (pauliRotOp (Real.pi / 2) ![-Real.sin (B 0 1), 0, Real.cos (B 0 1)] *ᵥ
          (cityState B 0 j).ofLp)) ≠
        blochVector (blochState ξ (equatorAzimuth 4 1)) := by
  intro ξ h
  rw [down_rotation_P1j_blochVector B hj, blochVector_blochState] at h
  have hφ1 : equatorAzimuth 4 1 = Real.pi / 2 := by
    simp [equatorAzimuth_eq]
    ring
  rw [hφ1] at h
  have h0 := congrFun h 0
  simp only [Matrix.cons_val_zero, Real.cos_pi_div_two, mul_zero] at h0
  have hsin12 : Real.sin (B 0 1) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hs12_pos (by linarith [Real.pi_pos])).ne'
  have hsin_diff : Real.sin (B 0 j - B 0 1) ≠ 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hneg : Real.sin (B 0 1 - B 0 j) > 0 :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
      have : Real.sin (B 0 j - B 0 1) = -Real.sin (B 0 1 - B 0 j) := by
        rw [← Real.sin_neg]; congr 1; ring
      linarith
    · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).ne'
  have hprod : Real.sin (B 0 j - B 0 1) * Real.sin (B 0 1) ≠ 0 :=
    mul_ne_zero hsin_diff hsin12
  exact hprod (by linarith)

/-! ### Penultimate-Layer Gram System `ℰ X = K` (Eqs. `EXK`, `MEQ`) -/

/-- The penultimate-layer Gram matrix `ℰ` is Hermitian (`main.tex:292–297`). -/
theorem penultimateGramMatrix_isHermitian {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → ℝ) :
    (penultimateGramMatrix B).IsHermitian := by
  ext j k
  simp [Matrix.conjTranspose_apply, RCLike.star_def, inner_conj_symm]

/-- Quadratic form identity `star X ⬝ᵥ (ℰ *ᵥ X) = ‖∑ k, X k • |P_{k1}⟩‖²`. -/
theorem star_dotProduct_penultimateGramMatrix_mulVec {n : ℕ}
    (B : Fin (n + 1) → Fin (n + 1) → ℝ) (X : Fin n → ℂ) :
    star X ⬝ᵥ (penultimateGramMatrix B *ᵥ X) =
      ((‖∑ k : Fin n, X k • cityState B k.succ 0‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Matrix.mulVec, penultimateGramMatrix_apply, Pi.star_apply]
  calc ∑ j : Fin n, star (X j) * ∑ k : Fin n, ⟪cityState B j.succ 0, cityState B k.succ 0⟫_ℂ * X k
      = ∑ j : Fin n, ∑ k : Fin n,
          star (X j) * (X k * ⟪cityState B j.succ 0, cityState B k.succ 0⟫_ℂ) :=
        Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ j : Fin n, ∑ k : Fin n,
          ⟪X j • cityState B j.succ 0, X k • cityState B k.succ 0⟫_ℂ :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
          rw [inner_smul_left, inner_smul_right, RCLike.star_def]
    _ = ⟪∑ j : Fin n, X j • cityState B j.succ 0, ∑ k : Fin n, X k • cityState B k.succ 0⟫_ℂ := by
        simp_rw [sum_inner, inner_sum]
    _ = ((‖∑ k : Fin n, X k • cityState B k.succ 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
        rfl

/-- The penultimate-layer Gram matrix `ℰ` is positive semidefinite. -/
theorem penultimateGramMatrix_posSemidef {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → ℝ) :
    (penultimateGramMatrix B).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (penultimateGramMatrix_isHermitian B)
    fun X => ?_
  rw [star_dotProduct_penultimateGramMatrix_mulVec]
  exact RCLike.ofReal_nonneg.2 (sq_nonneg _)

/-- Every diagonal entry of `ℰ` is `1` (`main.tex:293–296`). -/
theorem penultimateGramMatrix_diag {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → ℝ) (j : Fin n) :
    penultimateGramMatrix B j j = 1 := by
  rw [penultimateGramMatrix_apply, inner_self_eq_norm_sq_to_K,
    cityState_ne B (Fin.succ_ne_zero j), norm_blochState]
  simp

/-- If `g = ∑ k, X k • |P_{k1}⟩`, then `X` solves `ℰ X = K` (`main.tex:285`). -/
theorem penultimateGramMatrix_mulVec_of_eq {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → ℝ)
    (g : EuclideanSpace ℂ (Fin 2)) (X : Fin n → ℂ)
    (hg : ∑ k : Fin n, X k • cityState B k.succ 0 = g) :
    penultimateGramMatrix B *ᵥ X = penultimateOverlapVec B g := by
  ext j
  simp only [Matrix.mulVec, dotProduct, penultimateGramMatrix_apply, penultimateOverlapVec_apply,
    ← hg, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_smul_right, mul_comm]

/-- Conversely, if `g` lies in `span {|P_{k1}⟩}` and `ℰ X = K`, then `∑ k, X k • |P_{k1}⟩ = g`. -/
theorem eq_of_penultimateGramMatrix_mulVec {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → ℝ)
    {g : EuclideanSpace ℂ (Fin 2)}
    (hg : g ∈ Submodule.span ℂ (Set.range fun k : Fin n => cityState B k.succ 0))
    {X : Fin n → ℂ} (hX : penultimateGramMatrix B *ᵥ X = penultimateOverlapVec B g) :
    ∑ k : Fin n, X k • cityState B k.succ 0 = g := by
  set r := ∑ k : Fin n, X k • cityState B k.succ 0 - g
  have horth : ∀ j : Fin n, ⟪cityState B j.succ 0, r⟫_ℂ = 0 := by
    intro j
    have hj := congrFun hX j
    simp only [Matrix.mulVec, dotProduct, penultimateGramMatrix_apply,
      penultimateOverlapVec_apply] at hj
    simp only [r, inner_sub_right, inner_sum]
    have hsum : ∑ k : Fin n, ⟪cityState B j.succ 0, X k • cityState B k.succ 0⟫_ℂ =
        ⟪cityState B j.succ 0, g⟫_ℂ := by
      rw [← hj]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_smul_right, mul_comm]
    rw [hsum, sub_self]
  have hr_mem : r ∈ Submodule.span ℂ (Set.range fun k : Fin n => cityState B k.succ 0) :=
    Submodule.sub_mem _ (Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)) hg
  have hinner : ⟪r, r⟫_ℂ = 0 := by
    refine Submodule.span_induction (p := fun v _ => ⟪v, r⟫_ℂ = 0) ?_ ?_ ?_ ?_ hr_mem
    · rintro _ ⟨j, rfl⟩
      exact horth j
    · simp
    · intro x y _ _ hx hy
      rw [inner_add_left, hx, hy, add_zero]
    · intro c x _ hx
      rw [inner_smul_left, hx, mul_zero]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 hinner)

/-! ### Pairwise Linear Independence, `N = 3` Basis, and `N ≥ 4` Overcompleteness -/

/-- Any two distinct meridian states `|P_{j1}⟩`, `|P_{k1}⟩` (`j ≠ k`) with `0 ≤ s < π/2` are
linearly independent over `ℂ` in `ℂ²`. -/
theorem pairwise_linearIndependent_cityState {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hB : ∀ j : Fin n, 0 ≤ B j.succ 0 ∧ B j.succ 0 < Real.pi / 2)
    {j k : Fin n} (hjk : j ≠ k) :
    LinearIndependent ℂ ![cityState B j.succ 0, cityState B k.succ 0] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 : c 0 • cityState B j.succ 0 + c 1 • cityState B k.succ 0 = 0 := by
    simpa [Fin.sum_univ_two] using hc
  have hdet_eq :
      c 0 * (cityState B j.succ 0).ofLp 0 + c 1 * (cityState B k.succ 0).ofLp 0 = 0 ∧
      c 0 * (cityState B j.succ 0).ofLp 1 + c 1 * (cityState B k.succ 0).ofLp 1 = 0 := by
    constructor
    · have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v.ofLp 0) h0
      simpa using this
    · have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v.ofLp 1) h0
      simpa using this
  have hne_det :
      (cityState B j.succ 0).ofLp 0 * (cityState B k.succ 0).ofLp 1 -
        (cityState B j.succ 0).ofLp 1 * (cityState B k.succ 0).ofLp 0 ≠ 0 := by
    rw [cityState_ne B (Fin.succ_ne_zero j), cityState_ne B (Fin.succ_ne_zero k),
      blochState_apply_zero, blochState_apply_one, blochState_apply_zero, blochState_apply_one]
    intro hzero
    have hcos_j : 0 < Real.cos ((Real.pi / 2 - B j.succ 0) / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(hB j).2, Real.pi_pos],
        by linarith [(hB j).1, Real.pi_pos]⟩
    have hsin_j : 0 < Real.sin ((Real.pi / 2 - B j.succ 0) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [(hB j).2]) (by linarith [(hB j).1, Real.pi_pos])
    have hcos_k : 0 < Real.cos ((Real.pi / 2 - B k.succ 0) / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(hB k).2, Real.pi_pos],
        by linarith [(hB k).1, Real.pi_pos]⟩
    have hsin_k : 0 < Real.sin ((Real.pi / 2 - B k.succ 0) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [(hB k).2]) (by linarith [(hB k).1, Real.pi_pos])
    have hexp_eq :
        Complex.exp (Complex.I * ↑(equatorAzimuth (n + 1) k.succ)) *
            ↑(Real.cos ((Real.pi / 2 - B j.succ 0) / 2) *
              Real.sin ((Real.pi / 2 - B k.succ 0) / 2)) =
          Complex.exp (Complex.I * ↑(equatorAzimuth (n + 1) j.succ)) *
            ↑(Real.sin ((Real.pi / 2 - B j.succ 0) / 2) *
              Real.cos ((Real.pi / 2 - B k.succ 0) / 2)) := by
      simp only [Complex.ofReal_mul]
      linear_combination hzero
    have hnorm := congrArg (fun z : ℂ => ‖z‖) hexp_eq
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hnorm
    rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul,
      mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul,
      abs_of_pos hcos_j, abs_of_pos hsin_k, abs_of_pos hsin_j, abs_of_pos hcos_k] at hnorm
    have hnorm' : Real.cos ((Real.pi / 2 - B j.succ 0) / 2) *
          Real.sin ((Real.pi / 2 - B k.succ 0) / 2) =
        Real.sin ((Real.pi / 2 - B j.succ 0) / 2) *
          Real.cos ((Real.pi / 2 - B k.succ 0) / 2) := hnorm
    rw [hnorm'] at hexp_eq
    have hposC : (↑(Real.sin ((Real.pi / 2 - B j.succ 0) / 2) *
        Real.cos ((Real.pi / 2 - B k.succ 0) / 2)) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos hsin_j hcos_k).ne'
    have hexp_same :
        Complex.exp (Complex.I * ↑(equatorAzimuth (n + 1) k.succ)) =
          Complex.exp (Complex.I * ↑(equatorAzimuth (n + 1) j.succ)) :=
      mul_right_cancel₀ hposC hexp_eq
    have hre := congrArg Complex.re hexp_same
    have him := congrArg Complex.im hexp_same
    rw [mul_comm Complex.I _, Complex.exp_mul_I, mul_comm Complex.I _, Complex.exp_mul_I] at hre him
    have hcos_eq : Real.cos (equatorAzimuth (n + 1) k.succ) =
        Real.cos (equatorAzimuth (n + 1) j.succ) := by
      simpa [Complex.cos_ofReal_re, Complex.sin_ofReal_re] using hre
    have hsin_eq : Real.sin (equatorAzimuth (n + 1) k.succ) =
        Real.sin (equatorAzimuth (n + 1) j.succ) := by
      simpa [Complex.cos_ofReal_re, Complex.sin_ofReal_re] using him
    have hbv : blochVector (cityState B k.succ k.succ) =
        blochVector (cityState B j.succ j.succ) := by
      rw [blochVector_cityState_self, blochVector_cityState_self]
      ext a
      fin_cases a <;> simp [hcos_eq, hsin_eq]
    exact hjk (Fin.succ_injective _ (blochVector_cityState_self_injective B hbv).symm)
  have hc0 : c 0 = 0 := by
    have hcomb :
        c 0 * ((cityState B j.succ 0).ofLp 0 * (cityState B k.succ 0).ofLp 1 -
          (cityState B j.succ 0).ofLp 1 * (cityState B k.succ 0).ofLp 0) = 0 := by
      linear_combination (cityState B k.succ 0).ofLp 1 * hdet_eq.1 -
        (cityState B k.succ 0).ofLp 0 * hdet_eq.2
    exact (mul_eq_zero.1 hcomb).resolve_right hne_det
  have hc1 : c 1 = 0 := by
    have hcomb :
        c 1 * ((cityState B j.succ 0).ofLp 0 * (cityState B k.succ 0).ofLp 1 -
          (cityState B j.succ 0).ofLp 1 * (cityState B k.succ 0).ofLp 0) = 0 := by
      linear_combination (cityState B j.succ 0).ofLp 0 * hdet_eq.2 -
        (cityState B j.succ 0).ofLp 1 * hdet_eq.1
    exact (mul_eq_zero.1 hcomb).resolve_right hne_det
  intro a
  fin_cases a
  · exact hc0
  · exact hc1

/-- Any two distinct meridian states span all of `ℂ²` (`n ≥ 2`, `0 ≤ B _ 0 < π/2`). -/
theorem span_pair_cityState_eq_top {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hB : ∀ j : Fin n, 0 ≤ B j.succ 0 ∧ B j.succ 0 < Real.pi / 2)
    {j k : Fin n} (hjk : j ≠ k) :
    Submodule.span ℂ ({cityState B j.succ 0, cityState B k.succ 0} :
      Set (EuclideanSpace ℂ (Fin 2))) = ⊤ := by
  have hli := pairwise_linearIndependent_cityState B hB hjk
  have hcard : Module.finrank ℂ (Submodule.span ℂ
      (Set.range ![cityState B j.succ 0, cityState B k.succ 0])) = 2 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have htop : Submodule.span ℂ
      (Set.range ![cityState B j.succ 0, cityState B k.succ 0]) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hcard, finrank_euclideanSpace_fin]
  have hrange : Set.range ![cityState B j.succ 0, cityState B k.succ 0] =
      {cityState B j.succ 0, cityState B k.succ 0} := by
    ext v
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, rfl⟩
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rwa [hrange] at htop

/-- For `N = 3` cities (`n = 2`), `{|P_{21}⟩, |P_{31}⟩}` spans `ℂ²` and forms a complete basis,
so `ℰ` is invertible and `ℰ X = K` has a unique solution for every `g` (`main.tex:309`). -/
theorem gram_invertible_three_cities (B : Fin 3 → Fin 3 → ℝ)
    (hB : ∀ j : Fin 2, 0 ≤ B j.succ 0 ∧ B j.succ 0 < Real.pi / 2) :
    IsUnit (penultimateGramMatrix B).det ∧
      ∀ g : EuclideanSpace ℂ (Fin 2),
        ∃! X : Fin 2 → ℂ, penultimateGramMatrix B *ᵥ X = penultimateOverlapVec B g := by
  have hli := pairwise_linearIndependent_cityState B hB (by decide : (0 : Fin 2) ≠ 1)
  have hspan : Submodule.span ℂ (Set.range fun j : Fin 2 => cityState B j.succ 0) = ⊤ := by
    have h := span_pair_cityState_eq_top B hB (by decide : (0 : Fin 2) ≠ 1)
    have hr : Set.range (fun j : Fin 2 => cityState B j.succ 0) =
        {cityState B (0 : Fin 2).succ 0, cityState B (1 : Fin 2).succ 0} := by
      ext v
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨a, rfl⟩; fin_cases a <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [hr]
    exact h
  have hker : ∀ X : Fin 2 → ℂ, penultimateGramMatrix B *ᵥ X = 0 → X = 0 := by
    intro X hX
    have h0 : penultimateGramMatrix B *ᵥ X = penultimateOverlapVec B 0 := by
      rw [hX]
      ext j
      simp [penultimateOverlapVec_apply]
    have hsum := eq_of_penultimateGramMatrix_mulVec B (by rw [hspan]; trivial) h0
    have hli' : LinearIndependent ℂ (fun j : Fin 2 => cityState B j.succ 0) := by
      have heq : (fun j : Fin 2 => cityState B j.succ 0) =
          ![cityState B (0 : Fin 2).succ 0, cityState B (1 : Fin 2).succ 0] := by
        ext a; fin_cases a <;> rfl
      rw [heq]; exact hli
    exact funext (Fintype.linearIndependent_iff.1 hli' X hsum)
  have hdet : IsUnit (penultimateGramMatrix B).det := by
    have hdet_ne : (penultimateGramMatrix B).det ≠ 0 := by
      intro h0
      obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
      exact hv_ne (hker v hv0)
    exact isUnit_iff_ne_zero.2 hdet_ne
  refine ⟨hdet, fun g => ?_⟩
  have hmem : g ∈ Submodule.span ℂ (Set.range fun j : Fin 2 => cityState B j.succ 0) := by
    rw [hspan]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  rcases hmem with ⟨X₀, hX₀⟩
  refine ⟨X₀, penultimateGramMatrix_mulVec_of_eq B g X₀ hX₀, fun X hX => ?_⟩
  have hdiff : penultimateGramMatrix B *ᵥ (X - X₀) = 0 := by
    rw [Matrix.mulVec_sub, hX, penultimateGramMatrix_mulVec_of_eq B g X₀ hX₀, sub_self]
  exact sub_eq_zero.1 (hker _ hdiff)

/-- At the polar endpoint `B j.succ 0 = π / 2`, the auxiliary state `|P_{j1}⟩` collapses to the
north pole `|0⟩` (`blochState 0 0`), independent of the city index `j`. -/
theorem cityState_northPole_of_pi_div_two {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → ℝ)
    {j : Fin n} (hj : B j.succ 0 = Real.pi / 2) :
    cityState B j.succ 0 = blochState 0 0 := by
  rw [cityState_ne B (Fin.succ_ne_zero j), hj, sub_self]
  ext i
  fin_cases i <;> simp

/-- **Sharpness of `< π/2` polar bound (`main.tex:168, 309`)**: whenever two distinct non-initial
cities `j ≠ k` reach the endpoint `B j.succ 0 = B k.succ 0 = π/2`, their penultimate states
coincide at the north pole `|0⟩` and `det(ℰ) = 0` even for `N = 3`. -/
theorem gram_degenerate_at_north_pole {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → ℝ)
    {j k : Fin n} (hjk : j ≠ k)
    (hj : B j.succ 0 = Real.pi / 2) (hk : B k.succ 0 = Real.pi / 2) :
    cityState B j.succ 0 = cityState B k.succ 0 ∧ (penultimateGramMatrix B).det = 0 := by
  have hst : cityState B j.succ 0 = cityState B k.succ 0 := by
    rw [cityState_northPole_of_pi_div_two B hj, cityState_northPole_of_pi_div_two B hk]
  refine ⟨hst, ?_⟩
  let v : Fin n → ℂ := fun m => if m = j then 1 else if m = k then -1 else 0
  have hv_ne : v ≠ 0 := by
    intro h0
    have := congrFun h0 j
    simp [v] at this
  have hmul : penultimateGramMatrix B *ᵥ v = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, penultimateGramMatrix_apply, Pi.zero_apply]
    have hj_mem : j ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ j
    rw [← Finset.add_sum_erase _ _ hj_mem]
    have hk_mem : k ∈ (Finset.univ.erase j : Finset (Fin n)) :=
      Finset.mem_erase.2 ⟨hjk.symm, Finset.mem_univ k⟩
    rw [← Finset.add_sum_erase _ _ hk_mem]
    have hrest :
        ∑ m ∈ (Finset.univ.erase j).erase k,
          ⟪cityState B r.succ 0, cityState B m.succ 0⟫_ℂ * v m = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hmk : m ≠ k := (Finset.mem_erase.1 hm).1
      have hmj : m ≠ j := (Finset.mem_erase.1 (Finset.mem_erase.1 hm).2).1
      simp [v, hmj, hmk]
    rw [hrest, add_zero]
    simp [v, hjk.symm, hst]
  exact Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv_ne, hmul⟩

/-- For `N ≥ 4` (`n ≥ 2`), the penultimate-layer states `{|P_{21}⟩, ..., |P_{N1}⟩}` span `ℂ²`
(forming an overcomplete generating family, `main.tex:309`). -/
theorem overcomplete_span_ge_four {n : ℕ} (hn : 2 ≤ n) (B : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hB : ∀ j : Fin n, 0 ≤ B j.succ 0 ∧ B j.succ 0 < Real.pi / 2) :
    Submodule.span ℂ (Set.range fun j : Fin n => cityState B j.succ 0) = ⊤ := by
  have hpair := span_pair_cityState_eq_top B hB
    (show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ by simp)
  rw [eq_top_iff, ← hpair]
  refine Submodule.span_mono ?_
  rintro _ (rfl | rfl)
  · exact ⟨⟨0, by omega⟩, rfl⟩
  · exact ⟨⟨1, by omega⟩, rfl⟩

/-! ### Universal Singularity & Non-Determinism of `ℰ X = K` for `N ≥ 4` (`main.tex:309–312`) -/

/-- **Universal rank bound**: for **every** `n` and **every** cost matrix `B`, the penultimate-layer
Gram matrix `ℰ` of single-qubit states in `ℂ²` has `rank(ℰ) ≤ 2`. -/
theorem penultimateGramMatrix_rank_le_two {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → ℝ) :
    (penultimateGramMatrix B).rank ≤ 2 := by
  let L : Matrix (Fin n) (Fin 2) ℂ :=
    Matrix.of fun j a => star ((cityState B j.succ 0).ofLp a)
  let R : Matrix (Fin 2) (Fin n) ℂ :=
    Matrix.of fun a k => (cityState B k.succ 0).ofLp a
  have hfac : penultimateGramMatrix B = L * R := by
    ext j k
    rw [penultimateGramMatrix_apply, EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply]
    simp only [dotProduct, L, R, Matrix.of_apply, Pi.star_apply, mul_comm]
  rw [hfac]
  exact (Matrix.rank_mul_le_right L R).trans (Matrix.rank_le_height R)

/-- **Formalization note (`main.tex:309`)**: for **every** `N = n + 1 ≥ 4` (`n ≥ 3`) and **every**
cost matrix `B` (even when all states `|P_{j1}⟩` are pairwise distinct on distinct meridians), the
penultimate-layer Gram matrix `ℰ` is **unconditionally singular**: `det(ℰ) = 0`. -/
theorem det_penultimateGramMatrix_eq_zero {n : ℕ} (hn : 3 ≤ n)
    (B : Fin (n + 1) → Fin (n + 1) → ℝ) :
    (penultimateGramMatrix B).det = 0 := by
  by_contra hdet
  have hrank : (penultimateGramMatrix B).rank = n := by
    have hu : IsUnit (penultimateGramMatrix B) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
    have hbij : Function.Bijective (Matrix.mulVecLin (penultimateGramMatrix B)) := by
      have hlin := Matrix.mulVecLin_mul (penultimateGramMatrix B) (penultimateGramMatrix B)⁻¹
      exact ⟨fun x y hxy => by
        have := congrArg (fun v => (penultimateGramMatrix B)⁻¹ *ᵥ v) hxy
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)]
          using this,
        fun y => ⟨(penultimateGramMatrix B)⁻¹ *ᵥ y, by
          simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)]⟩⟩
    have htop : LinearMap.range (Matrix.mulVecLin (penultimateGramMatrix B)) = ⊤ :=
      LinearMap.range_eq_top.2 hbij.2
    rw [Matrix.rank, htop, finrank_top, Module.finrank_fin_fun]
  have hle := penultimateGramMatrix_rank_le_two B
  omega

/-- **Non-uniqueness for all `N ≥ 4`**: whenever `n ≥ 3` and `X₀` solves `ℰ X₀ = K`, there exists
a distinct solution `X₁ ≠ X₀` with `ℰ X₁ = K` (the solution space is an affine subspace of
dimension at least `n - 2 ≥ 1`). -/
theorem gram_system_nonunique_ge_four {n : ℕ} (hn : 3 ≤ n)
    (B : Fin (n + 1) → Fin (n + 1) → ℝ) (g : EuclideanSpace ℂ (Fin 2))
    {X₀ : Fin n → ℂ} (hX₀ : penultimateGramMatrix B *ᵥ X₀ = penultimateOverlapVec B g) :
    ∃ X₁ : Fin n → ℂ, X₁ ≠ X₀ ∧ penultimateGramMatrix B *ᵥ X₁ = penultimateOverlapVec B g := by
  obtain ⟨v, hv_ne, hv0⟩ :=
    Matrix.exists_mulVec_eq_zero_iff.2 (det_penultimateGramMatrix_eq_zero hn B)
  refine ⟨X₀ + v, ?_, ?_⟩
  · intro heq
    exact hv_ne (by simpa using congrArg (fun w => w - X₀) heq)
  · rw [Matrix.mulVec_add, hX₀, hv0, add_zero]

/-- **Formalization note (`main.tex:309–312`)**: for **every** `N = n + 1 ≥ 4` (`n ≥ 3`) with
`0 ≤ B j.succ 0 < π/2` and any penultimate state `g` not collinear with any single `|P_{j1}⟩`,
for **every** pair of distinct non-initial cities `j ≠ k`, the Gram system `ℰ X = K` admits both
an exact solution with `‖X k‖² < ‖X j‖²` and an exact solution with `‖X j‖² < ‖X k‖²`. Hence the
descending order of `|β_{j1}|²` is not determined by `ℰ X = K`. -/
theorem gram_ordering_not_determined {n : ℕ} (hn : 3 ≤ n)
    (B : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hB : ∀ j : Fin n, 0 ≤ B j.succ 0 ∧ B j.succ 0 < Real.pi / 2)
    (g : EuclideanSpace ℂ (Fin 2))
    (hg_noncol : ∀ (j : Fin n) (c : ℂ), g ≠ c • cityState B j.succ 0)
    {j k : Fin n} (hjk : j ≠ k) :
    (∃ X : Fin n → ℂ, penultimateGramMatrix B *ᵥ X = penultimateOverlapVec B g ∧
      ‖X k‖ ^ 2 < ‖X j‖ ^ 2) ∧
    (∃ X' : Fin n → ℂ, penultimateGramMatrix B *ᵥ X' = penultimateOverlapVec B g ∧
      ‖X' j‖ ^ 2 < ‖X' k‖ ^ 2) := by
  have hexists_third : ∀ (a b : Fin n), a ≠ b → ∃ l : Fin n, l ≠ a ∧ l ≠ b := by
    intro a b hab
    have hcard : (Finset.univ \ ({a, b} : Finset (Fin n))).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : (Finset.univ : Finset (Fin n)) ⊆ {a, b} :=
        Finset.sdiff_eq_empty_iff_subset.1 hempty
      have hle := Finset.card_le_card hsub
      have h2 : ({a, b} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega
    rcases hcard with ⟨l, hl⟩
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hl
    exact ⟨l, hl.1, hl.2⟩
  have hbuild : ∀ (a b : Fin n), a ≠ b →
      ∃ X : Fin n → ℂ, penultimateGramMatrix B *ᵥ X = penultimateOverlapVec B g ∧
        ‖X b‖ ^ 2 < ‖X a‖ ^ 2 := by
    intro a b hab
    obtain ⟨l, hla, hlb⟩ := hexists_third a b hab
    have hspan := span_pair_cityState_eq_top B hB hla.symm
    have hmem : g ∈ Submodule.span ℂ ({cityState B a.succ 0, cityState B l.succ 0} :
        Set (EuclideanSpace ℂ (Fin 2))) := by
      rw [hspan]; trivial
    rw [Submodule.mem_span_pair] at hmem
    rcases hmem with ⟨ca, cl, hcomb⟩
    let X : Fin n → ℂ := fun m => if m = a then ca else if m = l then cl else 0
    have hsum : ∑ m : Fin n, X m • cityState B m.succ 0 = g := by
      have hsub : (∑ m : Fin n, X m • cityState B m.succ 0) =
          ca • cityState B a.succ 0 + cl • cityState B l.succ 0 := by
        have ha_mem : a ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ a
        rw [← Finset.add_sum_erase _ _ ha_mem]
        have hl_mem : l ∈ (Finset.univ.erase a : Finset (Fin n)) :=
          Finset.mem_erase.2 ⟨hla, Finset.mem_univ l⟩
        rw [← Finset.add_sum_erase _ _ hl_mem]
        have hrest :
            ∑ m ∈ (Finset.univ.erase a).erase l, X m • cityState B m.succ 0 = 0 := by
          refine Finset.sum_eq_zero fun m hm => ?_
          have hml : m ≠ l := (Finset.mem_erase.1 hm).1
          have hma : m ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hm).2).1
          simp [X, hma, hml]
        rw [hrest, add_zero]
        simp [X, hla]
      rw [hsub, hcomb]
    have hXa : X a = ca := by simp [X]
    have hXb : X b = 0 := by simp [X, hab.symm, hlb.symm]
    have hca_ne : ca ≠ 0 := by
      intro hca0
      rw [hca0, zero_smul, zero_add] at hcomb
      exact hg_noncol l cl hcomb.symm
    refine ⟨X, penultimateGramMatrix_mulVec_of_eq B g X hsum, ?_⟩
    rw [hXa, hXb]
    have hpos : 0 < ‖ca‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hca_ne)
    simpa using hpos
  exact ⟨hbuild j k hjk, hbuild k j hjk.symm⟩

end Papers.arxiv_2407_17207
