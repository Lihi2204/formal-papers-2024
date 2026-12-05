module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henk D. L. Hollmann, Martin Puškin,
   Ago-Erik Riet, "PIR Codes, Unequal-Data-Demand Codes, and the Griesmer Bound",
   arXiv:2407.18124 (v1), https://arxiv.org/abs/2407.18124. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18124.ProjectiveILP

/-!
# Inductive Griesmer-Type Lower Bound for the PIR Integer Linear Program

Inductive lower bound on the optimal value `μ(T)` of the integer linear program `ILP(T)` over
any finite field under standard Lean axioms.

## Main definitions and results

* `outsideSum`: hyperplane complement multiplicity sum `∑_{⟨v, u⟩ ≠ 0} m(v)`.
* `exists_min_leadIdx_eq_zero`, `sum_ne_zero_eq_zero_le`: existence of a minimizing
  leading-index zero hyperplane `b ∈ 𝒫_{k+1}` (`outsideSum m b = T 0 + δ`) and the
  complementary-slice inequality.
* `outsideSum_eq_zero_slice_add_sum_pencil`, `sum_pencil_slice_le`,
  `demand_succ_leadIdx_le_card_mul_orthSlice`, `ceilDiv_demand_succ_le_orthSlice`: hyperplane
  pencil decomposition along `u_c = b + c • h` and slice bound `⌈T_{1+ν(h')}/q⌉`.
* `orthSliceEquiv`, `dotProduct_orthSliceEquiv_consZero`, `reducedMult`, `reducedDemand`,
  `isILPFeasible_reducedMult`, `ilpObj_reducedMult`, `ceilDiv_ceilDiv`: orthogonal-hyperplane
  bijection, inner-product preservation, dimension reduction to `ILP(T')`, and iterated
  ceiling-division identity.
* `griesmerSum_le_ilpObj_of_isILPFeasible`, `griesmerSum_le_ilpOpt`,
  `griesmerSum_le_ilpOpt_of_antitone`: sharp Griesmer-type lower bound
  `∑ j, ⌈T_j / |F|^j⌉ ≤ μ(T)`.

## Source correspondence

* `arXiv:2407.18124v1`, Section 8: Theorem 8.1 (Equation (9)) and intermediate proof equations
  (10)–(18).
-/

public section

namespace Papers.arxiv_2407_18124

open scoped Matrix

/-! ### Hyperplane complement sums and complementary-slice inequality -/

/-- Total multiplicity `∑_{⟨v, u⟩ ≠ 0} m(v)` of nonzero vectors outside `u⊥`. -/
def outsideSum {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (m : NonzeroVec F k → ℕ) (u : Fin k → F) : ℕ :=
  ∑ v : NonzeroVec F k with dotProduct v.1 u ≠ 0, m v
/-- Unapplied definitional form of `outsideSum`. -/
theorem outsideSum_def {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (m : NonzeroVec F k → ℕ) :
    outsideSum m = fun u ↦ ∑ v : NonzeroVec F k with dotProduct v.1 u ≠ 0, m v := by rfl
/-- Applied definitional form of `outsideSum`. -/
@[simp] theorem outsideSum_apply {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (m : NonzeroVec F k → ℕ) (u : Fin k → F) :
    outsideSum m u = ∑ v : NonzeroVec F k with dotProduct v.1 u ≠ 0, m v := by rfl

/-- On generator-matrix column multiplicities, `outsideSum` equals `hammingNorm (u ᵥ* G)`. -/
theorem outsideSum_colMult_eq_hammingNorm_vecMul {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {k : ℕ} {ι : Type*} [Fintype ι] (G : Matrix (Fin k) ι F) (u : Fin k → F) :
    outsideSum (fun v : NonzeroVec F k ↦ colMult G v.1) u = hammingNorm (u ᵥ* G) := by
  rw [outsideSum_apply]; exact sum_colMult_dotProduct_ne_zero_eq_hammingNorm_vecMul G u

/-- Feasibility for `ILP(T)` expressed via `outsideSum`. -/
theorem isILPFeasible_iff_outsideSum {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    {T : Fin k → ℕ} {m : NonzeroVec F k → ℕ} :
    IsILPFeasible F T m ↔ ∀ h : NormRep F k, T (leadIdx h) ≤ outsideSum m h.1 := by
  simp [isILPFeasible_iff, outsideSum_apply]

/-- A feasible multiplicity assignment satisfies `T (leadIdx h) ≤ outsideSum m h.1`. -/
theorem IsILPFeasible.le_outsideSum {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    {T : Fin k → ℕ} {m : NonzeroVec F k → ℕ} (hm : IsILPFeasible F T m) (h : NormRep F k) :
    T (leadIdx h) ≤ outsideSum m h.1 := isILPFeasible_iff_outsideSum.mp hm h

/-- Partitioning `ilpObj m` into vectors outside `u⊥` and vectors orthogonal to `u`. -/
theorem outsideSum_add_sum_eq_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (m : NonzeroVec F k → ℕ) (u : Fin k → F) :
    outsideSum m u + (∑ v : NonzeroVec F k with dotProduct v.1 u = 0, m v) = ilpObj m := by
  rw [outsideSum_apply, ilpObj_apply]
  have hnot : Finset.univ.filter (fun v : NonzeroVec F k ↦ ¬ dotProduct v.1 u ≠ 0) =
      Finset.univ.filter (fun v : NonzeroVec F k ↦ dotProduct v.1 u = 0) := by ext v; simp
  rw [← hnot]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun v : NonzeroVec F k ↦ dotProduct v.1 u ≠ 0) m

/-- Every hyperplane complement sum is bounded above by the total objective `ilpObj m`. -/
theorem outsideSum_le_ilpObj {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (m : NonzeroVec F k → ℕ) (u : Fin k → F) : outsideSum m u ≤ ilpObj m := by
  rw [← outsideSum_add_sum_eq_zero m u]; exact Nat.le_add_right _ _

/-- Among normalized representatives `u : NormRep F (k + 1)` with `leadIdx u = 0`, there exists
a minimizer `b` of `outsideSum m`, satisfying `outsideSum m b.1 = T 0 + δ` for some `δ : ℕ`. -/
theorem exists_min_leadIdx_eq_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    {T : Fin (k + 1) → ℕ} {m : NonzeroVec F (k + 1) → ℕ} (hm : IsILPFeasible F T m) :
    ∃ (b : NormRep F (k + 1)) (δ : ℕ),
      leadIdx b = 0 ∧ outsideSum m b.1 = T 0 + δ ∧
        ∀ u : NormRep F (k + 1), leadIdx u = 0 → outsideSum m b.1 ≤ outsideSum m u.1 := by
  let b₀ : NormRep F (k + 1) :=
    ⟨Pi.single 0 1, isNormRep_iff.mpr ⟨0, by simp, fun i hi ↦ (Fin.not_lt_zero i hi).elim⟩⟩
  have hb₀ : leadIdx b₀ = 0 := (leadIdx_eq_zero_iff b₀).mpr (by simp [b₀])
  let S : Finset (NormRep F (k + 1)) :=
    Finset.univ.filter (fun u : NormRep F (k + 1) ↦ leadIdx u = 0)
  have hS : S.Nonempty := ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ b₀, hb₀⟩⟩
  obtain ⟨b, hbS, hbmin⟩ :=
    Finset.exists_min_image S (fun u : NormRep F (k + 1) ↦ outsideSum m u.1) hS
  have hb0 : leadIdx b = 0 := (Finset.mem_filter.mp hbS).2
  have hTb : T 0 ≤ outsideSum m b.1 := hb0 ▸ hm.le_outsideSum b
  exact ⟨b, outsideSum m b.1 - T 0, hb0, by omega,
    fun u hu ↦ hbmin u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)⟩

/-- Decomposition of `outsideSum m b` according to whether `dotProduct v.1 u = 0`. -/
theorem outsideSum_eq_sum_eq_zero_add_sum_ne_zero {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {k : ℕ} (m : NonzeroVec F k → ℕ) (b u : Fin k → F) :
    outsideSum m b =
      (∑ v : NonzeroVec F k with dotProduct v.1 b ≠ 0 ∧ dotProduct v.1 u = 0, m v) +
        ∑ v : NonzeroVec F k with dotProduct v.1 b ≠ 0 ∧ dotProduct v.1 u ≠ 0, m v := by
  rw [outsideSum_apply]
  have hpart := Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun v : NonzeroVec F k ↦ dotProduct v.1 b ≠ 0))
    (fun v : NonzeroVec F k ↦ dotProduct v.1 u = 0) m
  rw [Finset.filter_filter, Finset.filter_filter] at hpart; exact hpart.symm

/-- Complementary-slice inequality: if `outsideSum m b ≤ outsideSum m u`, then the weight on
`{⟨v, b⟩ ≠ 0 ∧ ⟨v, u⟩ = 0}` is at most the weight on `{⟨v, u⟩ ≠ 0 ∧ ⟨v, b⟩ = 0}`. -/
theorem sum_ne_zero_eq_zero_le {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    {m : NonzeroVec F k → ℕ} {b u : Fin k → F} (hbu : outsideSum m b ≤ outsideSum m u) :
    (∑ v : NonzeroVec F k with dotProduct v.1 b ≠ 0 ∧ dotProduct v.1 u = 0, m v) ≤
      ∑ v : NonzeroVec F k with dotProduct v.1 u ≠ 0 ∧ dotProduct v.1 b = 0, m v := by
  have hb := outsideSum_eq_sum_eq_zero_add_sum_ne_zero m b u
  have hu := outsideSum_eq_sum_eq_zero_add_sum_ne_zero m u b
  have hinter :
      (∑ v : NonzeroVec F k with dotProduct v.1 b ≠ 0 ∧ dotProduct v.1 u ≠ 0, m v) =
        ∑ v : NonzeroVec F k with dotProduct v.1 u ≠ 0 ∧ dotProduct v.1 b ≠ 0, m v := by
    congr 1; ext v; simp [and_comm]
  omega

/-! ### Pencil decomposition along `b + c • h` -/

/-- Dot product against the perturbed hyperplane representative `NormRep.addSmul hb hh c`. -/
theorem dotProduct_addSmul {F : Type*} [Field F] {k : ℕ} {b h : NormRep F (k + 1)}
    (hb : leadIdx b = 0) (hh : 0 < leadIdx h) (v : Fin (k + 1) → F) (c : F) :
    dotProduct v (NormRep.addSmul hb hh c).1 = dotProduct v b.1 + c * dotProduct v h.1 := by
  simp [NormRep.val_addSmul, dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- When `dotProduct v h.1 ≠ 0`, `v` is orthogonal to `b + c • h` for the unique scalar
`c = -(dotProduct v b.1) * (dotProduct v h.1)⁻¹`. -/
theorem dotProduct_addSmul_eq_zero_iff_eq_neg_mul_inv {F : Type*} [Field F] {k : ℕ}
    {b h : NormRep F (k + 1)} (hb : leadIdx b = 0) (hh : 0 < leadIdx h)
    {v : Fin (k + 1) → F} (hv : dotProduct v h.1 ≠ 0) (c : F) :
    dotProduct v (NormRep.addSmul hb hh c).1 = 0 ↔
      -(dotProduct v b.1) * (dotProduct v h.1)⁻¹ = c := by
  rw [dotProduct_addSmul, mul_inv_eq_iff_eq_mul₀ hv, neg_eq_iff_add_eq_zero, add_comm]

/-- For `c ≠ 0`, on the hyperplane `⟨v, b + c • h⟩ = 0`, `⟨v, h⟩ = 0` iff `⟨v, b⟩ = 0`. -/
theorem dotProduct_eq_zero_iff_of_addSmul_eq_zero {F : Type*} [Field F] {k : ℕ}
    {b h : NormRep F (k + 1)} (hb : leadIdx b = 0) (hh : 0 < leadIdx h) {c : F} (hc : c ≠ 0)
    {v : Fin (k + 1) → F} (hu : dotProduct v (NormRep.addSmul hb hh c).1 = 0) :
    dotProduct v h.1 = 0 ↔ dotProduct v b.1 = 0 := by
  rw [dotProduct_addSmul] at hu
  exact ⟨fun hvh ↦ by simpa [hvh] using hu,
    fun hvb ↦ (mul_eq_zero.mp (by simpa [hvb] using hu)).resolve_left hc⟩

/-- For `c ≠ 0`, on `⟨v, b⟩ = 0`, `⟨v, b + c • h⟩ = 0` iff `⟨v, h⟩ = 0`. -/
theorem dotProduct_addSmul_eq_zero_iff_of_eq_zero {F : Type*} [Field F] {k : ℕ}
    {b h : NormRep F (k + 1)} (hb : leadIdx b = 0) (hh : 0 < leadIdx h) {c : F} (hc : c ≠ 0)
    {v : Fin (k + 1) → F} (hvb : dotProduct v b.1 = 0) :
    dotProduct v (NormRep.addSmul hb hh c).1 = 0 ↔ dotProduct v h.1 = 0 := by
  rw [dotProduct_addSmul, hvb, zero_add, mul_eq_zero]; exact or_iff_right hc

/-- Fiberwise decomposition of `outsideSum m h.1` over all scalars `c : F` along the pencil
`NormRep.addSmul hb hh c`. -/
theorem outsideSum_eq_sum_pencil {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (m : NonzeroVec F (k + 1) → ℕ) {b h : NormRep F (k + 1)} (hb : leadIdx b = 0)
    (hh : 0 < leadIdx h) :
    outsideSum m h.1 =
      ∑ c : F, ∑ v : NonzeroVec F (k + 1) with
        dotProduct v.1 h.1 ≠ 0 ∧ dotProduct v.1 (NormRep.addSmul hb hh c).1 = 0, m v := by
  rw [outsideSum_apply]
  let S := Finset.univ.filter (fun v : NonzeroVec F (k + 1) ↦ dotProduct v.1 h.1 ≠ 0)
  let g : NonzeroVec F (k + 1) → F := fun v ↦ -(dotProduct v.1 b.1) * (dotProduct v.1 h.1)⁻¹
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.univ) (g := g)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  congr 1; ext v; simp only [S, g, Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun hv ↦
    (dotProduct_addSmul_eq_zero_iff_eq_neg_mul_inv hb hh hv c).symm

/-- Pencil decomposition separating `c = 0` (`⟨v, b⟩ = 0`) and `c ≠ 0`
(`⟨v, b + c • h⟩ = 0`). -/
theorem outsideSum_eq_zero_slice_add_sum_pencil {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {k : ℕ} (m : NonzeroVec F (k + 1) → ℕ) {b h : NormRep F (k + 1)}
    (hb : leadIdx b = 0) (hh : 0 < leadIdx h) :
    outsideSum m h.1 =
      (∑ v : NonzeroVec F (k + 1) with dotProduct v.1 h.1 ≠ 0 ∧ dotProduct v.1 b.1 = 0, m v) +
        ∑ c : F with c ≠ 0, ∑ v : NonzeroVec F (k + 1) with
          dotProduct v.1 h.1 ≠ 0 ∧ dotProduct v.1 (NormRep.addSmul hb hh c).1 = 0, m v := by
  rw [outsideSum_eq_sum_pencil m hb hh]
  let f : F → ℕ := fun c ↦ ∑ v : NonzeroVec F (k + 1) with
    dotProduct v.1 h.1 ≠ 0 ∧ dotProduct v.1 (NormRep.addSmul hb hh c).1 = 0, m v
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : F ↦ c = 0) f
  have h0 : Finset.univ.filter (fun c : F ↦ c = 0) = {0} := by ext c; simp
  have hf0 : f 0 =
      ∑ v : NonzeroVec F (k + 1) with dotProduct v.1 h.1 ≠ 0 ∧ dotProduct v.1 b.1 = 0, m v := by
    dsimp only [f]; congr 1; ext v; simp
  rw [h0, Finset.sum_singleton, hf0] at hsplit; exact hsplit.symm

/-- For `c ≠ 0`, `{⟨v, h⟩ ≠ 0 ∧ ⟨v, u_c⟩ = 0}` has the same multiplicity sum as
`{⟨v, b⟩ ≠ 0 ∧ ⟨v, u_c⟩ = 0}`. -/
theorem sum_pencil_eq_zero_congr {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (m : NonzeroVec F (k + 1) → ℕ) {b h : NormRep F (k + 1)} (hb : leadIdx b = 0)
    (hh : 0 < leadIdx h) {c : F} (hc : c ≠ 0) :
    (∑ v : NonzeroVec F (k + 1) with
        dotProduct v.1 h.1 ≠ 0 ∧ dotProduct v.1 (NormRep.addSmul hb hh c).1 = 0, m v) =
      ∑ v : NonzeroVec F (k + 1) with
        dotProduct v.1 b.1 ≠ 0 ∧ dotProduct v.1 (NormRep.addSmul hb hh c).1 = 0, m v := by
  congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hvh, hvu⟩ ↦ ⟨mt (dotProduct_eq_zero_iff_of_addSmul_eq_zero hb hh hc hvu).mpr hvh,
      hvu⟩,
    fun ⟨hvb, hvu⟩ ↦ ⟨mt (dotProduct_eq_zero_iff_of_addSmul_eq_zero hb hh hc hvu).mp hvb, hvu⟩⟩

/-- For `c ≠ 0`, `{⟨v, u_c⟩ ≠ 0 ∧ ⟨v, b⟩ = 0}` has the same multiplicity sum as
`{⟨v, b⟩ = 0 ∧ ⟨v, h⟩ ≠ 0}`. -/
theorem sum_pencil_ne_zero_congr {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (m : NonzeroVec F (k + 1) → ℕ) {b h : NormRep F (k + 1)} (hb : leadIdx b = 0)
    (hh : 0 < leadIdx h) {c : F} (hc : c ≠ 0) :
    (∑ v : NonzeroVec F (k + 1) with
        dotProduct v.1 (NormRep.addSmul hb hh c).1 ≠ 0 ∧ dotProduct v.1 b.1 = 0, m v) =
      ∑ v : NonzeroVec F (k + 1) with dotProduct v.1 b.1 = 0 ∧ dotProduct v.1 h.1 ≠ 0, m v := by
  congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hvu, hvb⟩ ↦
      ⟨hvb, mt (dotProduct_addSmul_eq_zero_iff_of_eq_zero hb hh hc hvb).mpr hvu⟩,
    fun ⟨hvb, hvh⟩ ↦ ⟨mt (dotProduct_addSmul_eq_zero_iff_of_eq_zero hb hh hc hvb).mp hvh, hvb⟩⟩

/-- When `b` minimizes `outsideSum m` over `leadIdx u = 0`, every nonzero pencil slice `c ≠ 0`
has weight at most `∑_{⟨v, b⟩ = 0 ∧ ⟨v, h⟩ ≠ 0} m(v)`. -/
theorem sum_pencil_slice_le {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    {m : NonzeroVec F (k + 1) → ℕ} {b h : NormRep F (k + 1)} (hb : leadIdx b = 0)
    (hh : 0 < leadIdx h)
    (hbmin : ∀ u : NormRep F (k + 1), leadIdx u = 0 → outsideSum m b.1 ≤ outsideSum m u.1)
    {c : F} (hc : c ≠ 0) :
    (∑ v : NonzeroVec F (k + 1) with
        dotProduct v.1 h.1 ≠ 0 ∧ dotProduct v.1 (NormRep.addSmul hb hh c).1 = 0, m v) ≤
      ∑ v : NonzeroVec F (k + 1) with dotProduct v.1 b.1 = 0 ∧ dotProduct v.1 h.1 ≠ 0, m v := by
  rw [sum_pencil_eq_zero_congr m hb hh hc, ← sum_pencil_ne_zero_congr m hb hh hc]
  exact sum_ne_zero_eq_zero_le (hbmin (NormRep.addSmul hb hh c) (leadIdx_addSmul hb hh c))

/-- Upper bound `outsideSum m h.1 ≤ |F| * ∑_{⟨v, b⟩ = 0 ∧ ⟨v, h⟩ ≠ 0} m(v)` from summing the
pencil inequality over all `c ∈ F`. -/
theorem outsideSum_le_card_mul_orthSlice {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} {m : NonzeroVec F (k + 1) → ℕ} {b h : NormRep F (k + 1)} (hb : leadIdx b = 0)
    (hh : 0 < leadIdx h)
    (hbmin : ∀ u : NormRep F (k + 1), leadIdx u = 0 → outsideSum m b.1 ≤ outsideSum m u.1) :
    outsideSum m h.1 ≤ Fintype.card F *
      ∑ v : NonzeroVec F (k + 1) with dotProduct v.1 b.1 = 0 ∧ dotProduct v.1 h.1 ≠ 0, m v := by
  set S₀ :=
    ∑ v : NonzeroVec F (k + 1) with dotProduct v.1 b.1 = 0 ∧ dotProduct v.1 h.1 ≠ 0, m v
  have hcomm : (∑ v : NonzeroVec F (k + 1) with
      dotProduct v.1 h.1 ≠ 0 ∧ dotProduct v.1 b.1 = 0, m v) = S₀ := by
    congr 1; ext v; simp [and_comm]
  have herase : Finset.univ.filter (fun c : F ↦ c ≠ 0) = Finset.univ.erase 0 := by
    ext c; simp [and_comm]
  have hsum_le : (∑ c : F with c ≠ 0, ∑ v : NonzeroVec F (k + 1) with
      dotProduct v.1 h.1 ≠ 0 ∧ dotProduct v.1 (NormRep.addSmul hb hh c).1 = 0, m v) ≤
        (Fintype.card F - 1) * S₀ :=
    (Finset.sum_le_sum fun c hc ↦ sum_pencil_slice_le hb hh hbmin (Finset.mem_filter.mp hc).2)
      |>.trans_eq (by
        rw [Finset.sum_const, smul_eq_mul, herase,
          Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ])
  rw [outsideSum_eq_zero_slice_add_sum_pencil m hb hh, hcomm]
  exact (Nat.add_le_add_left hsum_le S₀).trans_eq
    (by rw [Nat.sub_one_mul, add_comm,
      Nat.sub_add_cancel (Nat.le_mul_of_pos_left S₀ Fintype.card_pos)])

/-- For any `h' : NormRep F k`, feasibility and minimality of `b` yield
`T (leadIdx h').succ ≤ |F| * ∑_{⟨v, b⟩ = 0 ∧ ⟨v, (0, h')⟩ ≠ 0} m(v)`. -/
theorem demand_succ_leadIdx_le_card_mul_orthSlice {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {k : ℕ} {T : Fin (k + 1) → ℕ} {m : NonzeroVec F (k + 1) → ℕ}
    (hm : IsILPFeasible F T m) {b : NormRep F (k + 1)} (hb : leadIdx b = 0)
    (hbmin : ∀ u : NormRep F (k + 1), leadIdx u = 0 → outsideSum m b.1 ≤ outsideSum m u.1)
    (h' : NormRep F k) :
    T (leadIdx h').succ ≤ Fintype.card F * ∑ v : NonzeroVec F (k + 1) with
      dotProduct v.1 b.1 = 0 ∧ dotProduct v.1 (NormRep.consZero h').1 ≠ 0, m v := by
  have hh : 0 < leadIdx (NormRep.consZero h') := by rw [leadIdx_consZero]; exact Fin.succ_pos _
  have hT : T (leadIdx h').succ ≤ outsideSum m (NormRep.consZero h').1 := by
    simpa [leadIdx_consZero] using hm.le_outsideSum (NormRep.consZero h')
  exact hT.trans (outsideSum_le_card_mul_orthSlice hb hh hbmin)

/-! ### Ceiling-division arithmetic and slice lower bound -/

/-- Galois-connection characterization `(a + q - 1) / q ≤ s ↔ a ≤ q * s` for `0 < q`. -/
theorem ceilDiv_le_iff {a q s : ℕ} (hq : 0 < q) : (a + q - 1) / q ≤ s ↔ a ≤ q * s := by
  have hassoc : a + q - 1 = a + (q - 1) := Nat.add_sub_assoc hq a
  rw [hassoc]
  have hdiv := Nat.div_add_mod (a + (q - 1)) q
  have hmod : (a + (q - 1)) % q < q := Nat.mod_lt _ hq
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · have hmul : q * ((a + (q - 1)) / q) ≤ q * s := Nat.mul_le_mul_left q hle
    omega
  · by_contra hgt
    have hs1 : s + 1 ≤ (a + (q - 1)) / q := by omega
    have hmul : q * (s + 1) ≤ q * ((a + (q - 1)) / q) := Nat.mul_le_mul_left q hs1
    have hdistrib : q * (s + 1) = q * s + q := by ring
    omega

/-- Iterated ceiling-division identity `⌈⌈a / q⌉ / q^j⌉ = ⌈a / q^(j + 1)⌉` for `1 ≤ q`. -/
theorem ceilDiv_ceilDiv {q : ℕ} (hq : 1 ≤ q) (a j : ℕ) :
    ((a + q - 1) / q + q ^ j - 1) / q ^ j = (a + q ^ (j + 1) - 1) / q ^ (j + 1) := by
  have hqj : 0 < q ^ j := Nat.pow_pos hq
  have hqj1 : 0 < q ^ (j + 1) := Nat.pow_pos hq
  have heq : ∀ s : ℕ, ((a + q - 1) / q + q ^ j - 1) / q ^ j ≤ s ↔
      (a + q ^ (j + 1) - 1) / q ^ (j + 1) ≤ s := fun s ↦ by
    rw [ceilDiv_le_iff hqj, ceilDiv_le_iff hq, ceilDiv_le_iff hqj1, ← mul_assoc, ← pow_succ']
  exact le_antisymm ((heq _).mpr le_rfl) ((heq _).mp le_rfl)

/-- Lower bound `⌈T_{1+ν(h')} / |F|⌉ ≤ ∑_{⟨v, b⟩ = 0 ∧ ⟨v, (0, h')⟩ ≠ 0} m(v)`. -/
theorem ceilDiv_demand_succ_le_orthSlice {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} {T : Fin (k + 1) → ℕ} {m : NonzeroVec F (k + 1) → ℕ} (hm : IsILPFeasible F T m)
    {b : NormRep F (k + 1)} (hb : leadIdx b = 0)
    (hbmin : ∀ u : NormRep F (k + 1), leadIdx u = 0 → outsideSum m b.1 ≤ outsideSum m u.1)
    (h' : NormRep F k) :
    (T (leadIdx h').succ + Fintype.card F - 1) / Fintype.card F ≤
      ∑ v : NonzeroVec F (k + 1) with
        dotProduct v.1 b.1 = 0 ∧ dotProduct v.1 (NormRep.consZero h').1 ≠ 0, m v :=
  (ceilDiv_le_iff Fintype.card_pos).mpr
    (demand_succ_leadIdx_le_card_mul_orthSlice hm hb hbmin h')

/-! ### Orthogonal-hyperplane bijection and dimension reduction -/

private lemma dotProduct_succ_eq {F : Type*} [Semiring F] {k : ℕ} (x y : Fin (k + 1) → F) :
    dotProduct x y = x 0 * y 0 + dotProduct (Fin.tail x) (Fin.tail y) := by
  simp [dotProduct, Fin.sum_univ_succ, Fin.tail]

private lemma eq_zero_of_dotProduct_eq_zero_of_tail_eq_zero {F : Type*} [Field F] {k : ℕ}
    {b : NormRep F (k + 1)} (hb : leadIdx b = 0) {v : Fin (k + 1) → F}
    (hvb : dotProduct v b.1 = 0) (ht : Fin.tail v = 0) : v = 0 := by
  have hv0 : v 0 = 0 := by
    rw [dotProduct_succ_eq, (leadIdx_eq_zero_iff b).mp hb, ht] at hvb; simpa using hvb
  rw [← Fin.cons_self_tail v, hv0, ht]; ext i; induction i using Fin.cases <;> rfl

/-- Explicit bijection between `NonzeroVec F k` and nonzero vectors in `Fin (k + 1) → F`
orthogonal to `b` (`leadIdx b = 0`). -/
def orthSliceEquiv {F : Type*} [Field F] {k : ℕ} {b : NormRep F (k + 1)} (hb : leadIdx b = 0) :
    NonzeroVec F k ≃ {v : NonzeroVec F (k + 1) // dotProduct v.1 b.1 = 0} where
  toFun v' := ⟨⟨Fin.cons (-dotProduct v'.1 (Fin.tail b.1)) v'.1,
      fun h0 ↦ v'.2 (funext fun j ↦ by simpa using congr_fun h0 j.succ)⟩,
    by rw [dotProduct_succ_eq, (leadIdx_eq_zero_iff b).mp hb]; simp⟩
  invFun v := ⟨Fin.tail v.1.1,
    fun ht ↦ v.1.2 (eq_zero_of_dotProduct_eq_zero_of_tail_eq_zero hb v.2 ht)⟩
  left_inv _ := Subtype.ext <| by dsimp only; exact Fin.tail_cons _ _
  right_inv := fun ⟨⟨v, _⟩, hvb⟩ ↦ Subtype.ext <| Subtype.ext <| by
    dsimp only; have hsum := hvb
    rw [dotProduct_succ_eq, (leadIdx_eq_zero_iff b).mp hb, mul_one] at hsum
    rw [← eq_neg_of_add_eq_zero_left hsum, Fin.cons_self_tail]
/-- Underlying vector of `orthSliceEquiv hb v'`. -/
@[simp] theorem val_orthSliceEquiv_apply {F : Type*} [Field F] {k : ℕ} {b : NormRep F (k + 1)}
    (hb : leadIdx b = 0) (v' : NonzeroVec F k) :
    (orthSliceEquiv hb v').1.1 = Fin.cons (-dotProduct v'.1 (Fin.tail b.1)) v'.1 := by rfl
/-- Underlying vector of `(orthSliceEquiv hb).symm v`. -/
@[simp] theorem val_orthSliceEquiv_symm_apply {F : Type*} [Field F] {k : ℕ}
    {b : NormRep F (k + 1)} (hb : leadIdx b = 0)
    (v : {v : NonzeroVec F (k + 1) // dotProduct v.1 b.1 = 0}) :
    ((orthSliceEquiv hb).symm v).1 = Fin.tail v.1.1 := by rfl

/-- Inner-product identity `⟨(-⟨v', tail b⟩, v'), (0, h')⟩ = ⟨v', h'⟩`. -/
theorem dotProduct_orthSliceEquiv_consZero {F : Type*} [Field F] {k : ℕ}
    {b : NormRep F (k + 1)} (hb : leadIdx b = 0) (v' : NonzeroVec F k) (h' : NormRep F k) :
    dotProduct (orthSliceEquiv hb v').1.1 (NormRep.consZero h').1 = dotProduct v'.1 h'.1 := by
  rw [dotProduct_succ_eq, val_orthSliceEquiv_apply, NormRep.val_consZero]; simp

/-- Reduced multiplicity assignment `m'(v') = m(orthSliceEquiv hb v')` on `NonzeroVec F k`. -/
def reducedMult {F : Type*} [Field F] {k : ℕ} {b : NormRep F (k + 1)} (hb : leadIdx b = 0)
    (m : NonzeroVec F (k + 1) → ℕ) (v' : NonzeroVec F k) : ℕ :=
  m (orthSliceEquiv hb v').1
/-- Unapplied definitional form of `reducedMult`. -/
theorem reducedMult_def {F : Type*} [Field F] {k : ℕ} {b : NormRep F (k + 1)}
    (hb : leadIdx b = 0) (m : NonzeroVec F (k + 1) → ℕ) :
    reducedMult hb m = fun v' ↦ m (orthSliceEquiv hb v').1 := by rfl
/-- Applied definitional form of `reducedMult`. -/
@[simp] theorem reducedMult_apply {F : Type*} [Field F] {k : ℕ} {b : NormRep F (k + 1)}
    (hb : leadIdx b = 0) (m : NonzeroVec F (k + 1) → ℕ) (v' : NonzeroVec F k) :
    reducedMult hb m v' = m (orthSliceEquiv hb v').1 := by rfl

/-- Reduced demand vector `T'(j) = ⌈T(j + 1) / |F|⌉` in dimension `k`. -/
def reducedDemand (F : Type*) [Fintype F] {k : ℕ} (T : Fin (k + 1) → ℕ) (j : Fin k) : ℕ :=
  (T j.succ + Fintype.card F - 1) / Fintype.card F
/-- Unapplied definitional form of `reducedDemand`. -/
theorem reducedDemand_def (F : Type*) [Fintype F] {k : ℕ} (T : Fin (k + 1) → ℕ) :
    reducedDemand F T = fun j ↦ (T j.succ + Fintype.card F - 1) / Fintype.card F := by rfl
/-- Applied definitional form of `reducedDemand`. -/
@[simp] theorem reducedDemand_apply (F : Type*) [Fintype F] {k : ℕ} (T : Fin (k + 1) → ℕ)
    (j : Fin k) :
    reducedDemand F T j = (T j.succ + Fintype.card F - 1) / Fintype.card F := by rfl

/-- Antitonicity of `T` is preserved by passing to `reducedDemand F T`. -/
theorem reducedDemand_antitone (F : Type*) [Fintype F] {k : ℕ} {T : Fin (k + 1) → ℕ}
    (hT : Antitone T) : Antitone (reducedDemand F T) := fun _ _ hij ↦ by
  simp only [reducedDemand_apply]
  have hle : T (Fin.succ _) ≤ T (Fin.succ _) := hT (Fin.succ_le_succ_iff.mpr hij)
  exact Nat.div_le_div_right (by omega)

/-- Under `orthSliceEquiv hb`, `outsideSum (reducedMult hb m) h'.1` equals the slice sum
`∑_{⟨v, b⟩ = 0 ∧ ⟨v, (0, h')⟩ ≠ 0} m(v)`. -/
theorem outsideSum_reducedMult {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    {b : NormRep F (k + 1)} (hb : leadIdx b = 0) (m : NonzeroVec F (k + 1) → ℕ)
    (h' : NormRep F k) :
    outsideSum (reducedMult hb m) h'.1 = ∑ v : NonzeroVec F (k + 1) with
      dotProduct v.1 b.1 = 0 ∧ dotProduct v.1 (NormRep.consZero h').1 ≠ 0, m v := by
  rw [outsideSum_apply]
  refine Finset.sum_bij (fun v' _ ↦ (orthSliceEquiv hb v').1)
    (fun v' hv' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (orthSliceEquiv hb v').2, ?_⟩)
    (fun v₁' _ v₂' _ heq ↦ (orthSliceEquiv hb).injective (Subtype.ext heq))
    (fun v hv ↦ ?_) (fun _ _ ↦ rfl)
  · rw [dotProduct_orthSliceEquiv_consZero]; exact (Finset.mem_filter.mp hv').2
  · obtain ⟨_, hvb, hvh⟩ := Finset.mem_filter.mp hv
    refine ⟨(orthSliceEquiv hb).symm ⟨v, hvb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      congr_arg Subtype.val ((orthSliceEquiv hb).apply_symm_apply ⟨v, hvb⟩)⟩
    have hip := dotProduct_orthSliceEquiv_consZero hb ((orthSliceEquiv hb).symm ⟨v, hvb⟩) h'
    rw [Equiv.apply_symm_apply] at hip; exact hip ▸ hvh

/-- Reduced hyperplane inequality `T'(leadIdx h') ≤ outsideSum (reducedMult hb m) h'.1`. -/
theorem reducedDemand_le_outsideSum_reducedMult {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {k : ℕ} {T : Fin (k + 1) → ℕ} {m : NonzeroVec F (k + 1) → ℕ}
    (hm : IsILPFeasible F T m) {b : NormRep F (k + 1)} (hb : leadIdx b = 0)
    (hbmin : ∀ u : NormRep F (k + 1), leadIdx u = 0 → outsideSum m b.1 ≤ outsideSum m u.1)
    (h' : NormRep F k) :
    reducedDemand F T (leadIdx h') ≤ outsideSum (reducedMult hb m) h'.1 := by
  rw [reducedDemand_apply, outsideSum_reducedMult]
  exact ceilDiv_demand_succ_le_orthSlice hm hb hbmin h'

/-- Feasibility of `reducedMult hb m` for the reduced `k`-dimensional problem `ILP(T')`. -/
theorem isILPFeasible_reducedMult {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    {T : Fin (k + 1) → ℕ} {m : NonzeroVec F (k + 1) → ℕ} (hm : IsILPFeasible F T m)
    {b : NormRep F (k + 1)} (hb : leadIdx b = 0)
    (hbmin : ∀ u : NormRep F (k + 1), leadIdx u = 0 → outsideSum m b.1 ≤ outsideSum m u.1) :
    IsILPFeasible F (reducedDemand F T) (reducedMult hb m) :=
  isILPFeasible_iff_outsideSum.mpr (reducedDemand_le_outsideSum_reducedMult hm hb hbmin)

/-- The objective value `ilpObj (reducedMult hb m)` equals `∑_{⟨v, b⟩ = 0} m(v)`. -/
theorem ilpObj_reducedMult {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    {b : NormRep F (k + 1)} (hb : leadIdx b = 0) (m : NonzeroVec F (k + 1) → ℕ) :
    ilpObj (reducedMult hb m) =
      ∑ v : NonzeroVec F (k + 1) with dotProduct v.1 b.1 = 0, m v := by
  rw [ilpObj_apply, reducedMult_def, Equiv.sum_comp (orthSliceEquiv hb) (fun v ↦ m v.1)]
  exact (Finset.sum_subtype
    (Finset.univ.filter (fun v : NonzeroVec F (k + 1) ↦ dotProduct v.1 b.1 = 0))
    (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) m).symm

/-- Reindexing identity equating the Griesmer sum of `reducedDemand F T` with the tail terms of
the `(k + 1)`-dimensional Griesmer sum. -/
theorem griesmerSum_reducedDemand (F : Type*) [Fintype F] [Nonempty F] {k : ℕ}
    (T : Fin (k + 1) → ℕ) :
    (∑ j : Fin k,
        (reducedDemand F T j + Fintype.card F ^ (j : ℕ) - 1) / Fintype.card F ^ (j : ℕ)) =
      ∑ j : Fin k,
        (T j.succ + Fintype.card F ^ (j.succ : ℕ) - 1) / Fintype.card F ^ (j.succ : ℕ) :=
  Finset.sum_congr rfl fun j _ ↦ by
    rw [reducedDemand_apply, Fin.val_succ, ceilDiv_ceilDiv Fintype.card_pos]

/-! ### Main inductive Griesmer-type lower bound for `ILP(T)` -/

private lemma griesmerSum_fin_one (F : Type*) [Fintype F] (T : Fin 1 → ℕ) :
    (∑ j : Fin 1, (T j + Fintype.card F ^ (j : ℕ) - 1) / Fintype.card F ^ (j : ℕ)) = T 0 := by
  simp

/-- In dimension `1`, the Griesmer-type lower bound holds with equality `μ(T) = T 0`. -/
theorem ilpOpt_fin_one_eq_griesmerSum (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (T : Fin 1 → ℕ) :
    ilpOpt F T =
      ∑ j : Fin 1, (T j + Fintype.card F ^ (j : ℕ) - 1) / Fintype.card F ^ (j : ℕ) := by
  rw [ilpOpt_fin_one, griesmerSum_fin_one]

private lemma griesmer_step {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    {T : Fin (k + 1) → ℕ} {m : NonzeroVec F (k + 1) → ℕ} {b : NormRep F (k + 1)} {δ : ℕ}
    (hb : leadIdx b = 0) (hb_eq : outsideSum m b.1 = T 0 + δ)
    (hih : (∑ j : Fin k,
        (reducedDemand F T j + Fintype.card F ^ (j : ℕ) - 1) / Fintype.card F ^ (j : ℕ)) ≤
      ilpObj (reducedMult hb m)) :
    (∑ j : Fin (k + 1), (T j + Fintype.card F ^ (j : ℕ) - 1) / Fintype.card F ^ (j : ℕ)) ≤
      ilpObj m := by
  rw [griesmerSum_reducedDemand F T, ilpObj_reducedMult hb m] at hih
  have h0 : (T 0 + Fintype.card F ^ (0 : ℕ) - 1) / Fintype.card F ^ (0 : ℕ) = T 0 := by simp
  rw [Fin.sum_univ_succ, Fin.val_zero, h0, ← outsideSum_add_sum_eq_zero m b.1, hb_eq]; omega

/-- Every feasible multiplicity assignment `m` for `ILP(T)` satisfies the Griesmer-type lower
bound `∑ j, ⌈T j / |F| ^ j⌉ ≤ ilpObj m` (without requiring antitonicity of `T`). -/
theorem griesmerSum_le_ilpObj_of_isILPFeasible {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {k : ℕ} {T : Fin k → ℕ} {m : NonzeroVec F k → ℕ}
    (hm : IsILPFeasible F T m) :
    (∑ j : Fin k, (T j + Fintype.card F ^ (j : ℕ) - 1) / Fintype.card F ^ (j : ℕ)) ≤
      ilpObj m := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨b, δ, hb0, hb_eq, hbmin⟩ := exists_min_leadIdx_eq_zero hm
    exact griesmer_step hb0 hb_eq (ih (isILPFeasible_reducedMult hm hb0 hbmin))

/-- Tail Griesmer lower bound on the orthogonal slice `∑_{⟨v, b⟩ = 0} m(v)` of a minimizing
leading-index zero hyperplane `b`. -/
theorem tail_griesmerSum_le_sum_orthSlice {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} {T : Fin (k + 1) → ℕ} {m : NonzeroVec F (k + 1) → ℕ} (hm : IsILPFeasible F T m)
    {b : NormRep F (k + 1)} (hb : leadIdx b = 0)
    (hbmin : ∀ u : NormRep F (k + 1), leadIdx u = 0 → outsideSum m b.1 ≤ outsideSum m u.1) :
    (∑ j : Fin k,
        (T j.succ + Fintype.card F ^ (j.succ : ℕ) - 1) / Fintype.card F ^ (j.succ : ℕ)) ≤
      ∑ v : NonzeroVec F (k + 1) with dotProduct v.1 b.1 = 0, m v := by
  rw [← griesmerSum_reducedDemand F T, ← ilpObj_reducedMult hb m]
  exact griesmerSum_le_ilpObj_of_isILPFeasible (isILPFeasible_reducedMult hm hb hbmin)

/-- Optimal-value lower bound `∑ j, ⌈T j / |F| ^ j⌉ ≤ μ(T)` for `ilpOpt F T` and any demand
vector `T : Fin k → ℕ`. -/
theorem griesmerSum_le_ilpOpt (F : Type*) [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (T : Fin k → ℕ) :
    (∑ j : Fin k, (T j + Fintype.card F ^ (j : ℕ) - 1) / Fintype.card F ^ (j : ℕ)) ≤
      ilpOpt F T :=
  le_ilpOpt_iff.mpr fun _ hm ↦ griesmerSum_le_ilpObj_of_isILPFeasible hm

private lemma griesmerSum_le_ilpObj_of_antitone_aux {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] :
    ∀ {k : ℕ} {T : Fin k → ℕ} (_hT : Antitone T) {m : NonzeroVec F k → ℕ},
      IsILPFeasible F T m →
        (∑ j : Fin k, (T j + Fintype.card F ^ (j : ℕ) - 1) / Fintype.card F ^ (j : ℕ)) ≤
          ilpObj m
  | 0, _, _, _, _ => by simp
  | _ + 1, _, hT, _, hm => by
    obtain ⟨b, δ, hb0, hb_eq, hbmin⟩ := exists_min_leadIdx_eq_zero hm
    exact griesmer_step hb0 hb_eq (griesmerSum_le_ilpObj_of_antitone_aux
      (reducedDemand_antitone F hT) (isILPFeasible_reducedMult hm hb0 hbmin))

/-- Optimal-value lower bound `∑ j, ⌈T j / |F| ^ j⌉ ≤ μ(T)` specialized to antitone demand
vectors `T : Fin k → ℕ`. -/
theorem griesmerSum_le_ilpOpt_of_antitone (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} {T : Fin k → ℕ} (hT : Antitone T) :
    (∑ j : Fin k, (T j + Fintype.card F ^ (j : ℕ) - 1) / Fintype.card F ^ (j : ℕ)) ≤
      ilpOpt F T :=
  le_ilpOpt_iff.mpr fun _ hm ↦ griesmerSum_le_ilpObj_of_antitone_aux hT hm

/-- For `F = ZMod 2` and `k = 2` with `Antitone T`, the Griesmer-type lower bound holds with
equality `ilpOpt (ZMod 2) T = ∑ j : Fin 2, ⌈T j / 2 ^ j⌉`. -/
theorem ilpOpt_zmod_two_fin_two_eq_griesmerSum {T : Fin 2 → ℕ} (hT : Antitone T) :
    ilpOpt (ZMod 2) T =
      ∑ j : Fin 2,
        (T j + Fintype.card (ZMod 2) ^ (j : ℕ) - 1) / Fintype.card (ZMod 2) ^ (j : ℕ) := by
  rw [ilpOpt_zmod_two_fin_two hT, Fin.sum_univ_two]; simp [ZMod.card]

end Papers.arxiv_2407_18124
