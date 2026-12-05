module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolei Cui, Yuebao Wang, "A Breiman's
   theorem for conditional dependent random vector and its applications to risk theory",
   arXiv:2404.17404, https://arxiv.org/abs/2404.17404. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2404_17404.BreimanCDCorollaries

/-!
# Applications to Discrete-Time Risk Theory (Section 3)

This module formalizes Section 3 of Zhaolei Cui and Yuebao Wang (`arXiv:2404.17404`), studying
the discrete-time stochastic discount risk model of Nyrhinen (1999, 2001):
- `discountedLossSum`: stochastic discounted aggregate net losses
  `S_n = ∑_{i=1}^n X_i ∏_{j=1}^i Y_j` (Equation 3.1).
- `finiteTimeRuinProb`, `infiniteTimeRuinProb`: finite-time ruin probability `ψ_n(x)` (Equation 3.2)
  and infinite-time ruin probability `ψ(x)` (Equation 3.3).
- `geomFactorSum`, `backwardDiscountedSum`: geometric discount-moment factor (Equations 3.5–3.6)
  and backward recursive representation `T_n = (T_{n-1} + X_n) Y_n`.
- `thm3_1_finiteTimeRuin_cd` and `thm3_A_finiteTimeRuin_sarmanov`: finite-time ruin asymptotics
  (Theorems 3.1 and 3.A).

## Source correspondence

- `main.tex` (`arXiv:2404.17404`), lines 758–978 (Section 3:
  Equations 3.1–3.21, Theorems 3.A, 3.B, 3.1, and 3.2).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal Asymptotics Interval

namespace Papers.arxiv_2404_17404

/-! ### 1. Discrete-Time Risk Model Definitions and Backward Recursion -/

section RiskModelDefs

/-- Stochastic discounted value `S_n = ∑_{i=0}^{n-1} X_i ∏_{j=0}^i Y_j` of aggregate net losses
up to time `n` (Equation 3.1 of Cui–Wang, indexed from `0`). -/
def discountedLossSum {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, X i ω * ∏ j ∈ Finset.range (i + 1), Y j ω

/-- Definitional unfolding of `discountedLossSum`. -/
theorem discountedLossSum_def {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    discountedLossSum X Y n ω =
      ∑ i ∈ Finset.range n, X i ω * ∏ j ∈ Finset.range (i + 1), Y j ω := (rfl)

@[simp]
theorem discountedLossSum_zero {Ω : Type*} (X Y : ℕ → Ω → ℝ) (ω : Ω) :
    discountedLossSum X Y 0 ω = 0 := by
  simp [discountedLossSum]

theorem discountedLossSum_succ {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    discountedLossSum X Y (n + 1) ω =
      discountedLossSum X Y n ω + X n ω * ∏ j ∈ Finset.range (n + 1), Y j ω := by
  simp [discountedLossSum, Finset.sum_range_succ]

lemma measurable_discountedLossSum {Ω : Type*} [MeasurableSpace Ω] {X Y : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hY : ∀ k, Measurable (Y k)) (n : ℕ) :
    Measurable (discountedLossSum X Y n) := by
  unfold discountedLossSum
  refine Finset.measurable_sum _ fun i _ ↦ (hX i).mul ?_
  exact Finset.measurable_prod _ fun j _ ↦ hY j

/-- Finite-time ruin probability `ψ_n(x) = P(max_{1 ≤ k ≤ n} S_k > x)` at horizon `n` with
initial wealth `x` (Equation 3.2). -/
def finiteTimeRuinProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  P.real {ω | ∃ k ∈ Finset.Icc 1 n, x < discountedLossSum X Y k ω}

/-- Definitional unfolding of `finiteTimeRuinProb`. -/
theorem finiteTimeRuinProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ) :
    finiteTimeRuinProb P X Y n x =
      P.real {ω | ∃ k ∈ Finset.Icc 1 n, x < discountedLossSum X Y k ω} := (rfl)

/-- Infinite-time ruin probability `ψ(x) = P(sup_{k ≥ 1} S_k > x)` with initial wealth `x`
(Equation 3.3). -/
def infiniteTimeRuinProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : ℕ → Ω → ℝ) (x : ℝ) : ℝ :=
  P.real {ω | ∃ k ≥ 1, x < discountedLossSum X Y k ω}

/-- Definitional unfolding of `infiniteTimeRuinProb`. -/
theorem infiniteTimeRuinProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : ℕ → Ω → ℝ) (x : ℝ) :
    infiniteTimeRuinProb P X Y x = P.real {ω | ∃ k ≥ 1, x < discountedLossSum X Y k ω} := (rfl)

/-- Geometric discount factor sum `(1 - r^n) / (1 - r)` for `r ≠ 1`, extended by continuity to `n`
at `r = 1` (Equations 3.5–3.6). -/
def geomFactorSum (r : ℝ) (n : ℕ) : ℝ :=
  if r = 1 then (n : ℝ) else (1 - r ^ n) / (1 - r)

/-- Definitional unfolding of `geomFactorSum`. -/
theorem geomFactorSum_def (r : ℝ) (n : ℕ) :
    geomFactorSum r n = if r = 1 then (n : ℝ) else (1 - r ^ n) / (1 - r) := (rfl)

/-- `geomFactorSum r n` equals the finite geometric sum `∑_{i=0}^{n-1} r^i` for every `r : ℝ`. -/
@[simp]
theorem geomFactorSum_eq_sum (r : ℝ) (n : ℕ) :
    geomFactorSum r n = ∑ i ∈ Finset.range n, r ^ i := by
  dsimp only [geomFactorSum]
  split_ifs with hr
  · subst hr; simp
  · rw [geom_sum_eq hr, ← neg_div_neg_eq, neg_sub, neg_sub]

/-- Backward recursive discounted loss sum `T_0 = 0`, `T_{n+1} = (T_n + X_n) Y_n`. -/
def backwardDiscountedSum {Ω : Type*} (X Y : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | n + 1, ω => (backwardDiscountedSum X Y n ω + X n ω) * Y n ω

@[simp]
theorem backwardDiscountedSum_zero {Ω : Type*} (X Y : ℕ → Ω → ℝ) (ω : Ω) :
    backwardDiscountedSum X Y 0 ω = 0 := (rfl)

@[simp]
theorem backwardDiscountedSum_succ {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    backwardDiscountedSum X Y (n + 1) ω =
      (backwardDiscountedSum X Y n ω + X n ω) * Y n ω := (rfl)

lemma measurable_backwardDiscountedSum {Ω : Type*} [MeasurableSpace Ω] {X Y : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hY : ∀ k, Measurable (Y k)) :
    ∀ n : ℕ, Measurable (backwardDiscountedSum X Y n)
  | 0 => measurable_const
  | n + 1 => ((measurable_backwardDiscountedSum hX hY n).add (hX n)).mul (hY n)

end RiskModelDefs

/-! ### 2. Distributional Equality `S_n =^d T_n` Under i.i.d. Risks -/

section DistributionalReversal

private def piForwardSum (n : ℕ) (z : Fin n → ℝ × ℝ) : ℝ :=
  ∑ i : Fin n, (z i).1 * ∏ j ∈ Finset.univ.filter (· ≤ i), (z j).2

private def piBackwardSum (n : ℕ) (z : Fin n → ℝ × ℝ) : ℝ :=
  ∑ i : Fin n, (z i).1 * ∏ j ∈ Finset.univ.filter (i ≤ ·), (z j).2

private lemma measurable_piForwardSum (n : ℕ) : Measurable (piForwardSum n) := by
  unfold piForwardSum
  refine Finset.measurable_sum _ fun i _ ↦ (measurable_fst.comp (measurable_pi_apply i)).mul ?_
  exact Finset.measurable_prod _ fun j _ ↦ measurable_snd.comp (measurable_pi_apply j)

private lemma piForwardSum_eq_discountedLossSum {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    piForwardSum n (fun i : Fin n ↦ (X i.1 ω, Y i.1 ω)) = discountedLossSum X Y n ω := by
  unfold piForwardSum discountedLossSum
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  refine Finset.prod_bij (fun (j : Fin n) _ ↦ (j : ℕ)) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro m hm
    have hm_lt : m < n := Nat.lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.succ_le_of_lt i.2)
    exact ⟨⟨m, hm_lt⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Nat.le_of_lt_succ (Finset.mem_range.mp hm)⟩, rfl⟩
  · intro _ _; rfl

private lemma piBackwardSum_eq_backwardDiscountedSum {Ω : Type*} (X Y : ℕ → Ω → ℝ) :
    ∀ (n : ℕ) (ω : Ω),
      piBackwardSum n (fun i : Fin n ↦ (X i.1 ω, Y i.1 ω)) = backwardDiscountedSum X Y n ω
  | 0, _ => by simp [piBackwardSum]
  | n + 1, ω => by
    unfold piBackwardSum
    rw [Fin.sum_univ_castSucc, backwardDiscountedSum_succ]
    have hlast : Finset.univ.filter ((Fin.last n) ≤ ·) = {Fin.last n} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_iff_val_le_val, Fin.val_last]
      exact ⟨fun h ↦ Fin.ext (le_antisymm (Nat.le_of_lt_succ j.2) h), fun h ↦ h ▸ le_rfl⟩
    rw [hlast, Finset.prod_singleton, add_mul]
    congr 1
    rw [← piBackwardSum_eq_backwardDiscountedSum X Y n ω, piBackwardSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc]
    congr 1
    have hsplit : Finset.univ.filter (i.castSucc ≤ ·) =
        insert (Fin.last n) ((Finset.univ.filter (i ≤ ·)).map Fin.castSuccEmb) := by
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp [Fin.le_last]
      · intro k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.castSucc_ne_last, false_or, Finset.mem_map, Fin.castSuccEmb_apply,
          Fin.castSucc_inj, exists_eq_right, Fin.castSucc_le_castSucc_iff]
    rw [hsplit, Finset.prod_insert (by simp), Finset.prod_map, mul_comm]
    rfl

private lemma piForwardSum_piCongrLeft_rev (n : ℕ) (z : Fin n → ℝ × ℝ) :
    piForwardSum n (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ × ℝ) Fin.revPerm z) =
      piBackwardSum n z := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ × ℝ) Fin.revPerm
  have he_apply : ∀ k : Fin n, e z (Fin.revPerm k) = z k :=
    fun k ↦ MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n ↦ ℝ × ℝ) Fin.revPerm z k
  dsimp only [piForwardSum, piBackwardSum]
  refine (Equiv.sum_comp Fin.revPerm (fun i : Fin n ↦
    (e z i).1 * ∏ j ∈ Finset.univ.filter (· ≤ i), (e z j).2)).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [he_apply i]
  congr 1
  have hprod := Finset.prod_map (Finset.univ.filter (i ≤ ·)) Fin.revPerm.toEmbedding
    (fun j : Fin n ↦ (e z j).2)
  have hmap : (Finset.univ.filter (i ≤ ·)).map Fin.revPerm.toEmbedding =
      Finset.univ.filter (· ≤ Fin.revPerm i) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding, Fin.revPerm_apply]
    refine ⟨?_, fun hj ↦ ⟨Fin.rev j, ?_, Fin.rev_rev j⟩⟩
    · rintro ⟨k, hik, rfl⟩
      exact Fin.rev_le_rev.mpr hik
    · exact Fin.rev_le_rev.mp (by simpa using hj)
  rw [hmap] at hprod
  refine hprod.trans (Finset.prod_congr rfl fun k _ ↦ ?_)
  dsimp only [Function.comp_apply, Equiv.coe_toEmbedding]
  rw [he_apply k]

/-- Under i.i.d. `(X_k, Y_k)`, the forward discounted loss sum `S_n` and backward recursive sum
`T_n` have identical probability distributions (`S_n =^d T_n`). -/
theorem discountedLossSum_distrib_eq_backwardDiscountedSum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hY : ∀ k, Measurable (Y k))
    (h_ind : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (h_ident : ∀ k, P.map (fun ω ↦ (X k ω, Y k ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω)))
    (n : ℕ) :
    P.map (discountedLossSum X Y n) = P.map (backwardDiscountedSum X Y n) := by
  let Z : Fin n → Ω → ℝ × ℝ := fun i ω ↦ (X i.1 ω, Y i.1 ω)
  have hZ_meas : ∀ i : Fin n, Measurable (Z i) := fun i ↦ (hX i.1).prodMk (hY i.1)
  have hZ_ind : iIndepFun Z P := h_ind.precomp Fin.val_injective
  have hZ_pi : P.map (fun ω (i : Fin n) ↦ Z i ω) =
      Measure.pi (fun _ : Fin n ↦ P.map (fun ω ↦ (X 0 ω, Y 0 ω))) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hZ_meas i).aemeasurable)).mp hZ_ind]
    congr 1; funext i; exact h_ident i.1
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ × ℝ) Fin.revPerm
  have he_mp : MeasurePreserving e
      (Measure.pi (fun _ : Fin n ↦ P.map (fun ω ↦ (X 0 ω, Y 0 ω))))
      (Measure.pi (fun _ : Fin n ↦ P.map (fun ω ↦ (X 0 ω, Y 0 ω)))) :=
    MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin n ↦ P.map (fun ω ↦ (X 0 ω, Y 0 ω))) Fin.revPerm
  have hfwd_eq : discountedLossSum X Y n = piForwardSum n ∘ (fun ω (i : Fin n) ↦ Z i ω) := by
    ext ω; exact (piForwardSum_eq_discountedLossSum X Y n ω).symm
  have hbwd_eq : backwardDiscountedSum X Y n =
      (piForwardSum n ∘ e) ∘ (fun ω (i : Fin n) ↦ Z i ω) := by
    ext ω
    dsimp only [Function.comp_apply]
    rw [piForwardSum_piCongrLeft_rev, piBackwardSum_eq_backwardDiscountedSum]
  have hZ_pi_meas : Measurable (fun ω (i : Fin n) ↦ Z i ω) := measurable_pi_iff.mpr hZ_meas
  rw [hfwd_eq, hbwd_eq, ← Measure.map_map (measurable_piForwardSum n) hZ_pi_meas,
    ← Measure.map_map ((measurable_piForwardSum n).comp e.measurable) hZ_pi_meas,
    hZ_pi, ← Measure.map_map (measurable_piForwardSum n) e.measurable, he_mp.map_eq]

end DistributionalReversal

/-! ### 3. Independence, Positive-Part Invariance, and Convolution Tail Step -/

section FiniteTimeHelpers

private def prefixBackwardSum : ∀ (n : ℕ), (Finset.range n → ℝ × ℝ) → ℝ
  | 0, _ => 0
  | n + 1, z =>
      (prefixBackwardSum n (fun i : Finset.range n ↦
        z ⟨i.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp i.2))⟩) +
        (z ⟨n, Finset.self_mem_range_succ n⟩).1) * (z ⟨n, Finset.self_mem_range_succ n⟩).2

private lemma measurable_prefixBackwardSum : ∀ n : ℕ, Measurable (prefixBackwardSum n)
  | 0 => measurable_const
  | n + 1 =>
      (((measurable_prefixBackwardSum n).comp (measurable_pi_iff.mpr fun _ ↦
        measurable_pi_apply _)).add (measurable_fst.comp (measurable_pi_apply _))).mul
        (measurable_snd.comp (measurable_pi_apply _))

private lemma prefixBackwardSum_eq {Ω : Type*} (X Y : ℕ → Ω → ℝ) :
    ∀ (n : ℕ) (ω : Ω),
      prefixBackwardSum n (fun i : Finset.range n ↦ (X i.1 ω, Y i.1 ω)) =
        backwardDiscountedSum X Y n ω
  | 0, _ => rfl
  | n + 1, ω => by
      dsimp only [prefixBackwardSum, backwardDiscountedSum]
      rw [prefixBackwardSum_eq X Y n ω]

lemma indepFun_backwardDiscountedSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hY : ∀ k, Measurable (Y k))
    (h_ind : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P) (n : ℕ) :
    IndepFun (backwardDiscountedSum X Y n) (fun ω ↦ (X n ω, Y n ω)) P := by
  have hdisj : Disjoint (Finset.range n) {n} := Finset.disjoint_singleton_right.mpr
    (Finset.notMem_range_self)
  have hfin := h_ind.indepFun_finset (Finset.range n) {n} hdisj
    (fun k ↦ (hX k).prodMk (hY k))
  have hcomp := hfin.comp (measurable_prefixBackwardSum n)
    (measurable_pi_apply (⟨n, Finset.mem_singleton_self n⟩ : ({n} : Finset ℕ)))
  refine hcomp.congr (Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  exact prefixBackwardSum_eq X Y n ω

lemma posPart_tail_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {x : ℝ} (hx : 0 ≤ x) :
    1 - cdf (P.map (fun ω ↦ max (X ω) 0)) x = 1 - cdf (P.map X) x := by
  have hXp : Measurable (fun ω ↦ max (X ω) 0) := hX.max measurable_const
  have _ : IsProbabilityMeasure (P.map (fun ω ↦ max (X ω) 0)) :=
    (Measure.isProbabilityMeasure_map_iff hXp.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, ← Measure.measureReal_Ioi_eq_one_sub_cdf,
    map_measureReal_apply hXp measurableSet_Ioi, map_measureReal_apply hX measurableSet_Ioi]
  congr 1; ext ω
  simp only [Set.mem_preimage, Set.mem_Ioi, lt_max_iff]
  exact ⟨fun h ↦ h.resolve_right (not_lt.mpr hx), fun h ↦ Or.inl h⟩

lemma posPart_isCondDepWith {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {s : ℝ → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hCD : IsCondDepWith P X Y s) :
    IsCondDepWith P (fun ω ↦ max (X ω) 0) Y s := by
  have hXp : Measurable (fun ω ↦ max (X ω) 0) := hX.max measurable_const
  obtain ⟨hs_m, hs_pos, hinf0, hlim0, hunif0⟩ := (isCondDepWith_iff P X Y s).mp hCD
  have hinf_xp : HasInfiniteRightEndpoint (cdf (P.map (fun ω ↦ max (X ω) 0))) := by
    refine hasInfiniteRightEndpoint_iff.mpr fun x ↦ sub_pos.mp ?_
    by_cases hx : 0 ≤ x
    · rw [posPart_tail_eq hX hx]; exact hinf0.one_sub_pos x
    · push Not at hx
      have h0 : 0 < 1 - cdf (P.map X) 0 := hinf0.one_sub_pos 0
      rw [← posPart_tail_eq hX le_rfl] at h0
      exact lt_of_lt_of_le h0 (sub_le_sub_left ((isCdf_cdf _).monotone hx.le) 1)
  have hratio_eq : ∀ {x : ℝ}, 0 ≤ x → ∀ y t : ℝ,
      condTailRatio P (fun ω ↦ max (X ω) 0) Y x y t = condTailRatio P X Y x y t := by
    intro x hx y t
    rw [condTailRatio_def, condTailRatio_def]
    congr 2; ext ω
    simp only [Set.mem_ofPred_eq, lt_max_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_right (not_lt.mpr hx), h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨Or.inl h1, h2⟩⟩
  refine (isCondDepWith_iff P (fun ω ↦ max (X ω) 0) Y s).mpr
    ⟨hs_m, hs_pos, hinf_xp, fun x y hy ↦ ?_, fun ε hε ↦ ?_⟩
  · by_cases hx : 0 ≤ x
    · obtain ⟨L, hL⟩ := (hasCondTailLim_iff P X Y x y).mp (hlim0 x y hy)
      exact (hasCondTailLim_iff P _ Y x y).mpr
        ⟨L, hL.congr fun t ↦ (hratio_eq hx y t).symm⟩
    · push Not at hx
      refine (hasCondTailLim_iff P _ Y x y).mpr ⟨1, ?_⟩
      have hnum : ∀ t : ℝ, P.real {ω | x < max (X ω) 0 ∧ Y ω ∈ Set.Ico y (y + t)} =
          P.real {ω | Y ω ∈ Set.Ico y (y + t)} := fun t ↦ by
        congr 1; ext ω; simp only [Set.mem_ofPred_eq, lt_max_iff, and_iff_right_iff_imp]
        intro _; exact Or.inr hx
      have hden : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < P.real {ω | Y ω ∈ Set.Ico y (y + t)} := by
        refine eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_
        have heq : P.real {ω | Y ω ∈ Set.Ico y (y + t)} = (P.map Y).real (Set.Ico y (y + t)) := by
          rw [map_measureReal_apply hY measurableSet_Ico]; rfl
        rw [heq]
        exact measureReal_Ico_pos_of_mem_rightPosSupport (P.map Y) hy ht
      exact tendsto_const_nhds.congr' (hden.mono fun t ht ↦ by
        rw [condTailRatio_def, hnum t, div_self ht.ne'])
  · filter_upwards [hunif0 ε hε, eventually_gt_atTop (0 : ℝ)] with x hx hx0 y hy
    have hlim_eq : condTailLim P (fun ω ↦ max (X ω) 0) Y x y = condTailLim P X Y x y := by
      rw [condTailLim_def, condTailLim_def]
      exact congr_arg (limUnder (𝓝[>] (0 : ℝ))) (funext fun t ↦ hratio_eq hx0.le y t)
    rw [hlim_eq, posPart_tail_eq hX hx0.le]
    exact hx y hy

lemma finiteTimeRuinProb_sandwiched {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hY : ∀ k, Measurable (Y k)) (hYpos : ∀ᵐ ω ∂P, ∀ k, 0 < Y k ω)
    {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    P.real {ω | x < discountedLossSum X Y n ω} ≤ finiteTimeRuinProb P X Y n x ∧
      finiteTimeRuinProb P X Y n x ≤
        P.real {ω | x < discountedLossSum (fun k ω ↦ max (X k ω) 0) Y n ω} := by
  let Xp : ℕ → Ω → ℝ := fun k ω ↦ max (X k ω) 0
  have hXp : ∀ k, Measurable (Xp k) := fun k ↦ (hX k).max measurable_const
  have hS_meas : ∀ k, Measurable (discountedLossSum X Y k) :=
    measurable_discountedLossSum hX hY
  have hSp_meas : ∀ k, Measurable (discountedLossSum Xp Y k) :=
    measurable_discountedLossSum hXp hY
  refine ⟨?_, ?_⟩
  · refine measureReal_mono (fun ω hω ↦ ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, hω⟩)
      (measure_ne_top P _)
  · have hae_sub : ∀ᵐ ω ∂P,
        (∃ k ∈ Finset.Icc 1 n, x < discountedLossSum X Y k ω) →
          x < discountedLossSum Xp Y n ω := by
      filter_upwards [hYpos] with ω hy
      rintro ⟨k, hk, hxk⟩
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      have hle1 : discountedLossSum X Y k ω ≤ discountedLossSum Xp Y k ω := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (le_max_left _ _) ?_
        exact Finset.prod_nonneg fun j _ ↦ (hy j).le
      have hle2 : discountedLossSum Xp Y k ω ≤ discountedLossSum Xp Y n ω := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkn) fun i _ _ ↦ ?_
        exact mul_nonneg (le_max_right _ _) (Finset.prod_nonneg fun j _ ↦ (hy j).le)
      exact hxk.trans_le (hle1.trans hle2)
    calc finiteTimeRuinProb P X Y n x
        ≤ P.real ({ω | ∃ k ∈ Finset.Icc 1 n, x < discountedLossSum X Y k ω} ∩
            {ω | x < discountedLossSum Xp Y n ω}) := by
          dsimp only [finiteTimeRuinProb]
          rw [measureReal_def, measureReal_def]
          refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae (μ := P) ?_)
          filter_upwards [hae_sub] with ω hω h1
          exact ⟨h1, hω h1⟩
      _ ≤ P.real {ω | x < discountedLossSum Xp Y n ω} :=
          measureReal_mono Set.inter_subset_right (measure_ne_top P _)

lemma ident_pair_transfer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₀ Y₀ X₁ Y₁ : Ω → ℝ} {s : ℝ → ℝ} {α : ℝ}
    (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀) (hX₁ : Measurable X₁) (hY₁ : Measurable Y₁)
    (h_ident : P.map (fun ω ↦ (X₁ ω, Y₁ ω)) = P.map (fun ω ↦ (X₀ ω, Y₀ ω))) :
    P.map X₁ = P.map X₀ ∧
    P.map Y₁ = P.map Y₀ ∧
    ((∀ᵐ ω ∂P, 0 < Y₀ ω) → ∀ᵐ ω ∂P, 0 < Y₁ ω) ∧
    (IsCondDepWith P X₀ Y₀ s → IsCondDepWith P X₁ Y₁ s) ∧
    (∀ β : ℝ, Integrable (fun ω ↦ (Y₀ ω) ^ β) P → Integrable (fun ω ↦ (Y₁ ω) ^ β) P) ∧
    (Measurable s → ∫ ω, (Y₁ ω) ^ α * s (Y₁ ω) ∂P = ∫ ω, (Y₀ ω) ^ α * s (Y₀ ω) ∂P) ∧
    (∫ ω, (Y₁ ω) ^ α ∂P = ∫ ω, (Y₀ ω) ^ α ∂P) := by
  have hmapX : P.map X₁ = P.map X₀ := by
    have h1 : X₁ = Prod.fst ∘ (fun ω ↦ (X₁ ω, Y₁ ω)) := rfl
    have h0 : X₀ = Prod.fst ∘ (fun ω ↦ (X₀ ω, Y₀ ω)) := rfl
    rw [h1, h0, ← Measure.map_map measurable_fst (hX₁.prodMk hY₁),
      ← Measure.map_map measurable_fst (hX₀.prodMk hY₀), h_ident]
  have hmapY : P.map Y₁ = P.map Y₀ := by
    have h1 : Y₁ = Prod.snd ∘ (fun ω ↦ (X₁ ω, Y₁ ω)) := rfl
    have h0 : Y₀ = Prod.snd ∘ (fun ω ↦ (X₀ ω, Y₀ ω)) := rfl
    rw [h1, h0, ← Measure.map_map measurable_snd (hX₁.prodMk hY₁),
      ← Measure.map_map measurable_snd (hX₀.prodMk hY₀), h_ident]
  refine ⟨hmapX, hmapY, fun hpos ↦ ?_, fun hCD ↦ ?_, fun β hi ↦ ?_, fun hs ↦ ?_, ?_⟩
  · refine (ae_map_iff hY₁.aemeasurable measurableSet_Ioi).mp ?_
    rw [hmapY]
    exact (ae_map_iff hY₀.aemeasurable measurableSet_Ioi).mpr hpos
  · obtain ⟨hs_m, hs_pos, hinf0, hlim0, hunif0⟩ := (isCondDepWith_iff P X₀ Y₀ s).mp hCD
    have hratio_eq : ∀ x y t : ℝ, condTailRatio P X₁ Y₁ x y t = condTailRatio P X₀ Y₀ x y t := by
      intro x y t
      rw [condTailRatio_def, condTailRatio_def]
      have hnum_set : ∀ (U V : Ω → ℝ), {ω | x < U ω ∧ V ω ∈ Set.Ico y (y + t)} =
          (fun ω ↦ (U ω, V ω)) ⁻¹' {p : ℝ × ℝ | x < p.1 ∧ p.2 ∈ Set.Ico y (y + t)} := fun _ _ ↦ rfl
      have hden_set : ∀ (V : Ω → ℝ), {ω | V ω ∈ Set.Ico y (y + t)} = V ⁻¹' Set.Ico y (y + t) :=
        fun _ ↦ rfl
      have hmeas_num : MeasurableSet {p : ℝ × ℝ | x < p.1 ∧ p.2 ∈ Set.Ico y (y + t)} :=
        (measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_Ico.preimage measurable_snd)
      rw [hnum_set, hnum_set, hden_set, hden_set,
        ← map_measureReal_apply (hX₁.prodMk hY₁) hmeas_num,
        ← map_measureReal_apply (hX₀.prodMk hY₀) hmeas_num,
        ← map_measureReal_apply hY₁ measurableSet_Ico,
        ← map_measureReal_apply hY₀ measurableSet_Ico, h_ident, hmapY]
    have hlim_eq : ∀ x y : ℝ, condTailLim P X₁ Y₁ x y = condTailLim P X₀ Y₀ x y := fun x y ↦ by
      rw [condTailLim_def, condTailLim_def]
      exact congr_arg (limUnder (𝓝[>] (0 : ℝ))) (funext fun t ↦ hratio_eq x y t)
    refine (isCondDepWith_iff P X₁ Y₁ s).mpr ⟨hs_m, hs_pos, ?_, fun x y hy ↦ ?_, fun ε hε ↦ ?_⟩
    · rw [hmapX]; exact hinf0
    · rw [hmapY] at hy
      obtain ⟨L, hL⟩ := (hasCondTailLim_iff P X₀ Y₀ x y).mp (hlim0 x y hy)
      exact (hasCondTailLim_iff P X₁ Y₁ x y).mpr
        ⟨L, hL.congr fun t ↦ (hratio_eq x y t).symm⟩
    · filter_upwards [hunif0 ε hε] with x hx y hy
      rw [hmapY] at hy
      rw [hlim_eq x y, hmapX]
      exact hx y hy
  · have hm : Integrable (fun y : ℝ ↦ y ^ β) (P.map Y₀) :=
      (integrable_map_measure (measurable_id.pow_const β).aestronglyMeasurable
        hY₀.aemeasurable).mpr hi
    rw [← hmapY] at hm
    exact (integrable_map_measure (measurable_id.pow_const β).aestronglyMeasurable
      hY₁.aemeasurable).mp hm
  · have hmeas_f : Measurable (fun y : ℝ ↦ y ^ α * s y) :=
      (measurable_id.pow_const α).mul hs
    rw [← integral_map hY₁.aemeasurable hmeas_f.aestronglyMeasurable,
      ← integral_map hY₀.aemeasurable hmeas_f.aestronglyMeasurable, hmapY]
  · have hmeas_f : Measurable (fun y : ℝ ↦ y ^ α) := measurable_id.pow_const α
    rw [← integral_map hY₁.aemeasurable hmeas_f.aestronglyMeasurable,
      ← integral_map hY₀.aemeasurable hmeas_f.aestronglyMeasurable, hmapY]

end FiniteTimeHelpers

end Papers.arxiv_2404_17404

end

end
