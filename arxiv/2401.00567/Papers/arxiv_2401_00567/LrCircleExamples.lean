module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: el Houcein el Abdalaoui, Michael Lin, "Mean
   ergodic theorems in $L^r(\mu)$ and $H^r(\mathbb T)$, $0<r<1$", arXiv:2401.00567,
   https://arxiv.org/abs/2401.00567. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00567.LrErgodic
public import Papers.arxiv_2401_00567.HardyRadial
public import Mathlib.Dynamics.Ergodic.AddCircleAdd

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.AddCircle.Real
import Papers.arxiv_2401_00567.HardyCircleAux
import Papers.arxiv_2401_00567.LrMajorExample
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Circle Coboundary Closure and Constant $1$ Example (`arXiv:2401.00567`, §2)

Formalizes the circle-rotation coboundary-closure theorems from Section 2 of el Abdalaoui and Lin
(`arXiv:2401.00567`):
- Equality of coboundary closures $\overline{(I - T_\alpha)L^r} = \overline{(I - T_\beta)L^r}$
  for arbitrary irrational rotations on $\mathbb{T}$ (`Lemma \ref{WCT}`).
- Membership $\mathbf{1} \in \overline{(I - T_\alpha)L^r}$ for every irrational rotation and
  $0 < r < 1/3$ on both `UnitAddCircle` and `(circleRot α, circleMeasure)`
  (`Proposition \ref{example}`), combining `Lemma \ref{WCT}` with `Proposition \ref{major}`
  (`Papers.arxiv_2401_00567.LrMajorExample`).
- Non-degeneracy of `(circleRot α, circleMeasure)`: $\mathbf{1} \notin (I - T_\alpha)L^r$ for
  $0 < r < 1$, and $\mathbf{1} \notin \overline{(I - T_\alpha)L^1}$ at $r = 1$.

## Main declarations
- `inCoboundaryClosure_circle_eq_of_irrational`: `Lemma \ref{WCT}`.
- `one_mem_inCoboundaryClosure_unitAddCircle`,
  `one_mem_inCoboundaryClosure_unitAddCircle_complex`, and
  `one_mem_inCoboundaryClosure_circleRot`: `Proposition \ref{example}`.
- `one_notMem_coboundarySet_circleRot` and `one_notMem_inCoboundaryClosure_circleRot_one`:
  non-degeneracy of the wrapped circle rotation (`1` is not a coboundary for $0 < r < 1$ and not
  in the $L^1$ coboundary closure).

## Source correspondence
Section 2 (`Lemma \ref{WCT}` and `Proposition \ref{example}`) of
`main.tex` (lines 350–388).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2401_00567

section LemmaWCT

private lemma isProbabilityMeasure_unitAddCircle :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

private lemma norm_coe_unitAddCircle_le_abs (t : ℝ) :
    ‖(t : UnitAddCircle)‖ ≤ |t| := by
  rw [UnitAddCircle.norm_eq]
  simpa only [Int.cast_zero, sub_zero] using round_le t 0

private lemma exists_pos_nsmul_dist_lt_of_irrational {α : ℝ} (hα : Irrational α)
    (b : UnitAddCircle) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, 1 ≤ n ∧ dist ((n : ℕ) • (α : UnitAddCircle)) b < δ := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  let M : ℕ := N + 1
  have hM_pos : (0 : ℝ) < M := by positivity
  let idx : Fin (M + 1) → Fin M := fun k ↦
    ⟨Nat.floor ((AddCircle.equivIco (1 : ℝ) 0 ((k : ℕ) • (α : UnitAddCircle)) : ℝ) * M), by
      refine Nat.floor_lt (mul_nonneg ?_ hM_pos.le) |>.mpr ?_
      · exact (AddCircle.equivIco (1 : ℝ) 0 _).2.1
      · have hlt : (AddCircle.equivIco (1 : ℝ) 0 ((k : ℕ) • (α : UnitAddCircle)) : ℝ) < 1 := by
          simpa using (AddCircle.equivIco (1 : ℝ) 0 _).2.2
        nlinarith⟩
  obtain ⟨i, j, hij_ne, hij_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt idx (by simp)
  wlog hij_lt : (i : ℕ) < (j : ℕ) generalizing i j
  · exact this j i hij_ne.symm hij_eq.symm
      (lt_of_le_of_ne (Nat.not_lt.mp hij_lt) (Fin.val_ne_of_ne hij_ne).symm)
  let d : ℕ := (j : ℕ) - (i : ℕ)
  have hd1 : 1 ≤ d := Nat.sub_pos_of_lt hij_lt
  let xi : ℝ := AddCircle.equivIco (1 : ℝ) 0 ((i : ℕ) • (α : UnitAddCircle))
  let xj : ℝ := AddCircle.equivIco (1 : ℝ) 0 ((j : ℕ) • (α : UnitAddCircle))
  have hfl : Nat.floor (xi * M) = Nat.floor (xj * M) := Fin.mk.inj hij_eq
  have hxi0 : 0 ≤ xi := (AddCircle.equivIco (1 : ℝ) 0 _).2.1
  have hxj0 : 0 ≤ xj := (AddCircle.equivIco (1 : ℝ) 0 _).2.1
  have hdiff_lt : |xj - xi| < δ := by
    have hi_lo : (Nat.floor (xi * M) : ℝ) ≤ xi * M := Nat.floor_le (mul_nonneg hxi0 hM_pos.le)
    have hi_hi : xi * M < (Nat.floor (xi * M) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hj_lo : (Nat.floor (xi * M) : ℝ) ≤ xj * M := hfl ▸ Nat.floor_le (mul_nonneg hxj0 hM_pos.le)
    have hj_hi : xj * M < (Nat.floor (xi * M) : ℝ) + 1 := hfl ▸ Nat.lt_floor_add_one _
    have hmul_lt : |xj - xi| * M < 1 := by
      rw [← abs_of_pos hM_pos, ← abs_mul, sub_mul, abs_lt]
      constructor <;> linarith
    have hlt_inv : |xj - xi| < 1 / (M : ℝ) := (lt_div_iff₀ hM_pos).mpr hmul_lt
    exact hlt_inv.trans (by simpa [M] using hN)
  let z : UnitAddCircle := d • (α : UnitAddCircle)
  have hz_eq : z = ((xj - xi : ℝ) : UnitAddCircle) := by
    have hj_sub : (j : ℕ) = d + (i : ℕ) := (Nat.sub_add_cancel hij_lt.le).symm
    have hsub : (j : ℕ) • (α : UnitAddCircle) - (i : ℕ) • (α : UnitAddCircle) = z := by
      rw [hj_sub, add_nsmul, add_sub_cancel_right]
    rw [← hsub, AddCircle.coe_sub, AddCircle.coe_equivIco, AddCircle.coe_equivIco]
  have hz_norm : ‖z‖ < δ := by
    rw [hz_eq]
    exact (norm_coe_unitAddCircle_le_abs _).trans_lt hdiff_lt
  have hz_ne : z ≠ 0 := by
    intro hz0
    dsimp only [z] at hz0
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.coe_eq_zero_iff] at hz0
    rcases hz0 with ⟨m, hm⟩
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine hα.ne_rat (m / d : ℚ) ?_
    push_cast
    rw [eq_div_iff hd0]
    simpa [zsmul_eq_mul, mul_comm] using hm.symm
  let u : ℝ := AddCircle.equivIco (1 : ℝ) 0 z
  have hu_mem : u ∈ Set.Ico (0 : ℝ) 1 := by simpa using (AddCircle.equivIco (1 : ℝ) 0 z).2
  have hu_pos : 0 < u := by
    refine lt_of_le_of_ne hu_mem.1 (fun hu0 ↦ hz_ne ?_)
    have : (u : UnitAddCircle) = z := AddCircle.coe_equivIco
    rw [← this, ← hu0, AddCircle.coe_zero]
  have hu_norm : |u - round u| < δ := by
    rwa [← UnitAddCircle.norm_eq, AddCircle.coe_equivIco]
  have hround_cases : round u = 0 ∨ round u = 1 := by
    have hr := abs_sub_round u
    rw [abs_le] at hr
    have hlo : (-1 : ℤ) < round u := by
      rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith [hu_mem.1, hr.1]
    have hhi : round u < (2 : ℤ) := by
      rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith [hu_mem.2, hr.2]
    omega
  rcases hround_cases with hr0 | hr1
  · rw [hr0, Int.cast_zero, sub_zero, abs_of_pos hu_pos] at hu_norm
    let v : ℝ := AddCircle.equivIco (1 : ℝ) 0 b
    have hv_mem : v ∈ Set.Ico (0 : ℝ) 1 := by simpa using (AddCircle.equivIco (1 : ℝ) 0 b).2
    let k : ℕ := Nat.floor (v / u) + 1
    have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
    have hku_gt : v < (k : ℝ) * u := by
      have h1 : v / u < (k : ℝ) := by
        simpa [k] using Nat.lt_floor_add_one (v / u)
      exact (div_lt_iff₀ hu_pos).mp h1
    have hku_le : (k : ℝ) * u ≤ v + u := by
      have h1 : (k : ℝ) - 1 ≤ v / u := by
        simpa [k] using Nat.floor_le (div_nonneg hv_mem.1 hu_pos.le)
      have h2 : ((k : ℝ) - 1) * u ≤ v := (le_div_iff₀ hu_pos).mp h1
      linarith
    have hz_coe : (u : UnitAddCircle) = z := AddCircle.coe_equivIco
    have hb_coe : (v : UnitAddCircle) = b := AddCircle.coe_equivIco
    refine ⟨k * d, Nat.mul_pos hk1 hd1, ?_⟩
    rw [mul_comm k d, mul_nsmul, show d • (α : UnitAddCircle) = z from rfl,
      dist_eq_norm, ← hz_coe, ← hb_coe, ← AddCircle.coe_nsmul, nsmul_eq_mul,
      ← AddCircle.coe_sub]
    refine (norm_coe_unitAddCircle_le_abs _).trans_lt ?_
    rw [abs_of_pos (sub_pos.mpr hku_gt)]
    linarith
  · rw [hr1, Int.cast_one] at hu_norm
    let w : ℝ := 1 - u
    have hw_pos : 0 < w := sub_pos.mpr hu_mem.2
    have hw_lt : w < δ := by
      rw [abs_of_neg (sub_neg.mpr hu_mem.2), neg_sub] at hu_norm
      exact hu_norm
    let v : ℝ := AddCircle.equivIco (1 : ℝ) 0 (-b)
    have hv_mem : v ∈ Set.Ico (0 : ℝ) 1 := by simpa using (AddCircle.equivIco (1 : ℝ) 0 (-b)).2
    let k : ℕ := Nat.floor (v / w) + 1
    have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
    have hkw_gt : v < (k : ℝ) * w := by
      have h1 : v / w < (k : ℝ) := by
        simpa [k] using Nat.lt_floor_add_one (v / w)
      exact (div_lt_iff₀ hw_pos).mp h1
    have hkw_le : (k : ℝ) * w ≤ v + w := by
      have h1 : (k : ℝ) - 1 ≤ v / w := by
        simpa [k] using Nat.floor_le (div_nonneg hv_mem.1 hw_pos.le)
      have h2 : ((k : ℝ) - 1) * w ≤ v := (le_div_iff₀ hw_pos).mp h1
      linarith
    refine ⟨k * d, Nat.mul_pos hk1 hd1, ?_⟩
    have hu_eq_neg_w : (u : UnitAddCircle) = -(w : UnitAddCircle) := by
      rw [← AddCircle.coe_neg, ← sub_eq_zero, ← AddCircle.coe_sub]
      simp [w, AddCircle.coe_period]
    have hz_coe : (u : UnitAddCircle) = z := AddCircle.coe_equivIco
    have hb_coe : b = -(v : UnitAddCircle) := by
      have h1 : (v : UnitAddCircle) = -b := AddCircle.coe_equivIco
      rw [h1, neg_neg]
    have hdiff_eq : (k * d) • (α : UnitAddCircle) - b =
        -(((k : ℝ) * w - v : ℝ) : UnitAddCircle) := by
      rw [mul_comm k d, mul_nsmul, show d • (α : UnitAddCircle) = z from rfl, ← hz_coe,
        hu_eq_neg_w, smul_neg, hb_coe, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub,
        ← AddCircle.coe_nsmul, nsmul_eq_mul, ← AddCircle.coe_sub]
    rw [dist_eq_norm, hdiff_eq, norm_neg]
    exact (norm_coe_unitAddCircle_le_abs _).trans_lt (by
      rw [abs_of_pos (sub_pos.mpr hkw_gt)]
      linarith)

private lemma memLr_sub_of_mem_coboundary {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {θ : X → X} {μ : Measure X} (hθ : MeasurePreserving θ μ μ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {h : X → E} (hh : h ∈ coboundarySet θ μ r) : MemLr μ r h := by
  rcases hh with ⟨g, hg, h_eq⟩
  have hgk := hg.sub hr0 hr1.le (memLr_koopman hθ hg)
  refine ⟨hgk.1.congr ?_, hgk.2.congr ?_⟩
  · filter_upwards [h_eq] with x hx; exact hx.symm
  · filter_upwards [h_eq] with x hx; simp [hx]

private lemma inCoboundaryClosure_sub {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {θ : X → X} {μ : Measure X} (hθ : MeasurePreserving θ μ μ) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) {f g : X → E} (hf : MemLr μ r f) (hg : MemLr μ r g)
    (hfc : InCoboundaryClosure θ μ r f) (hgc : InCoboundaryClosure θ μ r g) :
    InCoboundaryClosure θ μ r (f - g) := by
  refine ⟨hf.sub hr0 hr1.le hg, fun ε hε ↦ ?_⟩
  obtain ⟨h₁, hh₁, hint1, hd₁⟩ := hfc.2 (ε / 2) (half_pos hε)
  obtain ⟨h₂, hh₂, hint2, hd₂⟩ := hgc.2 (ε / 2) (half_pos hε)
  have hm₁ := memLr_sub_of_mem_coboundary hθ hr0 hr1 hh₁
  have hm₂ := memLr_sub_of_mem_coboundary hθ hr0 hr1 hh₂
  refine ⟨h₁ - h₂, ?_, ((hf.sub hr0 hr1.le hg).sub hr0 hr1.le (hm₁.sub hr0 hr1.le hm₂)).2, ?_⟩
  · rcases hh₁ with ⟨u₁, hu₁, heq₁⟩
    rcases hh₂ with ⟨u₂, hu₂, heq₂⟩
    refine ⟨u₁ - u₂, hu₁.sub hr0 hr1.le hu₂, ?_⟩
    filter_upwards [heq₁, heq₂] with x hx₁ hx₂
    simp only [Pi.sub_apply, koopman_apply] at hx₁ hx₂ ⊢
    rw [hx₁, hx₂]
    abel
  · have htri : lrDist μ r (f - g) (h₁ - h₂) ≤ lrDist μ r f h₁ + lrDist μ r g h₂ := by
      simp only [lrDist_apply, Pi.sub_apply]
      rw [← integral_add hint1 hint2]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (hint1.add hint2) (ae_of_all _ fun x ↦ ?_)
      have hid : f x - g x - (h₁ x - h₂ x) = (f x - h₁ x) + (h₂ x - g x) := by abel
      dsimp only
      rw [hid]
      simpa only [norm_sub_rev (h₂ x) (g x)] using
        norm_add_rpow_le (u := f x - h₁ x) (v := h₂ x - g x) hr0 hr1.le
    linarith

private lemma memLr_of_aestronglyMeasurable_bound {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} [IsFiniteMeasure μ] {r : ℝ} (hr0 : 0 < r)
    {f : X → E} (hf_sm : AEStronglyMeasurable f μ) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    MemLr μ r f := by
  refine ⟨hf_sm, Integrable.of_bound ?_ (max C 0 ^ r) (ae_of_all _ fun x ↦ ?_)⟩
  · exact (Real.continuous_rpow_const hr0.le).comp_aestronglyMeasurable hf_sm.norm
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) ((hC x).trans (le_max_left _ _)) hr0.le

private lemma tendstoLr_koopman_add_of_irrational
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} (hα : Irrational α) (β : ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {g : UnitAddCircle → E} (hg : MemLr volume r g) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧
      lrDist volume r (koopman (· + (n : ℕ) • (α : UnitAddCircle)) g)
        (koopman (· + (β : UnitAddCircle)) g) < ε := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := isProbabilityMeasure_unitAddCircle
  let g₀ : UnitAddCircle → E := hg.1.mk g
  have hg₀_sm : StronglyMeasurable g₀ := hg.1.stronglyMeasurable_mk
  have hg_ae : g =ᵐ[volume] g₀ := hg.1.ae_eq_mk
  have hg₀_mem : MemLr volume r g₀ :=
    ⟨hg₀_sm.aestronglyMeasurable, hg.2.congr (hg_ae.mono fun x hx ↦ by simp [hx])⟩
  let trunc : ℕ → UnitAddCircle → E := fun M x ↦ if ‖g₀ x‖ ≤ (M : ℝ) then g₀ x else 0
  have htrunc_sm : ∀ M, StronglyMeasurable (trunc M) := fun M ↦
    StronglyMeasurable.ite (measurableSet_le hg₀_sm.norm.measurable measurable_const)
      hg₀_sm stronglyMeasurable_const
  have htrunc_bd : ∀ M x, ‖trunc M x‖ ≤ (M : ℝ) := fun M x ↦ by
    dsimp only [trunc]
    split_ifs with h
    · exact h
    · simp
  have htrunc_int : ∀ M, Integrable (trunc M) (volume : Measure UnitAddCircle) := fun M ↦
    Integrable.of_bound (htrunc_sm M).aestronglyMeasurable (M : ℝ)
      (ae_of_all _ fun x ↦ htrunc_bd M x)
  have htrunc_tend : Tendsto (fun M ↦ lrDist volume r g₀ (trunc M)) atTop (nhds 0) := by
    have hzero : ∫ _ : UnitAddCircle, (0 : ℝ) ∂volume = 0 := integral_zero _ _
    rw [← hzero]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g₀ x‖ ^ r)
      (fun M ↦ ((Real.continuous_rpow_const hr0.le).comp_aestronglyMeasurable
        (hg₀_sm.sub (htrunc_sm M)).aestronglyMeasurable.norm))
      hg₀_mem.2 (fun M ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      dsimp only [trunc]
      split_ifs
      · simp only [sub_self, norm_zero, Real.zero_rpow hr0.ne']
        exact Real.rpow_nonneg (norm_nonneg _) _
      · simp
    · have hpt : ∀ᶠ M in atTop, trunc M x = g₀ x := by
        obtain ⟨M₀, hM₀⟩ := exists_nat_ge ‖g₀ x‖
        filter_upwards [eventually_ge_atTop M₀] with M hM
        have hle : ‖g₀ x‖ ≤ (M : ℝ) := hM₀.trans (Nat.cast_le.mpr hM)
        simp [trunc, hle]
      have hpt0 : ∀ᶠ M in atTop, ‖g₀ x - trunc M x‖ ^ r = 0 :=
        hpt.mono fun M hM ↦ by simp [hM, Real.zero_rpow hr0.ne']
      exact tendsto_const_nhds.congr' (hpt0.mono fun M hM ↦ hM.symm)
  obtain ⟨M, hM_dist⟩ := (htrunc_tend.eventually (gt_mem_nhds (by positivity : 0 < ε / 5))).exists
  let η : ℝ := (ε / 5) ^ (1 / r)
  have hη : 0 < η := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨φ, hφ_int, _⟩ :=
    (htrunc_int M).exists_boundedContinuous_integral_sub_le (ε := η) hη
  have hφ_int_vol : Integrable (φ : UnitAddCircle → E) (volume : Measure UnitAddCircle) :=
    Integrable.of_bound φ.continuous.aestronglyMeasurable ‖φ‖
      (ae_of_all _ fun x ↦ φ.norm_coe_le_norm x)
  have hφ_lr : lrDist volume r (trunc M) φ ≤ ε / 5 := by
    have h1 := lrDist_le_integral_rpow hr0 hr1 ((htrunc_int M).sub hφ_int_vol).norm
    have h2 : (∫ x, ‖trunc M x - φ x‖ ∂volume) ^ r ≤ η ^ r :=
      Real.rpow_le_rpow (integral_nonneg fun _ ↦ norm_nonneg _) hφ_int hr0.le
    have hηr : η ^ r = ε / 5 := by
      dsimp only [η]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr0.ne', Real.rpow_one]
    exact h1.trans (h2.trans_eq hηr)
  have htrunc_mem : MemLr volume r (trunc M) :=
    memLr_of_aestronglyMeasurable_bound hr0 (htrunc_sm M).aestronglyMeasurable (htrunc_bd M)
  have hφ_mem : MemLr volume r (φ : UnitAddCircle → E) :=
    memLr_of_aestronglyMeasurable_bound hr0 φ.continuous.aestronglyMeasurable
      fun x ↦ φ.norm_coe_le_norm x
  have hgφ_dist : lrDist volume r g φ < 2 * (ε / 5) := by
    have hgg₀ : lrDist volume r g φ = lrDist volume r g₀ φ := lrDist_congr_ae hg_ae EventuallyEq.rfl
    have htri := lrDist_triangle hr0 hr1.le
      (hg₀_mem.sub hr0 hr1.le htrunc_mem).2 (htrunc_mem.sub hr0 hr1.le hφ_mem).2
    linarith
  have hφ_unif : UniformContinuous φ := CompactSpace.uniformContinuous_of_continuous φ.continuous
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hφ_unif η hη
  obtain ⟨n, hn1, hnd⟩ := exists_pos_nsmul_dist_lt_of_irrational hα (β : UnitAddCircle) hδ_pos
  have hφ_shift : lrDist volume r (koopman (· + (n : ℕ) • (α : UnitAddCircle)) φ)
      (koopman (· + (β : UnitAddCircle)) φ) ≤ ε / 5 := by
    have hpt : ∀ x, ‖koopman (· + (n : ℕ) • (α : UnitAddCircle)) φ x -
        koopman (· + (β : UnitAddCircle)) φ x‖ ^ r ≤ ε / 5 := fun x ↦ by
      have hdist : dist (x + (n : ℕ) • (α : UnitAddCircle)) (x + (β : UnitAddCircle)) < δ := by
        simpa only [dist_add_left] using hnd
      have hval := (hδ hdist).le
      rw [dist_eq_norm] at hval
      have hrp := Real.rpow_le_rpow (norm_nonneg _) hval hr0.le
      have hηr : η ^ r = ε / 5 := by
        dsimp only [η]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr0.ne', Real.rpow_one]
      exact hrp.trans_eq hηr
    have hint : Integrable (fun x ↦ ‖koopman (· + (n : ℕ) • (α : UnitAddCircle)) φ x -
        koopman (· + (β : UnitAddCircle)) φ x‖ ^ r) volume :=
      ((memLr_koopman (measurePreserving_add_right volume _) hφ_mem).sub hr0 hr1.le
        (memLr_koopman (measurePreserving_add_right volume _) hφ_mem)).2
    calc lrDist volume r (koopman (· + (n : ℕ) • (α : UnitAddCircle)) φ)
          (koopman (· + (β : UnitAddCircle)) φ)
        ≤ ∫ _ : UnitAddCircle, (ε / 5 : ℝ) ∂volume :=
          integral_mono hint (integrable_const _) hpt
      _ = ε / 5 := by simp
  have hmp_n : MeasurePreserving (· + (n : ℕ) • (α : UnitAddCircle)) volume volume :=
    measurePreserving_add_right volume _
  have hmp_β : MeasurePreserving (· + (β : UnitAddCircle)) volume volume :=
    measurePreserving_add_right volume _
  have hkn := memLr_koopman hmp_n hg
  have hkφn := memLr_koopman hmp_n hφ_mem
  have hkβ := memLr_koopman hmp_β hg
  have hkφβ := memLr_koopman hmp_β hφ_mem
  have htri1 := lrDist_triangle hr0 hr1.le
    (hkn.sub hr0 hr1.le hkφn).2 (hkφn.sub hr0 hr1.le hkβ).2
  have htri2 := lrDist_triangle hr0 hr1.le
    (hkφn.sub hr0 hr1.le hkφβ).2 (hkφβ.sub hr0 hr1.le hkβ).2
  have hd1 : lrDist volume r (koopman (· + (n : ℕ) • (α : UnitAddCircle)) g)
      (koopman (· + (n : ℕ) • (α : UnitAddCircle)) φ) = lrDist volume r g φ :=
    lrDist_koopman hmp_n hr0.le hg.1 hφ_mem.1
  have hd2 : lrDist volume r (koopman (· + (β : UnitAddCircle)) φ)
      (koopman (· + (β : UnitAddCircle)) g) = lrDist volume r φ g :=
    lrDist_koopman hmp_β hr0.le hφ_mem.1 hg.1
  rw [lrDist_comm volume r (φ : UnitAddCircle → E) g] at hd2
  refine ⟨n, hn1, ?_⟩
  linarith

private lemma inCoboundaryClosure_circle_subset_of_irrational
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} (hα : Irrational α) (β : ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {f : UnitAddCircle → E} (hf : MemLr volume r f)
    (hβ : InCoboundaryClosure (· + (β : UnitAddCircle)) volume r f) :
    InCoboundaryClosure (· + (α : UnitAddCircle)) volume r f := by
  refine ⟨hf, fun ε hε ↦ ?_⟩
  obtain ⟨h, ⟨g, hg, hh_eq⟩, _, hfh⟩ := hβ.2 (ε / 2) (half_pos hε)
  obtain ⟨n, _, hgn⟩ := tendstoLr_koopman_add_of_irrational hα β hr0 hr1 hg (half_pos hε)
  let Tα : UnitAddCircle → UnitAddCircle := (· + (α : UnitAddCircle))
  have hmp_α : MeasurePreserving Tα (volume : Measure UnitAddCircle) volume :=
    measurePreserving_add_right volume _
  have hmp_β : MeasurePreserving (· + (β : UnitAddCircle))
      (volume : Measure UnitAddCircle) volume :=
    measurePreserving_add_right volume _
  let u : UnitAddCircle → E := fun x ↦ ∑ k ∈ Finset.range n, (koopman Tα)^[k] g x
  have hu_mem : MemLr volume r u := by
    have haux : ∀ m : ℕ, MemLr volume r (fun x ↦ ∑ k ∈ Finset.range m, (koopman Tα)^[k] g x) := by
      intro m
      induction m with
      | zero => exact memLr_zero (E := E) (volume : Measure UnitAddCircle) hr0
      | succ m ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add hr0 hr1.le (memLr_koopman_iterate hmp_α hg m)
    exact haux n
  have hTn : ∀ (m : ℕ) (x : UnitAddCircle), (Tα^[m]) x = x + m • (α : UnitAddCircle) := by
    intro m x
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, succ_nsmul, ← add_assoc]
  let h' : UnitAddCircle → E := u - koopman Tα u
  have hh'_eq : ∀ x, h' x = g x - koopman (· + (n : ℕ) • (α : UnitAddCircle)) g x := by
    intro x
    have hstep : ∀ k, (koopman Tα)^[k] g x - (koopman Tα)^[k] g (Tα x) =
        (koopman Tα)^[k] g x - (koopman Tα)^[k + 1] g x := fun k ↦ by
      rw [koopman_iterate_apply, koopman_iterate_apply, koopman_iterate_apply,
        Function.iterate_succ_apply]
    simp only [h', Pi.sub_apply, u, koopman_apply, ← Finset.sum_sub_distrib]
    simp_rw [hstep]
    rw [Finset.sum_range_sub' (fun k ↦ (koopman Tα)^[k] g x) n, Function.iterate_zero_apply,
      koopman_iterate_apply, hTn]
  have hh'_mem : h' ∈ coboundarySet Tα volume r := ⟨u, hu_mem, ae_of_all _ fun _ ↦ rfl⟩
  have hh_mem : MemLr volume r h := memLr_sub_of_mem_coboundary hmp_β hr0 hr1 ⟨g, hg, hh_eq⟩
  have hh'_lr : MemLr volume r h' := memLr_sub_of_mem_coboundary hmp_α hr0 hr1 hh'_mem
  have hdist_hh' : lrDist volume r h h' < ε / 2 := by
    have hcongr : h =ᵐ[volume] g - koopman (· + (β : UnitAddCircle)) g := hh_eq
    rw [lrDist_congr_ae hcongr EventuallyEq.rfl]
    have hsub : lrDist volume r (g - koopman (· + (β : UnitAddCircle)) g) h' =
        lrDist volume r (koopman (· + (n : ℕ) • (α : UnitAddCircle)) g)
          (koopman (· + (β : UnitAddCircle)) g) := by
      simp only [lrDist_apply]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [Pi.sub_apply, hh'_eq x, sub_sub_sub_cancel_left, norm_sub_rev]
    rwa [hsub]
  have htri := lrDist_triangle hr0 hr1.le (hf.sub hr0 hr1.le hh_mem).2
    (hh_mem.sub hr0 hr1.le hh'_lr).2
  exact ⟨h', hh'_mem, (hf.sub hr0 hr1.le hh'_lr).2, by linarith⟩

/-- **Equality of Coboundary Closures for Irrational Rotations** (`Lemma \ref{WCT}` of
`arXiv:2401.00567`): for any two irrational rotations on the circle and any $0 < r < 1$,
$\overline{(I - T_\alpha)L^r(\mu)} = \overline{(I - T_\beta)L^r(\mu)}$. -/
theorem inCoboundaryClosure_circle_eq_of_irrational
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {f : UnitAddCircle → E} (hf : MemLr volume r f) :
    InCoboundaryClosure (· + (α : UnitAddCircle)) volume r f ↔
      InCoboundaryClosure (· + (β : UnitAddCircle)) volume r f :=
  ⟨inCoboundaryClosure_circle_subset_of_irrational hβ α hr0 hr1 hf,
    inCoboundaryClosure_circle_subset_of_irrational hα β hr0 hr1 hf⟩

end LemmaWCT

section PropExample

open scoped Papers.arxiv_2401_00567

private noncomputable def circleToU (t : ℝ) : UnitAddCircle :=
  ((t / (2 * Real.pi) : ℝ) : UnitAddCircle)

private lemma measurePreserving_circleToU : MeasurePreserving circleToU circleMeasure volume := by
  have hlin : MeasurePreserving (fun t : ℝ ↦ t / (2 * Real.pi))
      circleMeasure (volume.restrict (Set.Ioc 0 (0 + 1))) := by
    refine ⟨measurable_id.div_const _, ?_⟩
    ext s hs
    have hmeas_div : Measurable (fun t : ℝ ↦ t / (2 * Real.pi)) := measurable_id.div_const _
    rw [Measure.map_apply hmeas_div hs, circleMeasure_def, smul_apply,
      Measure.restrict_apply (hs.preimage hmeas_div), Measure.restrict_apply hs, smul_eq_mul]
    have hpre : (fun t : ℝ ↦ t / (2 * Real.pi)) ⁻¹' s ∩ Set.Ioc 0 (2 * Real.pi) =
        ((2 * Real.pi)⁻¹ * ·) ⁻¹' (s ∩ Set.Ioc 0 (0 + 1)) := by
      ext t
      simp only [mem_inter_iff, mem_preimage, mem_Ioc, zero_add]
      exact ⟨fun ⟨h1, h0, h2⟩ ↦ ⟨by simpa [div_eq_inv_mul] using h1,
          mul_pos (inv_pos.mpr Real.two_pi_pos) h0,
          by rw [← div_eq_inv_mul]; exact (div_le_one Real.two_pi_pos).mpr h2⟩,
        fun ⟨h1, h0, h2⟩ ↦ ⟨by simpa [div_eq_inv_mul] using h1,
          pos_of_mul_pos_right h0 (inv_nonneg.mpr Real.two_pi_pos.le),
          (div_le_one Real.two_pi_pos).mp (by simpa [div_eq_inv_mul] using h2)⟩⟩
    rw [hpre, Real.volume_preimage_mul_left (inv_ne_zero Real.two_pi_pos.ne'), inv_inv,
      abs_of_pos Real.two_pi_pos, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one, one_mul]
  exact (UnitAddCircle.measurePreserving_mk 0).comp hlin

private lemma circleToU_circleRot (α t : ℝ) :
    circleToU (circleRot α t) = circleToU t + (α : UnitAddCircle) := by
  obtain ⟨m, hm⟩ := exists_circleRot_eq_add_zsmul α t
  dsimp only [circleToU]
  rw [hm, add_div, add_div, mul_div_cancel_left₀ _ Real.two_pi_pos.ne',
    mul_div_cancel_right₀ _ Real.two_pi_pos.ne', AddCircle.coe_add, AddCircle.coe_add,
    ← zsmul_one m, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

private lemma inCoboundaryClosure_circleRot_const_of_unitAddCircle
    {E : Type*} [NormedAddCommGroup E]
    {α : ℝ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (c : E)
    (hc : InCoboundaryClosure (· + (α : UnitAddCircle)) volume r (fun _ ↦ c)) :
    InCoboundaryClosure (circleRot α) circleMeasure r (fun _ ↦ c) := by
  refine ⟨memLr_const circleMeasure r c, fun ε hε ↦ ?_⟩
  obtain ⟨h, hh_cob, hint_h, hdist⟩ := hc.2 ε hε
  have hm : MemLr volume r h :=
    memLr_sub_of_mem_coboundary (measurePreserving_add_right volume _) hr0 hr1 hh_cob
  rcases hh_cob with ⟨g, hg_mem, hg_ae⟩
  refine ⟨h ∘ circleToU, ⟨g ∘ circleToU, ?_, ?_⟩,
    measurePreserving_circleToU.integrable_comp_of_integrable hint_h, ?_⟩
  · refine ⟨hg_mem.1.comp_measurePreserving measurePreserving_circleToU, ?_⟩
    have hcomp : (fun t ↦ ‖(g ∘ circleToU) t‖ ^ r) =
        (fun s ↦ ‖g s‖ ^ r) ∘ circleToU := rfl
    rw [hcomp]
    exact measurePreserving_circleToU.integrable_comp_of_integrable hg_mem.2
  · filter_upwards [measurePreserving_circleToU.quasiMeasurePreserving.ae hg_ae] with t ht
    simpa only [Function.comp_apply, koopman_apply, circleToU_circleRot] using ht
  · have hmeas : AEStronglyMeasurable (fun s ↦ ‖c - h s‖ ^ r)
        (Measure.map circleToU circleMeasure) :=
      measurePreserving_circleToU.map_eq.symm ▸
        ((Real.continuous_rpow_const hr0.le).comp_aestronglyMeasurable
          (aestronglyMeasurable_const.sub hm.1).norm)
    have heq : lrDist circleMeasure r (fun _ ↦ c) (h ∘ circleToU) =
        lrDist volume r (fun _ ↦ c) h := by
      simp only [lrDist_apply, Function.comp_apply]
      conv_rhs => rw [← measurePreserving_circleToU.map_eq]
      exact (integral_map measurePreserving_circleToU.aemeasurable hmeas).symm
    rwa [heq]

/-- **Constant $1$ in the $L^r$ Coboundary Closure of Irrational Rotations**
(`Proposition \ref{example}` of `arXiv:2401.00567`, real-valued on `UnitAddCircle`):
for every irrational $\alpha$ and every $0 < r < 1/3$,
$\mathbf{1} \in \overline{(I - T_\alpha)L^r(\mathbb{T})}$. -/
theorem one_mem_inCoboundaryClosure_unitAddCircle
    {α : ℝ} (hα : Irrational α) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 3) :
    InCoboundaryClosure (· + (α : UnitAddCircle)) volume r (fun _ : UnitAddCircle ↦ (1 : ℝ)) := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := isProbabilityMeasure_unitAddCircle
  obtain ⟨α₀, β₀, F, hα₀, hβ₀, heα₀, heβ₀, hmem, htα₀, htβ₀, _, _⟩ :=
    exists_irrational_rotations_tendstoLr_one_zero
  have hr1' : r < 1 := by linarith
  have hF : MemLr volume r F := hmem hr0 hr1
  have h1 : MemLr volume r (fun _ : UnitAddCircle ↦ (1 : ℝ)) := memLr_const volume r 1
  have ht_sub : TendstoLr volume r
      (cesaroAvg (· + (α₀ : UnitAddCircle)) · (F - fun _ ↦ (1 : ℝ))) 0 :=
    tendstoLr_cesaroAvg_sub_limit_zero heα₀.toMeasurePreserving hr0 hr1' hF h1 (htα₀ hr0 hr1)
  have hF1_α₀ : InCoboundaryClosure (· + (α₀ : UnitAddCircle)) volume r
      (F - fun _ ↦ (1 : ℝ)) :=
    inCoboundaryClosure_of_tendstoLr_cesaroAvg_zero heα₀.toMeasurePreserving hr0 hr1'
      (hF.sub hr0 hr1'.le h1) ht_sub
  have hF1_α : InCoboundaryClosure (· + (α : UnitAddCircle)) volume r
      (F - fun _ ↦ (1 : ℝ)) :=
    (inCoboundaryClosure_circle_eq_of_irrational hα hα₀ hr0 hr1'
      (hF.sub hr0 hr1'.le h1)).mpr hF1_α₀
  have hF_β₀ : InCoboundaryClosure (· + (β₀ : UnitAddCircle)) volume r F :=
    inCoboundaryClosure_of_tendstoLr_cesaroAvg_zero heβ₀.toMeasurePreserving hr0 hr1' hF
      (htβ₀ hr0 hr1)
  have hF_α : InCoboundaryClosure (· + (α : UnitAddCircle)) volume r F :=
    (inCoboundaryClosure_circle_eq_of_irrational hα hβ₀ hr0 hr1' hF).mpr hF_β₀
  have hdiff := inCoboundaryClosure_sub (measurePreserving_add_right volume (α : UnitAddCircle))
    hr0 hr1' hF (hF.sub hr0 hr1'.le h1) hF_α hF1_α
  simpa only [sub_sub_cancel] using hdiff

/-- Complex-valued counterpart of `one_mem_inCoboundaryClosure_unitAddCircle`
(`Proposition \ref{example}` of `arXiv:2401.00567`). -/
theorem one_mem_inCoboundaryClosure_unitAddCircle_complex
    {α : ℝ} (hα : Irrational α) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 3) :
    InCoboundaryClosure (· + (α : UnitAddCircle)) volume r (fun _ : UnitAddCircle ↦ (1 : ℂ)) := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := isProbabilityMeasure_unitAddCircle
  obtain ⟨α₀, β₀, F, hα₀, hβ₀, heα₀, heβ₀, hmem, htα₀, htβ₀, _, _⟩ :=
    exists_irrational_rotations_tendstoLr_one_zero_complex
  have hr1' : r < 1 := by linarith
  have hF : MemLr volume r F := hmem hr0 hr1
  have h1 : MemLr volume r (fun _ : UnitAddCircle ↦ (1 : ℂ)) := memLr_const volume r 1
  have ht_sub : TendstoLr volume r
      (cesaroAvg (· + (α₀ : UnitAddCircle)) · (F - fun _ ↦ (1 : ℂ))) 0 :=
    tendstoLr_cesaroAvg_sub_limit_zero heα₀.toMeasurePreserving hr0 hr1' hF h1 (htα₀ hr0 hr1)
  have hF1_α₀ : InCoboundaryClosure (· + (α₀ : UnitAddCircle)) volume r
      (F - fun _ ↦ (1 : ℂ)) :=
    inCoboundaryClosure_of_tendstoLr_cesaroAvg_zero heα₀.toMeasurePreserving hr0 hr1'
      (hF.sub hr0 hr1'.le h1) ht_sub
  have hF1_α : InCoboundaryClosure (· + (α : UnitAddCircle)) volume r
      (F - fun _ ↦ (1 : ℂ)) :=
    (inCoboundaryClosure_circle_eq_of_irrational hα hα₀ hr0 hr1'
      (hF.sub hr0 hr1'.le h1)).mpr hF1_α₀
  have hF_β₀ : InCoboundaryClosure (· + (β₀ : UnitAddCircle)) volume r F :=
    inCoboundaryClosure_of_tendstoLr_cesaroAvg_zero heβ₀.toMeasurePreserving hr0 hr1' hF
      (htβ₀ hr0 hr1)
  have hF_α : InCoboundaryClosure (· + (α : UnitAddCircle)) volume r F :=
    (inCoboundaryClosure_circle_eq_of_irrational hα hβ₀ hr0 hr1' hF).mpr hF_β₀
  have hdiff := inCoboundaryClosure_sub (measurePreserving_add_right volume (α : UnitAddCircle))
    hr0 hr1' hF (hF.sub hr0 hr1'.le h1) hF_α hF1_α
  simpa only [sub_sub_cancel] using hdiff

/-- **Constant $1$ in the $L^r$ Coboundary Closure on `(circleRot α, circleMeasure)`**
(`Proposition \ref{example}` of `arXiv:2401.00567`): for every irrational $\alpha$ and every
$0 < r < 1/3$, $\mathbf{1} \in \overline{(I - T_\alpha)L^r(\mathbb{T})}$. -/
theorem one_mem_inCoboundaryClosure_circleRot
    {α : ℝ} (hα : Irrational α) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 3) :
    InCoboundaryClosure (circleRot α) circleMeasure r (fun _ : ℝ ↦ (1 : ℂ)) :=
  inCoboundaryClosure_circleRot_const_of_unitAddCircle hr0 (by linarith) (1 : ℂ)
    (one_mem_inCoboundaryClosure_unitAddCircle_complex hα hr0 hr1)

/-- Non-degeneracy of `(circleRot α, circleMeasure)` for $0 < r < 1$: the constant function
$\mathbf{1}$ does not belong to $(I - T_\alpha)L^r(\mathbb{T})$. -/
theorem one_notMem_coboundarySet_circleRot (α : ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (fun _ : ℝ ↦ (1 : ℂ)) ∉ coboundarySet (circleRot α) circleMeasure r := by
  intro hc
  have htend := (tendstoLr_cesaroAvg_zero_of_mem_coboundary
    (measurePreserving_circleRot α) hr0 hr1 hc).tendsto_lrDist
  have hconst : ∀ᶠ n : ℕ in atTop,
      lrDist circleMeasure r (cesaroAvg (circleRot α) n (fun _ : ℝ ↦ (1 : ℂ))) 0 = 1 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnc : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnr
    have hces : cesaroAvg (circleRot α) n (fun _ : ℝ ↦ (1 : ℂ)) = fun _ : ℝ ↦ (1 : ℂ) := by
      ext t
      simp only [cesaroAvg_apply, koopman_iterate_apply, Finset.sum_const, Finset.card_range,
        Complex.real_smul, nsmul_eq_mul, mul_one, Complex.ofReal_inv]
      exact inv_mul_cancel₀ hnc
    rw [hces, lrDist_apply]
    simp
  exact one_ne_zero (tendsto_const_nhds_iff.mp (htend.congr' hconst))

/-- Non-degeneracy of `(circleRot α, circleMeasure)` at $r = 1$: the constant function
$\mathbf{1}$ does not belong to $\overline{(I - T_\alpha)L^1(\mathbb{T})}$. -/
theorem one_notMem_inCoboundaryClosure_circleRot_one (α : ℝ) :
    ¬ InCoboundaryClosure (circleRot α) circleMeasure 1 (fun _ : ℝ ↦ (1 : ℂ)) := by
  intro hmem
  obtain ⟨h, hh_cob, _, hdist⟩ := hmem.2 1 zero_lt_one
  rcases hh_cob with ⟨g, hg_mem, hh_ae⟩
  have hmp : MeasurePreserving (circleRot α) circleMeasure circleMeasure :=
    measurePreserving_circleRot α
  have hg_norm_int : Integrable (fun t ↦ ‖g t‖) circleMeasure := by
    simpa only [Real.rpow_one] using hg_mem.2
  have hg_int : Integrable g circleMeasure :=
    (integrable_norm_iff hg_mem.1).mp hg_norm_int
  have hkg_int : Integrable (koopman (circleRot α) g) circleMeasure :=
    hmp.integrable_comp_of_integrable hg_int
  have hmeas_map : AEStronglyMeasurable g (Measure.map (circleRot α) circleMeasure) :=
    hmp.map_eq.symm ▸ hg_int.aestronglyMeasurable
  have hint_koop : ∫ t, koopman (circleRot α) g t ∂circleMeasure = ∫ t, g t ∂circleMeasure := by
    simp only [koopman_apply]
    conv_rhs => rw [← hmp.map_eq]
    exact (integral_map hmp.aemeasurable hmeas_map).symm
  have hh_int : Integrable h circleMeasure :=
    (hg_int.sub hkg_int).congr (hh_ae.mono fun _ ht ↦ ht.symm)
  have hh_integral : ∫ t, h t ∂circleMeasure = 0 := by
    rw [integral_congr_ae hh_ae, integral_sub hg_int hkg_int, hint_koop, sub_self]
  have h1_int : Integrable (fun _ : ℝ ↦ (1 : ℂ)) circleMeasure := integrable_const (1 : ℂ)
  have hdiff_integral : ∫ t, ((1 : ℂ) - h t) ∂circleMeasure = 1 := by
    rw [integral_sub h1_int hh_int, hh_integral, sub_zero, integral_const, probReal_univ,
      one_smul]
  have hle : (1 : ℝ) ≤ lrDist circleMeasure 1 (fun _ : ℝ ↦ (1 : ℂ)) h := by
    have hnorm := norm_integral_le_integral_norm (μ := circleMeasure) (fun t ↦ (1 : ℂ) - h t)
    rw [hdiff_integral, norm_one] at hnorm
    simpa only [lrDist_apply, Real.rpow_one] using hnorm
  linarith

end PropExample

end Papers.arxiv_2401_00567
