module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "Memory Complexity of Estimating Entropy and Mutual Information", arXiv:2406.06312,
   https://arxiv.org/abs/2406.06312, DOI: https://doi.org/10.1109/tit.2025.3547871. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_06312/README.md.
-/

public import Papers.arxiv_2406_06312.Defs

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Papers.arxiv_2406_06312.MarkovCesaro
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-State Uniformity Testing Memory Lower Bound

Self-contained formalization of the finite-state uniformity testing memory lower bound of Berg,
Ordentlich, and Shayevitz (2022), cited in Section 5.1 of Tomer Berg, Or Ordentlich, and Ofer
Shayevitz, *Memory Complexity of Estimating Entropy and Mutual Information*
(`EntropyPaper.tex`, `arXiv:2406.06312`).

## Main declarations

- `UniformityTester`, `UniformityTester.acceptProb`, `UniformityTester.IsCorrect`: finite-state
  uniformity testers over `Fin n` and asymptotic `(ε, δ)`-correctness.
- `UniformityTester.states_ge_of_isCorrect`: every `(ε, δ)`-correct `S`-state uniformity tester
  with `0 < S`, `0 ≤ ε`, and `δ < 1 / 2` satisfies `(1 - 2 * ε) * n ≤ S`.
- `uniformityTester_two_states_at_half`: sharpness at `δ = 1 / 2` via a $2$-state tester
  alternating accept/reject at every step (`acceptProb = 1 / 2` for every distribution `p`).
-/

public section

noncomputable section

namespace Papers.arxiv_2406_06312

open scoped BigOperators ENNReal Matrix NNReal Topology
open Filter Finset Matrix ProbabilityTheory

/-! ### 1. Finite-State Uniformity Testers -/

/-- An `S`-state uniformity tester over alphabet `Fin n`, consisting of an `S`-state time-invariant
Markov machine and a Boolean acceptance subset of states (`true` declares uniform, `false` declares
far from uniform). -/
@[ext]
structure UniformityTester (S n : ℕ) where
  /-- Underlying `S`-state finite-state machine over alphabet `Fin n`. -/
  machine : FiniteStateMachine S (Fin n)
  /-- Acceptance predicate on states (`true` outputs "uniform"). -/
  accept : Fin S → Bool

/-- Acceptance probability at step `t` when `ut` is driven by i.i.d. samples from `p`. -/
def UniformityTester.acceptProb {S n : ℕ} (ut : UniformityTester S n)
    (p : PMF (Fin n)) (t : ℕ) : ℝ :=
  ∑ s : Fin S, if ut.accept s then ((ut.machine.stateDist p t) s).toReal else 0

/-- Definitional unfolding of `UniformityTester.acceptProb`. -/
lemma UniformityTester.acceptProb_def {S n : ℕ} (ut : UniformityTester S n)
    (p : PMF (Fin n)) (t : ℕ) :
    ut.acceptProb p t =
      ∑ s : Fin S, if ut.accept s then ((ut.machine.stateDist p t) s).toReal else 0 := by
  rfl

/-- Acceptance probability is nonnegative. -/
lemma UniformityTester.acceptProb_nonneg {S n : ℕ} (ut : UniformityTester S n)
    (p : PMF (Fin n)) (t : ℕ) :
    0 ≤ ut.acceptProb p t :=
  Finset.sum_nonneg fun s _ ↦ by
    cases ut.accept s <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

/-- Acceptance probability is at most `1`. -/
lemma UniformityTester.acceptProb_le_one {S n : ℕ} (ut : UniformityTester S n)
    (p : PMF (Fin n)) (t : ℕ) :
    ut.acceptProb p t ≤ 1 := by
  refine (Finset.sum_le_sum fun s _ ↦ ?_).trans_eq
    (PMF.sum_toReal_eq_one (ut.machine.stateDist p t))
  cases ut.accept s <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- Matrix-power expression for `UniformityTester.acceptProb`. -/
lemma UniformityTester.acceptProb_eq_vecMul {S n : ℕ} (ut : UniformityTester S n)
    (p : PMF (Fin n)) (t : ℕ) :
    ut.acceptProb p t =
      ∑ s : Fin S, if ut.accept s then
        (((PMF.pure ut.machine.init).toProbDist ᵥ* (ut.machine.transMatrix p) ^ t) s)
      else 0 := by
  rw [UniformityTester.acceptProb_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have h := congrFun (ut.machine.stateDist_toProbDist_eq_vecMul p t) s
  rw [PMF.toProbDist_apply] at h
  rw [h]

/-- Asymptotic `(ε, δ)`-correctness of a finite-state uniformity tester over `Fin n`:
under the uniform distribution `u`, the asymptotic rejection probability is at most `δ`, and under
every distribution `p` with `tvDistVec p u > ε`, the asymptotic acceptance probability is at most
`δ`. -/
def UniformityTester.IsCorrect {S n : ℕ} [NeZero n] (ut : UniformityTester S n)
    (ε δ : ℝ) : Prop :=
  Filter.limsup (fun t : ℕ ↦ 1 - ut.acceptProb (PMF.uniformFintype (Fin n)) t) Filter.atTop ≤ δ ∧
    ∀ p : PMF (Fin n),
      ε < tvDistVec p.toProbDist (PMF.uniformFintype (Fin n)).toProbDist →
        Filter.limsup (fun t : ℕ ↦ ut.acceptProb p t) Filter.atTop ≤ δ

/-- Definitional unfolding of `UniformityTester.IsCorrect`. -/
lemma UniformityTester.isCorrect_def {S n : ℕ} [NeZero n] (ut : UniformityTester S n)
    (ε δ : ℝ) :
    ut.IsCorrect ε δ =
      (Filter.limsup (fun t : ℕ ↦ 1 - ut.acceptProb (PMF.uniformFintype (Fin n)) t)
          Filter.atTop ≤ δ ∧
        ∀ p : PMF (Fin n),
          ε < tvDistVec p.toProbDist (PMF.uniformFintype (Fin n)).toProbDist →
            Filter.limsup (fun t : ℕ ↦ ut.acceptProb p t) Filter.atTop ≤ δ) := by
  rfl

/-- Equivalence characterization of `UniformityTester.IsCorrect`. -/
@[simp, grind =]
lemma UniformityTester.isCorrect_iff {S n : ℕ} [NeZero n] (ut : UniformityTester S n)
    (ε δ : ℝ) :
    ut.IsCorrect ε δ ↔
      Filter.limsup (fun t : ℕ ↦ 1 - ut.acceptProb (PMF.uniformFintype (Fin n)) t)
          Filter.atTop ≤ δ ∧
        ∀ p : PMF (Fin n),
          ε < tvDistVec p.toProbDist (PMF.uniformFintype (Fin n)).toProbDist →
            Filter.limsup (fun t : ℕ ↦ ut.acceptProb p t) Filter.atTop ≤ δ :=
  Iff.rfl

/-! ### 2. Carathéodory–Cesàro Matching and Sparse Mixture TV Lower Bound -/

/-- **Berg–Ordentlich–Shayevitz Carathéodory–Cesàro matching lemma**: for any `S`-state machine `M`
with `0 < S` over `Fin n` (`[NeZero n]`) and uniform input `u`, there exists `q : PMF (Fin n)` with
support size at most `S` such that under `p* = (1/2) u + (1/2) q`, the Cesàro-averaged state
distribution from `M.init` converges to the exact same limit distribution `π_∞` as under `u`. -/
private lemma exists_sparse_pmf_same_cesaro_limit {S n : ℕ} [NeZero n]
    (M : FiniteStateMachine S (Fin n)) :
    let u : PMF (Fin n) := PMF.uniformFintype (Fin n)
    let ha : (1 / 2 : ℝ≥0) + (1 / 2 : ℝ≥0) = 1 := by norm_num
    ∃ (q : PMF (Fin n)) (π_lim : Fin S → ℝ),
      (Finset.univ.filter fun x : Fin n ↦ q x ≠ 0).card ≤ S ∧
      IsProbDist π_lim ∧
      Tendsto (fun N : ℕ ↦ fun s : Fin S ↦
        (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, ((M.stateDist u t) s).toReal) atTop (𝓝 π_lim) ∧
      Tendsto (fun N : ℕ ↦ fun s : Fin S ↦
        (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, ((M.stateDist (u.mix ha q) t) s).toReal)
        atTop (𝓝 π_lim) := by
  classical
  intro u ha
  have _hne_fin : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n
  set P_u : Matrix (Fin S) (Fin S) ℝ := M.transMatrix u with hPu_def
  have hPu_stoch : IsStochasticMatrix P_u := M.transMatrix_isStochasticMatrix u
  let R_set : Finset (Fin S) :=
    Finset.univ.filter (fun s : Fin S ↦ ReachableUnder P_u M.init s)
  have hinit_mem : M.init ∈ R_set :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, reachableUnder_refl P_u M.init⟩
  let s₀ : R_set := ⟨M.init, hinit_mem⟩
  have _hneR : Nonempty R_set := ⟨s₀⟩
  have hclosed_R : ∀ (p : PMF (Fin n)) (a : R_set) (b : Fin S),
      b ∉ R_set → M.transMatrix p a.1 b = 0 := by
    intro p a b hb
    rw [FiniteStateMachine.transMatrix_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have htrans0 : (M.transition a.1 x b).toReal = 0 := by
      by_contra hne
      have hpos : 0 < (M.transition a.1 x b).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
      have hu_pos : 0 < (u x).toReal := by
        simp only [u, PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv]
        exact inv_pos.mpr hn_pos_real
      have hPu_pos : 0 < P_u a.1 b := by
        rw [hPu_def, FiniteStateMachine.transMatrix_apply]
        exact Finset.sum_pos' (fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          ⟨x, Finset.mem_univ x, mul_pos hu_pos hpos⟩
      exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b,
        reachableUnder_step hPu_stoch.nonneg (Finset.mem_filter.mp a.2).2 hPu_pos⟩)
    rw [htrans0, mul_zero]
  let Q : PMF (Fin n) → Matrix R_set R_set ℝ :=
    fun p ↦ Matrix.of fun a b ↦ M.transMatrix p a.1 b.1
  have hQ_stoch : ∀ p : PMF (Fin n), IsStochasticMatrix (Q p) := fun p ↦ by
    refine ⟨fun a b ↦ (M.transMatrix_isStochasticMatrix p).nonneg a.1 b.1, fun a ↦ ?_⟩
    calc ∑ b : R_set, M.transMatrix p a.1 b.1
        = ∑ b ∈ R_set, M.transMatrix p a.1 b :=
          Finset.sum_coe_sort R_set (fun b ↦ M.transMatrix p a.1 b)
      _ = ∑ b : Fin S, M.transMatrix p a.1 b :=
          Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ hclosed_R p a b hb
      _ = 1 := (M.transMatrix_isStochasticMatrix p).row_sum a.1
  have hQ_pow : ∀ (p : PMF (Fin n)) (t : ℕ) (a : R_set) (b : Fin S),
      ((M.transMatrix p) ^ t) a.1 b =
        if hb : b ∈ R_set then ((Q p) ^ t) a ⟨b, hb⟩ else 0 := by
    intro p t
    induction t with
    | zero =>
      intro a b
      simp only [pow_zero, Matrix.one_apply]
      by_cases hb : b ∈ R_set
      · simp [hb, Subtype.ext_iff]
      · have hne : a.1 ≠ b := fun h ↦ hb (h ▸ a.2)
        simp [hb, hne]
    | succ t ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      have h1 : ∑ c : Fin S, ((M.transMatrix p) ^ t) a.1 c * M.transMatrix p c b =
          ∑ c ∈ R_set, ((M.transMatrix p) ^ t) a.1 c * M.transMatrix p c b := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_).symm
        simp [ih a c, hc]
      rw [h1, ← Finset.sum_coe_sort R_set
        (fun c ↦ ((M.transMatrix p) ^ t) a.1 c * M.transMatrix p c b)]
      by_cases hb : b ∈ R_set
      · simp only [hb, ↓reduceDIte]
        rw [pow_succ, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp [ih a c.1, c.2, Q]
      · simp only [hb, ↓reduceDIte]
        exact Finset.sum_eq_zero fun c _ ↦ by rw [hclosed_R p c b hb, mul_zero]
  let Qu := Q u
  have hQu_stoch : IsStochasticMatrix Qu := hQ_stoch u
  let T : Finset R_set := Finset.univ.filter (fun a : R_set ↦ ¬ IsClosedRec Qu a)
  have hT : ∀ a : R_set, a ∈ T ↔ ¬ IsClosedRec Qu a := fun a ↦ by simp [T]
  obtain ⟨_, hsum_Qu, htend_Qu, _⟩ := transient_finset_summable hQu_stoch T hT
  let v : R_set → ℝ := fun a ↦ if a ∈ T then ∑' k : ℕ, (Qu ^ k) s₀ a else 0
  have hv_T_eq : ∀ b : T, v b.1 - ∑ a : T, v a.1 * Qu a.1 b.1 =
      if s₀ = b.1 then 1 else 0 := fun b ↦ by
    have hb_eq : v b.1 = ∑' k : ℕ, (Qu ^ k) s₀ b.1 := by simp [v, b.2]
    have hsum_v : ∑ a : T, v a.1 * Qu a.1 b.1 =
        ∑ a : T, (∑' k : ℕ, (Qu ^ k) s₀ a.1) * Qu a.1 b.1 :=
      Finset.sum_congr rfl fun a _ ↦ by
        have ha_eq : v a.1 = ∑' k : ℕ, (Qu ^ k) s₀ a.1 := by simp [v, a.2]
        rw [ha_eq]
    rw [hb_eq, hsum_v]
    have hsum_step : ∑ a : T, (∑' k : ℕ, (Qu ^ k) s₀ a.1) * Qu a.1 b.1 =
        ∑' k : ℕ, (Qu ^ (k + 1)) s₀ b.1 := by
      have hterm : ∀ a : T, (∑' k : ℕ, (Qu ^ k) s₀ a.1) * Qu a.1 b.1 =
          ∑' k : ℕ, (Qu ^ k) s₀ a.1 * Qu a.1 b.1 :=
        fun a ↦ (tsum_mul_right).symm
      simp_rw [hterm]
      rw [← Summable.tsum_finsetSum (fun a _ ↦ (hsum_Qu s₀ a.1 a.2).mul_right _)]
      refine tsum_congr fun k ↦ ?_
      rw [pow_succ, Matrix.mul_apply]
      calc ∑ a : T, (Qu ^ k) s₀ a.1 * Qu a.1 b.1
          = ∑ a ∈ T, (Qu ^ k) s₀ a * Qu a b.1 :=
            Finset.sum_coe_sort T (fun a ↦ (Qu ^ k) s₀ a * Qu a b.1)
        _ = ∑ a : R_set, (Qu ^ k) s₀ a * Qu a b.1 := by
            refine Finset.sum_subset (Finset.subset_univ _) fun a _ haT ↦ ?_
            rw [closedRec_no_exit_to_transient hQu_stoch.nonneg
              (not_not.mp ((hT a).not.mp haT)) ((hT b.1).mp b.2), mul_zero]
    rw [hsum_step]
    have hsplit := (hsum_Qu s₀ b.1 b.2).tsum_eq_zero_add
    simp only [pow_zero, Matrix.one_apply] at hsplit
    linarith
  let classOf : R_set → Finset R_set :=
    fun a ↦ Finset.univ.filter (fun b : R_set ↦ ReachableUnder Qu a b)
  have hclass_eq : ∀ {a b : R_set}, IsClosedRec Qu a → b ∈ classOf a →
      classOf b = classOf a := by
    intro a b ha_rec hb
    have hab : ReachableUnder Qu a b := (Finset.mem_filter.mp hb).2
    have hba : ReachableUnder Qu b a := (isClosedRec_iff Qu a).mp ha_rec b hab
    ext c
    simp only [classOf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hbc ↦ reachableUnder_trans hQu_stoch.nonneg hab hbc,
      fun hac ↦ reachableUnder_trans hQu_stoch.nonneg hba hac⟩
  obtain ⟨z₀, -, hz₀_rec⟩ := exists_reachable_closedRec hQu_stoch.nonneg s₀
  have hz₀_not_T : z₀ ∉ T := fun h ↦ ((hT z₀).mp h) hz₀_rec
  let pickRep : Finset R_set → R_set := fun C ↦
    if z₀ ∈ C then z₀ else if hC : C.Nonempty then hC.choose else s₀
  have hpickRep_mem : ∀ {z : R_set}, IsClosedRec Qu z → pickRep (classOf z) ∈ classOf z := by
    intro z _
    dsimp only [pickRep]
    split_ifs with hz0 hne
    · exact hz0
    · exact hne.choose_spec
    · exfalso; exact hne ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, reachableUnder_refl Qu z⟩⟩
  have hpickRep_z₀ : pickRep (classOf z₀) = z₀ := by
    have hz0_in : z₀ ∈ classOf z₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ z₀, reachableUnder_refl Qu z₀⟩
    simp [pickRep, hz0_in]
  have hmem_class_iff : ∀ {C : Finset R_set} {z : R_set}, C = classOf z →
      ∀ w : R_set, w ∈ C ↔ ReachableUnder Qu z w := by
    intro C z hCz w
    rw [hCz]
    exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ w))
  let π_class : Finset R_set → R_set → ℝ := fun C y ↦
    if hC_ex : ∃ z, IsClosedRec Qu z ∧ C = classOf z then
      if hy : y ∈ C then
        (closedClass_stationary_and_mass_tendsto hQu_stoch T hT hsum_Qu
          hC_ex.choose_spec.1 C (hmem_class_iff hC_ex.choose_spec.2)).2.1.choose ⟨y, hy⟩
      else 0
    else 0
  have hπ_class_spec : ∀ {C : Finset R_set},
      (∃ z, IsClosedRec Qu z ∧ C = classOf z) →
      let Q_C : Matrix C C ℝ := Matrix.of fun x y ↦ Qu x.1 y.1
      let π_C : C → ℝ := fun x ↦ π_class C x.1
      IsProbDist π_C ∧ π_C ᵥ* Q_C = π_C := by
    intro C hC_ex
    have hspec := (closedClass_stationary_and_mass_tendsto hQu_stoch T hT hsum_Qu
      hC_ex.choose_spec.1 C (hmem_class_iff hC_ex.choose_spec.2)).2.1.choose_spec
    have heq_fn : (fun x : C ↦ π_class C x.1) =
        (closedClass_stationary_and_mass_tendsto hQu_stoch T hT hsum_Qu
          hC_ex.choose_spec.1 C (hmem_class_iff hC_ex.choose_spec.2)).2.1.choose := by
      ext x
      simp only [π_class, hC_ex, x.2, ↓reduceDIte]
    dsimp only
    rw [heq_fn]
    exact ⟨hspec.1, hspec.2.1⟩
  let M_lin : (Fin n → ℝ) →ₗ[ℝ] Matrix R_set R_set ℝ :=
    { toFun := fun w ↦ Matrix.of fun a b ↦
        ∑ x : Fin n, w x * (M.transition a.1 x b.1).toReal
      map_add' := fun w₁ w₂ ↦ by
        ext a b; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by
        ext a b; simp [mul_assoc, ← Finset.mul_sum] }
  have hM_lin_pmf : ∀ p : PMF (Fin n), M_lin p.toProbDist = Q p := fun p ↦ by
    ext a b
    simp [M_lin, Q, FiniteStateMachine.transMatrix_apply, PMF.toProbDist_apply]
  let coordFun : Matrix R_set R_set ℝ → ({a : R_set // a ≠ z₀} → ℝ) := fun A a ↦
    if a.1 ∈ T then
      ∑ x : R_set, v x * A x a.1
    else if a.1 = pickRep (classOf a.1) then
      ∑ y ∈ classOf a.1, ∑ x : R_set, v x * A x y
    else
      ∑ x ∈ classOf a.1, π_class (classOf a.1) x * A x a.1
  let coordLin : Matrix R_set R_set ℝ →ₗ[ℝ] ({a : R_set // a ≠ z₀} → ℝ) :=
    { toFun := coordFun
      map_add' := fun A₁ A₂ ↦ by
        ext a
        dsimp only [coordFun, Pi.add_apply]
        split_ifs
        · simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
        · simp_rw [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
        · simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c A ↦ by
        ext a
        dsimp only [coordFun, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Matrix.smul_apply, smul_eq_mul]; ring
        · simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            simp only [Matrix.smul_apply, smul_eq_mul]; ring
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Matrix.smul_apply, smul_eq_mul]; ring }
  let L := coordLin.comp M_lin
  obtain ⟨q, hLq, hq_supp⟩ := exists_sparse_pmf_linear_eq L u
  have hcard_lt : Fintype.card {a : R_set // a ≠ z₀} + 1 ≤ S := by
    have h1 : Fintype.card {a : R_set // a ≠ z₀} < Fintype.card R_set :=
      Fintype.card_subtype_lt (not_not.mpr rfl)
    have h2 : Fintype.card R_set ≤ S := by
      rw [Fintype.card_coe]
      exact (Finset.card_le_univ R_set).trans_eq (Fintype.card_fin S)
    omega
  have hq_card : (Finset.univ.filter fun x : Fin n ↦ q x ≠ 0).card ≤ S :=
    hq_supp.trans hcard_lt
  let p_star := u.mix ha q
  have hp_star_prob : p_star.toProbDist =
      (1 / 2 : ℝ) • u.toProbDist + (1 / 2 : ℝ) • q.toProbDist := by
    ext x
    simp only [p_star, PMF.toProbDist_apply, PMF.mix_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    norm_num
  have hQp_star : Q p_star = (1 / 2 : ℝ) • Qu + (1 / 2 : ℝ) • Q q := by
    rw [← hM_lin_pmf p_star, hp_star_prob, map_add, map_smul, map_smul, hM_lin_pmf, hM_lin_pmf]
  have hcoord_eq : coordLin (Q p_star) = coordLin Qu := by
    rw [← hM_lin_pmf p_star, show Qu = M_lin u.toProbDist from (hM_lin_pmf u).symm]
    change L p_star.toProbDist = L u.toProbDist
    rw [hp_star_prob, map_add, map_smul, map_smul, hLq]
    ext a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  let Qs := Q p_star
  have hQs_stoch : IsStochasticMatrix Qs := hQ_stoch p_star
  have hpos_iff : ∀ a b : R_set, 0 < Qu a b ↔ 0 < Qs a b := by
    intro a b
    have heq : Qs a b = (1 / 2 : ℝ) * Qu a b + (1 / 2 : ℝ) * Q q a b := by
      change (Q p_star) a b = _; rw [hQp_star]; simp
    constructor
    · intro hpos
      have hq_nn : 0 ≤ Q q a b := (hQ_stoch q).nonneg a b
      linarith
    · intro hpos
      by_contra hle
      have hu0 : Qu a b = 0 := le_antisymm (not_lt.mp hle) (hQu_stoch.nonneg a b)
      have hq0 : Q q a b = 0 := by
        have hu_sum : ∑ x : Fin n, (u x).toReal * (M.transition a.1 x b.1).toReal = 0 := by
          simpa [Qu, Q, FiniteStateMachine.transMatrix_apply] using hu0
        have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
          mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp hu_sum
        simp only [Q, Matrix.of_apply, FiniteStateMachine.transMatrix_apply]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hx0 := hall0 x (Finset.mem_univ x)
        have hux_pos : (u x).toReal ≠ 0 := by
          simp only [u, PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv]
          exact inv_ne_zero hn_pos_real.ne'
        rw [(mul_eq_zero.mp hx0).resolve_left hux_pos, mul_zero]
      linarith
  have hreach_iff : ∀ a b : R_set, ReachableUnder Qu a b ↔ ReachableUnder Qs a b :=
    reachableUnder_iff_of_same_pos hQu_stoch.nonneg hQs_stoch.nonneg hpos_iff
  have hClosedRec_iff : ∀ a : R_set, IsClosedRec Qu a ↔ IsClosedRec Qs a := fun a ↦ by
    simp only [isClosedRec_iff, hreach_iff]
  have hT_Qs : ∀ a : R_set, a ∈ T ↔ ¬ IsClosedRec Qs a := fun a ↦ by
    rw [hT a, hClosedRec_iff a]
  obtain ⟨_, hsum_Qs, htend_Qs, hinj_QTs⟩ := transient_finset_summable hQs_stoch T hT_Qs
  let v_s : R_set → ℝ := fun a ↦ if a ∈ T then ∑' k : ℕ, (Qs ^ k) s₀ a else 0
  have hvs_T_eq : ∀ b : T, v_s b.1 - ∑ a : T, v_s a.1 * Qs a.1 b.1 =
      if s₀ = b.1 then 1 else 0 := fun b ↦ by
    have hb_eq : v_s b.1 = ∑' k : ℕ, (Qs ^ k) s₀ b.1 := by simp [v_s, b.2]
    have hsum_v : ∑ a : T, v_s a.1 * Qs a.1 b.1 =
        ∑ a : T, (∑' k : ℕ, (Qs ^ k) s₀ a.1) * Qs a.1 b.1 :=
      Finset.sum_congr rfl fun a _ ↦ by
        have ha_eq : v_s a.1 = ∑' k : ℕ, (Qs ^ k) s₀ a.1 := by simp [v_s, a.2]
        rw [ha_eq]
    rw [hb_eq, hsum_v]
    have hsum_step : ∑ a : T, (∑' k : ℕ, (Qs ^ k) s₀ a.1) * Qs a.1 b.1 =
        ∑' k : ℕ, (Qs ^ (k + 1)) s₀ b.1 := by
      have hterm : ∀ a : T, (∑' k : ℕ, (Qs ^ k) s₀ a.1) * Qs a.1 b.1 =
          ∑' k : ℕ, (Qs ^ k) s₀ a.1 * Qs a.1 b.1 :=
        fun a ↦ (tsum_mul_right).symm
      simp_rw [hterm]
      rw [← Summable.tsum_finsetSum (fun a _ ↦ (hsum_Qs s₀ a.1 a.2).mul_right _)]
      refine tsum_congr fun k ↦ ?_
      rw [pow_succ, Matrix.mul_apply]
      calc ∑ a : T, (Qs ^ k) s₀ a.1 * Qs a.1 b.1
          = ∑ a ∈ T, (Qs ^ k) s₀ a * Qs a b.1 :=
            Finset.sum_coe_sort T (fun a ↦ (Qs ^ k) s₀ a * Qs a b.1)
        _ = ∑ a : R_set, (Qs ^ k) s₀ a * Qs a b.1 := by
            refine Finset.sum_subset (Finset.subset_univ _) fun a _ haT ↦ ?_
            rw [closedRec_no_exit_to_transient hQs_stoch.nonneg
              (not_not.mp ((hT_Qs a).not.mp haT)) ((hT_Qs b.1).mp b.2), mul_zero]
    rw [hsum_step]
    have hsplit := (hsum_Qs s₀ b.1 b.2).tsum_eq_zero_add
    simp only [pow_zero, Matrix.one_apply] at hsplit
    linarith
  have hv_eq_vs : v_s = v := by
    let QT_s : Matrix T T ℝ := Matrix.of fun a b ↦ Qs a.1 b.1
    have hinj_eq : (fun b : T ↦ v b.1) - ((fun b : T ↦ v b.1) ᵥ* QT_s) =
        (fun b : T ↦ v_s b.1) - ((fun b : T ↦ v_s b.1) ᵥ* QT_s) := by
      ext b
      have hb_ne_z₀ : b.1 ≠ z₀ := fun h ↦ hz₀_not_T (h ▸ b.2)
      have hc := congrFun hcoord_eq ⟨b.1, hb_ne_z₀⟩
      change coordFun Qs ⟨b.1, hb_ne_z₀⟩ = coordFun Qu ⟨b.1, hb_ne_z₀⟩ at hc
      dsimp only [coordFun] at hc
      have hc' : ∑ x : R_set, v x * Qs x b.1 = ∑ x : R_set, v x * Qu x b.1 := by
        simpa only [b.2, ↓reduceIte] using hc
      have hsum_v : ∀ A : Matrix R_set R_set ℝ,
          ∑ x : R_set, v x * A x b.1 = ∑ x : T, v x.1 * A x.1 b.1 := fun A ↦ by
        rw [Finset.sum_coe_sort T (fun x ↦ v x * A x b.1)]
        refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hxT ↦ ?_).symm
        simp [v, hxT]
      rw [hsum_v Qs, hsum_v Qu] at hc'
      simp only [Pi.sub_apply]
      change v b.1 - ∑ x : T, v x.1 * Qs x.1 b.1 = v_s b.1 - ∑ x : T, v_s x.1 * Qs x.1 b.1
      rw [hc', hv_T_eq b, hvs_T_eq b]
    have hT_fun := hinj_QTs (fun b : T ↦ v b.1) (fun b : T ↦ v_s b.1) hinj_eq
    ext a
    by_cases haT : a ∈ T
    · exact (congrFun hT_fun ⟨a, haT⟩).symm
    · simp [v, v_s, haT]
  have hflow_class_eq : ∀ {z : R_set}, IsClosedRec Qu z →
      ∑ y ∈ classOf z, ∑ x ∈ T, v x * Qs x y =
        ∑ y ∈ classOf z, ∑ x ∈ T, v x * Qu x y := by
    intro z hz
    have hsum_v_T : ∀ (A : Matrix R_set R_set ℝ) (y : R_set),
        ∑ x ∈ T, v x * A x y = ∑ x : R_set, v x * A x y := fun A y ↦
      Finset.sum_subset (Finset.subset_univ _) fun x _ hxT ↦ by simp [v, hxT]
    simp_rw [hsum_v_T]
    set r := pickRep (classOf z)
    have hr_mem : r ∈ classOf z := hpickRep_mem hz
    have hclass_r : classOf r = classOf z := hclass_eq hz hr_mem
    have hr_rec : IsClosedRec Qu r :=
      closedRec_of_reachable hQu_stoch.nonneg hz (Finset.mem_filter.mp hr_mem).2
    have hr_not_T : r ∉ T := fun h ↦ ((hT r).mp h) hr_rec
    have hr_fix : r = pickRep (classOf r) := by rw [hclass_r]
    by_cases hrz₀ : r = z₀
    · have hclass_z0 : classOf z = classOf z₀ := by rw [← hclass_r, hrz₀]
      rw [hclass_z0]
      have htot : ∀ {A : Matrix R_set R_set ℝ}, IsStochasticMatrix A →
          ∑ y : R_set, ∑ x : R_set, v x * A x y = ∑ x : R_set, v x := fun {A} hA ↦ by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.mul_sum, hA.row_sum x, mul_one]
      let Rest : Finset R_set := (Finset.univ \ T) \ classOf z₀
      let Reps : Finset R_set := Rest.filter (fun w ↦ w = pickRep (classOf w))
      have hRest_sum : ∀ A : Matrix R_set R_set ℝ,
          ∑ y ∈ Rest, ∑ x : R_set, v x * A x y =
            ∑ w ∈ Reps, ∑ y ∈ classOf w, ∑ x : R_set, v x * A x y := fun A ↦ by
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext y
          simp only [Finset.mem_biUnion, Reps, Rest, Finset.mem_filter, Finset.mem_sdiff,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hyT, hyz₀⟩
            have hy_rec : IsClosedRec Qu y := not_not.mp ((hT y).not.mp hyT)
            set w := pickRep (classOf y)
            have hw_mem : w ∈ classOf y := hpickRep_mem hy_rec
            have hcw : classOf w = classOf y := hclass_eq hy_rec hw_mem
            have hw_rec : IsClosedRec Qu w :=
              closedRec_of_reachable hQu_stoch.nonneg hy_rec (Finset.mem_filter.mp hw_mem).2
            have hwT : w ∉ T := fun h ↦ ((hT w).mp h) hw_rec
            have hwz₀ : w ∉ classOf z₀ := by
              intro hw0
              have hc0 : classOf w = classOf z₀ := hclass_eq hz₀_rec hw0
              rw [hcw] at hc0
              have hy_in : y ∈ classOf y :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ y, reachableUnder_refl Qu y⟩
              rw [hc0] at hy_in
              exact hyz₀ hy_in
            refine ⟨w, ⟨⟨hwT, hwz₀⟩, by rw [hcw]⟩, ?_⟩
            rw [hcw]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, reachableUnder_refl Qu y⟩
          · rintro ⟨w, ⟨⟨hwT, hwz₀⟩, _⟩, hyw⟩
            have hw_rec : IsClosedRec Qu w := not_not.mp ((hT w).not.mp hwT)
            have hy_rec : IsClosedRec Qu y :=
              closedRec_of_reachable hQu_stoch.nonneg hw_rec (Finset.mem_filter.mp hyw).2
            refine ⟨fun h ↦ ((hT y).mp h) hy_rec, fun hy0 ↦ ?_⟩
            have hcy0 : classOf y = classOf z₀ := hclass_eq hz₀_rec hy0
            have hcyw : classOf y = classOf w := hclass_eq hw_rec hyw
            rw [hcy0] at hcyw
            have hw_in : w ∈ classOf w :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ w, reachableUnder_refl Qu w⟩
            rw [← hcyw] at hw_in
            exact hwz₀ hw_in
        · intro w₁ hw₁ w₂ hw₂ hne
          exact Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
            have hw₁_rec : IsClosedRec Qu w₁ :=
              not_not.mp ((hT w₁).not.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp
                (Finset.mem_filter.mp hw₁).1).1).2)
            have hw₂_rec : IsClosedRec Qu w₂ :=
              not_not.mp ((hT w₂).not.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp
                (Finset.mem_filter.mp hw₂).1).1).2)
            have hc1 : classOf y = classOf w₁ := hclass_eq hw₁_rec hy₁
            have hc2 : classOf y = classOf w₂ := hclass_eq hw₂_rec hy₂
            have hceq : classOf w₁ = classOf w₂ := hc1.symm.trans hc2
            have heq1 := (Finset.mem_filter.mp hw₁).2
            have heq2 := (Finset.mem_filter.mp hw₂).2
            rw [heq1, heq2, hceq] at hne
            exact hne rfl
      have hRest_eq : ∑ y ∈ Rest, ∑ x : R_set, v x * Qs x y =
          ∑ y ∈ Rest, ∑ x : R_set, v x * Qu x y := by
        rw [hRest_sum Qs, hRest_sum Qu]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hw_sdiff := (Finset.mem_filter.mp hw).1
        have hw_not_T : w ∉ T := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw_sdiff).1).2
        have hw_not_z₀ : w ∉ classOf z₀ := (Finset.mem_sdiff.mp hw_sdiff).2
        have hw_ne_z₀ : w ≠ z₀ := fun h ↦ by
          rw [h] at hw_not_z₀
          exact hw_not_z₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ z₀, reachableUnder_refl Qu z₀⟩)
        have hw_rep : w = pickRep (classOf w) := (Finset.mem_filter.mp hw).2
        have hc := congrFun hcoord_eq ⟨w, hw_ne_z₀⟩
        change coordFun Qs ⟨w, hw_ne_z₀⟩ = coordFun Qu ⟨w, hw_ne_z₀⟩ at hc
        dsimp only [coordFun] at hc
        simpa only [hw_not_T, ↓reduceIte, ← hw_rep] using hc
      have hT_sum_eq : ∑ y ∈ T, ∑ x : R_set, v x * Qs x y =
          ∑ y ∈ T, ∑ x : R_set, v x * Qu x y := by
        refine Finset.sum_congr rfl fun y hyT ↦ ?_
        have hy_ne : y ≠ z₀ := fun h ↦ hz₀_not_T (h ▸ hyT)
        have hc := congrFun hcoord_eq ⟨y, hy_ne⟩
        change coordFun Qs ⟨y, hy_ne⟩ = coordFun Qu ⟨y, hy_ne⟩ at hc
        dsimp only [coordFun] at hc
        simpa only [hyT, ↓reduceIte] using hc
      have hpart : ∀ A : Matrix R_set R_set ℝ,
          ∑ y : R_set, ∑ x : R_set, v x * A x y =
            (∑ y ∈ T, ∑ x : R_set, v x * A x y) +
              (∑ y ∈ Rest, ∑ x : R_set, v x * A x y) +
              (∑ y ∈ classOf z₀, ∑ x : R_set, v x * A x y) := fun A ↦ by
        have hcz₀_sub : classOf z₀ ⊆ Finset.univ \ T := fun y hy ↦
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyT ↦
            ((hT y).mp hyT) (closedRec_of_reachable hQu_stoch.nonneg hz₀_rec
              (Finset.mem_filter.mp hy).2)⟩
        have h1 := (Finset.sum_sdiff (s₁ := classOf z₀) (s₂ := Finset.univ \ T)
          (f := fun y ↦ ∑ x : R_set, v x * A x y) hcz₀_sub).symm
        have h2 := (Finset.sum_sdiff (s₁ := T) (s₂ := Finset.univ)
          (f := fun y ↦ ∑ x : R_set, v x * A x y) (Finset.subset_univ T)).symm
        linarith
      have htot_eq : ∑ y : R_set, ∑ x : R_set, v x * Qs x y =
          ∑ y : R_set, ∑ x : R_set, v x * Qu x y := by
        rw [htot hQs_stoch, htot hQu_stoch]
      linarith [hpart Qs, hpart Qu]
    · have hc := congrFun hcoord_eq ⟨r, hrz₀⟩
      change coordFun Qs ⟨r, hrz₀⟩ = coordFun Qu ⟨r, hrz₀⟩ at hc
      dsimp only [coordFun] at hc
      simp only [hr_not_T, ↓reduceIte] at hc
      rw [← hr_fix] at hc
      simp only [↓reduceIte] at hc
      rwa [hclass_r] at hc
  have hstat_class_Qs : ∀ {a : R_set}, a ∉ T → a ≠ pickRep (classOf a) →
      ∑ x ∈ classOf a, π_class (classOf a) x * Qs x a =
        ∑ x ∈ classOf a, π_class (classOf a) x * Qu x a := by
    intro a haT hne_rep
    have ha_ne_z₀ : a ≠ z₀ := fun h ↦ by
      rw [h] at hne_rep
      exact hne_rep hpickRep_z₀.symm
    have hc := congrFun hcoord_eq ⟨a, ha_ne_z₀⟩
    change coordFun Qs ⟨a, ha_ne_z₀⟩ = coordFun Qu ⟨a, ha_ne_z₀⟩ at hc
    dsimp only [coordFun] at hc
    simpa only [haT, ↓reduceIte, hne_rep] using hc
  let π_target : R_set → ℝ := fun a ↦
    if a ∈ T then 0
    else ((if s₀ ∈ classOf a then (1 : ℝ) else 0) +
      ∑ x ∈ T, v x * ∑ y ∈ classOf a, Qu x y) *
        π_class (classOf a) a
  have hcluster_eq : ∀ {A : Matrix R_set R_set ℝ}, IsStochasticMatrix A →
      (∀ a : R_set, a ∈ T ↔ ¬ IsClosedRec A a) →
      (∀ a b : R_set, ReachableUnder Qu a b ↔ ReachableUnder A a b) →
      (∀ x : R_set, ∀ y ∈ T, Summable (fun k : ℕ ↦ (A ^ k) x y)) →
      (∀ x : R_set, ∀ y ∈ T, Tendsto (fun k : ℕ ↦ (A ^ k) x y) atTop (𝓝 0)) →
      (∀ b ∈ T, ∑' k : ℕ, (A ^ k) s₀ b = v b) →
      (∀ {z : R_set}, IsClosedRec Qu z →
        ∑ y ∈ classOf z, ∑ x ∈ T, v x * A x y = ∑ y ∈ classOf z, ∑ x ∈ T, v x * Qu x y) →
      (∀ {a : R_set}, a ∉ T → a ≠ pickRep (classOf a) →
        ∑ x ∈ classOf a, π_class (classOf a) x * A x a =
          ∑ x ∈ classOf a, π_class (classOf a) x * Qu x a) →
      ∀ {π' : R_set → ℝ} {χ : ℕ → ℕ}, IsProbDist π' → π' ᵥ* A = π' →
        Tendsto χ atTop atTop →
        Tendsto (fun k : ℕ ↦ fun a : R_set ↦
          ((χ k + 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (χ k + 1),
            (Pi.single s₀ (1 : ℝ) ᵥ* (A ^ t)) a) atTop (𝓝 π') →
        ∀ a : R_set, π' a = π_target a := by
    intro A hA hTA hreachA hsumA htendA hvA hflowA hstatA π' χ hπ'_prob hπ'_stat hχ_top hlim'
    have hlim_coord : ∀ a : R_set, Tendsto (fun k : ℕ ↦
        ((χ k + 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (χ k + 1), (A ^ t) s₀ a) atTop (𝓝 (π' a)) := by
      intro a
      have hc := (continuous_apply a).continuousAt.tendsto.comp hlim'
      refine hc.congr fun k ↦ ?_
      change ((χ k + 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (χ k + 1),
          (Pi.single s₀ (1 : ℝ) ᵥ* (A ^ t)) a = _
      congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Matrix.single_vecMul, one_smul]
      rfl
    have hπ'_T : ∀ b ∈ T, π' b = 0 := fun b hbT ↦ by
      have hces0 : Tendsto (fun N : ℕ ↦
          ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (N + 1), (A ^ t) s₀ b) atTop (𝓝 0) :=
        (htendA s₀ b hbT).cesaro.comp
          (StrictMono.tendsto_atTop fun _ _ h ↦ Nat.add_lt_add_right h 1)
      exact tendsto_nhds_unique (hlim_coord b) (hces0.comp hχ_top)
    intro a
    by_cases haT : a ∈ T
    · simp only [π_target, haT, ↓reduceIte]
      exact hπ'_T a haT
    · simp only [π_target, haT, ↓reduceIte]
      have ha_rec_Qu : IsClosedRec Qu a := not_not.mp ((hT a).not.mp haT)
      have ha_rec_A : IsClosedRec A a := not_not.mp ((hTA a).not.mp haT)
      set C := classOf a
      have hC_A : ∀ y : R_set, y ∈ C ↔ ReachableUnder A a y := fun y ↦ by
        simp only [C, classOf, Finset.mem_filter, Finset.mem_univ, true_and, hreachA]
      obtain ⟨hQA_stoch, ⟨π_A, hπA_prob, hπA_stat, hπA_proj⟩, hmass_A⟩ :=
        closedClass_stationary_and_mass_tendsto hA T hTA hsumA ha_rec_A C hC_A
      let Q_CA : Matrix C C ℝ := Matrix.of fun x y ↦ A x.1 y.1
      let Q_Cu : Matrix C C ℝ := Matrix.of fun x y ↦ Qu x.1 y.1
      have hC_ex : ∃ z, IsClosedRec Qu z ∧ C = classOf z := ⟨a, ha_rec_Qu, rfl⟩
      let π_u : C → ℝ := fun x ↦ π_class C x.1
      obtain ⟨hπu_prob, hπu_stat⟩ := hπ_class_spec hC_ex
      have hπu_stat_A : π_u ᵥ* Q_CA = π_u := by
        have hne_eq : ∀ y : C, y.1 ≠ pickRep C → (π_u ᵥ* Q_CA) y = π_u y := by
          intro y hy_ne
          have hy_rec : IsClosedRec Qu y.1 :=
            closedRec_of_reachable hQu_stoch.nonneg ha_rec_Qu (Finset.mem_filter.mp y.2).2
          have hyT : y.1 ∉ T := fun h ↦ ((hT y.1).mp h) hy_rec
          have hcy : classOf y.1 = C := hclass_eq ha_rec_Qu y.2
          have hst := hstatA hyT (by rwa [hcy])
          rw [hcy] at hst
          calc (π_u ᵥ* Q_CA) y = ∑ x : C, π_class C x.1 * A x.1 y.1 := rfl
            _ = ∑ x ∈ C, π_class C x * A x y.1 :=
              Finset.sum_coe_sort C (fun x ↦ π_class C x * A x y.1)
            _ = ∑ x ∈ C, π_class C x * Qu x y.1 := hst
            _ = ∑ x : C, π_class C x.1 * Qu x.1 y.1 :=
              (Finset.sum_coe_sort C (fun x ↦ π_class C x * Qu x y.1)).symm
            _ = (π_u ᵥ* Q_Cu) y := rfl
            _ = π_u y := congrFun hπu_stat y
        have htot_A : ∑ y : C, (π_u ᵥ* Q_CA) y = ∑ y : C, π_u y := by
          rw [(hQA_stoch.vecMul_isProbDist hπu_prob).sum_eq_one, hπu_prob.sum_eq_one]
        let r_elem : C := ⟨pickRep C, hpickRep_mem ha_rec_Qu⟩
        ext y
        by_cases hy : y = r_elem
        · subst hy
          have h1 := Finset.add_sum_erase (Finset.univ : Finset C) (fun w ↦ (π_u ᵥ* Q_CA) w)
            (Finset.mem_univ r_elem)
          have h2 := Finset.add_sum_erase (Finset.univ : Finset C) π_u (Finset.mem_univ r_elem)
          have herase : ∑ w ∈ Finset.univ.erase r_elem, (π_u ᵥ* Q_CA) w =
              ∑ w ∈ Finset.univ.erase r_elem, π_u w :=
            Finset.sum_congr rfl fun w hw ↦
              hne_eq w (fun h ↦ (Finset.mem_erase.mp hw).1 (Subtype.ext h))
          linarith
        · exact hne_eq y (fun h ↦ hy (Subtype.ext h))
      let π_u_ext : R_set → ℝ := fun w ↦ if hw : w ∈ C then π_u ⟨w, hw⟩ else 0
      have hπu_ext_nn : ∀ w : R_set, 0 ≤ π_u_ext w := fun w ↦ by
        dsimp only [π_u_ext]; split_ifs with hw; exacts [hπu_prob.nonneg ⟨w, hw⟩, le_rfl]
      have hπu_ext_T : ∀ w ∈ T, π_u_ext w = 0 := fun w hwT ↦ by
        have hwC : w ∉ C := fun hwC ↦
          ((hT w).mp hwT) (closedRec_of_reachable hQu_stoch.nonneg ha_rec_Qu
            (Finset.mem_filter.mp hwC).2)
        simp [π_u_ext, hwC]
      have hπu_ext_stat : π_u_ext ᵥ* A = π_u_ext := by
        ext w
        have hsum_C : (π_u_ext ᵥ* A) w = ∑ x : C, π_u x * A x.1 w := by
          calc (π_u_ext ᵥ* A) w
              = ∑ x : R_set, π_u_ext x * A x w := rfl
            _ = ∑ x ∈ C, π_u_ext x * A x w :=
              (Finset.sum_subset (Finset.subset_univ _) fun x _ hxC ↦ by simp [π_u_ext, hxC]).symm
            _ = ∑ x : C, π_u_ext x.1 * A x.1 w :=
              (Finset.sum_coe_sort C (fun x ↦ π_u_ext x * A x w)).symm
            _ = ∑ x : C, π_u x * A x.1 w :=
              Finset.sum_congr rfl fun x _ ↦ by simp [π_u_ext, x.2]
        rw [hsum_C]
        by_cases hwC : w ∈ C
        · simp only [π_u_ext, hwC, ↓reduceDIte]
          exact congrFun hπu_stat_A ⟨w, hwC⟩
        · simp only [π_u_ext, hwC, ↓reduceDIte]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          have h0 : A x.1 w = 0 :=
            closedRec_no_exit_class hA.nonneg ((hC_A x.1).mp x.2) (fun h ↦ hwC ((hC_A w).mpr h))
          rw [h0, mul_zero]
      have hπu_sum : ∑ w ∈ C, π_u_ext w = 1 := by
        calc ∑ w ∈ C, π_u_ext w
            = ∑ w : C, π_u_ext w.1 := (Finset.sum_coe_sort C π_u_ext).symm
          _ = ∑ w : C, π_u w := Finset.sum_congr rfl fun w _ ↦ by simp [π_u_ext, w.2]
          _ = 1 := hπu_prob.sum_eq_one
      have ha_in_C : a ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ a, reachableUnder_refl Qu a⟩
      have hπu_eq_πA : π_class C a = π_A ⟨a, ha_in_C⟩ := by
        have hproj := hπA_proj π_u_ext hπu_ext_nn hπu_ext_stat hπu_ext_T ⟨a, ha_in_C⟩
        rw [hπu_sum, one_mul] at hproj
        simpa [π_u_ext, π_u, ha_in_C] using hproj
      have hmass_lim : ∑ w ∈ C, π' w =
          (if s₀ ∈ C then (1 : ℝ) else 0) + ∑ x ∈ T, v x * ∑ y ∈ C, Qu x y := by
        have hlim_sum : Tendsto (fun k : ℕ ↦
            ((χ k + 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (χ k + 1), ∑ y ∈ C, (A ^ t) s₀ y)
            atTop (𝓝 (∑ y ∈ C, π' y)) := by
          have hs := tendsto_sum_finset (s := C) fun y _ ↦ hlim_coord y
          refine hs.congr fun k ↦ ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
        have hlim_mass := (hmass_A s₀).comp hχ_top
        have huniq := tendsto_nhds_unique hlim_sum hlim_mass
        rw [huniq]
        congr 1
        have hswap : ∀ B : Matrix R_set R_set ℝ,
            ∑ x ∈ T, v x * ∑ y ∈ C, B x y = ∑ y ∈ C, ∑ x ∈ T, v x * B x y := fun B ↦ by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
        calc ∑ x ∈ T, (∑' k : ℕ, (A ^ k) s₀ x) * ∑ y ∈ C, A x y
            = ∑ x ∈ T, v x * ∑ y ∈ C, A x y :=
              Finset.sum_congr rfl fun x hx ↦ by rw [hvA x hx]
          _ = ∑ y ∈ C, ∑ x ∈ T, v x * A x y := hswap A
          _ = ∑ y ∈ C, ∑ x ∈ T, v x * Qu x y := hflowA ha_rec_Qu
          _ = ∑ x ∈ T, v x * ∑ y ∈ C, Qu x y := (hswap Qu).symm
      have hproj' := hπA_proj π' hπ'_prob.nonneg hπ'_stat hπ'_T ⟨a, ha_in_C⟩
      rw [hproj', hmass_lim, ← hπu_eq_πA]
  have hces_Qu : Tendsto (fun N : ℕ ↦ fun a : R_set ↦
      ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (N + 1), (Pi.single s₀ (1 : ℝ) ᵥ* (Qu ^ t)) a)
      atTop (𝓝 π_target) := by
    refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨π', ms, hms_mono, hπ'_prob, hπ'_stat, hlim'⟩ :=
      exists_cesaro_cluster_stationary_subseq hQu_stoch (isProbDist_pi_single s₀) hns
    have heq : π' = π_target := funext <|
      hcluster_eq hQu_stoch hT (fun _ _ ↦ Iff.rfl) hsum_Qu htend_Qu
        (fun b hbT ↦ by simp [v, hbT]) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
        hπ'_prob hπ'_stat hms_mono.tendsto_atTop hlim'
    exact ⟨ms, heq ▸ hlim'⟩
  have hces_Qs : Tendsto (fun N : ℕ ↦ fun a : R_set ↦
      ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (N + 1), (Pi.single s₀ (1 : ℝ) ᵥ* (Qs ^ t)) a)
      atTop (𝓝 π_target) := by
    refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨π', ms, hms_mono, hπ'_prob, hπ'_stat, hlim'⟩ :=
      exists_cesaro_cluster_stationary_subseq hQs_stoch (isProbDist_pi_single s₀) hns
    have hv_Qs : ∀ b ∈ T, ∑' k : ℕ, (Qs ^ k) s₀ b = v b := fun b hbT ↦ by
      have hb := congrFun hv_eq_vs b
      have hbs : v_s b = ∑' k : ℕ, (Qs ^ k) s₀ b := by simp [v_s, hbT]
      rwa [hbs] at hb
    have heq : π' = π_target := funext <|
      hcluster_eq hQs_stoch hT_Qs hreach_iff hsum_Qs htend_Qs
        hv_Qs hflow_class_eq hstat_class_Qs
        hπ'_prob hπ'_stat hms_mono.tendsto_atTop hlim'
    exact ⟨ms, heq ▸ hlim'⟩
  have hπ_target_prob : IsProbDist π_target := by
    obtain ⟨π', ms, hms_mono, hπ'_prob, hπ'_stat, hlim'⟩ :=
      exists_cesaro_cluster_stationary_subseq hQu_stoch (isProbDist_pi_single s₀) tendsto_id
    have heq : π' = π_target := funext <|
      hcluster_eq hQu_stoch hT (fun _ _ ↦ Iff.rfl) hsum_Qu htend_Qu
        (fun b hbT ↦ by simp [v, hbT]) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
        hπ'_prob hπ'_stat hms_mono.tendsto_atTop hlim'
    exact heq ▸ hπ'_prob
  let π_lim : Fin S → ℝ := fun b ↦ if hb : b ∈ R_set then π_target ⟨b, hb⟩ else 0
  have hπ_inf_prob : IsProbDist π_lim := by
    refine ⟨fun b ↦ by
      dsimp only [π_lim]; split_ifs with hb; exacts [hπ_target_prob.nonneg ⟨b, hb⟩, le_rfl], ?_⟩
    calc ∑ b : Fin S, π_lim b
        = ∑ b ∈ R_set, π_lim b :=
          (Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ by simp [π_lim, hb]).symm
      _ = ∑ a : R_set, π_target a := by
          rw [← Finset.sum_coe_sort R_set π_lim]
          exact Finset.sum_congr rfl fun a _ ↦ by simp [π_lim, a.2]
      _ = 1 := hπ_target_prob.sum_eq_one
  have hlift : ∀ (p : PMF (Fin n)),
      Tendsto (fun N : ℕ ↦ fun a : R_set ↦
        ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (N + 1), (Pi.single s₀ (1 : ℝ) ᵥ* ((Q p) ^ t)) a)
        atTop (𝓝 π_target) →
      Tendsto (fun N : ℕ ↦ fun b : Fin S ↦
        (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, ((M.stateDist p t) b).toReal)
        atTop (𝓝 π_lim) := by
    intro p hces_p
    rw [tendsto_pi_nhds]
    intro b
    have hstate_eq : ∀ t : ℕ, ((M.stateDist p t) b).toReal =
        if hb : b ∈ R_set then (Pi.single s₀ (1 : ℝ) ᵥ* ((Q p) ^ t)) ⟨b, hb⟩ else 0 := by
      intro t
      have hv_eq := congrFun (M.stateDist_toProbDist_eq_vecMul p t) b
      rw [PMF.toProbDist_apply] at hv_eq
      rw [hv_eq]
      have hpure : (PMF.pure M.init).toProbDist = Pi.single M.init (1 : ℝ) := by
        ext c
        rw [PMF.toProbDist_apply, PMF.pure_apply, Pi.single_apply]
        by_cases hc : c = M.init <;> simp [hc]
      rw [hpure, Matrix.single_vecMul, one_smul, Matrix.row_apply]
      change ((M.transMatrix p) ^ t) s₀.1 b = _
      rw [hQ_pow p t s₀ b]
      by_cases hb : b ∈ R_set
      · simp only [hb, ↓reduceDIte]
        rw [Matrix.single_vecMul, one_smul, Matrix.row_apply]
      · simp [hb]
    by_cases hb : b ∈ R_set
    · simp only [π_lim, hb, ↓reduceDIte]
      have hcoord := (continuous_apply ⟨b, hb⟩).continuousAt.tendsto.comp hces_p
      have hpred : Tendsto (fun N : ℕ ↦ N - 1) atTop atTop :=
        tendsto_atTop.mpr fun m ↦
          Filter.eventually_atTop.mpr ⟨m + 1, fun _ hN ↦ Nat.le_sub_one_of_lt hN⟩
      have hcomp := hcoord.comp hpred
      refine hcomp.congr' ?_
      filter_upwards [Filter.Ici_mem_atTop 1] with N hN
      have hN_eq : N - 1 + 1 = N := Nat.sub_add_cancel hN
      simp only [Function.comp_def, hN_eq]
      congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp [hstate_eq t, hb]
    · simp only [π_lim, hb, ↓reduceDIte]
      have hzero_fn : (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, ((M.stateDist p t) b).toReal) =
          fun _ ↦ 0 := by
        ext N
        simp [hstate_eq, hb]
      rw [hzero_fn]
      exact tendsto_const_nhds
  exact ⟨q, π_lim, hq_card, hπ_inf_prob, hlift u hces_Qu, hlift p_star hces_Qs⟩

/-- Total-variation distance from uniform for the `1/2`-mixture with a sparse distribution `q`
whose support has cardinality at most `S ≤ n`. -/
private lemma tvDistVec_half_mix_uniform_ge {S n : ℕ} [NeZero n]
    (q : PMF (Fin n)) (hq : (Finset.univ.filter fun x : Fin n ↦ q x ≠ 0).card ≤ S)
    (hSn : S ≤ n) :
    let u : PMF (Fin n) := PMF.uniformFintype (Fin n)
    let ha : (1 / 2 : ℝ≥0) + (1 / 2 : ℝ≥0) = 1 := by norm_num
    ((n : ℝ) - (S : ℝ)) / (2 * (n : ℝ)) ≤
      tvDistVec (u.mix ha q).toProbDist u.toProbDist := by
  classical
  intro u ha
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n
  let Z : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ q x = 0
  have hcard_Z : n - S ≤ Z.card := by
    have hcompl : Z = (Finset.univ.filter fun x : Fin n ↦ q x ≠ 0)ᶜ := by
      ext x; simp [Z]
    rw [hcompl, Finset.card_compl, Fintype.card_fin]
    omega
  have hsum_eq : ∑ x : Fin n, (u.mix ha q).toProbDist x = ∑ x : Fin n, u.toProbDist x := by
    rw [(u.mix ha q).isProbDist_toProbDist.sum_eq_one, u.isProbDist_toProbDist.sum_eq_one]
  have htv := abs_sum_sub_le_tvDistVec hsum_eq Z
  have hterm : ∀ x ∈ Z, (u.mix ha q).toProbDist x - u.toProbDist x = -(1 / (2 * (n : ℝ))) := by
    intro x hx
    have hqx : q x = 0 := (Finset.mem_filter.mp hx).2
    have hux : (u x).toReal = (n : ℝ)⁻¹ := by
      simp [u, PMF.uniformFintype_apply, Fintype.card_fin]
    have hmx : (u.mix ha q).toProbDist x = (1 / 2 : ℝ) * (n : ℝ)⁻¹ := by
      rw [PMF.toProbDist_apply, PMF.mix_apply, hqx, mul_zero, add_zero, ENNReal.toReal_mul, hux]
      norm_num
    rw [hmx, PMF.toProbDist_apply, hux]
    field_simp
    ring
  have hsum_Z : |∑ x ∈ Z, ((u.mix ha q).toProbDist x - u.toProbDist x)| =
      (Z.card : ℝ) / (2 * (n : ℝ)) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_neg, abs_neg,
      abs_of_nonneg (by positivity)]
    ring
  rw [hsum_Z] at htv
  have hcast : ((n : ℝ) - (S : ℝ)) ≤ (Z.card : ℝ) := by
    have h1 : ((n - S : ℕ) : ℝ) ≤ (Z.card : ℝ) := by exact_mod_cast hcard_Z
    rwa [Nat.cast_sub hSn] at h1
  exact (div_le_div_of_nonneg_right hcast (by positivity)).trans htv

/-! ### 3. Berg–Ordentlich–Shayevitz (2022) Uniformity Testing Lower Bound -/

/-- **Berg–Ordentlich–Shayevitz (2022) uniformity testing memory lower bound**: every
`(ε, δ)`-correct `S`-state uniformity tester over `Fin n` (`[NeZero n]`) with `0 ≤ ε` and
`δ < 1 / 2` requires at least `(1 - 2 * ε) * n` memory states. -/
theorem UniformityTester.states_ge_of_isCorrect {S n : ℕ} [NeZero n]
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : δ < 1 / 2)
    (ut : UniformityTester S n) (hcorr : ut.IsCorrect ε δ) :
    (1 - 2 * ε) * (n : ℝ) ≤ (S : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n
  by_contra! hlt
  have hS_lt_n : S < n := by
    have h1 : (S : ℝ) < (n : ℝ) := by nlinarith
    exact_mod_cast h1
  let u : PMF (Fin n) := PMF.uniformFintype (Fin n)
  let ha : (1 / 2 : ℝ≥0) + (1 / 2 : ℝ≥0) = 1 := by norm_num
  obtain ⟨q, π_lim, hq_card, -, hces_u, hces_ps⟩ := exists_sparse_pmf_same_cesaro_limit ut.machine
  let p_star : PMF (Fin n) := u.mix ha q
  have htv_gt : ε < tvDistVec p_star.toProbDist u.toProbDist := by
    have htv_ge := tvDistVec_half_mix_uniform_ge q hq_card hS_lt_n.le
    have hlt_frac : ε < ((n : ℝ) - (S : ℝ)) / (2 * (n : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    exact lt_of_lt_of_le hlt_frac htv_ge
  let A : ℝ := ∑ s : Fin S, if ut.accept s then π_lim s else 0
  have hces_acc : ∀ (p : PMF (Fin n)),
      Tendsto (fun N : ℕ ↦ fun s : Fin S ↦
        (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, ((ut.machine.stateDist p t) s).toReal)
        atTop (𝓝 π_lim) →
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, ut.acceptProb p t)
        atTop (𝓝 A) := by
    intro p hces_p
    have hsum := tendsto_sum_finset (s := Finset.univ) fun s (_ : s ∈ Finset.univ) ↦
      show Tendsto (fun N : ℕ ↦
          if ut.accept s then (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
            ((ut.machine.stateDist p t) s).toReal else 0)
        atTop (𝓝 (if ut.accept s then π_lim s else 0)) by
        cases hs : ut.accept s
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact tendsto_const_nhds
        · simp only [↓reduceIte]
          exact ((continuous_apply s).continuousAt.tendsto.comp hces_p).congr fun _ ↦ rfl
    refine hsum.congr fun N ↦ ?_
    simp_rw [UniformityTester.acceptProb_def]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    cases ut.accept s <;> simp
  have hces_rej_u :
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, (1 - ut.acceptProb u t))
        atTop (𝓝 (1 - A)) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub (hces_acc u hces_u)
    refine hsub.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      mul_sub, inv_mul_cancel₀ hN_pos.ne']
  have hA_le_δ : A ≤ δ :=
    (lim_le_limsup_of_bdd (ut.acceptProb_le_one p_star) (hces_acc p_star hces_ps)).trans
      (hcorr.2 p_star htv_gt)
  have h1mA_le_δ : 1 - A ≤ δ :=
    (lim_le_limsup_of_bdd (fun t ↦ by linarith [ut.acceptProb_nonneg u t]) hces_rej_u).trans hcorr.1
  linarith

/-- Sharpness of `δ < 1 / 2` in `UniformityTester.states_ge_of_isCorrect`: for every `n` with
`[NeZero n]` and every `ε : ℝ`, a $2$-state machine that flips uniformly between its two states on
every step achieves asymptotic rejection and acceptance probabilities equal to `1 / 2`, hence is
`(ε, 1 / 2)`-correct. -/
theorem uniformityTester_two_states_at_half (n : ℕ) [NeZero n] (ε : ℝ) :
    ∃ ut : UniformityTester 2 n, ut.IsCorrect ε (1 / 2) := by
  let ut : UniformityTester 2 n :=
    { machine := ⟨0, fun _ _ ↦ PMF.uniformFintype (Fin 2)⟩
      accept := fun s ↦ decide (s = 0) }
  have hacc : ∀ (p : PMF (Fin n)) (t : ℕ), ut.acceptProb p (t + 1) = 1 / 2 := by
    intro p t
    have hdist : ut.machine.stateDist p (t + 1) = PMF.uniformFintype (Fin 2) := by
      rw [FiniteStateMachine.stateDist_succ]
      simp [ut]
    rw [UniformityTester.acceptProb_def, hdist, Fin.sum_univ_two]
    simp [ut, PMF.uniformFintype_apply]
  refine ⟨ut, ?_, fun p _ ↦ ?_⟩
  · have hev : ∀ᶠ t : ℕ in atTop, 1 - ut.acceptProb (PMF.uniformFintype (Fin n)) t = 1 / 2 := by
      filter_upwards [Filter.Ici_mem_atTop 1] with t ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
      rw [hacc]
      norm_num
    rw [Filter.limsup_congr hev, Filter.limsup_const]
  · have hev : ∀ᶠ t : ℕ in atTop, ut.acceptProb p t = 1 / 2 := by
      filter_upwards [Filter.Ici_mem_atTop 1] with t ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
      exact hacc p k
    rw [Filter.limsup_congr hev, Filter.limsup_const]

end Papers.arxiv_2406_06312

end
