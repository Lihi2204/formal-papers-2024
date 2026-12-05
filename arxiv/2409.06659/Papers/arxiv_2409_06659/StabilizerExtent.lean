module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengkai Zhu, Yu-Ao Chen, Zhiping Liu, Zhan
   Yu, Zanqiu Shen, Xin Wang, "Amortized Stabilizer Rényi Entropy of Quantum Dynamics",
   arXiv:2409.06659, https://arxiv.org/abs/2409.06659. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06659.RobustnessOfMagic

import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stabilizer Extent and Amortized Log Stabilizer Extent (Appendix B)

Formalizes the stabilizer extent `ξ(|ψ⟩)` (`main.tex:880-884`), the amortized and strict
amortized log stabilizer extent `ξ_log^A(U)` and `ξ̃_log^A(U)` (`main.tex:886-898`), and
Proposition `pro:str_amo_stab_extent` (`main.tex:900-926`) proving `ξ_log^A(U) = ξ̃_log^A(U)`.

## Main definitions

* `Papers.arxiv_2409_06659.IsStabVecDecomp`: finite complex linear decomposition of a state
  vector into normalized pure stabilizer states.
* `Papers.arxiv_2409_06659.stabilizerExtent` and
  `Papers.arxiv_2409_06659.logStabilizerExtent`: `ξ(|ψ⟩)` and `log_2 ξ(|ψ⟩)`.
* `Papers.arxiv_2409_06659.logExtentMagicMeasure`: `MagicMeasure` instance for `log_2 ξ`.
* `Papers.arxiv_2409_06659.amortizedLogExtent` and
  `Papers.arxiv_2409_06659.strictAmortizedLogExtent`: `ξ_log^A(U)` and `ξ̃_log^A(U)`.

## Main results

* `Papers.arxiv_2409_06659.stabilizerExtent_eq_one_iff`: faithfulness `ξ(|ψ⟩) = 1 ↔ |ψ⟩ ∈ Stab`.
* `Papers.arxiv_2409_06659.stabilizerExtent_tensor_zero`: `|0^k⟩`-ancilla invariance.
* `Papers.arxiv_2409_06659.strictAmortizedLogExtent_attained`: `2n`-qubit stabilizer attainment.
* `Papers.arxiv_2409_06659.pro_str_amo_stab_extent`: Proposition `pro:str_amo_stab_extent`,
  `ξ_log^A(U) = ξ̃_log^A(U)`.
-/

public section

namespace Papers.arxiv_2409_06659

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped BigOperators ENNReal

private theorem bool_add_eq10 (a b : Bool) : a + b = (a ^^ b) := rfl

local instance instNonemptyPureStateExt {n : ℕ} : Nonempty (PureState n) :=
  ⟨zeroState n⟩

local instance instNonemptyStabilizerStateExt {n : ℕ} :
    Nonempty {φ : PureState n // IsStabilizerState φ} :=
  ⟨⟨zeroState n, isStabilizerState_zeroState n⟩⟩

private theorem isStabilizerState_castState_ext {n m : ℕ} (h : n = m) {ψ : PureState n}
    (hψ : IsStabilizerState ψ) : IsStabilizerState (castState h ψ) := by
  subst h
  have heq : castState rfl ψ = ψ := by ext x; exact castState_apply rfl ψ x
  rwa [heq]

/-! ### Stabilizer extent definitions (`main.tex:880-895`) -/

/-- A finite complex linear decomposition `|v⟩ = ∑ i, c_i |s_i⟩` into normalized pure stabilizer
states (`main.tex:882`). -/
def IsStabVecDecomp {n : ℕ} (v : Qubits n) (k : ℕ) (c : Fin k → ℂ) (s : Fin k → PureState n) :
    Prop :=
  (∀ i : Fin k, IsStabilizerState (s i)) ∧ v = ∑ i : Fin k, c i • (s i).vec

theorem isStabVecDecomp_iff {n : ℕ} {v : Qubits n} {k : ℕ} {c : Fin k → ℂ}
    {s : Fin k → PureState n} :
    IsStabVecDecomp v k c s ↔
      (∀ i : Fin k, IsStabilizerState (s i)) ∧ v = ∑ i : Fin k, c i • (s i).vec :=
  Iff.rfl

/-- **Stabilizer extent** `ξ(|ψ⟩)` of an `n`-qubit pure state (`main.tex:880-884`):
the minimum of `(∑ |c_i|)²` over all finite decompositions `|ψ⟩ = ∑ c_i |φ_i⟩` into normalized
pure stabilizer states. -/
noncomputable def stabilizerExtent {n : ℕ} (ψ : PureState n) : ℝ :=
  sInf { r : ℝ | ∃ (k : ℕ) (c : Fin k → ℂ) (s : Fin k → PureState n),
    IsStabVecDecomp ψ.vec k c s ∧ r = (∑ i : Fin k, ‖c i‖) ^ 2 }

/-- **Log stabilizer extent** `log_2 ξ(|ψ⟩)` (`main.tex:889`). -/
noncomputable def logStabilizerExtent {n : ℕ} (ψ : PureState n) : ℝ :=
  Real.logb 2 (stabilizerExtent ψ)

theorem logStabilizerExtent_eq {n : ℕ} (ψ : PureState n) :
    logStabilizerExtent ψ = Real.logb 2 (stabilizerExtent ψ) := by rfl

/-! ### Computational-basis spanning, phase equivalence, attainment, and faithfulness -/

/-- Every computational basis state `|x⟩` is a pure stabilizer state. -/
theorem isStabilizerState_ketState {n : ℕ} (x : Fin n → Bool) :
    IsStabilizerState (ketState x) := by
  have heq : ketState x = actGate (hermPauliGate x 0) (zeroState n) := by
    ext y
    simp only [actGate_vec, unitaryEquiv_apply, hermPauliGate_coe, zeroState_vec, ketState_vec,
      mulVec, dotProduct]
    rw [Finset.sum_eq_single (fun _ => false) (fun z _ hz => by
      rw [ket_apply, ite_eq_right hz, mul_zero]) (by simp)]
    rw [ket_apply, ket_apply, ite_eq_left rfl, mul_one, hermPauli_apply]
    have hiff : ((fun _ : Fin n => false) = y + x) ↔ y = x := by
      constructor
      · intro h; funext i
        have hi := congrFun h i
        simp only [Pi.add_apply, bool_add_eq10] at hi
        cases hy : y i <;> cases hx : x i <;> simp [hy, hx] at hi ⊢
      · intro h; subst h; funext i; simp [Pi.add_apply, bool_add_eq10]
    rw [if_congr hiff rfl rfl]
    split_ifs
    · have hov : bitOverlapCount x (0 : Fin n → Bool) = 0 := by
        rw [bitOverlapCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; simp
      have hdot : (0 : Fin n → Bool) ⬝ᵥ (fun _ => false) = false := by
        simp [dotProduct]; rfl
      rw [hov, hdot]; simp
    · rfl
  rw [heq]
  exact isStabilizerState_actGate_clifford (hermPauliGate_mem_cliffordGroup x 0)
    (isStabilizerState_zeroState n)

/-- Every `n`-qubit pure state vector admits a finite stabilizer decomposition (e.g. in the
computational basis). -/
theorem exists_pureState_vec_stab_decomp {n : ℕ} (ψ : PureState n) :
    ∃ (k : ℕ) (c : Fin k → ℂ) (s : Fin k → PureState n), IsStabVecDecomp ψ.vec k c s := by
  let e : (Fin n → Bool) ≃ Fin (Fintype.card (Fin n → Bool)) := Fintype.equivFin (Fin n → Bool)
  refine ⟨Fintype.card (Fin n → Bool), fun i => ψ.vec.ofLp (e.symm i),
    fun i => ketState (e.symm i), fun i => isStabilizerState_ketState (e.symm i), ?_⟩
  ext y
  have hsum : (∑ i : Fin (Fintype.card (Fin n → Bool)),
      ψ.vec.ofLp (e.symm i) • (ketState (e.symm i)).vec) =
      ∑ x : Fin n → Bool, ψ.vec.ofLp x • (ketState x).vec :=
    (Fintype.sum_equiv e (fun x => ψ.vec.ofLp x • (ketState x).vec)
      (fun i => ψ.vec.ofLp (e.symm i) • (ketState (e.symm i)).vec) fun x => by simp).symm
  rw [hsum]
  have hof : (∑ x : Fin n → Bool, ψ.vec.ofLp x • (ketState x).vec).ofLp y =
      ∑ x : Fin n → Bool, ψ.vec.ofLp x * (ketState x).vec.ofLp y := by
    change (WithLp.ofLp (∑ x : Fin n → Bool, ψ.vec.ofLp x • (ketState x).vec)) y = _
    simp
  rw [hof, Finset.sum_eq_single y (fun x _ hx => by
    simp [ketState_vec, ket_apply, Ne.symm hx]) (by simp)]
  simp [ketState_vec, ket_apply]

theorem one_le_sum_norm_of_isStabVecDecomp {n : ℕ} {ψ : PureState n}
    {k : ℕ} {c : Fin k → ℂ} {s : Fin k → PureState n}
    (h : IsStabVecDecomp ψ.vec k c s) :
    1 ≤ ∑ i : Fin k, ‖c i‖ := by
  calc (1 : ℝ) = ‖ψ.vec‖ := ψ.norm_eq_one.symm
    _ = ‖∑ i : Fin k, c i • (s i).vec‖ := by rw [h.2]
    _ ≤ ∑ i : Fin k, ‖c i • (s i).vec‖ := norm_sum_le _ _
    _ = ∑ i : Fin k, ‖c i‖ := Finset.sum_congr rfl fun i _ => by
        rw [norm_smul, (s i).norm_eq_one, mul_one]

theorem stabilizerExtent_le_of_decomp {n : ℕ} {ψ : PureState n}
    {k : ℕ} {c : Fin k → ℂ} {s : Fin k → PureState n}
    (h : IsStabVecDecomp ψ.vec k c s) :
    stabilizerExtent ψ ≤ (∑ i : Fin k, ‖c i‖) ^ 2 := by
  refine csInf_le ⟨1, ?_⟩ ⟨k, c, s, h, rfl⟩
  rintro r ⟨k', c', s', h', rfl⟩
  have h1 := one_le_sum_norm_of_isStabVecDecomp h'
  nlinarith

theorem one_le_stabilizerExtent {n : ℕ} (ψ : PureState n) :
    1 ≤ stabilizerExtent ψ := by
  rcases exists_pureState_vec_stab_decomp ψ with ⟨k, c, s, h⟩
  refine le_csInf ⟨(∑ i, ‖c i‖) ^ 2, k, c, s, h, rfl⟩ ?_
  rintro r ⟨k', c', s', h', rfl⟩
  have h1 := one_le_sum_norm_of_isStabVecDecomp h'
  nlinarith

theorem stabilizerExtent_pos {n : ℕ} (ψ : PureState n) :
    0 < stabilizerExtent ψ :=
  lt_of_lt_of_le zero_lt_one (one_le_stabilizerExtent ψ)

theorem logStabilizerExtent_nonneg {n : ℕ} (ψ : PureState n) :
    0 ≤ logStabilizerExtent ψ :=
  Real.logb_nonneg (by norm_num) (one_le_stabilizerExtent ψ)

/-- Two normalized pure states with equal projectors differ by a unit complex phase. -/
theorem exists_unit_phase_of_pureState_eq {n : ℕ} {ψ φ : PureState n}
    (h : pureState ψ.vec = pureState φ.vec) :
    ∃ α : ℂ, ‖α‖ = 1 ∧ ψ.vec = α • φ.vec := by
  have hoverlap : ∀ χ₁ χ₂ : PureState n,
      (pureState χ₁.vec * pureState χ₂.vec).trace =
        ((‖@inner ℂ _ _ χ₂.vec χ₁.vec‖ ^ 2 : ℝ) : ℂ) := by
    intro χ₁ χ₂
    have h1 : (pureState χ₁.vec * pureState χ₂.vec).trace =
        (@inner ℂ _ _ χ₁.vec χ₂.vec) * (@inner ℂ _ _ χ₂.vec χ₁.vec) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, mul_comm, ← inner_conj_symm χ₁.vec χ₂.vec, Complex.mul_conj', Complex.ofReal_pow]
  set α : ℂ := @inner ℂ _ _ φ.vec ψ.vec
  have htr : ((‖α‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← hoverlap ψ φ, h, hoverlap φ φ, inner_self_eq_norm_sq_to_K, φ.norm_eq_one]
    norm_num
  have hsq : ‖α‖ ^ 2 = 1 := by exact_mod_cast htr
  have hα : ‖α‖ = 1 := by nlinarith [norm_nonneg α]
  have hsub0 : ‖ψ.vec - α • φ.vec‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), ψ.norm_eq_one, norm_smul, hα, φ.norm_eq_one,
      inner_smul_right, ← inner_conj_symm ψ.vec φ.vec]
    change 1 ^ 2 - 2 * RCLike.re (α * starRingEnd ℂ α) + (1 * 1) ^ 2 = 0
    rw [Complex.mul_conj']
    simp [hα]; norm_num
  exact ⟨α, hα, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub0))⟩

/-- The infimum defining `stabilizerExtent ψ` is attained by a finite stabilizer decomposition. -/
theorem exists_stabilizerExtent_min {n : ℕ} (ψ : PureState n) :
    ∃ (k : ℕ) (c : Fin k → ℂ) (s : Fin k → PureState n),
      IsStabVecDecomp ψ.vec k c s ∧ stabilizerExtent ψ = (∑ i : Fin k, ‖c i‖) ^ 2 := by
  classical
  let Pset : Set (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
    { ρ | ∃ χ : PureState n, IsStabilizerState χ ∧ ρ = pureState χ.vec }
  have hPfin : Pset.Finite := finite_stabilizerProjectors n
  let S : Finset (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := hPfin.toFinset
  let rep : S → PureState n := fun σ => ((hPfin.mem_toFinset).mp σ.2).choose
  have hrep_stab : ∀ σ : S, IsStabilizerState (rep σ) :=
    fun σ => ((hPfin.mem_toFinset).mp σ.2).choose_spec.1
  have hrep_eq : ∀ σ : S, pureState (rep σ).vec = σ.1 :=
    fun σ => ((hPfin.mem_toFinset).mp σ.2).choose_spec.2.symm
  -- Collapse any `IsStabVecDecomp` onto canonical representatives indexed by `S`.
  have hcollapse : ∀ {k : ℕ} {c : Fin k → ℂ} {s : Fin k → PureState n},
      IsStabVecDecomp ψ.vec k c s →
      ∃ d : S → ℂ, (∑ σ : S, d σ • (rep σ).vec = ψ.vec) ∧
        ∑ σ : S, ‖d σ‖ ≤ ∑ i : Fin k, ‖c i‖ := by
    intro k c s h
    let f : Fin k → S := fun i =>
      ⟨pureState (s i).vec, (hPfin.mem_toFinset).mpr ⟨s i, h.1 i, rfl⟩⟩
    have hphase : ∀ i : Fin k, ∃ α : ℂ, ‖α‖ = 1 ∧ (s i).vec = α • (rep (f i)).vec := fun i =>
      exists_unit_phase_of_pureState_eq (hrep_eq (f i)).symm
    let α : Fin k → ℂ := fun i => (hphase i).choose
    have hα_norm : ∀ i, ‖α i‖ = 1 := fun i => (hphase i).choose_spec.1
    have hα_vec : ∀ i, (s i).vec = α i • (rep (f i)).vec := fun i => (hphase i).choose_spec.2
    let d : S → ℂ := fun σ => ∑ i ∈ Finset.univ.filter (fun i => f i = σ), c i * α i
    refine ⟨d, ?_, ?_⟩
    · have hsum : ∑ σ : S, d σ • (rep σ).vec =
          ∑ σ : S, ∑ i ∈ Finset.univ.filter (fun i => f i = σ), c i • (s i).vec := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp only [d, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hfi : f i = σ := (Finset.mem_filter.mp hi).2
        rw [← hfi, hα_vec i, smul_smul]
      rw [hsum, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
      exact h.2.symm
    · calc ∑ σ : S, ‖d σ‖
          ≤ ∑ σ : S, ∑ i ∈ Finset.univ.filter (fun i => f i = σ), ‖c i * α i‖ :=
            Finset.sum_le_sum fun σ _ => norm_sum_le _ _
        _ = ∑ σ : S, ∑ i ∈ Finset.univ.filter (fun i => f i = σ), ‖c i‖ :=
            Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun i _ => by
              rw [norm_mul, hα_norm i, mul_one]
        _ = ∑ i : Fin k, ‖c i‖ :=
            Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  have hlift : ∀ d : S → ℂ, (∑ σ : S, d σ • (rep σ).vec = ψ.vec) →
      ∃ (k : ℕ) (c : Fin k → ℂ) (s : Fin k → PureState n),
        IsStabVecDecomp ψ.vec k c s ∧ ∑ i : Fin k, ‖c i‖ = ∑ σ : S, ‖d σ‖ := by
    intro d hd
    let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
    refine ⟨Fintype.card S, fun i => d (e.symm i), fun i => rep (e.symm i),
      ⟨fun i => hrep_stab _, ?_⟩, ?_⟩
    · rw [← hd]
      exact Fintype.sum_equiv e (fun σ : S => d σ • (rep σ).vec)
        (fun i => d (e.symm i) • (rep (e.symm i)).vec) fun σ => by simp
    · exact (Fintype.sum_equiv e (fun σ => ‖d σ‖) (fun i => ‖d (e.symm i)‖)
        fun σ => by simp).symm
  rcases exists_pureState_vec_stab_decomp ψ with ⟨k₀, c₀, s₀, h₀⟩
  rcases hcollapse h₀ with ⟨d₀, hd₀_eq, _⟩
  let r₀ : ℝ := ∑ σ : S, ‖d₀ σ‖
  let K : Set (S → ℂ) :=
    { d | (∑ σ : S, d σ • (rep σ).vec = ψ.vec) ∧ ∑ σ : S, ‖d σ‖ ≤ r₀ }
  have hK_ne : K.Nonempty := ⟨d₀, hd₀_eq, le_rfl⟩
  have hcont_vec : Continuous (fun d : S → ℂ => ∑ σ : S, d σ • (rep σ).vec) := by
    fun_prop
  have hcont_l1 : Continuous (fun d : S → ℂ => ∑ σ : S, ‖d σ‖) := by
    fun_prop
  have hK_closed : IsClosed K :=
    (isClosed_eq hcont_vec continuous_const).inter (isClosed_le hcont_l1 continuous_const)
  have hK_sub : K ⊆ Metric.closedBall (0 : S → ℂ) r₀ := by
    intro d hd
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    intro σ
    calc ‖d σ‖ ≤ ∑ τ : S, ‖d τ‖ :=
          Finset.single_le_sum (f := fun τ : S => ‖d τ‖) (fun _ _ => norm_nonneg _)
            (Finset.mem_univ σ)
      _ ≤ r₀ := hd.2
  have hK_compact : IsCompact K := (isCompact_closedBall (0 : S → ℂ) r₀).of_isClosed_subset
    hK_closed hK_sub
  rcases hK_compact.exists_isMinOn hK_ne hcont_l1.continuousOn with ⟨dstar, hdstarK, hmin⟩
  rcases hlift dstar hdstarK.1 with ⟨k, c, s, hdecomp, hl1⟩
  refine ⟨k, c, s, hdecomp, le_antisymm (stabilizerExtent_le_of_decomp hdecomp) ?_⟩
  rw [hl1]
  refine le_csInf ⟨(∑ i, ‖c i‖) ^ 2, k, c, s, hdecomp, rfl⟩ ?_
  rintro r ⟨k', c', s', h', rfl⟩
  rcases hcollapse h' with ⟨d', hd'_eq, hd'_le⟩
  have hle_l1 : ∑ σ : S, ‖dstar σ‖ ≤ ∑ i : Fin k', ‖c' i‖ := by
    by_cases hdr : ∑ σ : S, ‖d' σ‖ ≤ r₀
    · exact le_trans (hmin ⟨hd'_eq, hdr⟩) hd'_le
    · linarith [hdstarK.2]
  have hnn : 0 ≤ ∑ σ : S, ‖dstar σ‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  nlinarith

/-- **Faithfulness of stabilizer extent**: `ξ(|ψ⟩) = 1 ↔ |ψ⟩ ∈ Stab_n`. -/
theorem stabilizerExtent_eq_one_iff {n : ℕ} (ψ : PureState n) :
    stabilizerExtent ψ = 1 ↔ IsStabilizerState ψ := by
  constructor
  · intro h1
    rcases exists_stabilizerExtent_min ψ with ⟨k, c, s, hdecomp, hmin⟩
    have hsq1 : (∑ i : Fin k, ‖c i‖) ^ 2 = 1 := by linarith
    have hsum1 : ∑ i : Fin k, ‖c i‖ = 1 := by
      have hnn : 0 ≤ ∑ i : Fin k, ‖c i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      nlinarith
    have hinner1 : (1 : ℝ) ≤ ∑ i : Fin k, ‖c i‖ * ‖@inner ℂ _ _ ψ.vec (s i).vec‖ := by
      have heq : @inner ℂ _ _ ψ.vec ψ.vec = ∑ i : Fin k, c i * @inner ℂ _ _ ψ.vec (s i).vec := by
        have hstep : @inner ℂ _ _ ψ.vec ψ.vec =
            @inner ℂ _ _ ψ.vec (∑ i : Fin k, c i • (s i).vec) := by rw [← hdecomp.2]
        rw [hstep, inner_sum]
        refine Finset.sum_congr rfl fun i _ => inner_smul_right _ _ _
      calc (1 : ℝ) = ‖@inner ℂ _ _ ψ.vec ψ.vec‖ := by
            rw [inner_self_eq_norm_sq_to_K, ψ.norm_eq_one]; norm_num
        _ = ‖∑ i : Fin k, c i * @inner ℂ _ _ ψ.vec (s i).vec‖ := by rw [heq]
        _ ≤ ∑ i : Fin k, ‖c i * @inner ℂ _ _ ψ.vec (s i).vec‖ := norm_sum_le _ _
        _ = ∑ i : Fin k, ‖c i‖ * ‖@inner ℂ _ _ ψ.vec (s i).vec‖ :=
            Finset.sum_congr rfl fun i _ => norm_mul _ _
    have hcs : ∀ i : Fin k, ‖@inner ℂ _ _ ψ.vec (s i).vec‖ ≤ 1 := fun i => by
      calc ‖@inner ℂ _ _ ψ.vec (s i).vec‖ ≤ ‖ψ.vec‖ * ‖(s i).vec‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [ψ.norm_eq_one, (s i).norm_eq_one, mul_one]
    have hdiff0 : ∑ i : Fin k, ‖c i‖ * (1 - ‖@inner ℂ _ _ ψ.vec (s i).vec‖) = 0 := by
      have hnn : 0 ≤ ∑ i : Fin k, ‖c i‖ * (1 - ‖@inner ℂ _ _ ψ.vec (s i).vec‖) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (sub_nonneg.mpr (hcs i))
      have hrew : ∑ i : Fin k, ‖c i‖ * (1 - ‖@inner ℂ _ _ ψ.vec (s i).vec‖) =
          (∑ i : Fin k, ‖c i‖) - ∑ i : Fin k, ‖c i‖ * ‖@inner ℂ _ _ ψ.vec (s i).vec‖ := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      linarith
    obtain ⟨i₀, hi₀pos⟩ : ∃ i₀ : Fin k, 0 < ‖c i₀‖ := by
      by_contra hall; push Not at hall
      have h0 : ∑ i : Fin k, ‖c i‖ ≤ 0 := Finset.sum_nonpos fun i _ => hall i
      linarith
    have hzero_i₀ := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (norm_nonneg _) (sub_nonneg.mpr (hcs i))).mp hdiff0 i₀ (Finset.mem_univ i₀)
    have hnorm_in : ‖@inner ℂ _ _ ψ.vec (s i₀).vec‖ = 1 := by
      have := (mul_eq_zero.mp hzero_i₀).resolve_left (ne_of_gt hi₀pos)
      linarith
    set α : ℂ := @inner ℂ _ _ (s i₀).vec ψ.vec
    have hα : ‖α‖ = 1 := by
      rw [show α = @inner ℂ _ _ (s i₀).vec ψ.vec from rfl,
        ← inner_conj_symm (s i₀).vec ψ.vec, RCLike.norm_conj]
      exact hnorm_in
    have hsub0 : ‖ψ.vec - α • (s i₀).vec‖ ^ 2 = 0 := by
      rw [norm_sub_sq (𝕜 := ℂ), ψ.norm_eq_one, norm_smul, hα, (s i₀).norm_eq_one,
        inner_smul_right, ← inner_conj_symm ψ.vec (s i₀).vec]
      change 1 ^ 2 - 2 * RCLike.re (α * starRingEnd ℂ α) + (1 * 1) ^ 2 = 0
      rw [Complex.mul_conj']
      simp [hα]; norm_num
    have hvec_eq : ψ.vec = α • (s i₀).vec :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub0))
    have hψ_eq : ψ = smulPhase α hα (s i₀) := by
      ext x; rw [smulPhase_vec]; exact congrArg (fun v => v.ofLp x) hvec_eq
    rw [hψ_eq]
    exact isStabilizerState_smulPhase hα (hdecomp.1 i₀)
  · intro hψ
    refine le_antisymm ?_ (one_le_stabilizerExtent ψ)
    have hdecomp : IsStabVecDecomp ψ.vec 1 (fun _ => 1) (fun _ => ψ) :=
      ⟨fun _ => hψ, by simp⟩
    have hle := stabilizerExtent_le_of_decomp hdecomp
    simpa using hle

theorem logStabilizerExtent_eq_zero_iff {n : ℕ} (ψ : PureState n) :
    logStabilizerExtent ψ = 0 ↔ IsStabilizerState ψ := by
  rw [logStabilizerExtent, Real.logb_eq_zero]
  have hpos := stabilizerExtent_pos ψ
  have h1 := one_le_stabilizerExtent ψ
  constructor
  · intro h
    rcases h with h | h | h | h | h | h <;> try norm_num at h
    · linarith
    · exact (stabilizerExtent_eq_one_iff ψ).mp h
    · linarith
  · intro hψ
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((stabilizerExtent_eq_one_iff ψ).mpr hψ)))))

/-! ### Phase, Clifford, cast, tensor, and `|0^k⟩`-ancilla invariance of stabilizer extent -/

theorem stabilizerExtent_eq_of_pureState_eq {n : ℕ} {ψ φ : PureState n}
    (h : pureState ψ.vec = pureState φ.vec) :
    stabilizerExtent ψ = stabilizerExtent φ := by
  have hle : ∀ {χ₁ χ₂ : PureState n}, pureState χ₁.vec = pureState χ₂.vec →
      stabilizerExtent χ₁ ≤ stabilizerExtent χ₂ := by
    intro χ₁ χ₂ heq
    rcases exists_unit_phase_of_pureState_eq heq with ⟨α, hα, hvec⟩
    rcases exists_stabilizerExtent_min χ₂ with ⟨k, c, s, hdecomp, hmin⟩
    rw [hmin]
    have hdecomp' : IsStabVecDecomp χ₁.vec k (fun i => α * c i) s := by
      refine ⟨hdecomp.1, ?_⟩
      rw [hvec, hdecomp.2, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]
    refine le_trans (stabilizerExtent_le_of_decomp hdecomp') (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [norm_mul, hα, one_mul]
  exact le_antisymm (hle h) (hle h.symm)

theorem stabilizerExtent_actGate_clifford {n : ℕ} {C : Gate n} (hC : C ∈ CliffordGroup n)
    (ψ : PureState n) :
    stabilizerExtent (actGate C ψ) = stabilizerExtent ψ := by
  have hle : ∀ {D : Gate n}, D ∈ CliffordGroup n → ∀ χ : PureState n,
      stabilizerExtent (actGate D χ) ≤ stabilizerExtent χ := by
    intro D hD χ
    rcases exists_stabilizerExtent_min χ with ⟨k, c, s, hdecomp, hmin⟩
    rw [hmin]
    refine stabilizerExtent_le_of_decomp (k := k) (c := c) (s := fun i => actGate D (s i))
      ⟨fun i => isStabilizerState_actGate_clifford hD (hdecomp.1 i), ?_⟩
    rw [actGate_vec, hdecomp.2, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, actGate_vec]
  refine le_antisymm (hle hC ψ) ?_
  have hback := hle (inv_mem hC) (actGate C ψ)
  rwa [← actGate_mul, inv_mul_cancel, actGate_one] at hback

theorem stabilizerExtent_castState {n m : ℕ} (h : n = m) (ψ : PureState n) :
    stabilizerExtent (castState h ψ) = stabilizerExtent ψ := by
  subst h
  have heq : castState rfl ψ = ψ := by ext x; exact castState_apply rfl ψ x
  rw [heq]

theorem stabilizerExtent_tensor_le {n m : ℕ} (ψ : PureState n) (φ : PureState m) :
    stabilizerExtent (tensorState ψ φ) ≤ stabilizerExtent ψ * stabilizerExtent φ := by
  rcases exists_stabilizerExtent_min ψ with ⟨k₁, c₁, s₁, h₁, hm₁⟩
  rcases exists_stabilizerExtent_min φ with ⟨k₂, c₂, s₂, h₂, hm₂⟩
  rw [hm₁, hm₂]
  have hdecomp : IsStabVecDecomp (tensorState ψ φ).vec (k₁ * k₂)
      (fun idx => c₁ (finProdFinEquiv.symm idx).1 * c₂ (finProdFinEquiv.symm idx).2)
      (fun idx => tensorState (s₁ (finProdFinEquiv.symm idx).1)
        (s₂ (finProdFinEquiv.symm idx).2)) := by
    refine ⟨fun idx => isStabilizerState_tensorState (h₁.1 _) (h₂.1 _), ?_⟩
    have hsum : (tensorState ψ φ).vec =
        ∑ i : Fin k₁, ∑ j : Fin k₂,
          (c₁ i * c₂ j) • (tensorState (s₁ i) (s₂ j)).vec := by
      ext x
      have h1x := congrArg (fun v : Qubits n => v.ofLp (fstBits x)) h₁.2
      have h2x := congrArg (fun v : Qubits m => v.ofLp (sndBits x)) h₂.2
      have hof1 : (∑ i : Fin k₁, c₁ i • (s₁ i).vec).ofLp (fstBits x) =
          ∑ i : Fin k₁, c₁ i * (s₁ i).vec.ofLp (fstBits x) := by
        change (WithLp.ofLp (∑ i : Fin k₁, c₁ i • (s₁ i).vec)) (fstBits x) = _; simp
      have hof2 : (∑ j : Fin k₂, c₂ j • (s₂ j).vec).ofLp (sndBits x) =
          ∑ j : Fin k₂, c₂ j * (s₂ j).vec.ofLp (sndBits x) := by
        change (WithLp.ofLp (∑ j : Fin k₂, c₂ j • (s₂ j).vec)) (sndBits x) = _; simp
      have hofr : (∑ i : Fin k₁, ∑ j : Fin k₂,
          (c₁ i * c₂ j) • (tensorState (s₁ i) (s₂ j)).vec).ofLp x =
          ∑ i : Fin k₁, ∑ j : Fin k₂, c₁ i * c₂ j * (tensorState (s₁ i) (s₂ j)).vec.ofLp x := by
        change (WithLp.ofLp (∑ i : Fin k₁, ∑ j : Fin k₂,
          (c₁ i * c₂ j) • (tensorState (s₁ i) (s₂ j)).vec)) x = _; simp
      rw [tensorState_vec, tensorVec_apply, h1x, h2x, hof1, hof2, hofr, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [tensorState_vec, tensorVec_apply]
      ring
    rw [hsum, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv finProdFinEquiv
      (fun p : Fin k₁ × Fin k₂ => (c₁ p.1 * c₂ p.2) • (tensorState (s₁ p.1) (s₂ p.2)).vec)
      (fun idx => (c₁ (finProdFinEquiv.symm idx).1 * c₂ (finProdFinEquiv.symm idx).2) •
        (tensorState (s₁ (finProdFinEquiv.symm idx).1) (s₂ (finProdFinEquiv.symm idx).2)).vec)
      fun p => by simp
  refine le_trans (stabilizerExtent_le_of_decomp hdecomp) (le_of_eq ?_)
  rw [← mul_pow]
  congr 1
  rw [Fintype.sum_equiv finProdFinEquiv.symm _
    (fun p : Fin k₁ × Fin k₂ => ‖c₁ p.1 * c₂ p.2‖) (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => norm_mul _ _

/-- `|0^k⟩`-ancilla invariance of stabilizer extent: `ξ(|ψ⟩ ⊗ |0^k⟩) = ξ(|ψ⟩)`. -/
theorem stabilizerExtent_tensor_zero {n k : ℕ} (ψ : PureState n) :
    stabilizerExtent (tensorState ψ (zeroState k)) = stabilizerExtent ψ := by
  refine le_antisymm ?_ ?_
  · calc stabilizerExtent (tensorState ψ (zeroState k))
        ≤ stabilizerExtent ψ * stabilizerExtent (zeroState k) :=
          stabilizerExtent_tensor_le ψ (zeroState k)
      _ = stabilizerExtent ψ := by
          rw [(stabilizerExtent_eq_one_iff _).mpr (isStabilizerState_zeroState k), mul_one]
  · rcases exists_stabilizerExtent_min (tensorState ψ (zeroState k)) with
      ⟨m, c, s, hdecomp, hmin⟩
    rw [hmin]
    classical
    let v : Fin m → Qubits n := fun i =>
      WithLp.toLp 2 fun x => (s i).vec.ofLp (Fin.append x (fun _ : Fin k => false))
    have hv_spec : ∀ i : Fin m,
        ∃ (r : ℝ) (φ : PureState n), 0 ≤ r ∧ r ≤ 1 ∧ IsStabilizerState φ ∧
          v i = (r : ℂ) • φ.vec := by
      intro i
      rcases proj_zero_ancilla_stabilizer k (hdecomp.1 i) with hv0 | ⟨φ, hφ, hveq, hvle⟩
      · refine ⟨0, zeroState n, le_rfl, zero_le_one, isStabilizerState_zeroState n, ?_⟩
        change v i = (0 : ℂ) • (zeroState n).vec
        rw [show v i = 0 from hv0, zero_smul]
      · exact ⟨‖v i‖, φ, norm_nonneg _, hvle, hφ, hveq⟩
    let r : Fin m → ℝ := fun i => (hv_spec i).choose
    let φ : Fin m → PureState n := fun i => (hv_spec i).choose_spec.choose
    have hr_nn : ∀ i, 0 ≤ r i := fun i => (hv_spec i).choose_spec.choose_spec.1
    have hr_le : ∀ i, r i ≤ 1 := fun i => (hv_spec i).choose_spec.choose_spec.2.1
    have hφ_stab : ∀ i, IsStabilizerState (φ i) :=
      fun i => (hv_spec i).choose_spec.choose_spec.2.2.1
    have hv_eq : ∀ i, v i = (r i : ℂ) • (φ i).vec :=
      fun i => (hv_spec i).choose_spec.choose_spec.2.2.2
    have hdecomp_ψ : IsStabVecDecomp ψ.vec m (fun i => c i * (r i : ℂ)) φ := by
      refine ⟨hφ_stab, ?_⟩
      ext x
      have hx := congrArg (fun w : Qubits (n + k) =>
        w.ofLp (Fin.append x (fun _ : Fin k => false))) hdecomp.2
      have hlhs : (tensorState ψ (zeroState k)).vec.ofLp (Fin.append x (fun _ => false)) =
          ψ.vec.ofLp x := by
        simp [tensorState_vec, tensorVec_apply, fstBits_append, sndBits_append,
          zeroState_vec, ket_apply]
      rw [hlhs] at hx
      rw [hx]
      have hof1 : (∑ i : Fin m, c i • (s i).vec).ofLp (Fin.append x (fun _ => false)) =
          ∑ i : Fin m, c i * (v i).ofLp x := by
        change (WithLp.ofLp (∑ i : Fin m, c i • (s i).vec)) (Fin.append x (fun _ => false)) = _
        simp [v]
      have hof2 : (∑ i : Fin m, (c i * (r i : ℂ)) • (φ i).vec).ofLp x =
          ∑ i : Fin m, c i * (r i : ℂ) * (φ i).vec.ofLp x := by
        change (WithLp.ofLp (∑ i : Fin m, (c i * (r i : ℂ)) • (φ i).vec)) x = _
        simp
      rw [hof1, hof2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hv_eq i]; simp [mul_assoc]
    have hl1_le : ∑ i : Fin m, ‖c i * (r i : ℂ)‖ ≤ ∑ i : Fin m, ‖c i‖ :=
      Finset.sum_le_sum fun i _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr_nn i)]
        exact mul_le_of_le_one_right (norm_nonneg _) (hr_le i)
    have hnn : 0 ≤ ∑ i : Fin m, ‖c i * (r i : ℂ)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    exact le_trans (stabilizerExtent_le_of_decomp hdecomp_ψ) (by nlinarith)

/-! ### `MagicMeasure` instance and Proposition `pro:str_amo_stab_extent` (`main.tex:886-926`) -/

/-- The log stabilizer extent `log_2 ξ(|ψ⟩)` packaged as a `MagicMeasure`. -/
noncomputable def logExtentMagicMeasure : MagicMeasure where
  val := logStabilizerExtent
  nonneg := logStabilizerExtent_nonneg
  eq_zero_iff := logStabilizerExtent_eq_zero_iff
  clifford_mono hC ψ := le_of_eq (by
    simp only [logStabilizerExtent, stabilizerExtent_actGate_clifford hC])

/-- **Amortized log stabilizer extent** `ξ_log^A(U)` (Appendix B, `main.tex:886-890`). -/
noncomputable def amortizedLogExtent {n : ℕ} (U : Gate n) : ℝ :=
  ⨆ m : ℕ, ⨆ φ : PureState (n + m),
    (logStabilizerExtent (actGate (tensorGate U (1 : Gate m)) φ) - logStabilizerExtent φ)

/-- **Strict amortized log stabilizer extent** `ξ̃_log^A(U)` (Appendix B, `main.tex:891-894`). -/
noncomputable def strictAmortizedLogExtent {n : ℕ} (U : Gate n) : ℝ :=
  ⨆ m : ℕ, ⨆ φ : {φ : PureState (n + m) // IsStabilizerState φ},
    logStabilizerExtent (actGate (tensorGate U (1 : Gate m)) φ.1)

private theorem actGate_tensorGate_assoc_ext {n k m : ℕ} (U : Gate n)
    (φ : PureState ((n + k) + m)) :
    actGate (tensorGate (tensorGate U (1 : Gate k)) (1 : Gate m)) φ =
      castState (Nat.add_assoc n k m).symm
        (actGate (tensorGate U (1 : Gate (k + m))) (castState (Nat.add_assoc n k m) φ)) := by
  ext x
  simp only [actGate_vec, unitaryEquiv_apply, castState_apply, mulVec, dotProduct]
  let e : (Fin ((n + k) + m) → Bool) ≃ (Fin (n + (k + m)) → Bool) :=
    Equiv.arrowCongr (finCongr (Nat.add_assoc n k m)) (Equiv.refl Bool)
  refine Fintype.sum_equiv e _ _ fun w => ?_
  have hw : φ.vec.ofLp w = φ.vec.ofLp (e w ∘ Fin.cast (Nat.add_assoc n k m)) :=
    congrArg φ.vec.ofLp (funext fun i => by
      change w i = w (Fin.cast (Nat.add_assoc n k m).symm (Fin.cast (Nat.add_assoc n k m) i))
      congr 1)
  rw [hw]; congr 1
  simp only [tensorGate_coe, tensorMat_apply, OneMemClass.coe_one, Matrix.one_apply]
  have hf1 : fstBits (x ∘ Fin.cast (Nat.add_assoc n k m).symm) = fstBits (fstBits x) :=
    funext fun _ => rfl
  have hf2 : fstBits (e w) = fstBits (fstBits w) :=
    funext fun i => by
      change w (Fin.cast (Nat.add_assoc n k m).symm (Fin.castAdd (k + m) i)) =
        w (Fin.castAdd m (Fin.castAdd k i))
      congr 1
  have hsnd : (sndBits (x ∘ Fin.cast (Nat.add_assoc n k m).symm) = sndBits (e w)) ↔
      (sndBits (fstBits x) = sndBits (fstBits w) ∧ sndBits x = sndBits w) := by
    constructor
    · intro h
      refine ⟨funext fun i => ?_, funext fun i => ?_⟩
      · have hi := congrFun h (Fin.castAdd m i)
        simp only [sndBits_apply, fstBits_apply, Function.comp_apply, e, Equiv.arrowCongr_apply,
          Equiv.refl_apply, finCongr_symm, finCongr_apply] at hi ⊢
        convert hi using 2 <;> exact Fin.ext (by simp)
      · have hi := congrFun h (Fin.natAdd k i)
        simp only [sndBits_apply, Function.comp_apply, e, Equiv.arrowCongr_apply,
          Equiv.refl_apply, finCongr_symm, finCongr_apply] at hi ⊢
        convert hi using 2 <;> exact Fin.ext (by simp; omega)
    · rintro ⟨h1, h2⟩
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · have hj := congrFun h1 j
        simp only [sndBits_apply, fstBits_apply, Function.comp_apply, e, Equiv.arrowCongr_apply,
          Equiv.refl_apply, finCongr_symm, finCongr_apply] at hj ⊢
        convert hj using 2 <;> exact Fin.ext (by simp)
      · have hj := congrFun h2 j
        simp only [sndBits_apply, Function.comp_apply, e, Equiv.arrowCongr_apply,
          Equiv.refl_apply, finCongr_symm, finCongr_apply] at hj ⊢
        convert hj using 2 <;> exact Fin.ext (by simp; omega)
  rw [hf1, hf2, if_congr hsnd rfl rfl]
  split_ifs <;> simp_all

/-- For any `m : ℕ` and any `(n + m)`-qubit stabilizer state `|φ⟩`, there is a `2n`-qubit
stabilizer state `|ψ⟩` with the same output stabilizer extent under `U ⊗ I` (`main.tex:897`). -/
theorem exists_stabilizer_2n_eq_stabilizerExtent {n m : ℕ} (U : Gate n)
    {φ : PureState (n + m)} (hφ : IsStabilizerState φ) :
    ∃ ψ : PureState (n + n), IsStabilizerState ψ ∧
      stabilizerExtent (actGate (tensorGate U (1 : Gate m)) φ) =
        stabilizerExtent (actGate (tensorGate U (1 : Gate n)) ψ) := by
  have hcast_act : ∀ {a b : ℕ} (h : a = b) (G : Gate a) (χ : PureState a),
      actGate (castGate h G) (castState h χ) = castState h (actGate G χ) := by
    intro a b h G χ; subst h
    have hG : castGate rfl G = G := by
      apply Subtype.ext; ext y x; rw [castGate_coe, castMat_apply]; rfl
    have hχ : ∀ χ₀ : PureState a, castState rfl χ₀ = χ₀ := fun χ₀ => by
      ext x; exact castState_apply rfl χ₀ x
    rw [hG, hχ, hχ]
  rcases le_total n m with hnm | hmn
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rcases bipartite_stabilizer_factor n t φ hφ with ⟨V, hV, ψ, hψ, hfac⟩
    refine ⟨ψ, hψ, ?_⟩
    have hcomm : tensorGate (1 : Gate n) V * tensorGate U (1 : Gate (n + t)) =
        tensorGate U (1 : Gate (n + t)) * tensorGate (1 : Gate n) V := by
      rw [tensorGate_mul, tensorGate_mul, one_mul, mul_one, mul_one, one_mul]
    have hstep1 : stabilizerExtent (actGate (tensorGate U (1 : Gate (n + t))) φ) =
        stabilizerExtent (actGate (tensorGate U (1 : Gate (n + t)))
          (castState (Nat.add_assoc n n t) (tensorState ψ (zeroState t)))) := by
      rw [← stabilizerExtent_actGate_clifford
        (tensorGate_mem_cliffordGroup (one_mem _) hV), ← actGate_mul, hcomm, actGate_mul, hfac]
    rw [hstep1]
    have hstep2 := actGate_tensorGate_assoc_ext (n := n) (k := n) (m := t) U
      (tensorState ψ (zeroState t))
    rw [actGate_tensor, actGate_one] at hstep2
    have hinv : actGate (tensorGate U (1 : Gate (n + t)))
        (castState (Nat.add_assoc n n t) (tensorState ψ (zeroState t))) =
        castState (Nat.add_assoc n n t)
          (tensorState (actGate (tensorGate U (1 : Gate n)) ψ) (zeroState t)) := by
      ext x
      have hx := congrArg (fun χ : PureState ((n + n) + t) =>
        χ.vec.ofLp (x ∘ Fin.cast (Nat.add_assoc n n t))) hstep2
      simp only [castState_apply] at hx ⊢
      convert hx.symm using 2
      funext i; simp only [Function.comp_apply]; congr 1
    rw [hinv, stabilizerExtent_castState, stabilizerExtent_tensor_zero]
  · obtain ⟨t, hn⟩ := Nat.exists_eq_add_of_le hmn
    have hdim : (n + m) + t = n + n := by omega
    let ψ : PureState (n + n) := castState hdim (tensorState φ (zeroState t))
    have hψ : IsStabilizerState ψ :=
      isStabilizerState_castState_ext hdim
        (isStabilizerState_tensorState hφ (isStabilizerState_zeroState t))
    refine ⟨ψ, hψ, ?_⟩
    have h1 := actGate_tensorGate_assoc_ext (n := n) (k := m) (m := t) U
      (tensorState φ (zeroState t))
    rw [actGate_tensor, actGate_one] at h1
    have hUeq : tensorGate U (1 : Gate n) =
        castGate (congrArg (n + ·) hn.symm) (tensorGate U (1 : Gate (m + t))) := by
      apply Subtype.ext; ext y x
      simp only [tensorGate_coe, castGate_coe, castMat_apply, tensorMat_apply, OneMemClass.coe_one,
        Matrix.one_apply]
      have hf : ∀ u : Fin (n + n) → Bool,
          fstBits (u ∘ Fin.cast (congrArg (n + ·) hn.symm)) = fstBits u :=
        fun _ => funext fun _ => rfl
      have hs : (sndBits (y ∘ Fin.cast (congrArg (n + ·) hn.symm)) =
          sndBits (x ∘ Fin.cast (congrArg (n + ·) hn.symm))) ↔ sndBits y = sndBits x := by
        constructor
        · intro h; funext i
          have hi := congrFun h (Fin.cast hn i)
          simp only [sndBits_apply, Function.comp_apply] at hi ⊢
          convert hi using 2 <;> exact Fin.ext (by simp; omega)
        · intro h; funext i
          have hi := congrFun h (Fin.cast hn.symm i)
          simp only [sndBits_apply, Function.comp_apply] at hi ⊢
          convert hi using 2 <;> exact Fin.ext (by simp; omega)
      rw [hf y, hf x, if_congr hs rfl rfl]
    have hψ' : ψ = castState (congrArg (n + ·) hn.symm)
        (castState (Nat.add_assoc n m t) (tensorState φ (zeroState t))) := by
      ext x; simp only [ψ, castState_apply]
      exact congrArg (tensorState φ (zeroState t)).vec.ofLp (funext fun i => by
        simp only [Function.comp_apply]; congr 1)
    have hact : actGate (tensorGate U (1 : Gate n)) ψ =
        castState hdim (tensorState (actGate (tensorGate U (1 : Gate m)) φ) (zeroState t)) := by
      rw [hUeq, hψ', hcast_act]
      ext x
      have hx := congrArg (fun χ : PureState ((n + m) + t) =>
        χ.vec.ofLp (x ∘ Fin.cast hdim)) h1
      simp only [castState_apply] at hx ⊢
      convert hx.symm using 2
      funext i; simp only [Function.comp_apply]; congr 1
    rw [hact, stabilizerExtent_castState, stabilizerExtent_tensor_zero]

/-- For any `n`-qubit unitary `U`, the maximum of `ξ((U ⊗ I_m) |φ⟩)` over all stabilizer states
`|φ⟩ ∈ Stab_{n+m}` and all `m` is attained at a `2n`-qubit pure stabilizer state `|φ*⟩ ∈ Stab_{2n}`.
-/
theorem exists_max_stabilizerExtent_stabilizer {n : ℕ} (U : Gate n) :
    ∃ φ : PureState (n + n), IsStabilizerState φ ∧
      ∀ (m : ℕ) (ψ : PureState (n + m)), IsStabilizerState ψ →
        stabilizerExtent (actGate (tensorGate U (1 : Gate m)) ψ) ≤
          stabilizerExtent (actGate (tensorGate U (1 : Gate n)) φ) := by
  classical
  let Pset := { ρ : Matrix (Fin (n + n) → Bool) (Fin (n + n) → Bool) ℂ |
    ∃ χ : PureState (n + n), IsStabilizerState χ ∧ ρ = pureState χ.vec }
  have hPfin : Pset.Finite := finite_stabilizerProjectors (n + n)
  let vals : Set ℝ := Set.range fun φ : {φ : PureState (n + n) // IsStabilizerState φ} =>
    stabilizerExtent (actGate (tensorGate U (1 : Gate n)) φ.1)
  let g : Pset → ℝ := fun ρ =>
    stabilizerExtent (actGate (tensorGate U (1 : Gate n)) ρ.2.choose)
  have hsub : vals ⊆ Set.range g := by
    rintro y ⟨⟨φ, hφ⟩, rfl⟩
    let ρ : Pset := ⟨pureState φ.vec, ⟨φ, hφ, rfl⟩⟩
    refine ⟨ρ, ?_⟩
    apply stabilizerExtent_eq_of_pureState_eq
    rw [pureState_actGate, pureState_actGate, ← ρ.2.choose_spec.2]
  have : Finite Pset := hPfin.to_subtype
  have hfin : vals.Finite := (Set.finite_range g).subset hsub
  have hne : hfin.toFinset.Nonempty := by
    rw [Set.Finite.toFinset_nonempty]
    exact ⟨_, ⟨⟨zeroState (n + n), isStabilizerState_zeroState _⟩, rfl⟩⟩
  rcases Finset.exists_max_image hfin.toFinset id hne with ⟨y, hy, hmax⟩
  rw [Set.Finite.mem_toFinset] at hy
  rcases hy with ⟨⟨φ, hφ⟩, rfl⟩
  refine ⟨φ, hφ, fun m ψ hψ => ?_⟩
  rcases exists_stabilizer_2n_eq_stabilizerExtent U hψ with ⟨ψ', hψ', heq⟩
  rw [heq]
  exact hmax _ ((Set.Finite.mem_toFinset hfin).mpr ⟨⟨ψ', hψ'⟩, rfl⟩)

/-- Multiplicative stabilizer-extent bound for unitary channels (`main.tex:905-918`):
`ξ((U ⊗ I_{2^m}) |ψ⟩) ≤ ξ(|ψ⟩) * max_{|φ⟩ ∈ Stab_{2n}} ξ((U ⊗ I_{2^n}) |φ⟩)`. -/
theorem stabilizerExtent_actGate_tensor_one_le {n m : ℕ} (U : Gate n) (ψ : PureState (n + m))
    {φstar : PureState (n + n)}
    (hmax : ∀ (m' : ℕ) (χ : PureState (n + m')), IsStabilizerState χ →
      stabilizerExtent (actGate (tensorGate U (1 : Gate m')) χ) ≤
        stabilizerExtent (actGate (tensorGate U (1 : Gate n)) φstar)) :
    stabilizerExtent (actGate (tensorGate U (1 : Gate m)) ψ) ≤
      stabilizerExtent ψ * stabilizerExtent (actGate (tensorGate U (1 : Gate n)) φstar) := by
  classical
  rcases exists_stabilizerExtent_min ψ with ⟨k, c, s, hdecomp, hmin⟩
  let G : Gate (n + m) := tensorGate U (1 : Gate m)
  have hsub : ∀ j : Fin k, ∃ (k' : ℕ) (β : Fin k' → ℂ) (t : Fin k' → PureState (n + m)),
      IsStabVecDecomp (actGate G (s j)).vec k' β t ∧
        ∑ i : Fin k', ‖β i‖ = Real.sqrt (stabilizerExtent (actGate G (s j))) := fun j => by
    rcases exists_stabilizerExtent_min (actGate G (s j)) with ⟨k', β, t, hd, hm⟩
    refine ⟨k', β, t, hd, ?_⟩
    rw [hm, Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  have hcomb : ∀ u : Finset (Fin k),
      ∃ (k' : ℕ) (d : Fin k' → ℂ) (w : Fin k' → PureState (n + m)),
        IsStabVecDecomp (∑ j ∈ u, c j • (actGate G (s j)).vec) k' d w ∧
          ∑ i : Fin k', ‖d i‖ ≤
            ∑ j ∈ u, ‖c j‖ * Real.sqrt (stabilizerExtent (actGate G (s j))) := by
    intro u
    induction u using Finset.induction with
    | empty =>
      refine ⟨0, Fin.elim0, Fin.elim0, ⟨fun i => i.elim0, by simp⟩, by simp⟩
    | insert a u ha ih =>
      rcases hsub a with ⟨k₁, β₁, t₁, hd₁, hβ₁⟩
      rcases ih with ⟨k₂, d₂, w₂, hd₂, hd₂_le⟩
      refine ⟨k₁ + k₂, Fin.append (fun i => c a * β₁ i) d₂, Fin.append t₁ w₂, ?_, ?_⟩
      · refine ⟨fun i => Fin.addCases (fun i₁ => by simpa using hd₁.1 i₁)
          (fun i₂ => by simpa using hd₂.1 i₂) i, ?_⟩
        rw [Finset.sum_insert ha, hd₁.2, hd₂.2, Finset.smul_sum, Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => by simp [smul_smul]
        · refine Finset.sum_congr rfl fun i _ => by simp
      · rw [Fin.sum_univ_add, Finset.sum_insert ha]
        have h1 : (∑ i : Fin k₁, ‖Fin.append (fun i => c a * β₁ i) d₂ (Fin.castAdd k₂ i)‖) =
            ‖c a‖ * Real.sqrt (stabilizerExtent (actGate G (s a))) := by
          simp only [Fin.append_left, norm_mul, ← Finset.mul_sum, hβ₁]
        have h2 : (∑ i : Fin k₂, ‖Fin.append (fun i => c a * β₁ i) d₂ (Fin.natAdd k₁ i)‖) =
            ∑ i : Fin k₂, ‖d₂ i‖ := by
          simp only [Fin.append_right]
        rw [h1, h2]; linarith
  rcases hcomb Finset.univ with ⟨k', d, w, hdecomp', hnorm'⟩
  have hGψ : (actGate G ψ).vec = ∑ j : Fin k, c j • (actGate G (s j)).vec := by
    rw [actGate_vec, hdecomp.2, map_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_smul, actGate_vec]
  rw [← hGψ] at hdecomp'
  set M := stabilizerExtent (actGate (tensorGate U (1 : Gate n)) φstar)
  have hMnn : 0 ≤ M := le_of_lt (stabilizerExtent_pos _)
  have hsqrt_le : ∑ i : Fin k', ‖d i‖ ≤ (∑ j : Fin k, ‖c j‖) * Real.sqrt M := by
    calc ∑ i : Fin k', ‖d i‖
        ≤ ∑ j : Fin k, ‖c j‖ * Real.sqrt (stabilizerExtent (actGate G (s j))) := hnorm'
      _ ≤ ∑ j : Fin k, ‖c j‖ * Real.sqrt M :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hmax m (s j) (hdecomp.1 j)))
              (norm_nonneg _)
      _ = (∑ j : Fin k, ‖c j‖) * Real.sqrt M := by rw [← Finset.sum_mul]
  have hd_nn : 0 ≤ ∑ i : Fin k', ‖d i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsq_le : (∑ i : Fin k', ‖d i‖) ^ 2 ≤ ((∑ j : Fin k, ‖c j‖) * Real.sqrt M) ^ 2 := by
    nlinarith
  rw [mul_pow, Real.sq_sqrt hMnn, ← hmin] at hsq_le
  exact le_trans (stabilizerExtent_le_of_decomp hdecomp') hsq_le

/-- Strict amortized log stabilizer extent reduces to maximizing over `2n`-qubit pure stabilizer
states and is attained at some `|φ*⟩ ∈ Stab_{2n}` (`main.tex:897`). -/
theorem strictAmortizedLogExtent_attained {n : ℕ} (U : Gate n) :
    ∃ φ : PureState (n + n), IsStabilizerState φ ∧
      strictAmortizedLogExtent U =
        logStabilizerExtent (actGate (tensorGate U (1 : Gate n)) φ) ∧
      ∀ (m : ℕ) (ψ : PureState (n + m)), IsStabilizerState ψ →
        logStabilizerExtent (actGate (tensorGate U (1 : Gate m)) ψ) ≤
          logStabilizerExtent (actGate (tensorGate U (1 : Gate n)) φ) := by
  rcases exists_max_stabilizerExtent_stabilizer U with ⟨φ, hφ, hmax⟩
  have hlog_le : ∀ (m : ℕ) (ψ : PureState (n + m)), IsStabilizerState ψ →
      logStabilizerExtent (actGate (tensorGate U (1 : Gate m)) ψ) ≤
        logStabilizerExtent (actGate (tensorGate U (1 : Gate n)) φ) := fun m ψ hψ =>
    Real.logb_le_logb_of_le (by norm_num) (stabilizerExtent_pos _) (hmax m ψ hψ)
  refine ⟨φ, hφ, le_antisymm ?_ ?_, hlog_le⟩
  · refine ciSup_le fun m => ciSup_le fun ψ => hlog_le m ψ.1 ψ.2
  · have hbdd_n : BddAbove (Set.range fun ψ : {ψ : PureState (n + n) // IsStabilizerState ψ} =>
        logStabilizerExtent (actGate (tensorGate U (1 : Gate n)) ψ.1)) :=
      ⟨_, by rintro _ ⟨ψ, rfl⟩; exact hlog_le n ψ.1 ψ.2⟩
    have hbdd_out : BddAbove (Set.range fun m : ℕ =>
        ⨆ ψ : {ψ : PureState (n + m) // IsStabilizerState ψ},
          logStabilizerExtent (actGate (tensorGate U (1 : Gate m)) ψ.1)) :=
      ⟨_, by rintro _ ⟨m, rfl⟩; exact ciSup_le fun ψ => hlog_le m ψ.1 ψ.2⟩
    exact le_trans (le_ciSup hbdd_n ⟨φ, hφ⟩) (le_ciSup hbdd_out n)

theorem strictAmortizedLogExtent_eq_iSup_2n {n : ℕ} (U : Gate n) :
    strictAmortizedLogExtent U =
      ⨆ φ : {φ : PureState (n + n) // IsStabilizerState φ},
        logStabilizerExtent (actGate (tensorGate U (1 : Gate n)) φ.1) := by
  rcases strictAmortizedLogExtent_attained U with ⟨φ, hφ, heq, hmax⟩
  rw [heq]
  have hbdd : BddAbove (Set.range fun ψ : {ψ : PureState (n + n) // IsStabilizerState ψ} =>
      logStabilizerExtent (actGate (tensorGate U (1 : Gate n)) ψ.1)) :=
    ⟨_, by rintro _ ⟨ψ, rfl⟩; exact hmax n ψ.1 ψ.2⟩
  exact le_antisymm (le_ciSup hbdd ⟨φ, hφ⟩) (ciSup_le fun ψ => hmax n ψ.1 ψ.2)

/-- **Proposition `pro:str_amo_stab_extent`** (`main.tex:900-926`): for every `n`-qubit unitary
`U`, the amortized log stabilizer extent equals the strict amortized log stabilizer extent:
`ξ_log^A(U) = ξ̃_log^A(U)`. -/
theorem pro_str_amo_stab_extent {n : ℕ} (U : Gate n) :
    amortizedLogExtent U = strictAmortizedLogExtent U := by
  rcases exists_max_stabilizerExtent_stabilizer U with ⟨φstar, hφstar, hmax⟩
  have hdiff_le : ∀ (m : ℕ) (ψ : PureState (n + m)),
      logStabilizerExtent (actGate (tensorGate U (1 : Gate m)) ψ) - logStabilizerExtent ψ ≤
        logStabilizerExtent (actGate (tensorGate U (1 : Gate n)) φstar) := by
    intro m ψ
    have hmul := stabilizerExtent_actGate_tensor_one_le U ψ hmax
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (stabilizerExtent_pos _) hmul
    rw [Real.logb_mul (ne_of_gt (stabilizerExtent_pos ψ))
      (ne_of_gt (stabilizerExtent_pos _))] at hlog
    simp only [logStabilizerExtent] at hlog ⊢
    linarith
  have hbdd_m : ∀ m : ℕ, BddAbove (Set.range fun ψ : PureState (n + m) =>
      logStabilizerExtent (actGate (tensorGate U (1 : Gate m)) ψ) - logStabilizerExtent ψ) :=
    fun m => ⟨_, by rintro _ ⟨ψ, rfl⟩; exact hdiff_le m ψ⟩
  have hbdd_out : BddAbove (Set.range fun m : ℕ => ⨆ ψ : PureState (n + m),
      logStabilizerExtent (actGate (tensorGate U (1 : Gate m)) ψ) - logStabilizerExtent ψ) :=
    ⟨_, by rintro _ ⟨m, rfl⟩; exact ciSup_le fun ψ => hdiff_le m ψ⟩
  have hstrict_ge : logStabilizerExtent (actGate (tensorGate U (1 : Gate n)) φstar) ≤
      strictAmortizedLogExtent U := by
    have hbdd_sn : BddAbove (Set.range fun ψ : {ψ : PureState (n + n) // IsStabilizerState ψ} =>
        logStabilizerExtent (actGate (tensorGate U (1 : Gate n)) ψ.1)) :=
      ⟨_, by
        rintro _ ⟨ψ, rfl⟩
        exact Real.logb_le_logb_of_le (by norm_num) (stabilizerExtent_pos _) (hmax n ψ.1 ψ.2)⟩
    have hbdd_sout : BddAbove (Set.range fun m : ℕ =>
        ⨆ ψ : {ψ : PureState (n + m) // IsStabilizerState ψ},
          logStabilizerExtent (actGate (tensorGate U (1 : Gate m)) ψ.1)) :=
      ⟨_, by
        rintro _ ⟨m, rfl⟩
        exact ciSup_le fun ψ =>
          Real.logb_le_logb_of_le (by norm_num) (stabilizerExtent_pos _) (hmax m ψ.1 ψ.2)⟩
    exact le_trans (le_ciSup hbdd_sn ⟨φstar, hφstar⟩) (le_ciSup hbdd_sout n)
  refine le_antisymm ?_ ?_
  · exact le_trans (ciSup_le fun m => ciSup_le fun ψ => hdiff_le m ψ) hstrict_ge
  · refine ciSup_le fun m => ciSup_le fun φ => ?_
    have h0 : logStabilizerExtent φ.1 = 0 := (logStabilizerExtent_eq_zero_iff φ.1).mpr φ.2
    rw [← sub_zero (logStabilizerExtent _), ← h0]
    exact le_trans (le_ciSup (hbdd_m m) φ.1) (le_ciSup hbdd_out m)

/-- Real-valued `amortizedLogExtent U` agrees with `amortizedMagic logExtentMagicMeasure U` in
`ℝ≥0∞`. -/
theorem ofReal_amortizedLogExtent_eq_amortizedMagic {n : ℕ} (U : Gate n) :
    ENNReal.ofReal (amortizedLogExtent U) = amortizedMagic logExtentMagicMeasure U := by
  rcases exists_max_stabilizerExtent_stabilizer U with ⟨φstar, _, hmax⟩
  have hdiff_le : ∀ (m : ℕ) (ψ : PureState (n + m)),
      logStabilizerExtent (actGate (tensorGate U (1 : Gate m)) ψ) - logStabilizerExtent ψ ≤
        logStabilizerExtent (actGate (tensorGate U (1 : Gate n)) φstar) := by
    intro m ψ
    have hmul := stabilizerExtent_actGate_tensor_one_le U ψ hmax
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (stabilizerExtent_pos _) hmul
    rw [Real.logb_mul (ne_of_gt (stabilizerExtent_pos ψ))
      (ne_of_gt (stabilizerExtent_pos _))] at hlog
    simp only [logStabilizerExtent] at hlog ⊢
    linarith
  have hbdd_m : ∀ m : ℕ, BddAbove (Set.range fun ψ : PureState (n + m) =>
      logStabilizerExtent (actGate (tensorGate U (1 : Gate m)) ψ) - logStabilizerExtent ψ) :=
    fun m => ⟨_, by rintro _ ⟨ψ, rfl⟩; exact hdiff_le m ψ⟩
  have hbdd_out : BddAbove (Set.range fun m : ℕ => ⨆ ψ : PureState (n + m),
      logStabilizerExtent (actGate (tensorGate U (1 : Gate m)) ψ) - logStabilizerExtent ψ) :=
    ⟨_, by rintro _ ⟨m, rfl⟩; exact ciSup_le fun ψ => hdiff_le m ψ⟩
  have htop : amortizedMagic logExtentMagicMeasure U ≠ ⊤ := by
    let B : ℝ := logStabilizerExtent (actGate (tensorGate U (1 : Gate n)) φstar)
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B)) ?_
    rw [amortizedMagic_eq_iSup]
    exact iSup_le fun m' => iSup_le fun ψ' => ENNReal.ofReal_le_ofReal (hdiff_le m' ψ')
  refine le_antisymm ?_ ?_
  · rw [amortizedLogExtent, ENNReal.ofReal_le_iff_le_toReal htop]
    refine ciSup_le fun m => ciSup_le fun ψ => ?_
    have h1 : ENNReal.ofReal (logStabilizerExtent (actGate (tensorGate U (1 : Gate m)) ψ) -
        logStabilizerExtent ψ) ≤ amortizedMagic logExtentMagicMeasure U := by
      rw [amortizedMagic_eq_iSup]
      exact le_iSup_of_le m (le_iSup_of_le ψ le_rfl)
    exact (ENNReal.ofReal_le_iff_le_toReal htop).mp h1
  · rw [amortizedMagic_eq_iSup]
    refine iSup_le fun m => iSup_le fun ψ => ?_
    exact ENNReal.ofReal_le_ofReal (le_trans (le_ciSup (hbdd_m m) ψ) (le_ciSup hbdd_out m))

end Papers.arxiv_2409_06659
