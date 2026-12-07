module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Suruga, "Direct sum theorems beyond
   query complexity", arXiv:2408.15570v1, https://arxiv.org/abs/2408.15570, DOI:
   https://doi.org/10.1109/ISIT63088.2025.11195428. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import PaperLib.Optimization.Minimax.KyFan
public import Papers.arxiv_2408_15570.ClassicalProblems
public import Papers.arxiv_2408_15570.QuantumSim
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Quantum Oracle Problems, Minimax Duality, Additivity, Continuity, and Optimal Algorithms

Sections 2.2, 4, 5 (positive error `ε > 0`), 6, and Appendix B (`Preliminaries.tex:90–126`,
`Proof_additivity.tex:102–141`, `Proof_continuity.tex:176–215`, `Proof_algorithms.tex:95–126`,
`Appendix.tex:36–88`) of Daiki Suruga, *Direct sum theorems beyond query complexity*
(`arXiv:2408.15570v1`):

## Main definitions & results

* `QDistProblem`, `QRandProblem`: quantum distributional (`P_{QD}`) and randomized (`P_{QR}`)
  oracle problems with hybrid quantum-classical target sets `F_θ ⊆ DensityState HOut × ℝ^d` and
  complexity measures `QD`, `QD̄`, `QR`, `QR̄`, `QR̄_D` on `[P_{QC}, ε]`, `[P_{QC}, ε]^n`, and
  `[P_{QC}^n, ε]`, plus classical embeddings `QDistProblem.ofClassical`,
  `QRandProblem.ofClassical`.
* `lem_qFinite_minimax`, `lem_qInf_minimax`, `prop_qMinimax`, `qRandExp_eq_qRandExpDual`: Appendix
  B minimax duality (`QR̄([P_{QR}, ε]) = QR̄_D([P_{QR}, ε])`).
* `lem_nleq_qd`, `lem_leqn_qd`, `prop_equal_qd`, `lem_nleq_qr`, `lem_leqn_qr`, `prop_equal_qr`:
  Section 4 exact additivity `QD̄([P_{QD}, ε]^n) = n · QD̄([P_{QD}, ε])` and
  `QR̄([P_{QR}, ε]^n) = n · QR̄([P_{QR}, ε])`.
* `convexOn_qDistExp`, `lem_conti_qd`, `convexOn_qRandExp`, `lem_conti_qr`: Section 5 convexity and
  continuity on `(0, ∞)`.
* `lem_algo_qd`, `lem_algo_qd_zero`, `lem_algo_qr`, `lem_algo_qr_zero`: Section 6 diagonal
  Chebyshev asymptotically optimal worst-case quantum algorithms.
-/

public section

namespace Papers.arxiv_2408_15570

open Finset Filter MeasureTheory PaperLib Set Topology
open scoped ENNReal NNReal

universe u v v' z

/-! ### Section 2.2: Quantum Distributional (`P_{QD}`) and Randomized (`P_{QR}`) Problems -/

/-- A quantum distributional oracle problem `P_{QD} = (F_Θ, E_Θ, μ)` (`Preliminaries.tex:90–105`,
`Technical.tex:3–6`): a compact metric parameter space `Θ`, hybrid quantum-classical target sets
`F_θ ⊆ DensityState HOut × ℝ^d` (`d ≥ 1`), a quantum CPTP oracle family `E_Θ`, and an input Borel
probability distribution `μ ∈ P(Θ)` satisfying `[P_{QD}, ε] ≠ ∅` for every `ε > 0`. -/
structure QDistProblem (Θ : Type u) (QIn : Type v) (QOut : Type v') (HOut : Type z) (d : ℕ)
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype QIn] [DecidableEq QIn] [Fintype QOut]
    [Fintype HOut] [DecidableEq HOut] [Nonempty HOut] [NeZero d] where
  /-- Hybrid quantum-classical target subset family `F_Θ : θ ↦ F_θ ⊆ DensityState HOut × ℝ^d`. -/
  target : Θ → Set (DensityState HOut × EuclideanSpace ℝ (Fin d))
  /-- Borel measurability of the target graph. -/
  measurableSet_target :
    MeasurableSet {q : Θ × (DensityState HOut × EuclideanSpace ℝ (Fin d)) | q.2 ∈ target q.1}
  /-- Quantum CPTP oracle family `E_Θ`. -/
  oracle : QuantumOracle Θ QIn QOut
  /-- Input parameter distribution `μ ∈ P(Θ)`. -/
  dist : ProbabilityMeasure Θ
  /-- Standing assumption (`Technical.tex:4`): `[P_{QD}, ε] ≠ ∅` for every `ε > 0`. -/
  feasible_pos : ∀ ε : ℝ, 0 < ε →
    ∃ π : QOracleAlg Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)),
      π.distErrorProb (fun _ ↦ oracle) target dist ≤ ε

/-- A quantum randomized oracle problem `P_{QR} = (F_Θ, E_Θ)` (`Preliminaries.tex:107–126`,
`Technical.tex:3–6`) on a nonempty compact metric parameter space `Θ` with hybrid target sets
`F_θ ⊆ DensityState HOut × ℝ^d` (`d ≥ 1`) and `[P_{QR}, ε] ≠ ∅` for every `ε > 0`. -/
structure QRandProblem (Θ : Type u) (QIn : Type v) (QOut : Type v') (HOut : Type z) (d : ℕ)
    [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype QIn] [DecidableEq QIn] [Fintype QOut]
    [Fintype HOut] [DecidableEq HOut] [Nonempty HOut] [NeZero d] where
  /-- Hybrid quantum-classical target subset family `F_Θ : θ ↦ F_θ ⊆ DensityState HOut × ℝ^d`. -/
  target : Θ → Set (DensityState HOut × EuclideanSpace ℝ (Fin d))
  /-- Borel measurability of the target graph. -/
  measurableSet_target :
    MeasurableSet {q : Θ × (DensityState HOut × EuclideanSpace ℝ (Fin d)) | q.2 ∈ target q.1}
  /-- Quantum CPTP oracle family `E_Θ`. -/
  oracle : QuantumOracle Θ QIn QOut
  /-- Standing assumption (`Technical.tex:4`): `[P_{QR}, ε] ≠ ∅` for every `ε > 0`. -/
  feasible_pos : ∀ ε : ℝ, 0 < ε →
    ∃ π : QOracleAlg Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)),
      ∀ θ : Θ, π.errorProbAt (fun _ ↦ oracle) target θ ≤ ε

namespace QDistProblem

variable {Θ : Type u} {QIn : Type v} {QOut : Type v'} {HOut : Type z} {d : ℕ}
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [Fintype QIn] [DecidableEq QIn] [Fintype QOut]
  [Fintype HOut] [DecidableEq HOut] [Nonempty HOut] [NeZero d]

/-- `[P_{QD}, ε]`: quantum algorithms solving `P_{QD}` with distributional Born-rule error `≤ ε`
(`Preliminaries.tex:92`). -/
@[expose] def feasible (P : QDistProblem Θ QIn QOut HOut d) (ε : ℝ) :
    Set (QOracleAlg Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d))) :=
  {π | π.distErrorProb (fun _ ↦ P.oracle) P.target P.dist ≤ ε}

/-- `[P_{QD}, ε]^n`: `n`-oracle quantum algorithms solving `P_{QD}^n` under `μ^n` with
coordinate-wise marginal error `≤ ε` (`Preliminaries.tex:93–94`). -/
@[expose] def feasibleCoord (P : QDistProblem Θ QIn QOut HOut d) (n : ℕ) (ε : ℝ) :
    Set (QOracleAlgN Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)) n) :=
  {π | ∀ i : Fin n,
    π.distErrorProb (fun j ↦ P.oracle.onCoord j) (qCoordTarget P.target i)
      (iidProb n P.dist) ≤ ε}

/-- `[P_{QD}^n, ε]`: `n`-oracle quantum algorithms solving `P_{QD}^n` under `μ^n` with joint error
`≤ ε` across all `n` coordinates simultaneously (`Introduction.tex:142`). -/
@[expose] def feasibleJoint (P : QDistProblem Θ QIn QOut HOut d) (n : ℕ) (ε : ℝ) :
    Set (QOracleAlgN Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)) n) :=
  {π | π.distErrorProb (fun j ↦ P.oracle.onCoord j) (qJointTarget P.target n)
    (iidProb n P.dist) ≤ ε}

/-- `QD̄([P_{QD}, ε]) := inf_{π ∈ [P_{QD}, ε]} E_μ[π]` (`Preliminaries.tex:97`). -/
@[expose] noncomputable def exp (P : QDistProblem Θ QIn QOut HOut d) (ε : ℝ) : ℝ :=
  ⨅ π : P.feasible ε, π.1.expectedCost (fun _ ↦ P.oracle) P.dist

/-- `QD̄([P_{QD}, ε]^n) := inf_{π_n ∈ [P_{QD}, ε]^n} E_{μ^n}[π_n]` (`Preliminaries.tex:98`). -/
@[expose] noncomputable def expCoord (P : QDistProblem Θ QIn QOut HOut d) (n : ℕ) (ε : ℝ) : ℝ :=
  ⨅ π : P.feasibleCoord n ε, π.1.expectedCost (fun j ↦ P.oracle.onCoord j) (iidProb n P.dist)

/-- `QD̄([P_{QD}^n, ε]) := inf_{π_n ∈ [P_{QD}^n, ε]} E_{μ^n}[π_n]`. -/
@[expose] noncomputable def expJoint (P : QDistProblem Θ QIn QOut HOut d) (n : ℕ) (ε : ℝ) : ℝ :=
  ⨅ π : P.feasibleJoint n ε, π.1.expectedCost (fun j ↦ P.oracle.onCoord j) (iidProb n P.dist)

/-- `QD([P_{QD}, ε]) := min_{π ∈ [P_{QD}, ε]} |π|` (`Preliminaries.tex:102`). -/
@[expose] noncomputable def worst (P : QDistProblem Θ QIn QOut HOut d) (ε : ℝ) : ℕ :=
  ⨅ π : P.feasible ε, π.1.worstCost

/-- `QD([P_{QD}, ε]^n) := min_{π_n ∈ [P_{QD}, ε]^n} |π_n|` (`Preliminaries.tex:103`). -/
@[expose] noncomputable def worstCoord (P : QDistProblem Θ QIn QOut HOut d) (n : ℕ) (ε : ℝ) : ℕ :=
  ⨅ π : P.feasibleCoord n ε, π.1.worstCost

/-- `QD([P_{QD}^n, ε]) := min_{π_n ∈ [P_{QD}^n, ε]} |π_n|`. -/
@[expose] noncomputable def worstJoint (P : QDistProblem Θ QIn QOut HOut d) (n : ℕ) (ε : ℝ) : ℕ :=
  ⨅ π : P.feasibleJoint n ε, π.1.worstCost

theorem feasible_mono (P : QDistProblem Θ QIn QOut HOut d) {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    P.feasible ε₁ ⊆ P.feasible ε₂ :=
  fun π (hπ : π.distErrorProb (fun _ ↦ P.oracle) P.target P.dist ≤ ε₁) ↦ hπ.trans h

/-- Joint feasibility `[P_{QD}^n, ε]` implies coordinate feasibility `[P_{QD}, ε]^n`. -/
theorem feasibleJoint_subset_feasibleCoord (P : QDistProblem Θ QIn QOut HOut d) (n : ℕ) (ε : ℝ) :
    P.feasibleJoint n ε ⊆ P.feasibleCoord n ε := by
  intro π hπ i
  have hFc := QuantumAlg.measurableSet_qCoordTarget P.measurableSet_target i
  have hFj := QuantumAlg.measurableSet_qJointTarget P.measurableSet_target n
  refine le_trans ?_ hπ
  refine integral_mono (π.integrable_errorProbAt _ hFc _)
    (π.integrable_errorProbAt _ hFj _)
    fun θ ↦ integral_mono (π.integrable_seed_errorProb _ hFc θ)
      (π.integrable_seed_errorProb _ hFj θ)
      fun r ↦ (π.tree r).errorProb_mono _
        (S₁ := qJointTarget P.target n θ) (S₂ := qCoordTarget P.target i θ)
        (fun _ hp ↦ hp i) posSemidef_initAncilla

/-- Coordinate feasibility at error `ε / n` implies joint feasibility `[P_{QD}^n, ε]`. -/
theorem feasibleCoord_div_subset_feasibleJoint (P : QDistProblem Θ QIn QOut HOut d)
    {n : ℕ} (hn : 0 < n) (ε : ℝ) :
    P.feasibleCoord n (ε / n) ⊆ P.feasibleJoint n ε := by
  intro π hπ
  have hFc := fun i : Fin n ↦ QuantumAlg.measurableSet_qCoordTarget P.measurableSet_target i
  have hFj := QuantumAlg.measurableSet_qJointTarget P.measurableSet_target n
  calc π.distErrorProb (fun j ↦ P.oracle.onCoord j) (qJointTarget P.target n) (iidProb n P.dist)
      ≤ ∑ i : Fin n, π.distErrorProb (fun j ↦ P.oracle.onCoord j)
          (qCoordTarget P.target i) (iidProb n P.dist) := by
        simp_rw [QuantumAlg.distErrorProb_eq_integral]
        rw [← integral_finsetSum _ fun i _ ↦ π.integrable_errorProbAt _ (hFc i) _]
        refine integral_mono (π.integrable_errorProbAt _ hFj _)
          (integrable_finsetSum _ fun i _ ↦ π.integrable_errorProbAt _ (hFc i) _) fun θ ↦ ?_
        simp_rw [QuantumAlg.errorProbAt_eq_integral]
        rw [← integral_finsetSum _ fun i _ ↦ π.integrable_seed_errorProb _ (hFc i) θ]
        refine integral_mono (π.integrable_seed_errorProb _ hFj θ)
          (integrable_finsetSum _ fun i _ ↦ π.integrable_seed_errorProb _ (hFc i) θ) fun r ↦ ?_
        rw [qJointTarget_eq_iInter]
        exact (π.tree r).errorProb_iInter_le_sum _ _ posSemidef_initAncilla
    _ ≤ ∑ _ : Fin n, ε / (n : ℝ) := sum_le_sum fun i _ ↦ hπ i
    _ = ε := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_div_cancel₀ ε (Nat.cast_ne_zero.mpr hn.ne')

theorem feasibleCoord_zero_eq_feasibleJoint_zero (P : QDistProblem Θ QIn QOut HOut d) (n : ℕ) :
    P.feasibleCoord n 0 = P.feasibleJoint n 0 := by
  refine Subset.antisymm ?_ (P.feasibleJoint_subset_feasibleCoord n 0)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro π _
    change π.distErrorProb _ _ _ ≤ 0
    simp [QuantumAlg.distErrorProb_eq_integral, QuantumAlg.errorProbAt_eq_integral]
  · simpa using P.feasibleCoord_div_subset_feasibleJoint hn 0

theorem feasibleCoord_nonempty (P : QDistProblem Θ QIn QOut HOut d) (n : ℕ) {ε : ℝ}
    (h : (P.feasible ε).Nonempty) : (P.feasibleCoord n ε).Nonempty := by
  obtain ⟨π, hπ⟩ := h
  have hiid : iidProb n P.dist = piProb fun _ : Fin n ↦ P.dist :=
    Subtype.ext (by simp [coe_iidProb, coe_piProb])
  refine ⟨π.repeatN n, fun i ↦ ?_⟩
  rwa [hiid, π.distErrorProb_repeatN_coord P.oracle P.measurableSet_target i]

theorem feasibleJoint_nonempty_pos (P : QDistProblem Θ QIn QOut HOut d) (n : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    (P.feasibleJoint n ε).Nonempty := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let σ₀ : DensityState (Fin 0 → HOut) := DensityState.basis Fin.elim0
    have h0 : (QuantumAlg.const σ₀ Fin.elim0 :
        QOracleAlgN Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)) 0) ∈ P.feasibleJoint 0 0 := by
      rw [← P.feasibleCoord_zero_eq_feasibleJoint_zero 0]
      exact fun i ↦ Fin.elim0 i
    exact ⟨QuantumAlg.const σ₀ Fin.elim0, le_trans h0 hε.le⟩
  · obtain ⟨π, hπ⟩ := P.feasibleCoord_nonempty n
      (P.feasible_pos _ (div_pos hε (Nat.cast_pos.mpr hn)))
    exact ⟨π, P.feasibleCoord_div_subset_feasibleJoint hn ε hπ⟩

theorem exp_nonneg (P : QDistProblem Θ QIn QOut HOut d) (ε : ℝ) : 0 ≤ P.exp ε :=
  Real.iInf_nonneg fun π ↦ π.1.expectedCost_nonneg _ P.dist

theorem exp_anti (P : QDistProblem Θ QIn QOut HOut d) {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂)
    (hne : (P.feasible ε₁).Nonempty) :
    P.exp ε₂ ≤ P.exp ε₁ := by
  have : Nonempty (P.feasible ε₁) := hne.to_subtype
  unfold exp
  refine le_ciInf fun π ↦ ciInf_le ⟨(0 : ℝ), by
    rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩
    (⟨π.1, P.feasible_mono h π.2⟩ : P.feasible ε₂)

theorem expCoord_le_worstCoord (P : QDistProblem Θ QIn QOut HOut d) (n : ℕ) {ε : ℝ}
    (hne : (P.feasibleCoord n ε).Nonempty) :
    P.expCoord n ε ≤ P.worstCoord n ε := by
  have : Nonempty (P.feasibleCoord n ε) := hne.to_subtype
  obtain ⟨π, hπ⟩ : ∃ π : P.feasibleCoord n ε, π.1.worstCost = P.worstCoord n ε :=
    Nat.sInf_mem (Set.range_nonempty fun σ : P.feasibleCoord n ε ↦ σ.1.worstCost)
  rw [← hπ]
  unfold expCoord
  exact (ciInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩ π).trans
    (π.1.expectedCost_le_worstCost _ _)

theorem expJoint_le_worstJoint (P : QDistProblem Θ QIn QOut HOut d) (n : ℕ) {ε : ℝ}
    (hne : (P.feasibleJoint n ε).Nonempty) :
    P.expJoint n ε ≤ P.worstJoint n ε := by
  have : Nonempty (P.feasibleJoint n ε) := hne.to_subtype
  obtain ⟨π, hπ⟩ : ∃ π : P.feasibleJoint n ε, π.1.worstCost = P.worstJoint n ε :=
    Nat.sInf_mem (Set.range_nonempty fun σ : P.feasibleJoint n ε ↦ σ.1.worstCost)
  rw [← hπ]
  unfold expJoint
  exact (ciInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩ π).trans
    (π.1.expectedCost_le_worstCost _ _)

/-- Embed a classical `DistProblem Θ X Y d` as a classical-output `QDistProblem Θ X Y Unit d` over
`QuantumOracle.ofClassical P.oracle`. -/
@[expose] noncomputable def ofClassical {X Y : Type u} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (P : DistProblem Θ X Y d) :
    QDistProblem Θ X Y Unit d where
  target θ := Set.univ ×ˢ P.target θ
  measurableSet_target := by
    have heq : {q : Θ × (DensityState Unit × EuclideanSpace ℝ (Fin d)) |
        q.2 ∈ Set.univ ×ˢ P.target q.1} =
        (fun q : Θ × (DensityState Unit × EuclideanSpace ℝ (Fin d)) ↦ (q.1, q.2.2)) ⁻¹'
          {p | p.2 ∈ P.target p.1} := by
      ext; simp
    rw [heq]
    exact P.measurableSet_target.preimage
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  oracle := QuantumOracle.ofClassical P.oracle
  dist := P.dist
  feasible_pos ε hε := by
    obtain ⟨π, hπ⟩ := P.feasible_pos ε hε
    exact ⟨QuantumAlg.ofClassicalAlg π, by simpa using hπ⟩

@[simp] theorem ofClassical_target {X Y : Type u} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (P : DistProblem Θ X Y d) :
    (ofClassical P).target = fun θ ↦ Set.univ ×ˢ P.target θ := rfl

@[simp] theorem ofClassical_oracle {X Y : Type u} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (P : DistProblem Θ X Y d) :
    (ofClassical P).oracle = QuantumOracle.ofClassical P.oracle := rfl

@[simp] theorem ofClassical_dist {X Y : Type u} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (P : DistProblem Θ X Y d) :
    (ofClassical P).dist = P.dist := rfl

/-- Quantum expected distributional complexity is at most classical expected complexity. -/
theorem exp_ofClassical_le {X Y : Type u} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (P : DistProblem Θ X Y d) {ε : ℝ}
    (hfeas : (P.feasible ε).Nonempty) :
    (ofClassical P).exp ε ≤ P.exp ε := by
  have : Nonempty (P.feasible ε) := hfeas.to_subtype
  refine le_ciInf fun ⟨π, hπ⟩ ↦ ?_
  have hq : QuantumAlg.ofClassicalAlg π ∈ (ofClassical P).feasible ε := by
    have hπ' : π.distErrorProb P.oracle P.target P.dist ≤ ε := hπ
    change (QuantumAlg.ofClassicalAlg π).distErrorProb _ _ _ ≤ ε
    simpa [ofClassical] using hπ'
  exact (ciInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩
    (⟨QuantumAlg.ofClassicalAlg π,
      hq⟩ : (ofClassical P).feasible ε)).trans_eq (by simp [ofClassical])

end QDistProblem

namespace QRandProblem

variable {Θ : Type u} {QIn : Type v} {QOut : Type v'} {HOut : Type z} {d : ℕ}
  [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [Fintype QIn] [DecidableEq QIn] [Fintype QOut]
  [Fintype HOut] [DecidableEq HOut] [Nonempty HOut] [NeZero d]

/-- View a quantum randomized problem `P_{QR}` under a fixed distribution `μ ∈ P(Θ)` as a
`QDistProblem`. -/
@[expose] def toQDist (P : QRandProblem Θ QIn QOut HOut d) (μ : ProbabilityMeasure Θ) :
    QDistProblem Θ QIn QOut HOut d where
  target := P.target
  measurableSet_target := P.measurableSet_target
  oracle := P.oracle
  dist := μ
  feasible_pos ε hε := by
    obtain ⟨π, hπ⟩ := P.feasible_pos ε hε
    exact ⟨π, π.distErrorProb_le_of_forall (fun _ ↦ P.oracle) P.target μ hπ⟩

/-- `[P_{QR}, ε]`: quantum algorithms computing `F_Θ` with Born-rule error `≤ ε` for every
`θ ∈ Θ` (`Preliminaries.tex:109`; note typo `∈` in `Preliminaries.tex:109` for `∉`). -/
@[expose] def feasible (P : QRandProblem Θ QIn QOut HOut d) (ε : ℝ) :
    Set (QOracleAlg Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d))) :=
  {π | ∀ θ : Θ, π.errorProbAt (fun _ ↦ P.oracle) P.target θ ≤ ε}

/-- `[P_{QR}, ε]^n`: `n`-oracle quantum algorithms computing `F_Θ^n` with coordinate-wise marginal
error `≤ ε` for every `θ ∈ Θ^n` (`Preliminaries.tex:110`). -/
@[expose] def feasibleCoord (P : QRandProblem Θ QIn QOut HOut d) (n : ℕ) (ε : ℝ) :
    Set (QOracleAlgN Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)) n) :=
  {π | ∀ (θ : Fin n → Θ) (i : Fin n),
    π.errorProbAt (fun j ↦ P.oracle.onCoord j) (qCoordTarget P.target i) θ ≤ ε}

/-- `[P_{QR}^n, ε]`: `n`-oracle quantum algorithms computing `F_Θ^n` with joint error `≤ ε` across
all `n` coordinates simultaneously for every `θ ∈ Θ^n` (`Introduction.tex:142`). -/
@[expose] def feasibleJoint (P : QRandProblem Θ QIn QOut HOut d) (n : ℕ) (ε : ℝ) :
    Set (QOracleAlgN Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)) n) :=
  {π | ∀ θ : Fin n → Θ,
    π.errorProbAt (fun j ↦ P.oracle.onCoord j) (qJointTarget P.target n) θ ≤ ε}

/-- `QR̄([P_{QR}, ε]) := inf_{π ∈ [P_{QR}, ε]} max_{μ ∈ P(Θ)} E_μ[π]` (`Preliminaries.tex:113`). -/
@[expose] noncomputable def exp (P : QRandProblem Θ QIn QOut HOut d) (ε : ℝ) : ℝ :=
  ⨅ π : P.feasible ε, ⨆ μ : ProbabilityMeasure Θ, π.1.expectedCost (fun _ ↦ P.oracle) μ

/-- `QR̄_D([P_{QR}, ε]) := max_{μ ∈ P(Θ)} inf_{π ∈ [P_{QR}, ε]} E_μ[π]`
(`Preliminaries.tex:118`). -/
@[expose] noncomputable def expDual (P : QRandProblem Θ QIn QOut HOut d) (ε : ℝ) : ℝ :=
  ⨆ μ : ProbabilityMeasure Θ, ⨅ π : P.feasible ε, π.1.expectedCost (fun _ ↦ P.oracle) μ

/-- `QR̄([P_{QR}, ε]^n) := inf_{π_n ∈ [P_{QR}, ε]^n} max_{μ^n ∈ P(Θ)^n} E_{μ^n}[π_n]`
(`Preliminaries.tex:114`). -/
@[expose] noncomputable def expCoord (P : QRandProblem Θ QIn QOut HOut d) (n : ℕ) (ε : ℝ) : ℝ :=
  ⨅ π : P.feasibleCoord n ε,
    ⨆ μ : Fin n → ProbabilityMeasure Θ,
      π.1.expectedCost (fun j ↦ P.oracle.onCoord j) (piProb μ)

/-- `QR̄([P_{QR}^n, ε]) := inf_{π_n ∈ [P_{QR}^n, ε]} max_{μ^n ∈ P(Θ)^n} E_{μ^n}[π_n]`. -/
@[expose] noncomputable def expJoint (P : QRandProblem Θ QIn QOut HOut d) (n : ℕ) (ε : ℝ) : ℝ :=
  ⨅ π : P.feasibleJoint n ε,
    ⨆ μ : Fin n → ProbabilityMeasure Θ,
      π.1.expectedCost (fun j ↦ P.oracle.onCoord j) (piProb μ)

/-- `QR([P_{QR}, ε]) := min_{π ∈ [P_{QR}, ε]} |π|` (`Preliminaries.tex:123`). -/
@[expose] noncomputable def worst (P : QRandProblem Θ QIn QOut HOut d) (ε : ℝ) : ℕ :=
  ⨅ π : P.feasible ε, π.1.worstCost

/-- `QR([P_{QR}, ε]^n) := min_{π_n ∈ [P_{QR}, ε]^n} |π_n|` (`Preliminaries.tex:124`). -/
@[expose] noncomputable def worstCoord (P : QRandProblem Θ QIn QOut HOut d) (n : ℕ) (ε : ℝ) : ℕ :=
  ⨅ π : P.feasibleCoord n ε, π.1.worstCost

/-- `QR([P_{QR}^n, ε]) := min_{π_n ∈ [P_{QR}^n, ε]} |π_n|`. -/
@[expose] noncomputable def worstJoint (P : QRandProblem Θ QIn QOut HOut d) (n : ℕ) (ε : ℝ) : ℕ :=
  ⨅ π : P.feasibleJoint n ε, π.1.worstCost

theorem feasible_mono (P : QRandProblem Θ QIn QOut HOut d) {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    P.feasible ε₁ ⊆ P.feasible ε₂ :=
  fun π (hπ : ∀ θ, π.errorProbAt (fun _ ↦ P.oracle) P.target θ ≤ ε₁) θ ↦ (hπ θ).trans h

theorem feasible_subset_dist (P : QRandProblem Θ QIn QOut HOut d)
    (μ : ProbabilityMeasure Θ) (ε : ℝ) :
    P.feasible ε ⊆ (P.toQDist μ).feasible ε :=
  fun π hπ ↦ π.distErrorProb_le_of_forall (fun _ ↦ P.oracle) P.target μ hπ

theorem feasibleJoint_subset_feasibleCoord (P : QRandProblem Θ QIn QOut HOut d) (n : ℕ) (ε : ℝ) :
    P.feasibleJoint n ε ⊆ P.feasibleCoord n ε := by
  intro π hπ θ i
  have hFc := QuantumAlg.measurableSet_qCoordTarget P.measurableSet_target i
  have hFj := QuantumAlg.measurableSet_qJointTarget P.measurableSet_target n
  exact (integral_mono (π.integrable_seed_errorProb _ hFc θ)
    (π.integrable_seed_errorProb _ hFj θ)
    fun r ↦ (π.tree r).errorProb_mono _
      (S₁ := qJointTarget P.target n θ) (S₂ := qCoordTarget P.target i θ)
      (fun _ hp ↦ hp i) posSemidef_initAncilla).trans (hπ θ)

theorem feasibleCoord_div_subset_feasibleJoint (P : QRandProblem Θ QIn QOut HOut d)
    {n : ℕ} (hn : 0 < n) (ε : ℝ) :
    P.feasibleCoord n (ε / n) ⊆ P.feasibleJoint n ε := by
  intro π hπ θ
  have hFc := fun i : Fin n ↦ QuantumAlg.measurableSet_qCoordTarget P.measurableSet_target i
  have hFj := QuantumAlg.measurableSet_qJointTarget P.measurableSet_target n
  calc π.errorProbAt (fun j ↦ P.oracle.onCoord j) (qJointTarget P.target n) θ
      ≤ ∑ i : Fin n, π.errorProbAt (fun j ↦ P.oracle.onCoord j) (qCoordTarget P.target i) θ := by
        simp_rw [QuantumAlg.errorProbAt_eq_integral]
        rw [← integral_finsetSum _ fun i _ ↦ π.integrable_seed_errorProb _ (hFc i) θ]
        refine integral_mono (π.integrable_seed_errorProb _ hFj θ)
          (integrable_finsetSum _ fun i _ ↦ π.integrable_seed_errorProb _ (hFc i) θ) fun r ↦ ?_
        rw [qJointTarget_eq_iInter]
        exact (π.tree r).errorProb_iInter_le_sum _ _ posSemidef_initAncilla
    _ ≤ ∑ _ : Fin n, ε / (n : ℝ) := sum_le_sum fun i _ ↦ hπ θ i
    _ = ε := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_div_cancel₀ ε (Nat.cast_ne_zero.mpr hn.ne')

theorem feasibleCoord_zero_eq_feasibleJoint_zero (P : QRandProblem Θ QIn QOut HOut d) (n : ℕ) :
    P.feasibleCoord n 0 = P.feasibleJoint n 0 := by
  refine Subset.antisymm ?_ (P.feasibleJoint_subset_feasibleCoord n 0)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro π _ θ
    simp [QuantumAlg.errorProbAt_eq_integral]
  · simpa using P.feasibleCoord_div_subset_feasibleJoint hn 0

theorem feasibleCoord_nonempty (P : QRandProblem Θ QIn QOut HOut d) (n : ℕ) {ε : ℝ}
    (h : (P.feasible ε).Nonempty) : (P.feasibleCoord n ε).Nonempty := by
  obtain ⟨π, hπ⟩ := h
  refine ⟨π.repeatN n, fun θ i ↦ ?_⟩
  rw [π.errorProbAt_repeatN_coord P.oracle P.measurableSet_target i θ]
  exact hπ (θ i)

theorem feasibleJoint_nonempty_pos (P : QRandProblem Θ QIn QOut HOut d) (n : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    (P.feasibleJoint n ε).Nonempty := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let σ₀ : DensityState (Fin 0 → HOut) := DensityState.basis Fin.elim0
    refine ⟨QuantumAlg.const σ₀ Fin.elim0, fun θ ↦ ?_⟩
    have : (QuantumAlg.const σ₀ Fin.elim0 :
        QOracleAlgN Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)) 0) ∈ P.feasibleJoint 0 0 := by
      rw [← P.feasibleCoord_zero_eq_feasibleJoint_zero 0]
      exact fun _ i ↦ Fin.elim0 i
    exact (this θ).trans hε.le
  · obtain ⟨π, hπ⟩ := P.feasibleCoord_nonempty n
      (P.feasible_pos _ (div_pos hε (Nat.cast_pos.mpr hn)))
    exact ⟨π, P.feasibleCoord_div_subset_feasibleJoint hn ε hπ⟩

theorem mixFin_mem_feasible (P : QRandProblem Θ QIn QOut HOut d) {ε : ℝ} {m : ℕ} [NeZero m]
    (π : Fin m → QOracleAlg Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)))
    (hπ : ∀ i, π i ∈ P.feasible ε) (w : Fin m → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) :
    QuantumAlg.mixFin π w hw0 hw1 ∈ P.feasible ε := by
  intro θ
  rw [QuantumAlg.errorProbAt_mixFin π w hw0 hw1 (fun _ ↦ P.oracle) P.measurableSet_target θ]
  calc ∑ i : Fin m, w i * (π i).errorProbAt (fun _ ↦ P.oracle) P.target θ
      ≤ ∑ i : Fin m, w i * ε := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hπ i θ) (hw0 i)
    _ = ε := by rw [← sum_mul, hw1, one_mul]

theorem exp_nonneg (P : QRandProblem Θ QIn QOut HOut d) (ε : ℝ) : 0 ≤ P.exp ε :=
  Real.iInf_nonneg fun π ↦ Real.iSup_nonneg fun μ ↦
    π.1.expectedCost_nonneg (fun _ ↦ P.oracle) μ

theorem exp_anti (P : QRandProblem Θ QIn QOut HOut d) {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂)
    (hne : (P.feasible ε₁).Nonempty) :
    P.exp ε₂ ≤ P.exp ε₁ := by
  have : Nonempty (P.feasible ε₁) := hne.to_subtype
  unfold exp
  refine le_ciInf fun π ↦ ciInf_le ⟨(0 : ℝ), by
    rintro _ ⟨σ, rfl⟩; exact Real.iSup_nonneg fun μ ↦ σ.1.expectedCost_nonneg _ μ⟩
    (⟨π.1, P.feasible_mono h π.2⟩ : P.feasible ε₂)

theorem expCoord_le_worstCoord (P : QRandProblem Θ QIn QOut HOut d) (n : ℕ) {ε : ℝ}
    (hne : (P.feasibleCoord n ε).Nonempty) :
    P.expCoord n ε ≤ P.worstCoord n ε := by
  have : Nonempty (P.feasibleCoord n ε) := hne.to_subtype
  have : Nonempty (ProbabilityMeasure Θ) := ⟨diracProb (Classical.arbitrary Θ)⟩
  obtain ⟨π, hπ⟩ : ∃ π : P.feasibleCoord n ε, π.1.worstCost = P.worstCoord n ε :=
    Nat.sInf_mem (Set.range_nonempty fun σ : P.feasibleCoord n ε ↦ σ.1.worstCost)
  rw [← hπ]
  refine (ciInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact Real.iSup_nonneg fun _ ↦
    σ.1.expectedCost_nonneg _ _⟩ π).trans ?_
  exact ciSup_le fun μ ↦ π.1.expectedCost_le_worstCost _ _

theorem expJoint_le_worstJoint (P : QRandProblem Θ QIn QOut HOut d) (n : ℕ) {ε : ℝ}
    (hne : (P.feasibleJoint n ε).Nonempty) :
    P.expJoint n ε ≤ P.worstJoint n ε := by
  have : Nonempty (P.feasibleJoint n ε) := hne.to_subtype
  have : Nonempty (ProbabilityMeasure Θ) := ⟨diracProb (Classical.arbitrary Θ)⟩
  obtain ⟨π, hπ⟩ : ∃ π : P.feasibleJoint n ε, π.1.worstCost = P.worstJoint n ε :=
    Nat.sInf_mem (Set.range_nonempty fun σ : P.feasibleJoint n ε ↦ σ.1.worstCost)
  rw [← hπ]
  refine (ciInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact Real.iSup_nonneg fun _ ↦
    σ.1.expectedCost_nonneg _ _⟩ π).trans ?_
  exact ciSup_le fun μ ↦ π.1.expectedCost_le_worstCost _ _

/-- Embed a classical `RandProblem Θ X Y d` as a classical-output `QRandProblem Θ X Y Unit d` over
`QuantumOracle.ofClassical P.oracle`. -/
@[expose] noncomputable def ofClassical {X Y : Type u} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (P : RandProblem Θ X Y d) :
    QRandProblem Θ X Y Unit d where
  target θ := Set.univ ×ˢ P.target θ
  measurableSet_target := by
    have heq : {q : Θ × (DensityState Unit × EuclideanSpace ℝ (Fin d)) |
        q.2 ∈ Set.univ ×ˢ P.target q.1} =
        (fun q : Θ × (DensityState Unit × EuclideanSpace ℝ (Fin d)) ↦ (q.1, q.2.2)) ⁻¹'
          {p | p.2 ∈ P.target p.1} := by
      ext; simp
    rw [heq]
    exact P.measurableSet_target.preimage
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  oracle := QuantumOracle.ofClassical P.oracle
  feasible_pos ε hε := by
    obtain ⟨π, hπ⟩ := P.feasible_pos ε hε
    exact ⟨QuantumAlg.ofClassicalAlg π, fun θ ↦ by simpa using hπ θ⟩

@[simp] theorem ofClassical_target {X Y : Type u} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (P : RandProblem Θ X Y d) :
    (ofClassical P).target = fun θ ↦ Set.univ ×ˢ P.target θ := rfl

@[simp] theorem ofClassical_oracle {X Y : Type u} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (P : RandProblem Θ X Y d) :
    (ofClassical P).oracle = QuantumOracle.ofClassical P.oracle := rfl

/-- Quantum expected randomized complexity is at most classical expected complexity. -/
theorem exp_ofClassical_le {X Y : Type u} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (P : RandProblem Θ X Y d) {ε : ℝ}
    (hfeas : (P.feasible ε).Nonempty) :
    (ofClassical P).exp ε ≤ P.exp ε := by
  have : Nonempty (P.feasible ε) := hfeas.to_subtype
  have : Nonempty (ProbabilityMeasure Θ) := ⟨diracProb (Classical.arbitrary Θ)⟩
  refine le_ciInf fun ⟨π, hπ⟩ ↦ ?_
  have hq : QuantumAlg.ofClassicalAlg π ∈ (ofClassical P).feasible ε :=
    fun θ ↦ by simpa [ofClassical, feasible] using hπ θ
  refine (ciInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact Real.iSup_nonneg fun _ ↦
    σ.1.expectedCost_nonneg _ _⟩
    (⟨QuantumAlg.ofClassicalAlg π, hq⟩ : (ofClassical P).feasible ε)).trans ?_
  exact ciSup_le fun μ ↦ by
    simpa [ofClassical] using le_ciSup ⟨(π.worstCost : ℝ), by
      rintro _ ⟨(ν : ProbabilityMeasure Θ), rfl⟩
      exact π.expectedCost_le_worstCost _ ν⟩ μ

end QRandProblem

/-! ### Appendix B: Minimax Duality for Quantum Randomized Algorithms -/

section QuantumMinimax

variable {Θ : Type u} {QIn : Type v} {QOut : Type v'} {HOut : Type z} {d : ℕ}
  [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [Fintype QIn] [DecidableEq QIn] [Fintype QOut]
  [Fintype HOut] [DecidableEq HOut] [Nonempty HOut] [NeZero d]

private theorem isConvexlikeOn_of_qMixFin (P : QRandProblem Θ QIn QOut HOut d) {ε : ℝ}
    {U : Set (ProbabilityMeasure Θ)}
    {F : QOracleAlg Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)) → ProbabilityMeasure Θ → ℝ}
    (hconv : ∀ {m : ℕ} [NeZero m]
      (π : Fin m → QOracleAlg Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d))),
      (∀ i, π i ∈ P.feasible ε) →
      ∀ (w : Fin m → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1),
      ∀ μ ∈ U, F (QuantumAlg.mixFin π w hw0 hw1) μ ≤ ∑ i, w i * F (π i) μ) :
    Optimization.IsConvexlikeOn F (P.feasible ε) U := by
  classical
  rw [Optimization.isConvexlikeOn_iff]
  intro H hHne hHS w hw0 hw1
  have hm : 0 < H.card := Finset.card_pos.mpr hHne
  have : NeZero H.card := ⟨hm.ne'⟩
  let e : Fin H.card ≃ H := H.equivFin.symm
  let πs : Fin H.card → QOracleAlg Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)) := fun i ↦ (e i).1
  let ws : Fin H.card → ℝ := fun i ↦ w (e i).1
  have hws0 : ∀ i, 0 ≤ ws i := fun i ↦ hw0 (e i).1 (e i).2
  have hws1 : ∑ i, ws i = 1 := by
    rw [Equiv.sum_comp e (fun x : H ↦ w x.1), Finset.sum_coe_sort H]
    exact hw1
  have hπs : ∀ i, πs i ∈ P.feasible ε := fun i ↦ hHS (e i).2
  refine ⟨QuantumAlg.mixFin πs ws hws0 hws1, P.mixFin_mem_feasible πs hπs ws hws0 hws1,
    fun μ hμ ↦ (hconv πs hπs ws hws0 hws1 μ hμ).trans_eq ?_⟩
  exact (Equiv.sum_comp e (fun x : H ↦ w x.1 * F x.1 μ)).trans
    (Finset.sum_coe_sort H fun a ↦ w a * F a μ)

/-- **Quantum Lemma `Lem_finite_minimax`** (`Appendix.tex:54–59`). -/
theorem lem_qFinite_minimax (P : QRandProblem Θ QIn QOut HOut d) {ε : ℝ}
    {U : Set (ProbabilityMeasure Θ)} (hUconv : IsProbConvex U)
    {F : QOracleAlg Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)) → ProbabilityMeasure Θ → ℝ}
    (hconc : ∀ (G : Finset (ProbabilityMeasure Θ)) (_ : G.Nonempty)
      (_ : (G : Set (ProbabilityMeasure Θ)) ⊆ U) (v : ProbabilityMeasure Θ → ℝ)
      (hv0 : ∀ μ ∈ G, 0 ≤ v μ) (hv1 : ∑ μ ∈ G, v μ = 1),
      ∀ π ∈ P.feasible ε, ∑ μ ∈ G, v μ * F π μ ≤ F π (mixProb G v hv0 hv1))
    {Hπ : Finset (QOracleAlg Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)))}
    (hHπne : Hπ.Nonempty) (hHπ : (Hπ : Set _) ⊆ P.feasible ε)
    {Hμ : Finset (ProbabilityMeasure Θ)} (hHμne : Hμ.Nonempty) (hHμ : (Hμ : Set _) ⊆ U)
    {α : ℝ} (hα : ∀ μ ∈ U, ∃ π ∈ Hπ, F π μ ≤ α) :
    ∃ w : QOracleAlg Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)) → ℝ,
      (∀ π ∈ Hπ, 0 ≤ w π) ∧ ∑ π ∈ Hπ, w π = 1 ∧
      ∀ v : ProbabilityMeasure Θ → ℝ, (∀ μ ∈ Hμ, 0 ≤ v μ) → ∑ μ ∈ Hμ, v μ = 1 →
        ∑ π ∈ Hπ, ∑ μ ∈ Hμ, w π * v μ * F π μ ≤ α :=
  Optimization.finite_minimax_le
    (Optimization.isConcavelikeOn_iff.mpr fun G hGne hGU v hv0 hv1 ↦
      ⟨mixProb G v hv0 hv1, hUconv G hGne hGU v hv0 hv1, hconc G hGne hGU v hv0 hv1⟩)
    hHπne hHπ hHμne hHμ hα

/-- **Quantum Lemma `Lem_inf_minimax`** (`Appendix.tex:83–88`). -/
theorem lem_qInf_minimax (P : QRandProblem Θ QIn QOut HOut d) {ε : ℝ}
    {U : Set (ProbabilityMeasure Θ)} (hUne : U.Nonempty) (hUconv : IsProbConvex U)
    (hUcomp : IsCompact U)
    {F : QOracleAlg Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)) → ProbabilityMeasure Θ → ℝ}
    (hconv : ∀ {m : ℕ} [NeZero m]
      (π : Fin m → QOracleAlg Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d))),
      (∀ i, π i ∈ P.feasible ε) →
      ∀ (w : Fin m → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1),
      ∀ μ ∈ U, F (QuantumAlg.mixFin π w hw0 hw1) μ ≤ ∑ i, w i * F (π i) μ)
    (hconc : ∀ (G : Finset (ProbabilityMeasure Θ)) (_ : G.Nonempty)
      (_ : (G : Set (ProbabilityMeasure Θ)) ⊆ U) (v : ProbabilityMeasure Θ → ℝ)
      (hv0 : ∀ μ ∈ G, 0 ≤ v μ) (hv1 : ∑ μ ∈ G, v μ = 1),
      ∀ π ∈ P.feasible ε, ∑ μ ∈ G, v μ * F π μ ≤ F π (mixProb G v hv0 hv1))
    (hcont : ∀ π ∈ P.feasible ε, ContinuousOn (F π) U)
    {Hπ : Finset (QOracleAlg Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)))}
    (hHπne : Hπ.Nonempty) (hHπ : (Hπ : Set _) ⊆ P.feasible ε)
    {α : ℝ} (hα : ∀ μ ∈ U, ∃ π ∈ Hπ, F π μ ≤ α) :
    ∃ τ ∈ P.feasible ε, ∀ μ ∈ U, F τ μ ≤ α :=
  Optimization.exists_forall_le_of_finset_minimax hUcomp hUne
    (isConvexlikeOn_of_qMixFin P hconv)
    (Optimization.isConcavelikeOn_iff.mpr fun G hGne hGU v hv0 hv1 ↦
      ⟨mixProb G v hv0 hv1, hUconv G hGne hGU v hv0 hv1, hconc G hGne hGU v hv0 hv1⟩)
    hHπne hHπ (fun π hπ ↦ hcont π (hHπ hπ)) hα

/-- **Quantum Proposition `Prop_minimax`** (`Appendix.tex:36–51`). -/
theorem prop_qMinimax (P : QRandProblem Θ QIn QOut HOut d) {ε : ℝ} (hfeas : (P.feasible ε).Nonempty)
    {U : Set (ProbabilityMeasure Θ)} (hUne : U.Nonempty) (hUconv : IsProbConvex U)
    (hUcomp : IsCompact U)
    {F : QOracleAlg Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)) → ProbabilityMeasure Θ → ℝ}
    (hconv : ∀ {m : ℕ} [NeZero m]
      (π : Fin m → QOracleAlg Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d))),
      (∀ i, π i ∈ P.feasible ε) →
      ∀ (w : Fin m → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1),
      ∀ μ ∈ U, F (QuantumAlg.mixFin π w hw0 hw1) μ ≤ ∑ i, w i * F (π i) μ)
    (hconc : ∀ (G : Finset (ProbabilityMeasure Θ)) (_ : G.Nonempty)
      (_ : (G : Set (ProbabilityMeasure Θ)) ⊆ U) (v : ProbabilityMeasure Θ → ℝ)
      (hv0 : ∀ μ ∈ G, 0 ≤ v μ) (hv1 : ∑ μ ∈ G, v μ = 1),
      ∀ π ∈ P.feasible ε, ∑ μ ∈ G, v μ * F π μ ≤ F π (mixProb G v hv0 hv1))
    (hcont : ∀ π ∈ P.feasible ε, ContinuousOn (F π) U)
    (hbdd : ∃ B : ℝ, ∀ π ∈ P.feasible ε, ∀ μ ∈ U, B ≤ F π μ) :
    (⨅ π : P.feasible ε, ⨆ μ : U, F π.1 μ.1) = (⨆ μ : U, ⨅ π : P.feasible ε, F π.1 μ.1) ∧
      ∃ μ₀ ∈ U, IsMaxOn (fun μ ↦ ⨅ π : P.feasible ε, F π.1 μ) U μ₀ :=
  ⟨Optimization.kyFan_minimax hfeas hUcomp hUne
      (isConvexlikeOn_of_qMixFin P hconv)
      (Optimization.isConcavelikeOn_iff.mpr fun G hGne hGU v hv0 hv1 ↦
        ⟨mixProb G v hv0 hv1, hUconv G hGne hGU v hv0 hv1, hconc G hGne hGU v hv0 hv1⟩)
      hcont hbdd,
    Optimization.exists_isMaxOn_iInf hfeas hUcomp hUne hcont hbdd⟩

/-- Quantum minimax duality `QR̄([P_{QR}, ε]) = QR̄_D([P_{QR}, ε])` (`Preliminaries.tex:120`) with
attained worst-case distribution `μ* ∈ P(Θ)`. -/
theorem qRandExp_eq_qRandExpDual (P : QRandProblem Θ QIn QOut HOut d) {ε : ℝ}
    (hfeas : (P.feasible ε).Nonempty) :
    P.exp ε = P.expDual ε ∧
      ∃ μ₀ : ProbabilityMeasure Θ,
        (⨅ π : P.feasible ε, π.1.expectedCost (fun _ ↦ P.oracle) μ₀) = P.expDual ε := by
  have : CompactSpace (ProbabilityMeasure Θ) := fact_compactSpace_probabilityMeasure Θ
  obtain ⟨θ₀⟩ := ‹Nonempty Θ›
  have : Nonempty (ProbabilityMeasure Θ) := ⟨diracProb θ₀⟩
  have hUne : (univ : Set (ProbabilityMeasure Θ)).Nonempty := ⟨diracProb θ₀, mem_univ _⟩
  obtain ⟨heq, μ₀, _, hmax⟩ := prop_qMinimax P hfeas hUne isProbConvex_univ isCompact_univ
    (F := fun π μ ↦ π.expectedCost (fun _ ↦ P.oracle) μ)
    (fun π _ w hw0 hw1 μ _ ↦ le_of_eq (QuantumAlg.expectedCost_mixFin π w hw0 hw1 _ μ))
    (fun G _ _ v hv0 hv1 π _ ↦ le_of_eq
      (integral_mixProb G v hv0 hv1 (π.continuous_expectedCostAt (fun _ ↦ P.oracle))).symm)
    (fun π _ ↦ (π.fact_continuous_expectedCost (fun _ ↦ P.oracle)).continuousOn)
    ⟨0, fun π _ μ _ ↦ π.expectedCost_nonneg _ μ⟩
  have hsup_eq : ∀ g : ProbabilityMeasure Θ → ℝ,
      (⨆ μ : (univ : Set (ProbabilityMeasure Θ)), g μ.1) = ⨆ μ : ProbabilityMeasure Θ, g μ :=
    fun g ↦ Equiv.iSup_comp (g := g) (Equiv.Set.univ (ProbabilityMeasure Θ))
  have heq' : P.exp ε = P.expDual ε := by
    unfold QRandProblem.exp QRandProblem.expDual
    calc (⨅ π : P.feasible ε, ⨆ μ : ProbabilityMeasure Θ, π.1.expectedCost (fun _ ↦ P.oracle) μ)
        = ⨅ π : P.feasible ε, ⨆ μ : (univ : Set (ProbabilityMeasure Θ)),
            π.1.expectedCost (fun _ ↦ P.oracle) μ.1 :=
          iInf_congr fun π ↦ (hsup_eq fun μ ↦ π.1.expectedCost (fun _ ↦ P.oracle) μ).symm
      _ = ⨆ μ : (univ : Set (ProbabilityMeasure Θ)),
            ⨅ π : P.feasible ε, π.1.expectedCost (fun _ ↦ P.oracle) μ.1 := heq
      _ = ⨆ μ : ProbabilityMeasure Θ, ⨅ π : P.feasible ε, π.1.expectedCost (fun _ ↦ P.oracle) μ :=
          hsup_eq fun μ ↦ ⨅ π : P.feasible ε, π.1.expectedCost (fun _ ↦ P.oracle) μ
  refine ⟨heq', μ₀, le_antisymm ?_ (ciSup_le fun μ ↦ hmax (mem_univ μ))⟩
  obtain ⟨π₀, hπ₀⟩ := hfeas
  refine le_ciSup (f := fun μ ↦ ⨅ π : P.feasible ε, π.1.expectedCost (fun _ ↦ P.oracle) μ)
    ⟨π₀.worstCost, ?_⟩ μ₀
  rintro _ ⟨μ, rfl⟩
  have : Nonempty (P.feasible ε) := ⟨⟨π₀, hπ₀⟩⟩
  exact (ciInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩ ⟨π₀, hπ₀⟩).trans
    (π₀.expectedCost_le_worstCost _ μ)

end QuantumMinimax

/-! ### Section 4: Quantum Additivity of Expected Query Complexity -/

section QuantumAdditivity

variable {Θ : Type u} {QIn : Type v} {QOut : Type v'} {HOut : Type z} {d : ℕ}
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [Fintype QIn] [DecidableEq QIn] [Fintype QOut]
  [Fintype HOut] [DecidableEq HOut] [Nonempty HOut] [NeZero d]

omit [MetricSpace Θ] [CompactSpace Θ] [BorelSpace Θ] in
private theorem iidProb_eq_piProb_q (n : ℕ) (μ : ProbabilityMeasure Θ) :
    iidProb n μ = piProb fun _ : Fin n ↦ μ :=
  Subtype.ext (by simp [coe_iidProb, coe_piProb])

/-- **Lemma `Lem_nleq_QD`** (`Proof_additivity.tex:105–111`):
`n · QD̄([P_{QD}, ε]) ≤ QD̄([P_{QD}, ε]^n)` whenever `[P_{QD}, ε] ≠ ∅`. -/
theorem lem_nleq_qd (P : QDistProblem Θ QIn QOut HOut d) (n : ℕ) {ε : ℝ}
    (hfeas : (P.feasible ε).Nonempty) :
    (n : ℝ) * P.exp ε ≤ P.expCoord n ε := by
  have : Nonempty (P.feasibleCoord n ε) := (P.feasibleCoord_nonempty n hfeas).to_subtype
  unfold QDistProblem.expCoord
  refine le_ciInf fun ⟨π, hπ⟩ ↦ ?_
  let μs : Fin n → ProbabilityMeasure Θ := fun _ ↦ P.dist
  have hiid : iidProb n P.dist = piProb μs := iidProb_eq_piProb_q n P.dist
  have hsim_feas : ∀ i : Fin n, π.simulateCoord P.oracle μs i ∈ P.feasible ε := fun i ↦ by
    change (π.simulateCoord P.oracle μs i).distErrorProb (fun _ ↦ P.oracle) P.target (μs i) ≤ ε
    rw [π.distErrorProb_simulateCoord P.oracle P.measurableSet_target μs i, ← hiid]
    exact hπ i
  calc (n : ℝ) * P.exp ε
      = ∑ _i : Fin n, P.exp ε := by simp
    _ ≤ ∑ i : Fin n, (π.simulateCoord P.oracle μs i).expectedCost (fun _ ↦ P.oracle) (μs i) :=
        sum_le_sum fun i _ ↦
          ciInf_le ⟨(0 : ℝ), by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩
            (⟨π.simulateCoord P.oracle μs i, hsim_feas i⟩ : P.feasible ε)
    _ = π.expectedCost (fun j ↦ P.oracle.onCoord j) (piProb μs) :=
        π.sum_expectedCost_simulateCoord P.oracle μs
    _ = π.expectedCost (fun j ↦ P.oracle.onCoord j) (iidProb n P.dist) := by rw [hiid]

/-- **Lemma `Lem_leqn_QD`** (`Proof_additivity.tex:113–119`):
`QD̄([P_{QD}, ε]^n) ≤ n · QD̄([P_{QD}, ε])` whenever `[P_{QD}, ε] ≠ ∅`. -/
theorem lem_leqn_qd (P : QDistProblem Θ QIn QOut HOut d) (n : ℕ) {ε : ℝ}
    (hfeas : (P.feasible ε).Nonempty) :
    P.expCoord n ε ≤ (n : ℝ) * P.exp ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_mul]
    let σ₀ : DensityState (Fin 0 → HOut) := DensityState.basis Fin.elim0
    have h0 : (QuantumAlg.const σ₀ (fun _ : Fin 0 ↦ (0 : EuclideanSpace ℝ (Fin d))) :
        QOracleAlgN Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)) 0) ∈ P.feasibleCoord 0 ε :=
      fun i ↦ Fin.elim0 i
    refine (ciInf_le ⟨(0 : ℝ), by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩
      (⟨_, h0⟩ : P.feasibleCoord 0 ε)).trans ?_
    simp
  · refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hηn : 0 < η / n := div_pos hη (Nat.cast_pos.mpr hn)
    have : Nonempty (P.feasible ε) := hfeas.to_subtype
    obtain ⟨⟨π, hπ⟩, hlt⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (P.exp ε) hηn)
    have hiid : iidProb n P.dist = piProb fun _ : Fin n ↦ P.dist := iidProb_eq_piProb_q n P.dist
    have hrep_feas : π.repeatN n ∈ P.feasibleCoord n ε := fun i ↦ by
      rwa [hiid, π.distErrorProb_repeatN_coord P.oracle P.measurableSet_target i]
    calc P.expCoord n ε
        ≤ (π.repeatN n).expectedCost (fun j ↦ P.oracle.onCoord j) (iidProb n P.dist) :=
          ciInf_le ⟨(0 : ℝ), by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩
            (⟨π.repeatN n, hrep_feas⟩ : P.feasibleCoord n ε)
      _ = (n : ℝ) * π.expectedCost (fun _ ↦ P.oracle) P.dist := by
          rw [hiid, π.expectedCost_repeatN P.oracle]; simp
      _ ≤ (n : ℝ) * (P.exp ε + η / n) :=
          mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg n)
      _ = (n : ℝ) * P.exp ε + η := by
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          field_simp

/-- **Proposition `Prop_equal_QD`** (`Proof_additivity.tex:123–125`):
`QD̄([P_{QD}, ε]^n) = n · QD̄([P_{QD}, ε])` whenever `[P_{QD}, ε] ≠ ∅`. -/
theorem prop_equal_qd (P : QDistProblem Θ QIn QOut HOut d) (n : ℕ) {ε : ℝ}
    (hfeas : (P.feasible ε).Nonempty) :
    P.expCoord n ε = (n : ℝ) * P.exp ε :=
  le_antisymm (lem_leqn_qd P n hfeas) (lem_nleq_qd P n hfeas)

/-- **Lemma `Lem_nleq_QR`** (`Proof_additivity.tex:129–132`):
`n · QR̄([P_{QR}, ε]) ≤ QR̄([P_{QR}, ε]^n)` whenever `[P_{QR}, ε] ≠ ∅`. -/
theorem lem_nleq_qr [Nonempty Θ] (P : QRandProblem Θ QIn QOut HOut d) (n : ℕ) {ε : ℝ}
    (hfeas : (P.feasible ε).Nonempty) :
    (n : ℝ) * P.exp ε ≤ P.expCoord n ε := by
  obtain ⟨hdual, μ₀, hμ₀⟩ := qRandExp_eq_qRandExpDual P hfeas
  rw [hdual, ← hμ₀]
  have : Nonempty (P.feasibleCoord n ε) := (P.feasibleCoord_nonempty n hfeas).to_subtype
  have : Nonempty (ProbabilityMeasure Θ) := ⟨μ₀⟩
  unfold QRandProblem.expCoord
  refine le_ciInf fun ⟨π, hπ⟩ ↦ ?_
  let μs : Fin n → ProbabilityMeasure Θ := fun _ ↦ μ₀
  have hsim_rand : ∀ i : Fin n, π.simulateCoord P.oracle μs i ∈ P.feasible ε := fun i θ_i ↦ by
    classical
    rw [π.errorProbAt_simulateCoord P.oracle P.measurableSet_target μs i θ_i]
    have hFc := QuantumAlg.measurableSet_qCoordTarget P.measurableSet_target i
    have hupd_meas : Measurable fun θ : Fin n → Θ ↦ Function.update θ i θ_i := by
      refine measurable_pi_iff.mpr fun j ↦ ?_
      by_cases hj : j = i
      · subst hj; simp [measurable_const]
      · simpa [hj] using measurable_pi_apply j
    have hint_prod : Integrable
        (fun p : π.Seed × (Fin n → Θ) ↦
          (π.tree p.1).errorProb (fun j ↦ P.oracle.chan (Function.update p.2 i θ_i j))
            (qCoordTarget P.target i (Function.update p.2 i θ_i)) initAncilla)
        ((π.law : Measure π.Seed).prod (piProb μs : Measure (Fin n → Θ))) :=
      Integrable.mono' (integrable_const (1 : ℝ))
        ((π.measurable_joint_errorProb (fun j ↦ P.oracle.onCoord j) hFc).comp
          (measurable_fst.prodMk (hupd_meas.comp measurable_snd))).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg ((π.tree p.1).errorProb_nonneg _ _ posSemidef_initAncilla)]
          exact ((π.tree p.1).errorProb_le_trace_re _ _ posSemidef_initAncilla).trans_eq
            trace_re_initAncilla)
    have hint : Integrable
        (fun θ : Fin n → Θ ↦
          π.errorProbAt (fun j ↦ P.oracle.onCoord j) (qCoordTarget P.target i)
            (Function.update θ i θ_i))
        (piProb μs : Measure (Fin n → Θ)) :=
      hint_prod.integral_prod_right
    refine (integral_mono hint (integrable_const ε) fun θ ↦ hπ _ i).trans_eq
      (by simp [Measure.real])
  calc (n : ℝ) * (⨅ σ : P.feasible ε, σ.1.expectedCost (fun _ ↦ P.oracle) μ₀)
      = ∑ _i : Fin n, (⨅ σ : P.feasible ε, σ.1.expectedCost (fun _ ↦ P.oracle) μ₀) := by simp
    _ ≤ ∑ i : Fin n, (π.simulateCoord P.oracle μs i).expectedCost (fun _ ↦ P.oracle) (μs i) :=
        sum_le_sum fun i _ ↦
          ciInf_le ⟨(0 : ℝ), by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩
            (⟨π.simulateCoord P.oracle μs i, hsim_rand i⟩ : P.feasible ε)
    _ = π.expectedCost (fun j ↦ P.oracle.onCoord j) (piProb μs) :=
        π.sum_expectedCost_simulateCoord P.oracle μs
    _ ≤ ⨆ μ : Fin n → ProbabilityMeasure Θ,
          π.expectedCost (fun j ↦ P.oracle.onCoord j) (piProb μ) :=
        le_ciSup
          (f := fun μ : Fin n → ProbabilityMeasure Θ ↦
            π.expectedCost (fun j ↦ P.oracle.onCoord j) (piProb μ))
          ⟨(π.worstCost : ℝ), by
            rintro _ ⟨μ, rfl⟩; exact π.expectedCost_le_worstCost _ (piProb μ)⟩ μs

/-- **Lemma `Lem_leqn_QR`** (`Proof_additivity.tex:134–137`):
`QR̄([P_{QR}, ε]^n) ≤ n · QR̄([P_{QR}, ε])` whenever `[P_{QR}, ε] ≠ ∅`. -/
theorem lem_leqn_qr [Nonempty Θ] (P : QRandProblem Θ QIn QOut HOut d) (n : ℕ) {ε : ℝ}
    (hfeas : (P.feasible ε).Nonempty) :
    P.expCoord n ε ≤ (n : ℝ) * P.exp ε := by
  have : Nonempty (ProbabilityMeasure Θ) := ⟨diracProb (Classical.arbitrary Θ)⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_mul]
    let σ₀ : DensityState (Fin 0 → HOut) := DensityState.basis Fin.elim0
    have h0 : (QuantumAlg.const σ₀ (fun _ : Fin 0 ↦ (0 : EuclideanSpace ℝ (Fin d))) :
        QOracleAlgN Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)) 0) ∈ P.feasibleCoord 0 ε :=
      fun _ i ↦ Fin.elim0 i
    refine (ciInf_le ⟨(0 : ℝ), by
      rintro _ ⟨σ, rfl⟩; exact Real.iSup_nonneg fun _ ↦ σ.1.expectedCost_nonneg _ _⟩
      (⟨_, h0⟩ : P.feasibleCoord 0 ε)).trans ?_
    exact ciSup_le fun _ ↦ by simp
  · refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hηn : 0 < η / n := div_pos hη (Nat.cast_pos.mpr hn)
    have : Nonempty (P.feasible ε) := hfeas.to_subtype
    obtain ⟨⟨π, hπ⟩, hlt⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (P.exp ε) hηn)
    have hrep_feas : π.repeatN n ∈ P.feasibleCoord n ε := fun θ i ↦ by
      rw [π.errorProbAt_repeatN_coord P.oracle P.measurableSet_target i θ]
      exact hπ (θ i)
    have hsup_le :
        (⨆ μ : Fin n → ProbabilityMeasure Θ,
          (π.repeatN n).expectedCost (fun j ↦ P.oracle.onCoord j) (piProb μ)) ≤
        (n : ℝ) * (P.exp ε + η / n) := by
      refine ciSup_le fun μ ↦ ?_
      rw [π.expectedCost_repeatN P.oracle μ]
      calc ∑ i : Fin n, π.expectedCost (fun _ ↦ P.oracle) (μ i)
          ≤ ∑ _i : Fin n, (P.exp ε + η / n) := sum_le_sum fun i _ ↦
            (le_ciSup ⟨(π.worstCost : ℝ), by
              rintro _ ⟨ν, rfl⟩; exact π.expectedCost_le_worstCost _ _⟩ (μ i)).trans hlt.le
        _ = (n : ℝ) * (P.exp ε + η / n) := by simp only [sum_const, card_fin, nsmul_eq_mul]
    calc P.expCoord n ε
        ≤ ⨆ μ : Fin n → ProbabilityMeasure Θ,
            (π.repeatN n).expectedCost (fun j ↦ P.oracle.onCoord j) (piProb μ) :=
          ciInf_le ⟨(0 : ℝ), by
            rintro _ ⟨σ, rfl⟩; exact Real.iSup_nonneg fun _ ↦ σ.1.expectedCost_nonneg _ _⟩
            (⟨π.repeatN n, hrep_feas⟩ : P.feasibleCoord n ε)
      _ ≤ (n : ℝ) * (P.exp ε + η / n) := hsup_le
      _ = (n : ℝ) * P.exp ε + η := by
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          field_simp

/-- **Proposition `Prop_equal_QR`** (`Proof_additivity.tex:139–141`):
`QR̄([P_{QR}, ε]^n) = n · QR̄([P_{QR}, ε])` whenever `[P_{QR}, ε] ≠ ∅`. -/
theorem prop_equal_qr [Nonempty Θ] (P : QRandProblem Θ QIn QOut HOut d) (n : ℕ) {ε : ℝ}
    (hfeas : (P.feasible ε).Nonempty) :
    P.expCoord n ε = (n : ℝ) * P.exp ε :=
  le_antisymm (lem_leqn_qr P n hfeas) (lem_nleq_qr P n hfeas)

end QuantumAdditivity

/-! ### Section 5 (Positive Error): Quantum Convexity and Continuity on `(0, ∞)` -/

section QuantumContinuityPos

variable {Θ : Type u} {QIn : Type v} {QOut : Type v'} {HOut : Type z} {d : ℕ}
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [Fintype QIn] [DecidableEq QIn] [Fintype QOut]
  [Fintype HOut] [DecidableEq HOut] [Nonempty HOut] [NeZero d]

/-- `ε ↦ QD̄([P_{QD}, ε])` is convex on `(0, ∞)` (`Proof_continuity.tex:178–187`). -/
theorem convexOn_qDistExp (P : QDistProblem Θ QIn QOut HOut d) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) P.exp := by
  refine ⟨convex_Ioi 0, fun ε₁ hε₁ ε₂ hε₂ a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  have ha1 : a ≤ 1 := by linarith
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have : Nonempty (P.feasible ε₁) := Set.Nonempty.to_subtype (P.feasible_pos ε₁ hε₁)
  have : Nonempty (P.feasible ε₂) := Set.Nonempty.to_subtype (P.feasible_pos ε₂ hε₂)
  obtain ⟨⟨π₁, hπ₁⟩, h₁⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (P.exp ε₁) hη)
  obtain ⟨⟨π₂, hπ₂⟩, h₂⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (P.exp ε₂) hη)
  let σ := QuantumAlg.mixTwo π₁ π₂ ha ha1
  have hσ_feas : σ ∈ P.feasible (a * ε₁ + b * ε₂) := by
    change σ.distErrorProb (fun _ ↦ P.oracle) P.target P.dist ≤ a * ε₁ + b * ε₂
    rw [QuantumAlg.distErrorProb_mixTwo π₁ π₂ ha ha1 (fun _ ↦ P.oracle) P.measurableSet_target
      P.dist, ← hb_eq]
    exact add_le_add (mul_le_mul_of_nonneg_left hπ₁ ha) (mul_le_mul_of_nonneg_left hπ₂ hb)
  calc P.exp (a * ε₁ + b * ε₂)
      ≤ σ.expectedCost (fun _ ↦ P.oracle) P.dist :=
        ciInf_le ⟨(0 : ℝ), by rintro _ ⟨τ, rfl⟩; exact τ.1.expectedCost_nonneg _ _⟩
          (⟨σ, hσ_feas⟩ : P.feasible (a * ε₁ + b * ε₂))
    _ = a * π₁.expectedCost (fun _ ↦ P.oracle) P.dist +
          b * π₂.expectedCost (fun _ ↦ P.oracle) P.dist := by
        rw [QuantumAlg.expectedCost_mixTwo, ← hb_eq]
    _ ≤ a * (P.exp ε₁ + η) + b * (P.exp ε₂ + η) :=
        add_le_add (mul_le_mul_of_nonneg_left h₁.le ha) (mul_le_mul_of_nonneg_left h₂.le hb)
    _ = a * P.exp ε₁ + b * P.exp ε₂ + η := by linear_combination η * hab

/-- **Lemma `Lem_conti_QD`** (`Proof_continuity.tex:178–187`):
For every `ε > 0`, `ε' ↦ QD̄([P_{QD}, ε'])` is continuous at `ε`. -/
theorem lem_conti_qd (P : QDistProblem Θ QIn QOut HOut d) {ε : ℝ} (hε : 0 < ε) :
    ContinuousAt P.exp ε := by
  have hcont := (convexOn_qDistExp P).continuousOn_interior
  rw [isOpen_Ioi.interior_eq] at hcont
  exact hcont.continuousAt (isOpen_Ioi.mem_nhds hε)

/-- `ε ↦ QR̄([P_{QR}, ε])` is convex on `(0, ∞)` (`Proof_continuity.tex:208–214`). -/
theorem convexOn_qRandExp [Nonempty Θ] (P : QRandProblem Θ QIn QOut HOut d) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) P.exp := by
  have : Nonempty (ProbabilityMeasure Θ) := ⟨diracProb (Classical.arbitrary Θ)⟩
  refine ⟨convex_Ioi 0, fun ε₁ hε₁ ε₂ hε₂ a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  have ha1 : a ≤ 1 := by linarith
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have : Nonempty (P.feasible ε₁) := Set.Nonempty.to_subtype (P.feasible_pos ε₁ hε₁)
  have : Nonempty (P.feasible ε₂) := Set.Nonempty.to_subtype (P.feasible_pos ε₂ hε₂)
  obtain ⟨⟨π₁, hπ₁⟩, h₁⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (P.exp ε₁) hη)
  obtain ⟨⟨π₂, hπ₂⟩, h₂⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (P.exp ε₂) hη)
  let σ := QuantumAlg.mixTwo π₁ π₂ ha ha1
  have hσ_feas : σ ∈ P.feasible (a * ε₁ + b * ε₂) := fun θ ↦ by
    rw [QuantumAlg.errorProbAt_mixTwo π₁ π₂ ha ha1 (fun _ ↦ P.oracle) P.measurableSet_target θ,
      ← hb_eq]
    exact add_le_add (mul_le_mul_of_nonneg_left (hπ₁ θ) ha) (mul_le_mul_of_nonneg_left (hπ₂ θ) hb)
  calc P.exp (a * ε₁ + b * ε₂)
      ≤ ⨆ μ : ProbabilityMeasure Θ, σ.expectedCost (fun _ ↦ P.oracle) μ :=
        ciInf_le ⟨(0 : ℝ), by
          rintro _ ⟨τ, rfl⟩; exact Real.iSup_nonneg fun _ ↦ τ.1.expectedCost_nonneg _ _⟩
          (⟨σ, hσ_feas⟩ : P.feasible (a * ε₁ + b * ε₂))
    _ ≤ a * (P.exp ε₁ + η) + b * (P.exp ε₂ + η) := ciSup_le fun μ ↦ by
        rw [QuantumAlg.expectedCost_mixTwo π₁ π₂ ha ha1 _ μ, ← hb_eq]
        have hm₁ : π₁.expectedCost (fun _ ↦ P.oracle) μ ≤ P.exp ε₁ + η :=
          (le_ciSup ⟨(π₁.worstCost : ℝ), by
            rintro _ ⟨ν, rfl⟩; exact π₁.expectedCost_le_worstCost _ _⟩ μ).trans h₁.le
        have hm₂ : π₂.expectedCost (fun _ ↦ P.oracle) μ ≤ P.exp ε₂ + η :=
          (le_ciSup ⟨(π₂.worstCost : ℝ), by
            rintro _ ⟨ν, rfl⟩; exact π₂.expectedCost_le_worstCost _ _⟩ μ).trans h₂.le
        exact add_le_add (mul_le_mul_of_nonneg_left hm₁ ha) (mul_le_mul_of_nonneg_left hm₂ hb)
    _ = a * P.exp ε₁ + b * P.exp ε₂ + η := by linear_combination η * hab

/-- **Lemma `Lem_conti_QR`** (`Proof_continuity.tex:208–214`; note typo `R̄([P_R, ε])` on RHS of
`Proof_continuity.tex:212` for `QR̄([P_{QR}, ε])`):
For every `ε > 0`, `ε' ↦ QR̄([P_{QR}, ε'])` is continuous at `ε`. -/
theorem lem_conti_qr [Nonempty Θ] (P : QRandProblem Θ QIn QOut HOut d) {ε : ℝ} (hε : 0 < ε) :
    ContinuousAt P.exp ε := by
  have hcont := (convexOn_qRandExp P).continuousOn_interior
  rw [isOpen_Ioi.interior_eq] at hcont
  exact hcont.continuousAt (isOpen_Ioi.mem_nhds hε)

end QuantumContinuityPos

/-! ### Section 6: Asymptotically Optimal Quantum Worst-Case Algorithms -/

section QuantumAlgorithms

variable {Θ : Type u} {QIn : Type v} {QOut : Type v'} {HOut : Type z} {d : ℕ}
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [Fintype QIn] [DecidableEq QIn] [Fintype QOut]
  [Fintype HOut] [DecidableEq HOut] [Nonempty HOut] [NeZero d]

omit [MetricSpace Θ] [CompactSpace Θ] [BorelSpace Θ] in
private theorem piProb_dirac_q {n : ℕ} (θ : Fin n → Θ) :
    (piProb (fun i ↦ diracProb (θ i)) : Measure (Fin n → Θ)) = Measure.dirac θ := by
  rw [coe_piProb]
  simp_rw [coe_diracProb]
  apply Measure.pi_eq
  intro s hs
  classical
  rw [Measure.dirac_apply' θ (MeasurableSet.univ_pi hs)]
  by_cases h : ∀ i, θ i ∈ s i
  · rw [Set.indicator_of_mem (by simpa using h) (1 : (Fin n → Θ) → ℝ≥0∞)]
    symm
    refine prod_eq_one fun i _ ↦ ?_
    rw [Measure.dirac_apply' (θ i) (hs i)]
    exact Set.indicator_of_mem (h i) (1 : Θ → ℝ≥0∞)
  · push Not at h
    obtain ⟨i₀, hi₀⟩ := h
    rw [Set.indicator_of_notMem
      (by simp only [Set.mem_pi, Set.mem_univ, forall_const, not_forall]; exact ⟨i₀, hi₀⟩)
      (1 : (Fin n → Θ) → ℝ≥0∞)]
    symm
    refine Finset.prod_eq_zero (mem_univ i₀) ?_
    rw [Measure.dirac_apply' (θ i₀) (hs i₀)]
    exact Set.indicator_of_notMem hi₀ (1 : Θ → ℝ≥0∞)

private theorem exists_qChebyshev_schedule {B : ℕ → ℕ} :
    ∃ (kOf : ℕ → ℕ),
      (∀ n : ℕ, 1 ≤ n → (B 0 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) →
        (B (kOf n) : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((kOf n : ℝ) + 1)) atTop (𝓝 0) := by
  classical
  let S : ℕ → Finset ℕ := fun n ↦
    (range (n + 1)).filter fun k ↦ (B k : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ)
  let kOf : ℕ → ℕ := fun n ↦ if h : (S n).Nonempty then (S n).max' h else 0
  refine ⟨kOf, fun n _ h0 ↦ ?_, ?_⟩
  · have hmem0 : 0 ∈ S n := mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ n), h0⟩
    have hne : (S n).Nonempty := ⟨0, hmem0⟩
    simpa [kOf, hne] using (mem_filter.mp (Finset.max'_mem (S n) hne)).2
  · rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / η)
    let M : ℕ := (range (K + 1)).sup B
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((M : ℝ) ^ 4)
    refine ⟨max K (max N₁ 1), fun n hn ↦ ?_⟩
    have hnK : K ≤ n := (le_max_left _ _).trans hn
    have hnN : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hMK : (B K : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      have hBM : (B K : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast le_sup (f := B) (mem_range.mpr (Nat.lt_succ_self K))
      have hM4 : (M : ℝ) ^ 4 ≤ (n : ℝ) := hN₁.le.trans (by exact_mod_cast hnN)
      have hMr : (M : ℝ) = ((M : ℝ) ^ 4) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast (M : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg M)]
        norm_num
      exact hBM.trans (hMr.trans_le (Real.rpow_le_rpow (by positivity) hM4 (by norm_num)))
    have hK_mem : K ∈ S n := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hnK), hMK⟩
    have hne : (S n).Nonempty := ⟨K, hK_mem⟩
    have hK_le : (K : ℝ) ≤ (kOf n : ℝ) := by
      simp only [kOf, hne, ↓reduceDIte]
      exact_mod_cast Finset.le_max' (S n) K hK_mem
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    have hK_pos : 0 < (K : ℝ) := lt_trans (div_pos zero_lt_one hη) hK
    calc (1 : ℝ) / ((kOf n : ℝ) + 1)
        ≤ 1 / (K : ℝ) := one_div_le_one_div_of_le hK_pos (by linarith)
      _ < η := (div_lt_iff₀ hK_pos).mpr (by have := (div_lt_iff₀ hη).mp hK; linarith)

private theorem tendsto_q_rpow_neg_eighth :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop

omit [DecidableEq HOut] [Nonempty HOut] [NeZero d] in
private theorem qVarianceCost_le_bound_sq
    (π : QOracleAlg Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)))
    (E : QuantumOracle Θ QIn QOut) (μ : ProbabilityMeasure Θ) :
    π.varianceCost (fun _ ↦ E) μ ≤ (π.bound : ℝ) ^ 2 := by
  have hsq : π.expectedSqCost (fun _ ↦ E) μ ≤ (π.bound : ℝ) ^ 2 := by
    have hat : ∀ θ, π.expectedSqCostAt (fun _ ↦ E) θ ≤ (π.bound : ℝ) ^ 2 := fun θ ↦ by
      rw [QuantumAlg.expectedSqCostAt_eq_sum]
      calc ∑ k ∈ range (π.bound + 1), (k : ℝ) ^ 2 * π.stepProbAt (fun _ ↦ E) θ k
          ≤ ∑ k ∈ range (π.bound + 1), (π.bound : ℝ) ^ 2 * π.stepProbAt (fun _ ↦ E) θ k :=
            sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (Nat.cast_nonneg k)
                (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk)) 2)
              (π.stepProbAt_nonneg (fun _ ↦ E) θ k)
        _ = (π.bound : ℝ) ^ 2 := by rw [← mul_sum, π.sum_stepProbAt, mul_one]
    rw [QuantumAlg.expectedSqCost_eq_integral]
    calc ∫ θ, π.expectedSqCostAt (fun _ ↦ E) θ ∂(μ : Measure Θ)
        ≤ ∫ _θ, (π.bound : ℝ) ^ 2 ∂(μ : Measure Θ) :=
          integral_mono ((π.continuous_expectedSqCostAt _).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) (integrable_const _) hat
      _ = (π.bound : ℝ) ^ 2 := by simp [Measure.real]
  rw [QuantumAlg.varianceCost_eq_sub]
  linarith [sq_nonneg (π.expectedCost (fun _ ↦ E) μ)]

private theorem q_rpow_tail_bound {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : b ≤ (n : ℝ) ^ (1 / 4 : ℝ)) :
    (n : ℝ) * b ^ 2 / ((n : ℝ) ^ (7 / 8 : ℝ)) ^ 2 ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hb2 : b ^ 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    calc b ^ 2 ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hb0 hb 2
      _ = (n : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
          norm_num
  have hden : ((n : ℝ) ^ (7 / 8 : ℝ)) ^ 2 = (n : ℝ) ^ (7 / 4 : ℝ) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (7 / 8 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
    norm_num
  rw [hden]
  calc (n : ℝ) * b ^ 2 / (n : ℝ) ^ (7 / 4 : ℝ)
      ≤ (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (7 / 4 : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb2 hn_pos.le) (by positivity)
    _ = (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [mul_comm, ← Real.rpow_add_one hn_pos.ne', ← Real.rpow_sub hn_pos]
        norm_num

private theorem lem_algo_qd_aux (P : QDistProblem Θ QIn QOut HOut d) {β α : ℝ}
    (hfeas : (P.feasible β).Nonempty) (hα : 0 < α) :
    ∃ (πs : ∀ n : ℕ, QOracleAlgN Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)) n) (err : ℕ → ℝ),
      (∀ n, πs n ∈ P.feasibleCoord n (β + α)) ∧
      (β = 0 → ∀ n, πs n ∈ P.feasibleJoint n α) ∧
      (∀ n : ℕ, 1 ≤ n → ((πs n).worstCost : ℝ) / n ≤ P.exp β + err n) ∧
      Tendsto err atTop (𝓝 0) := by
  classical
  have : Nonempty (P.feasible β) := hfeas.to_subtype
  let h₀ : HOut := Classical.arbitrary HOut
  let σdflt : ∀ n : ℕ, DensityState (Fin n → HOut) := fun n ↦ DensityState.basis fun _ ↦ h₀
  have hchoose : ∀ k : ℕ, ∃ π : QOracleAlg Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)),
      π ∈ P.feasible β ∧ π.expectedCost (fun _ ↦ P.oracle) P.dist ≤ P.exp β + 1 / ((k : ℝ) + 1) :=
    fun k ↦ by
      obtain ⟨⟨π, hπ⟩, hlt⟩ := exists_lt_of_ciInf_lt
        (lt_add_of_pos_right (P.exp β) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
      exact ⟨π, hπ, hlt.le⟩
  choose πk hπk_feas hπk_cost using hchoose
  obtain ⟨kOf, hk_bd, hk_lim⟩ := exists_qChebyshev_schedule (B := fun k ↦ (πk k).bound)
  let good : ℕ → Prop := fun n ↦
    1 ≤ n ∧ ((πk 0).bound : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) ∧ (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ α
  let cutoff : ℕ → ℕ := fun n ↦
    Nat.floor ((n : ℝ) * (P.exp β + 1 / ((kOf n : ℝ) + 1)) + (n : ℝ) ^ (7 / 8 : ℝ))
  let πs : ∀ n : ℕ, QOracleAlgN Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)) n := fun n ↦
    if good n then ((πk (kOf n)).repeatN n).truncate (σdflt n) 0 (cutoff n)
    else (πk 0).repeatN n
  let err : ℕ → ℝ := fun n ↦
    if good n then 1 / ((kOf n : ℝ) + 1) + (n : ℝ) ^ (-(1 / 8 : ℝ))
    else (((πk 0).repeatN n).worstCost : ℝ)
  have hgood_ev : ∀ᶠ n : ℕ in atTop, good n := by
    have h1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
    have h2 : ∀ᶠ n : ℕ in atTop, ((πk 0).bound : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    have h3 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ α :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).eventually (Iic_mem_nhds hα)
    filter_upwards [h1, h2, h3] with n hn1 hn2 hn3 using ⟨hn1, hn2, hn3⟩
  have htail_le : ∀ n : ℕ, good n →
      ∫ θ : Fin n → Θ, (∫ r, (((πk (kOf n)).repeatN n).tree r).tailProb
        (fun j ↦ P.oracle.chan (θ j)) initAncilla (cutoff n)
        ∂(((πk (kOf n)).repeatN n).law : Measure _))
        ∂(iidProb n P.dist : Measure (Fin n → Θ)) ≤ α := by
    rintro n ⟨hn1, hb0, hna⟩
    let ρ := πk (kOf n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hc_pos : (0 : ℝ) < (n : ℝ) ^ (7 / 8 : ℝ) := by positivity
    have hiid := iidProb_eq_piProb_q n P.dist
    have hrep_exp : (ρ.repeatN n).expectedCost (fun j ↦ P.oracle.onCoord j) (iidProb n P.dist) ≤
        (n : ℝ) * (P.exp β + 1 / ((kOf n : ℝ) + 1)) := by
      rw [hiid, ρ.expectedCost_repeatN]
      simp only [sum_const, card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hπk_cost (kOf n)) hn_pos.le
    have hBc : (ρ.repeatN n).expectedCost (fun j ↦ P.oracle.onCoord j) (iidProb n P.dist) +
        (n : ℝ) ^ (7 / 8 : ℝ) ≤ (cutoff n : ℝ) + 1 := by
      have hlt := Nat.lt_floor_add_one
        ((n : ℝ) * (P.exp β + 1 / ((kOf n : ℝ) + 1)) + (n : ℝ) ^ (7 / 8 : ℝ))
      linarith
    have hcheb := (ρ.repeatN n).integral_tailProb_le_variance_div_sq
      (fun j ↦ P.oracle.onCoord j) (iidProb n P.dist) hc_pos hBc
    have hvar : (ρ.repeatN n).varianceCost (fun j ↦ P.oracle.onCoord j) (iidProb n P.dist) ≤
        (n : ℝ) * (ρ.bound : ℝ) ^ 2 := by
      rw [hiid, ρ.varianceCost_repeatN]
      simp only [sum_const, card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (qVarianceCost_le_bound_sq ρ P.oracle P.dist) hn_pos.le
    exact hcheb.trans ((div_le_div_of_nonneg_right hvar (by positivity)).trans
      ((q_rpow_tail_bound hn1 (Nat.cast_nonneg _) (hk_bd n hn1 hb0)).trans hna))
  refine ⟨πs, err, fun n i ↦ ?_, fun hβ0 n ↦ ?_, fun n hn1 ↦ ?_, ?_⟩
  · dsimp only [πs]
    split_ifs with hg
    · refine (((πk (kOf n)).repeatN n).distErrorProb_truncate_le _
        (QuantumAlg.measurableSet_qCoordTarget P.measurableSet_target i)
        (iidProb n P.dist) (σdflt n) 0 (cutoff n)).trans ?_
      have hbase : ((πk (kOf n)).repeatN n).distErrorProb (fun j ↦ P.oracle.onCoord j)
          (qCoordTarget P.target i) (iidProb n P.dist) ≤ β := by
        rw [iidProb_eq_piProb_q, (πk (kOf n)).distErrorProb_repeatN_coord P.oracle
          P.measurableSet_target i]
        exact hπk_feas (kOf n)
      exact add_le_add hbase (htail_le n hg)
    · rw [iidProb_eq_piProb_q, (πk 0).distErrorProb_repeatN_coord P.oracle
        P.measurableSet_target i]
      exact (hπk_feas 0).trans (by linarith)
  · have hFj := QuantumAlg.measurableSet_qJointTarget P.measurableSet_target n
    have hrep0 : ∀ k : ℕ, ((πk k).repeatN n).distErrorProb (fun j ↦ P.oracle.onCoord j)
        (qJointTarget P.target n) (iidProb n P.dist) = 0 := fun k ↦ by
      refine le_antisymm ?_ (QuantumAlg.distErrorProb_nonneg _ _ _ _)
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · have h0 : (πk k).repeatN 0 ∈ P.feasibleJoint 0 0 := by
          rw [← P.feasibleCoord_zero_eq_feasibleJoint_zero 0]
          exact fun i ↦ Fin.elim0 i
        exact h0
      · refine P.feasibleCoord_div_subset_feasibleJoint hn_pos 0 fun i ↦ ?_
        simp only [zero_div]
        change ((πk k).repeatN n).distErrorProb _ _ _ ≤ 0
        rw [iidProb_eq_piProb_q, (πk k).distErrorProb_repeatN_coord P.oracle
          P.measurableSet_target i, ← hβ0]
        exact hπk_feas k
    dsimp only [πs]
    split_ifs with hg
    · refine (((πk (kOf n)).repeatN n).distErrorProb_truncate_le _ hFj
        (iidProb n P.dist) (σdflt n) 0 (cutoff n)).trans ?_
      rw [hrep0 (kOf n), zero_add]
      exact htail_le n hg
    · change ((πk 0).repeatN n).distErrorProb _ _ _ ≤ α
      rw [hrep0 0]; exact hα.le
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    dsimp only [πs, err]
    split_ifs with hg
    · have hwc : ((((πk (kOf n)).repeatN n).truncate (σdflt n) 0 (cutoff n)).worstCost : ℝ) ≤
          (n : ℝ) * (P.exp β + 1 / ((kOf n : ℝ) + 1)) + (n : ℝ) ^ (7 / 8 : ℝ) := by
        have h1 := QuantumAlg.worstCost_truncate_le ((πk (kOf n)).repeatN n)
          (σdflt n) 0 (cutoff n)
        have hnn : 0 ≤ (n : ℝ) * (P.exp β + 1 / ((kOf n : ℝ) + 1)) + (n : ℝ) ^ (7 / 8 : ℝ) :=
          add_nonneg (mul_nonneg hn_pos.le (add_nonneg (P.exp_nonneg β) (by positivity)))
            (by positivity)
        exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hnn)
      rw [div_le_iff₀ hn_pos]
      refine hwc.trans_eq ?_
      have hpow : (n : ℝ) ^ (-(1 / 8 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (7 / 8 : ℝ) := by
        rw [← Real.rpow_add_one hn_pos.ne']; norm_num
      linear_combination hpow.symm
    · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hdiv : (((πk 0).repeatN n).worstCost : ℝ) / (n : ℝ) ≤
          (((πk 0).repeatN n).worstCost : ℝ) :=
        div_le_self (Nat.cast_nonneg _) h1
      linarith [P.exp_nonneg β]
  · have hlim : Tendsto (fun n : ℕ ↦ 1 / ((kOf n : ℝ) + 1) + (n : ℝ) ^ (-(1 / 8 : ℝ)))
        atTop (𝓝 0) := by
      simpa using hk_lim.add tendsto_q_rpow_neg_eighth
    exact hlim.congr' (by filter_upwards [hgood_ev] with n hn; simp [err, hn])

/-- **Lemma `Lem_algo_QD`** (`Proof_algorithms.tex:99–111`, positive error `ε > 0`):
For every `ε > 0` and `α ∈ (0, ε)`, there exist `π_n ∈ [P_{QD}, ε]^n` satisfying
`|π_n| / n ≤ QD̄([P_{QD}, ε - α]) + o(1)`. -/
theorem lem_algo_qd (P : QDistProblem Θ QIn QOut HOut d) {ε α : ℝ} (hα0 : 0 < α) (hαε : α < ε) :
    ∃ (πs : ∀ n : ℕ, QOracleAlgN Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)) n) (err : ℕ → ℝ),
      (∀ n, πs n ∈ P.feasibleCoord n ε) ∧
      (∀ n : ℕ, 1 ≤ n → ((πs n).worstCost : ℝ) / n ≤ P.exp (ε - α) + err n) ∧
      Tendsto err atTop (𝓝 0) := by
  obtain ⟨πs, err, hcoord, _, hcost, hlim⟩ :=
    lem_algo_qd_aux P (P.feasible_pos (ε - α) (sub_pos.mpr hαε)) hα0
  exact ⟨πs, err, fun n ↦ by simpa using hcoord n, hcost, hlim⟩

/-- **Lemma `Lem_algo_QD` at `ε = 0`** (`Proof_algorithms.tex:99–111`, with `[P_{QD}, 0] ≠ ∅`):
For every `α > 0`, there exist `π_n ∈ [P_{QD}^n, α]` satisfying
`|π_n| / n ≤ QD̄([P_{QD}, 0]) + o(1)`. -/
theorem lem_algo_qd_zero (P : QDistProblem Θ QIn QOut HOut d) (hfeas0 : (P.feasible 0).Nonempty)
    {α : ℝ} (hα0 : 0 < α) :
    ∃ (πs : ∀ n : ℕ, QOracleAlgN Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)) n) (err : ℕ → ℝ),
      (∀ n, πs n ∈ P.feasibleJoint n α) ∧
      (∀ n : ℕ, 1 ≤ n → ((πs n).worstCost : ℝ) / n ≤ P.exp 0 + err n) ∧
      Tendsto err atTop (𝓝 0) := by
  obtain ⟨πs, err, _, hjoint, hcost, hlim⟩ := lem_algo_qd_aux P hfeas0 hα0
  exact ⟨πs, err, hjoint rfl, hcost, hlim⟩

private theorem lem_algo_qr_aux [Nonempty Θ] (P : QRandProblem Θ QIn QOut HOut d) {β α : ℝ}
    (hfeas : (P.feasible β).Nonempty) (hα : 0 < α) :
    ∃ (πs : ∀ n : ℕ, QOracleAlgN Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)) n) (err : ℕ → ℝ),
      (∀ n, πs n ∈ P.feasibleCoord n (β + α)) ∧
      (β = 0 → ∀ n, πs n ∈ P.feasibleJoint n α) ∧
      (∀ n : ℕ, 1 ≤ n → ((πs n).worstCost : ℝ) / n ≤ P.exp β + err n) ∧
      Tendsto err atTop (𝓝 0) := by
  classical
  have : Nonempty (P.feasible β) := hfeas.to_subtype
  have : Nonempty (ProbabilityMeasure Θ) := ⟨diracProb (Classical.arbitrary Θ)⟩
  let h₀ : HOut := Classical.arbitrary HOut
  let σdflt : ∀ n : ℕ, DensityState (Fin n → HOut) := fun n ↦ DensityState.basis fun _ ↦ h₀
  have hchoose : ∀ k : ℕ, ∃ π : QOracleAlg Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)),
      π ∈ P.feasible β ∧
        ∀ μ : ProbabilityMeasure Θ,
          π.expectedCost (fun _ ↦ P.oracle) μ ≤ P.exp β + 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨⟨π, hπ⟩, hlt⟩ := exists_lt_of_ciInf_lt
      (lt_add_of_pos_right (P.exp β) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
    exact ⟨π, hπ, fun μ ↦
      (le_ciSup ⟨(π.worstCost : ℝ), by
        rintro _ ⟨ν, rfl⟩; exact π.expectedCost_le_worstCost _ _⟩ μ).trans hlt.le⟩
  choose πk hπk_feas hπk_cost using hchoose
  obtain ⟨kOf, hk_bd, hk_lim⟩ := exists_qChebyshev_schedule (B := fun k ↦ (πk k).bound)
  let good : ℕ → Prop := fun n ↦
    1 ≤ n ∧ ((πk 0).bound : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) ∧ (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ α
  let cutoff : ℕ → ℕ := fun n ↦
    Nat.floor ((n : ℝ) * (P.exp β + 1 / ((kOf n : ℝ) + 1)) + (n : ℝ) ^ (7 / 8 : ℝ))
  let πs : ∀ n : ℕ, QOracleAlgN Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)) n := fun n ↦
    if good n then ((πk (kOf n)).repeatN n).truncate (σdflt n) 0 (cutoff n)
    else (πk 0).repeatN n
  let err : ℕ → ℝ := fun n ↦
    if good n then 1 / ((kOf n : ℝ) + 1) + (n : ℝ) ^ (-(1 / 8 : ℝ))
    else (((πk 0).repeatN n).worstCost : ℝ)
  have hgood_ev : ∀ᶠ n : ℕ in atTop, good n := by
    have h1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
    have h2 : ∀ᶠ n : ℕ in atTop, ((πk 0).bound : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    have h3 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ α :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).eventually (Iic_mem_nhds hα)
    filter_upwards [h1, h2, h3] with n hn1 hn2 hn3 using ⟨hn1, hn2, hn3⟩
  have htail_pt : ∀ (n : ℕ), good n → ∀ (θ : Fin n → Θ),
      ∫ r, (((πk (kOf n)).repeatN n).tree r).tailProb
        (fun j ↦ P.oracle.chan (θ j)) initAncilla (cutoff n)
        ∂(((πk (kOf n)).repeatN n).law : Measure _) ≤ α := by
    rintro n ⟨hn1, hb0, hna⟩ θ
    let ρ := πk (kOf n)
    let μs : Fin n → ProbabilityMeasure Θ := fun j ↦ diracProb (θ j)
    have hc_pos : (0 : ℝ) < (n : ℝ) ^ (7 / 8 : ℝ) := by positivity
    have hrep_exp : (ρ.repeatN n).expectedCost (fun j ↦ P.oracle.onCoord j) (piProb μs) ≤
        (n : ℝ) * (P.exp β + 1 / ((kOf n : ℝ) + 1)) := by
      rw [ρ.expectedCost_repeatN]
      calc ∑ j : Fin n, ρ.expectedCost (fun _ ↦ P.oracle) (μs j)
          ≤ ∑ _j : Fin n, (P.exp β + 1 / ((kOf n : ℝ) + 1)) :=
            sum_le_sum fun j _ ↦ hπk_cost (kOf n) (μs j)
        _ = (n : ℝ) * (P.exp β + 1 / ((kOf n : ℝ) + 1)) := by
            simp only [sum_const, card_fin, nsmul_eq_mul]
    have hBc : (ρ.repeatN n).expectedCost (fun j ↦ P.oracle.onCoord j) (piProb μs) +
        (n : ℝ) ^ (7 / 8 : ℝ) ≤ (cutoff n : ℝ) + 1 := by
      have hlt := Nat.lt_floor_add_one
        ((n : ℝ) * (P.exp β + 1 / ((kOf n : ℝ) + 1)) + (n : ℝ) ^ (7 / 8 : ℝ))
      linarith
    have hcheb := (ρ.repeatN n).integral_tailProb_le_variance_div_sq
      (fun j ↦ P.oracle.onCoord j) (piProb μs) hc_pos hBc
    rw [piProb_dirac_q θ, integral_dirac] at hcheb
    have hvar : (ρ.repeatN n).varianceCost (fun j ↦ P.oracle.onCoord j) (piProb μs) ≤
        (n : ℝ) * (ρ.bound : ℝ) ^ 2 := by
      rw [ρ.varianceCost_repeatN]
      calc ∑ j : Fin n, ρ.varianceCost (fun _ ↦ P.oracle) (μs j)
          ≤ ∑ _j : Fin n, (ρ.bound : ℝ) ^ 2 :=
            sum_le_sum fun j _ ↦ qVarianceCost_le_bound_sq ρ P.oracle (μs j)
        _ = (n : ℝ) * (ρ.bound : ℝ) ^ 2 := by simp
    exact hcheb.trans ((div_le_div_of_nonneg_right hvar (by positivity)).trans
      ((q_rpow_tail_bound hn1 (Nat.cast_nonneg _) (hk_bd n hn1 hb0)).trans hna))
  refine ⟨πs, err, fun n θ i ↦ ?_, fun hβ0 n θ ↦ ?_, fun n hn1 ↦ ?_, ?_⟩
  · dsimp only [πs]
    split_ifs with hg
    · refine (((πk (kOf n)).repeatN n).errorProbAt_truncate_le _
        (QuantumAlg.measurableSet_qCoordTarget P.measurableSet_target i)
        (σdflt n) 0 (cutoff n) θ).trans ?_
      rw [(πk (kOf n)).errorProbAt_repeatN_coord P.oracle P.measurableSet_target i θ]
      exact add_le_add (hπk_feas (kOf n) (θ i)) (htail_pt n hg θ)
    · rw [(πk 0).errorProbAt_repeatN_coord P.oracle P.measurableSet_target i θ]
      linarith [hπk_feas 0 (θ i)]
  · have hFj := QuantumAlg.measurableSet_qJointTarget P.measurableSet_target n
    have hrep0 : ∀ k : ℕ, ((πk k).repeatN n).errorProbAt (fun j ↦ P.oracle.onCoord j)
        (qJointTarget P.target n) θ = 0 := fun k ↦ by
      refine le_antisymm ?_ (QuantumAlg.errorProbAt_nonneg _ _ _ _)
      refine ((πk k).errorProbAt_repeatN_joint_le P.oracle P.measurableSet_target θ).trans ?_
      exact sum_nonpos fun i _ ↦ hβ0 ▸ hπk_feas k (θ i)
    dsimp only [πs]
    split_ifs with hg
    · refine (((πk (kOf n)).repeatN n).errorProbAt_truncate_le _ hFj
        (σdflt n) 0 (cutoff n) θ).trans ?_
      rw [hrep0 (kOf n), zero_add]
      exact htail_pt n hg θ
    · change ((πk 0).repeatN n).errorProbAt _ _ _ ≤ α
      rw [hrep0 0]; exact hα.le
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    dsimp only [πs, err]
    split_ifs with hg
    · have hwc : ((((πk (kOf n)).repeatN n).truncate (σdflt n) 0 (cutoff n)).worstCost : ℝ) ≤
          (n : ℝ) * (P.exp β + 1 / ((kOf n : ℝ) + 1)) + (n : ℝ) ^ (7 / 8 : ℝ) := by
        have h1 := QuantumAlg.worstCost_truncate_le ((πk (kOf n)).repeatN n)
          (σdflt n) 0 (cutoff n)
        have hnn : 0 ≤ (n : ℝ) * (P.exp β + 1 / ((kOf n : ℝ) + 1)) + (n : ℝ) ^ (7 / 8 : ℝ) :=
          add_nonneg (mul_nonneg hn_pos.le (add_nonneg (P.exp_nonneg β) (by positivity)))
            (by positivity)
        exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hnn)
      rw [div_le_iff₀ hn_pos]
      refine hwc.trans_eq ?_
      have hpow : (n : ℝ) ^ (-(1 / 8 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (7 / 8 : ℝ) := by
        rw [← Real.rpow_add_one hn_pos.ne']; norm_num
      linear_combination hpow.symm
    · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hdiv : (((πk 0).repeatN n).worstCost : ℝ) / (n : ℝ) ≤
          (((πk 0).repeatN n).worstCost : ℝ) :=
        div_le_self (Nat.cast_nonneg _) h1
      linarith [P.exp_nonneg β]
  · have hlim : Tendsto (fun n : ℕ ↦ 1 / ((kOf n : ℝ) + 1) + (n : ℝ) ^ (-(1 / 8 : ℝ)))
        atTop (𝓝 0) := by
      simpa using hk_lim.add tendsto_q_rpow_neg_eighth
    exact hlim.congr' (by filter_upwards [hgood_ev] with n hn; simp [err, hn])

/-- **Lemma `Lem_algo_QR`** (`Proof_algorithms.tex:114–126`, positive error `ε > 0`):
For every `ε > 0` and `α ∈ (0, ε)`, there exist `π_n ∈ [P_{QR}, ε]^n` satisfying
`|π_n| / n ≤ QR̄([P_{QR}, ε - α]) + o(1)`. -/
theorem lem_algo_qr [Nonempty Θ] (P : QRandProblem Θ QIn QOut HOut d)
    {ε α : ℝ} (hα0 : 0 < α) (hαε : α < ε) :
    ∃ (πs : ∀ n : ℕ, QOracleAlgN Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)) n) (err : ℕ → ℝ),
      (∀ n, πs n ∈ P.feasibleCoord n ε) ∧
      (∀ n : ℕ, 1 ≤ n → ((πs n).worstCost : ℝ) / n ≤ P.exp (ε - α) + err n) ∧
      Tendsto err atTop (𝓝 0) := by
  obtain ⟨πs, err, hcoord, _, hcost, hlim⟩ :=
    lem_algo_qr_aux P (P.feasible_pos (ε - α) (sub_pos.mpr hαε)) hα0
  exact ⟨πs, err, fun n ↦ by simpa using hcoord n, hcost, hlim⟩

/-- **Lemma `Lem_algo_QR` at `ε = 0`** (`Proof_algorithms.tex:114–126`, with `[P_{QR}, 0] ≠ ∅`):
For every `α > 0`, there exist `π_n ∈ [P_{QR}^n, α]` satisfying
`|π_n| / n ≤ QR̄([P_{QR}, 0]) + o(1)`. -/
theorem lem_algo_qr_zero [Nonempty Θ] (P : QRandProblem Θ QIn QOut HOut d)
    (hfeas0 : (P.feasible 0).Nonempty) {α : ℝ} (hα0 : 0 < α) :
    ∃ (πs : ∀ n : ℕ, QOracleAlgN Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)) n) (err : ℕ → ℝ),
      (∀ n, πs n ∈ P.feasibleJoint n α) ∧
      (∀ n : ℕ, 1 ≤ n → ((πs n).worstCost : ℝ) / n ≤ P.exp 0 + err n) ∧
      Tendsto err atTop (𝓝 0) := by
  obtain ⟨πs, err, _, hjoint, hcost, hlim⟩ := lem_algo_qr_aux P hfeas0 hα0
  exact ⟨πs, err, hjoint rfl, hcost, hlim⟩

end QuantumAlgorithms

end Papers.arxiv_2408_15570
