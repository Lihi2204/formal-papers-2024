module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih-Yu Chang, "Multivariate Mond-Pecaric
   Method with Applications to Hypercomplex Function Sobolev Embedding", arXiv:2405.17203,
   https://arxiv.org/abs/2405.17203. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.JointFunctionalCalculus
public import PaperLib.Analysis.CStarAlgebra.PositiveMapBounds
public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Topology.Order.Compact

/-!
# Shared Definitions and Functional-Calculus API for arXiv:2405.17203

Core definitions, normalized positive linear maps, Kraus map examples, hyperrectangular bounds,
probability-weighted operator averages, commuting joint functional calculus bridges, and
hypercomplex operator derivatives for the formalization of Shih-Yu Chang, *Multivariate Mond-Pecaric
Method with Applications to Hypercomplex Function Sobolev Embedding* (`arXiv:2405.17203v2`).

## Main declarations

- `IsNormalizedPosMap`, `IsNormalizedPosMap.toPositiveLinearMap`,
  `isNormalizedPosMap_of_positiveLinearMap`, `isNormalizedPosMap_krausMap`: Definition 1 and the
  Kraus conjugation channel example.
- `box`, `boxMax`, `boxMin`, `IsProbVec`, `prodWeight`: hyperrectangular domains, exact real
  extrema, probability vectors, and product weights.
- `avgOp`, `avgEval`, `avgOp_loewner_interval`, `jointSpectrum_avgOp_subset_box`, `avgEval_bounds`:
  probability-weighted averages of positive maps and affine sandwiching bounds.
- `rpow_real_smul`, `jointCfc_affine_eval`, `continuousOn_linear_sum`,
  `continuousOn_rpow_linear_sum`, `continuousOn_log_linear_sum`, `continuousOn_exp_linear_sum`,
  `rpow_jointCfc_linear_sum`, `cfcLog_jointCfc_linear_sum`, `exp_jointCfc_linear_sum`: commuting
  evaluation bridges for power, logarithmic, and exponential functionals.
- `partialDeriv`, `gradNorm`, `opAbsDeriv`, `opAbsDeriv_eq_jointCfc`,
  `cfcAbs_eq_sqrt_adjoint_comp`: hypercomplex gradient and operator absolute value definitions.

## Source correspondence

Formalizes Section 2 and the auxiliary definitions of Sections 3--5 of
`MultivariateMP_Linear_v2.tex` (`arXiv:2405.17203v2`, up to
`\end{document}` at line 949):
- `def: normalized positive linear map`: `IsNormalizedPosMap` and `PositiveLinearMap` equivalence.
- Kraus channel example (Section 2): `isNormalizedPosMap_krausMap`.
- `eq: abs operator def`, `eq1: abs der operator def`, `eq2: abs der operator def`:
  `cfcAbs_eq_sqrt_adjoint_comp`, `partialDeriv`, `gradNorm`, `opAbsDeriv`,
  `opAbsDeriv_eq_jointCfc`.

Note: `avgEval_bounds` includes pairwise commutativity `hA_comm` so multivariate functional
calculus is canonically defined (see `README.md#formalization-notes` and `Counterexamples.lean`).
-/

public section

namespace Papers.arxiv_2405_17203

open scoped ComplexStarModule

private lemma continuousOn_sum_fin {n : ℕ} (f : Fin n → (Fin n → ℝ) → ℝ)
    {S : Set (Fin n → ℝ)} (hf : ∀ i, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i : Fin n, f i x) S := by
  have hsum : ∀ s : Finset (Fin n), ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp [continuousOn_const]
    | @insert k s hk ih =>
        have heq : (fun x ↦ ∑ i ∈ insert k s, f i x) = fun x ↦ f k x + ∑ i ∈ s, f i x := by
          ext x
          exact Finset.sum_insert hk
        rw [heq]
        exact (hf k).add ih
  exact hsum Finset.univ

section NormalizedPositiveMaps

section BasicDefs

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- A map between bounded operator algebras `B(H)` and `B(K)` is a normalized positive linear
map if it is `ℂ`-linear, order-preserving in the Loewner order, and maps `1` to `1`. -/
def IsNormalizedPosMap (Φ : (H →L[ℂ] H) → (K →L[ℂ] K)) : Prop :=
  (∀ (a b : ℂ) (X Y : H →L[ℂ] H), Φ (a • X + b • Y) = a • Φ X + b • Φ Y) ∧
    (∀ X Y : H →L[ℂ] H, Y ≤ X → Φ Y ≤ Φ X) ∧ Φ 1 = 1

/-- Definitional characterization of `IsNormalizedPosMap`. -/
theorem isNormalizedPosMap_def (Φ : (H →L[ℂ] H) → (K →L[ℂ] K)) :
    IsNormalizedPosMap Φ ↔
      (∀ (a b : ℂ) (X Y : H →L[ℂ] H), Φ (a • X + b • Y) = a • Φ X + b • Φ Y) ∧
        (∀ X Y : H →L[ℂ] H, Y ≤ X → Φ Y ≤ Φ X) ∧ Φ 1 = 1 := by
  exact Iff.rfl

/-- View an `IsNormalizedPosMap` as a canonical `PositiveLinearMap`. -/
def IsNormalizedPosMap.toPositiveLinearMap {Φ : (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hΦ : IsNormalizedPosMap Φ) : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K) where
  toFun := Φ
  map_add' X Y := by simpa only [one_smul] using hΦ.1 1 1 X Y
  map_smul' c X := by simpa only [zero_smul, add_zero, RingHom.id_apply] using hΦ.1 c 0 X 0
  monotone' X Y hXY := hΦ.2.1 Y X hXY

/-- Evaluation lemma for `IsNormalizedPosMap.toPositiveLinearMap`. -/
@[simp, grind =]
theorem IsNormalizedPosMap.toPositiveLinearMap_apply {Φ : (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hΦ : IsNormalizedPosMap Φ) (X : H →L[ℂ] H) :
    hΦ.toPositiveLinearMap X = Φ X := by rfl

/-- Unitality of `IsNormalizedPosMap.toPositiveLinearMap`. -/
theorem IsNormalizedPosMap.toPositiveLinearMap_one {Φ : (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hΦ : IsNormalizedPosMap Φ) : hΦ.toPositiveLinearMap 1 = 1 := by
  exact hΦ.2.2

/-- A unital `PositiveLinearMap` satisfies `IsNormalizedPosMap`. -/
theorem isNormalizedPosMap_of_positiveLinearMap (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K))
    (h1 : Φ 1 = 1) : IsNormalizedPosMap Φ := by
  refine ⟨fun a b X Y ↦ ?_, fun X Y hXY ↦ OrderHomClass.mono Φ hXY, h1⟩
  rw [map_add, map_smul, map_smul]

/-- Characterization of `IsNormalizedPosMap` in terms of `PositiveLinearMap` and unitality. -/
theorem isNormalizedPosMap_iff_positiveLinearMap (Φ : (H →L[ℂ] H) → (K →L[ℂ] K)) :
    IsNormalizedPosMap Φ ↔
      ∃ Ψ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K), (∀ X, Ψ X = Φ X) ∧ Ψ 1 = 1 :=
  ⟨fun h ↦ ⟨h.toPositiveLinearMap, fun _ ↦ rfl, h.toPositiveLinearMap_one⟩, fun ⟨Ψ, hΨ, h1⟩ ↦ by
    have hnorm := isNormalizedPosMap_of_positiveLinearMap Ψ h1
    simpa only [funext hΨ] using hnorm⟩

end BasicDefs

section KrausExample

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Kraus conjugation map `X ↦ ∑ i, (V i).adjoint ∘L X ∘L V i` is a normalized positive linear
map whenever `∑ i, (V i).adjoint ∘L V i = 1`. -/
theorem isNormalizedPosMap_krausMap {m : ℕ} (V : Fin m → H →L[ℂ] H)
    (hV : ∑ i : Fin m, (V i).adjoint ∘L V i = 1) :
    PositiveLinearMap.krausMap Finset.univ V 1 = 1 ∧
      IsNormalizedPosMap (fun X ↦ PositiveLinearMap.krausMap Finset.univ V X) := by
  have h1 : PositiveLinearMap.krausMap Finset.univ V 1 = 1 := by
    rw [PositiveLinearMap.krausMap_one, hV]
  exact ⟨h1, isNormalizedPosMap_of_positiveLinearMap (PositiveLinearMap.krausMap Finset.univ V) h1⟩

end KrausExample

end NormalizedPositiveMaps

section HyperrectangleAndWeights

/-- Closed hyperrectangular product `×_{i=1}^n [m_i, M_i]` in `Fin n → ℝ`. -/
def box {n : ℕ} (m M : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun i ↦ Set.Icc (m i) (M i)

/-- Definitional equation for `box`. -/
theorem box_def {n : ℕ} (m M : Fin n → ℝ) :
    box m M = Set.pi Set.univ fun i ↦ Set.Icc (m i) (M i) := by rfl

/-- Membership characterization for `box`. -/
@[simp, grind =]
theorem mem_box_iff {n : ℕ} (m M x : Fin n → ℝ) :
    x ∈ box m M ↔ ∀ i, m i ≤ x i ∧ x i ≤ M i := by
  simp only [box_def, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]

/-- `box m M` is nonempty whenever `m i ≤ M i` for all `i`. -/
theorem box_nonempty {n : ℕ} {m M : Fin n → ℝ} (hmM : ∀ i, m i ≤ M i) : (box m M).Nonempty :=
  ⟨m, (mem_box_iff m M m).mpr fun i ↦ ⟨le_rfl, hmM i⟩⟩

/-- `box m M` is compact in `Fin n → ℝ`. -/
theorem isCompact_box {n : ℕ} (m M : Fin n → ℝ) : IsCompact (box m M) := by
  rw [box_def]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Maximum of a real-valued function on `box m M`. -/
noncomputable def boxMax {n : ℕ} (h : (Fin n → ℝ) → ℝ) (m M : Fin n → ℝ) : ℝ :=
  sSup (h '' box m M)

/-- Minimum of a real-valued function on `box m M`. -/
noncomputable def boxMin {n : ℕ} (h : (Fin n → ℝ) → ℝ) (m M : Fin n → ℝ) : ℝ :=
  sInf (h '' box m M)

/-- Definitional equation for `boxMax`. -/
theorem boxMax_def {n : ℕ} (h : (Fin n → ℝ) → ℝ) (m M : Fin n → ℝ) :
    boxMax h m M = sSup (h '' box m M) := by rfl

/-- Definitional equation for `boxMin`. -/
theorem boxMin_def {n : ℕ} (h : (Fin n → ℝ) → ℝ) (m M : Fin n → ℝ) :
    boxMin h m M = sInf (h '' box m M) := by rfl

/-- Pointwise upper bound by `boxMax` for continuous functions on `box m M`. -/
theorem le_boxMax {n : ℕ} {h : (Fin n → ℝ) → ℝ} {m M : Fin n → ℝ}
    (hh : ContinuousOn h (box m M)) {x : Fin n → ℝ} (hx : x ∈ box m M) :
    h x ≤ boxMax h m M := by
  rw [boxMax_def]
  exact le_csSup ((isCompact_box m M).image_of_continuousOn hh).bddAbove ⟨x, hx, rfl⟩

/-- Pointwise lower bound by `boxMin` for continuous functions on `box m M`. -/
theorem boxMin_le {n : ℕ} {h : (Fin n → ℝ) → ℝ} {m M : Fin n → ℝ}
    (hh : ContinuousOn h (box m M)) {x : Fin n → ℝ} (hx : x ∈ box m M) :
    boxMin h m M ≤ h x := by
  rw [boxMin_def]
  exact csInf_le ((isCompact_box m M).image_of_continuousOn hh).bddBelow ⟨x, hx, rfl⟩

/-- Attainment of `boxMax` when `m i ≤ M i` for all `i`. -/
theorem exists_eq_boxMax {n : ℕ} {h : (Fin n → ℝ) → ℝ} {m M : Fin n → ℝ}
    (hmM : ∀ i, m i ≤ M i) (hh : ContinuousOn h (box m M)) :
    ∃ x ∈ box m M, h x = boxMax h m M := by
  obtain ⟨x, hx, hmax⟩ := (isCompact_box m M).exists_isMaxOn (box_nonempty hmM) hh
  refine ⟨x, hx, le_antisymm (le_boxMax hh hx) ?_⟩
  rw [boxMax_def]
  exact csSup_le ((box_nonempty hmM).image h) fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ hmax hy

/-- Attainment of `boxMin` when `m i ≤ M i` for all `i`. -/
theorem exists_eq_boxMin {n : ℕ} {h : (Fin n → ℝ) → ℝ} {m M : Fin n → ℝ}
    (hmM : ∀ i, m i ≤ M i) (hh : ContinuousOn h (box m M)) :
    ∃ x ∈ box m M, h x = boxMin h m M := by
  obtain ⟨x, hx, hmin⟩ := (isCompact_box m M).exists_isMinOn (box_nonempty hmM) hh
  refine ⟨x, hx, le_antisymm ?_ (boxMin_le hh hx)⟩
  rw [boxMin_def]
  exact le_csInf ((box_nonempty hmM).image h) fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ hmin hy

/-- `w : Fin m → ℝ` is a probability vector if its entries are nonnegative and sum to `1`. -/
def IsProbVec {m : ℕ} (w : Fin m → ℝ) : Prop :=
  (∀ l, 0 ≤ w l) ∧ ∑ l, w l = 1

/-- Definitional equation for `IsProbVec`. -/
theorem isProbVec_def {m : ℕ} (w : Fin m → ℝ) :
    IsProbVec w ↔ (∀ l, 0 ≤ w l) ∧ ∑ l, w l = 1 := by exact Iff.rfl

/-- Characterization of `IsProbVec`. -/
@[simp, grind =]
theorem isProbVec_iff {m : ℕ} (w : Fin m → ℝ) :
    IsProbVec w ↔ (∀ l, 0 ≤ w l) ∧ ∑ l, w l = 1 := by exact Iff.rfl

/-- Product weight `w_1(j_1) * ... * w_n(j_n)` on multi-indices. -/
noncomputable def prodWeight {n : ℕ} {k : Fin n → ℕ} (w : (i : Fin n) → Fin (k i) → ℝ)
    (j : (i : Fin n) → Fin (k i)) : ℝ :=
  ∏ i : Fin n, w i (j i)

/-- Definitional equation for `prodWeight`. -/
theorem prodWeight_def {n : ℕ} {k : Fin n → ℕ} (w : (i : Fin n) → Fin (k i) → ℝ) :
    prodWeight w = fun j ↦ ∏ i : Fin n, w i (j i) := by rfl

/-- Evaluation lemma for `prodWeight`. -/
@[simp, grind =]
theorem prodWeight_apply {n : ℕ} {k : Fin n → ℕ} (w : (i : Fin n) → Fin (k i) → ℝ)
    (j : (i : Fin n) → Fin (k i)) : prodWeight w j = ∏ i : Fin n, w i (j i) := by rfl

/-- Nonnegativity of `prodWeight` for probability vectors. -/
theorem prodWeight_nonneg {n : ℕ} {k : Fin n → ℕ} {w : (i : Fin n) → Fin (k i) → ℝ}
    (hw : ∀ i, IsProbVec (w i)) (j : (i : Fin n) → Fin (k i)) : 0 ≤ prodWeight w j := by
  rw [prodWeight_apply]
  exact Finset.prod_nonneg fun i _ ↦ ((isProbVec_iff _).mp (hw i)).1 (j i)

/-- Total sum of `prodWeight` over all multi-indices equals `1`. -/
theorem sum_prodWeight_eq_one {n : ℕ} {k : Fin n → ℕ} {w : (i : Fin n) → Fin (k i) → ℝ}
    (hw : ∀ i, IsProbVec (w i)) : ∑ j : (i : Fin n) → Fin (k i), prodWeight w j = 1 := by
  simp only [prodWeight_apply]
  rw [← Fintype.prod_sum fun i l ↦ w i l]
  exact Finset.prod_eq_one fun i _ ↦ ((isProbVec_iff _).mp (hw i)).2

end HyperrectangleAndWeights

section OperatorAverages

section AvgDefs

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Weighted positive-map average `∑ j, w(j) • Φ_j(A_{i, j_i})` in `B(K)`. -/
noncomputable def avgOp {n : ℕ} {k : Fin n → ℕ} (A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H))
    (Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)))
    (w : (i : Fin n) → Fin (k i) → ℝ) (i : Fin n) : K →L[ℂ] K :=
  ∑ j : (i' : Fin n) → Fin (k i'), prodWeight w j • Φ j (A i (j i))

/-- Definitional equation for `avgOp`. -/
theorem avgOp_def {n : ℕ} {k : Fin n → ℕ} (A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H))
    (Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)))
    (w : (i : Fin n) → Fin (k i) → ℝ) :
    avgOp A Φ w = fun i ↦ ∑ j, prodWeight w j • Φ j (A i (j i)) := by rfl

/-- Evaluation formula for `avgOp`. -/
@[simp, grind =]
theorem avgOp_apply {n : ℕ} {k : Fin n → ℕ} (A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H))
    (Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)))
    (w : (i : Fin n) → Fin (k i) → ℝ) (i : Fin n) :
    avgOp A Φ w i = ∑ j, prodWeight w j • Φ j (A i (j i)) := by rfl

end AvgDefs

section AvgEvalDef

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Weighted positive-map average of joint functional calculus evaluations
`∑ j, w(j) • Φ_j(f(A_{j_1}, ..., A_{j_n}))`. -/
noncomputable def avgEval {n : ℕ} {k : Fin n → ℕ} (f : (Fin n → ℝ) → ℝ)
    (A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H))
    (Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)))
    (w : (i : Fin n) → Fin (k i) → ℝ) : K →L[ℂ] K :=
  ∑ j : (i : Fin n) → Fin (k i),
    prodWeight w j • Φ j (CStarAlgebra.jointCfc f fun i ↦ A i (j i))

/-- Definitional equation for `avgEval`. -/
theorem avgEval_def {n : ℕ} {k : Fin n → ℕ} (f : (Fin n → ℝ) → ℝ)
    (A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H))
    (Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)))
    (w : (i : Fin n) → Fin (k i) → ℝ) :
    avgEval f A Φ w =
      ∑ j, prodWeight w j • Φ j (CStarAlgebra.jointCfc f fun i ↦ A i (j i)) := by rfl

/-- Evaluation formula for `avgEval`. -/
@[simp, grind =]
theorem avgEval_apply {n : ℕ} {k : Fin n → ℕ} (f : (Fin n → ℝ) → ℝ)
    (A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H))
    (Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)))
    (w : (i : Fin n) → Fin (k i) → ℝ) :
    avgEval f A Φ w =
      ∑ j, prodWeight w j • Φ j (CStarAlgebra.jointCfc f fun i ↦ A i (j i)) := by rfl

end AvgEvalDef

section AvgProperties

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Each averaged operator `avgOp A Φ w i` is self-adjoint when every `A i l` is self-adjoint. -/
theorem isSelfAdjoint_avgOp {n : ℕ} {k : Fin n → ℕ}
    {A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H)} (hA_sa : ∀ i l, IsSelfAdjoint (A i l))
    (Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)))
    (w : (i : Fin n) → Fin (k i) → ℝ) (i : Fin n) :
    IsSelfAdjoint (avgOp A Φ w i) := by
  rw [avgOp_apply]
  exact PositiveLinearMap.weightedSum_isSelfAdjoint Finset.univ (prodWeight w) Φ
    (fun j ↦ A i (j i)) fun j _ ↦ hA_sa i (j i)

/-- The operator average `avgEval f A Φ w` is always self-adjoint. -/
theorem isSelfAdjoint_avgEval {n : ℕ} {k : Fin n → ℕ} (f : (Fin n → ℝ) → ℝ)
    (A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H))
    (Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)))
    (w : (i : Fin n) → Fin (k i) → ℝ) :
    IsSelfAdjoint (avgEval f A Φ w) := by
  rw [avgEval_apply]
  exact PositiveLinearMap.weightedSum_isSelfAdjoint Finset.univ (prodWeight w) Φ
    (fun j ↦ CStarAlgebra.jointCfc f fun i ↦ A i (j i))
    fun j _ ↦ CStarAlgebra.isSelfAdjoint_jointCfc f _

/-- Loewner scalar interval bounds propagate from `A i l` to `avgOp A Φ w i`. -/
theorem avgOp_loewner_interval {n : ℕ} {k : Fin n → ℕ}
    {A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H)} (hA_sa : ∀ i l, IsSelfAdjoint (A i l))
    {m M : Fin n → ℝ} (hA_spec : ∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m i) (M i))
    {Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K))}
    (hΦ : ∀ j, Φ j 1 = 1) {w : (i : Fin n) → Fin (k i) → ℝ} (hw : ∀ i, IsProbVec (w i))
    (i : Fin n) :
    m i • (1 : K →L[ℂ] K) ≤ avgOp A Φ w i ∧ avgOp A Φ w i ≤ M i • (1 : K →L[ℂ] K) := by
  rw [avgOp_apply]
  refine PositiveLinearMap.weightedSum_loewner_interval Finset.univ (prodWeight w)
    (fun j _ ↦ prodWeight_nonneg hw j) (sum_prodWeight_eq_one hw) Φ (fun j _ ↦ hΦ j)
    (fun j ↦ A i (j i)) fun j _ ↦ ?_
  exact (ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_spectrum_subset_Icc
    (hA_sa i (j i)) (m i) (M i)).mpr (hA_spec i (j i))

/-- Joint spectrum of `avgOp A Φ w` lies in `box m M`. -/
theorem jointSpectrum_avgOp_subset_box {n : ℕ} {k : Fin n → ℕ}
    {A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H)} (hA_sa : ∀ i l, IsSelfAdjoint (A i l))
    {m M : Fin n → ℝ} (hA_spec : ∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m i) (M i))
    {Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K))}
    (hΦ : ∀ j, Φ j 1 = 1) {w : (i : Fin n) → Fin (k i) → ℝ} (hw : ∀ i, IsProbVec (w i)) :
    CStarAlgebra.jointSpectrum (avgOp A Φ w) ⊆ box m M := by
  rw [box_def]
  exact CStarAlgebra.jointSpectrum_subset_pi (isSelfAdjoint_avgOp hA_sa Φ w)
    fun i ↦ avgOp_loewner_interval hA_sa hA_spec hΦ hw i

/-- Joint spectrum of a single multi-index tuple `fun i ↦ A i (j i)` lies in `box m M`. -/
theorem jointSpectrum_tuple_subset_box {n : ℕ} {k : Fin n → ℕ}
    {A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H)} (hA_sa : ∀ i l, IsSelfAdjoint (A i l))
    {m M : Fin n → ℝ} (hA_spec : ∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m i) (M i))
    (j : (i : Fin n) → Fin (k i)) :
    CStarAlgebra.jointSpectrum (fun i ↦ A i (j i)) ⊆ box m M := by
  rw [box_def]
  refine CStarAlgebra.jointSpectrum_subset_pi (fun i ↦ hA_sa i (j i)) fun i ↦ ?_
  exact (ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_spectrum_subset_Icc
    (hA_sa i (j i)) (m i) (M i)).mpr (hA_spec i (j i))

private lemma real_smul_map {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (Ψ : (E₁ →L[ℂ] E₁) →ₚ[ℂ] (E₂ →L[ℂ] E₂)) (r : ℝ) (X : E₁ →L[ℂ] E₁) :
    Ψ (r • X) = r • Ψ X := by
  rw [← Complex.coe_smul r X, map_smul, Complex.coe_smul]

omit [CompleteSpace H] [CompleteSpace K] in
private lemma weightedSum_affine_apply {n : ℕ} {k : Fin n → ℕ}
    (A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H))
    {Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K))}
    (hΦ : ∀ j, Φ j 1 = 1) {w : (i : Fin n) → Fin (k i) → ℝ} (hw : ∀ i, IsProbVec (w i))
    (c : Fin n → ℝ) (d : ℝ) :
    ∑ j : (i : Fin n) → Fin (k i),
        prodWeight w j • Φ j ((∑ i : Fin n, c i • A i (j i)) + d • (1 : H →L[ℂ] H)) =
      (∑ i : Fin n, c i • avgOp A Φ w i) + d • (1 : K →L[ℂ] K) := by
  have hterm : ∀ j, prodWeight w j • Φ j ((∑ i : Fin n, c i • A i (j i)) + d • (1 : H →L[ℂ] H)) =
      (∑ i : Fin n, c i • (prodWeight w j • Φ j (A i (j i)))) +
        (d * prodWeight w j) • (1 : K →L[ℂ] K) := by
    intro j
    rw [map_add, map_sum, smul_add, Finset.smul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_
    · rw [real_smul_map (Φ j) (c i) (A i (j i)), smul_comm]
    · rw [real_smul_map (Φ j) d 1, hΦ j, smul_smul, mul_comm (prodWeight w j) d]
  simp_rw [hterm, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.smul_sum, avgOp_apply]
  · rw [← Finset.sum_smul, ← Finset.mul_sum, sum_prodWeight_eq_one hw, mul_one]

/-- Fundamental affine sandwiching lemma for `avgEval`: if `f` lies pointwise between
`∑ a_i x_i + b` and `∑ c_i x_i + d` on `box m M`, then `avgEval f A Φ w` lies between
`∑ a_i • avgOp A Φ w i + b • 1` and `∑ c_i • avgOp A Φ w i + d • 1`. -/
theorem avgEval_bounds {n : ℕ} {k : Fin n → ℕ}
    {A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H)} (hA_sa : ∀ i l, IsSelfAdjoint (A i l))
    (hA_comm : ∀ j : (i : Fin n) → Fin (k i), ∀ i₁ i₂, Commute (A i₁ (j i₁)) (A i₂ (j i₂)))
    {m M : Fin n → ℝ} (hA_spec : ∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m i) (M i))
    {Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K))}
    (hΦ : ∀ j, Φ j 1 = 1) {w : (i : Fin n) → Fin (k i) → ℝ} (hw : ∀ i, IsProbVec (w i))
    {f : (Fin n → ℝ) → ℝ} (hf_cont : ContinuousOn f (box m M))
    {a c : Fin n → ℝ} {b d : ℝ}
    (hf_bounds : ∀ x ∈ box m M, (∑ i, a i * x i) + b ≤ f x ∧ f x ≤ (∑ i, c i * x i) + d) :
    (∑ i, a i • avgOp A Φ w i) + b • (1 : K →L[ℂ] K) ≤ avgEval f A Φ w ∧
      avgEval f A Φ w ≤ (∑ i, c i • avgOp A Φ w i) + d • (1 : K →L[ℂ] K) := by
  have hcont_lin : ∀ coeff : Fin n → ℝ, ContinuousOn (fun x : Fin n → ℝ ↦
      (∑ i, coeff i * x i) + (0 : ℝ)) (box m M) := fun coeff ↦
    (continuousOn_sum_fin (fun i x ↦ coeff i * x i) fun i ↦
      continuousOn_const.mul (continuous_apply i).continuousOn).add continuousOn_const
  have hlo : ∑ j, prodWeight w j •
        Φ j ((∑ i, a i • A i (j i)) + b • (1 : H →L[ℂ] H)) ≤ avgEval f A Φ w := by
    rw [avgEval_apply]
    refine Finset.sum_le_sum fun j _ ↦ smul_le_smul_of_nonneg_left ?_ (prodWeight_nonneg hw j)
    refine OrderHomClass.mono (Φ j) ?_
    have hsp := jointSpectrum_tuple_subset_box hA_sa hA_spec j
    have hsa_j : ∀ i, IsSelfAdjoint (A i (j i)) := fun i ↦ hA_sa i (j i)
    rw [← CStarAlgebra.jointCfc_affine Finset.univ a b hsa_j (hA_comm j)]
    refine CStarAlgebra.jointCfc_mono hsa_j (hA_comm j) ?_ (hf_cont.mono hsp)
      fun x hx ↦ (hf_bounds x (hsp hx)).1
    exact ((continuousOn_sum_fin (fun i x ↦ a i * x i) fun i ↦
      continuousOn_const.mul (continuous_apply i).continuousOn).add continuousOn_const).mono hsp
  have hhi : avgEval f A Φ w ≤ ∑ j, prodWeight w j •
        Φ j ((∑ i, c i • A i (j i)) + d • (1 : H →L[ℂ] H)) := by
    rw [avgEval_apply]
    refine Finset.sum_le_sum fun j _ ↦ smul_le_smul_of_nonneg_left ?_ (prodWeight_nonneg hw j)
    refine OrderHomClass.mono (Φ j) ?_
    have hsp := jointSpectrum_tuple_subset_box hA_sa hA_spec j
    have hsa_j : ∀ i, IsSelfAdjoint (A i (j i)) := fun i ↦ hA_sa i (j i)
    rw [← CStarAlgebra.jointCfc_affine Finset.univ c d hsa_j (hA_comm j)]
    refine CStarAlgebra.jointCfc_mono hsa_j (hA_comm j) (hf_cont.mono hsp) ?_
      fun x hx ↦ (hf_bounds x (hsp hx)).2
    exact ((continuousOn_sum_fin (fun i x ↦ c i * x i) fun i ↦
      continuousOn_const.mul (continuous_apply i).continuousOn).add continuousOn_const).mono hsp
  rw [weightedSum_affine_apply A hΦ hw a b] at hlo
  rw [weightedSum_affine_apply A hΦ hw c d] at hhi
  exact ⟨hlo, hhi⟩

end AvgProperties

end OperatorAverages

section FunctionalCalculusBridges

/-- Real scalar multiplication inside nonnegative continuous-functional-calculus powers:
`(c • T) ^ r = c ^ r • T ^ r` for `0 ≤ c`, `0 ≤ T`, and `0 ≤ r`. -/
theorem rpow_real_smul {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) {T : A} (hT : 0 ≤ T) :
    (c • T) ^ r = (c ^ r) • (T ^ r) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_smul]
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · change CFC.rpow (0 : A) 0 = (0 : ℝ) ^ (0 : ℝ) • T ^ (0 : ℝ)
      rw [CFC.rpow_eq_pow, CFC.rpow_zero (0 : A) le_rfl, CFC.rpow_zero T hT,
        Real.rpow_zero, one_smul]
    · rw [← CFC.rpow_eq_pow, CFC.zero_rpow hr_pos.ne', Real.zero_rpow hr_pos.ne', zero_smul]
  · have hsa : IsSelfAdjoint T := hT.isSelfAdjoint
    have hcT_nonneg : 0 ≤ c • T := smul_nonneg hc hT
    have hsmul_cfc : c • T = cfc (fun t : ℝ ↦ c * t) T := by
      calc c • T = c • cfc (id : ℝ → ℝ) T := by rw [cfc_id ℝ T]
        _ = cfc (fun t : ℝ ↦ c * t) T := by
            rw [← cfc_const_mul (R := ℝ) c id T continuousOn_id]
            rfl
    have hcont_mul : ContinuousOn (fun t : ℝ ↦ c * t) (spectrum ℝ T) :=
      continuousOn_const.mul continuousOn_id
    have hcont_rpow : ContinuousOn (fun t : ℝ ↦ t ^ r) ((fun t : ℝ ↦ c * t) '' spectrum ℝ T) :=
      (Real.continuous_rpow_const hr).continuousOn
    rw [CFC.rpow_eq_cfc_real hcT_nonneg, CFC.rpow_eq_cfc_real hT, hsmul_cfc,
      ← cfc_comp (fun t : ℝ ↦ t ^ r) (fun t : ℝ ↦ c * t) T hsa hcont_rpow hcont_mul,
      ← cfc_const_mul (R := ℝ) (c ^ r) (fun t : ℝ ↦ t ^ r) T
        (Real.continuous_rpow_const hr).continuousOn]
    refine cfc_congr fun t ht ↦ ?_
    have ht0 : 0 ≤ t := (StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) T hsa).mp hT t ht
    exact Real.mul_rpow hc_pos.le ht0

/-- Affine evaluation `jointCfc (fun x ↦ (∑ i, c i * x i) + d) B = (∑ i, c i • B i) + d • 1`. -/
theorem jointCfc_affine_eval {A : Type*} [CStarAlgebra A] {n : ℕ} (c : Fin n → ℝ) (d : ℝ)
    {B : Fin n → A} (hB_sa : ∀ i, IsSelfAdjoint (B i)) (hB_comm : ∀ i j, Commute (B i) (B j)) :
    CStarAlgebra.jointCfc (fun x : Fin n → ℝ ↦ (∑ i, c i * x i) + d) B =
      (∑ i, c i • B i) + d • (1 : A) :=
  CStarAlgebra.jointCfc_affine Finset.univ c d hB_sa hB_comm

/-- Continuity of `x ↦ ∑ i, β i * x i` on any set `S : Set (Fin n → ℝ)`. -/
theorem continuousOn_linear_sum {n : ℕ} (β : Fin n → ℝ) (S : Set (Fin n → ℝ)) :
    ContinuousOn (fun x : Fin n → ℝ ↦ ∑ i, β i * x i) S :=
  continuousOn_sum_fin (fun i x ↦ β i * x i) fun i ↦
    continuousOn_const.mul (continuous_apply i).continuousOn

/-- Continuity of `x ↦ (∑ i, β i * x i) ^ q` on `S` when `0 ≤ q` or `∑ β_i x_i > 0` on `S`. -/
theorem continuousOn_rpow_linear_sum {n : ℕ} (β : Fin n → ℝ) (q : ℝ) {S : Set (Fin n → ℝ)}
    (hq_pos : 0 ≤ q ∨ ∀ x ∈ S, 0 < ∑ i, β i * x i) :
    ContinuousOn (fun x : Fin n → ℝ ↦ (∑ i, β i * x i) ^ q) S := by
  rcases hq_pos with hq | hpos
  · exact (Real.continuous_rpow_const hq).continuousOn.comp (continuousOn_linear_sum β S)
      fun _ _ ↦ Set.mem_univ _
  · refine (continuousOn_linear_sum β S).rpow_const fun x hx ↦ Or.inl (hpos x hx).ne'

/-- Continuity of `x ↦ Real.log (∑ i, β i * x i)` on `S` when `∑ β_i x_i > 0` on `S`. -/
theorem continuousOn_log_linear_sum {n : ℕ} (β : Fin n → ℝ) {S : Set (Fin n → ℝ)}
    (hpos : ∀ x ∈ S, 0 < ∑ i, β i * x i) :
    ContinuousOn (fun x : Fin n → ℝ ↦ Real.log (∑ i, β i * x i)) S :=
  Real.continuousOn_log.comp (continuousOn_linear_sum β S) fun x hx ↦ (hpos x hx).ne'

/-- Continuity of `x ↦ Real.exp (∑ i, β i * x i)` on any set `S : Set (Fin n → ℝ)`. -/
theorem continuousOn_exp_linear_sum {n : ℕ} (β : Fin n → ℝ) (S : Set (Fin n → ℝ)) :
    ContinuousOn (fun x : Fin n → ℝ ↦ Real.exp (∑ i, β i * x i)) S :=
  Real.continuous_exp.continuousOn.comp (continuousOn_linear_sum β S) fun _ _ ↦ Set.mem_univ _

/-- Positivity of `∑ i, β i * x i` on `box m M` when `0 ≤ β`, `∀ i, 0 ≤ m i`, and
`0 < ∑ i, β i * m i`. -/
theorem pos_linear_sum_on_box {n : ℕ} {β m M : Fin n → ℝ} (hβ : ∀ i, 0 ≤ β i)
    (hsum : 0 < ∑ i, β i * m i) {x : Fin n → ℝ} (hx : x ∈ box m M) :
    0 < ∑ i, β i * x i := by
  refine lt_of_lt_of_le hsum (Finset.sum_le_sum fun i _ ↦ ?_)
  exact mul_le_mul_of_nonneg_left ((mem_box_iff m M x).mp hx i).1 (hβ i)

/-- Positivity of `∑ i, β i * x i` on `box m M` when `0 ≤ β`, `∀ i, 0 < m i`, and `∃ i, 0 < β i`.
-/
theorem pos_linear_sum_of_exists_pos {n : ℕ} {β m M : Fin n → ℝ} (hβ : ∀ i, 0 ≤ β i)
    (hm : ∀ i, 0 < m i) (hβ_pos : ∃ i, 0 < β i) {x : Fin n → ℝ} (hx : x ∈ box m M) :
    0 < ∑ i, β i * x i := by
  obtain ⟨i₀, hi₀⟩ := hβ_pos
  have hsum : 0 < ∑ i, β i * m i :=
    Finset.sum_pos' (fun i _ ↦ mul_nonneg (hβ i) (hm i).le)
      ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (hm i₀)⟩
  exact pos_linear_sum_on_box hβ hsum hx

/-- Evaluation of `(∑ i, β i • B i) ^ q` via `CStarAlgebra.jointCfc` for `0 < ∑ β_i x_i`. -/
theorem rpow_jointCfc_linear_sum {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {n : ℕ} (β : Fin n → ℝ) (q : ℝ) {B : Fin n → A} (hB_sa : ∀ i, IsSelfAdjoint (B i))
    (hB_comm : ∀ i j, Commute (B i) (B j))
    (hpos : ∀ x ∈ CStarAlgebra.jointSpectrum B, 0 < ∑ i, β i * x i) :
    (∑ i, β i • B i) ^ q = CStarAlgebra.jointCfc (fun x : Fin n → ℝ ↦ (∑ i, β i * x i) ^ q) B := by
  have hlin : ∑ i, β i • B i = CStarAlgebra.jointCfc (fun x : Fin n → ℝ ↦ ∑ i, β i * x i) B := by
    simpa only [add_zero, zero_smul] using
      (jointCfc_affine_eval β 0 hB_sa hB_comm).symm
  rw [hlin]
  exact CStarAlgebra.rpow_jointCfc q hB_sa hB_comm (continuousOn_linear_sum β _) hpos

/-- Evaluation of `(∑ i, β i • B i) ^ q` via `CStarAlgebra.jointCfc` when `0 ≤ q` and
`0 ≤ ∑ β_i x_i` on `jointSpectrum B`. -/
theorem rpow_jointCfc_linear_sum_of_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {n : ℕ} (β : Fin n → ℝ) {q : ℝ} (hq : 0 ≤ q) {B : Fin n → A}
    (hB_sa : ∀ i, IsSelfAdjoint (B i)) (hB_comm : ∀ i j, Commute (B i) (B j))
    (hnn : ∀ x ∈ CStarAlgebra.jointSpectrum B, 0 ≤ ∑ i, β i * x i) :
    (∑ i, β i • B i) ^ q = CStarAlgebra.jointCfc (fun x : Fin n → ℝ ↦ (∑ i, β i * x i) ^ q) B := by
  have hlin : ∑ i, β i • B i = CStarAlgebra.jointCfc (fun x : Fin n → ℝ ↦ ∑ i, β i * x i) B := by
    simpa only [add_zero, zero_smul] using
      (jointCfc_affine_eval β 0 hB_sa hB_comm).symm
  rw [hlin]
  exact CStarAlgebra.rpow_jointCfc_of_nonneg hq hB_sa hB_comm (continuousOn_linear_sum β _) hnn

/-- Evaluation of `CFC.log (∑ i, β i • B i)` via `CStarAlgebra.jointCfc`. -/
theorem cfcLog_jointCfc_linear_sum {A : Type*} [CStarAlgebra A] {n : ℕ} (β : Fin n → ℝ)
    {B : Fin n → A} (hB_sa : ∀ i, IsSelfAdjoint (B i)) (hB_comm : ∀ i j, Commute (B i) (B j))
    (hpos : ∀ x ∈ CStarAlgebra.jointSpectrum B, 0 < ∑ i, β i * x i) :
    CFC.log (∑ i, β i • B i) =
      CStarAlgebra.jointCfc (fun x : Fin n → ℝ ↦ Real.log (∑ i, β i * x i)) B := by
  have hlin : ∑ i, β i • B i = CStarAlgebra.jointCfc (fun x : Fin n → ℝ ↦ ∑ i, β i * x i) B := by
    simpa only [add_zero, zero_smul] using
      (jointCfc_affine_eval β 0 hB_sa hB_comm).symm
  rw [hlin]
  exact CStarAlgebra.cfcLog_jointCfc hB_sa hB_comm (continuousOn_linear_sum β _) hpos

/-- Evaluation of `NormedSpace.exp (∑ i, β i • B i)` via `CStarAlgebra.jointCfc`. -/
theorem exp_jointCfc_linear_sum {A : Type*} [CStarAlgebra A] {n : ℕ} (β : Fin n → ℝ)
    {B : Fin n → A} (hB_sa : ∀ i, IsSelfAdjoint (B i)) (hB_comm : ∀ i j, Commute (B i) (B j)) :
    NormedSpace.exp (∑ i, β i • B i) =
      CStarAlgebra.jointCfc (fun x : Fin n → ℝ ↦ Real.exp (∑ i, β i * x i)) B := by
  have hlin : ∑ i, β i • B i = CStarAlgebra.jointCfc (fun x : Fin n → ℝ ↦ ∑ i, β i * x i) B := by
    simpa only [add_zero, zero_smul] using
      (jointCfc_affine_eval β 0 hB_sa hB_comm).symm
  rw [hlin]
  exact CStarAlgebra.exp_jointCfc hB_sa hB_comm (continuousOn_linear_sum β _)

end FunctionalCalculusBridges

section HypercomplexDerivatives

/-- Coordinate partial derivative `∂f/∂x_i(x)` defined via the Fréchet derivative `fderiv`. -/
noncomputable def partialDeriv {n : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- Definitional equation for `partialDeriv`. -/
theorem partialDeriv_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n) :
    partialDeriv f i = fun x ↦ fderiv ℝ f x (Pi.single i 1) := by rfl

/-- Evaluation formula for `partialDeriv`. -/
@[simp, grind =]
theorem partialDeriv_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) :
    partialDeriv f i x = fderiv ℝ f x (Pi.single i 1) := by rfl

/-- Euclidean gradient norm `|f'(x)| = √(∑ i, (∂f/∂x_i(x)) ^ 2)`. -/
noncomputable def gradNorm {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, (partialDeriv f i x) ^ 2)

/-- Definitional equation for `gradNorm`. -/
theorem gradNorm_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    gradNorm f = fun x ↦ Real.sqrt (∑ i : Fin n, (partialDeriv f i x) ^ 2) := by rfl

/-- Evaluation formula for `gradNorm`. -/
@[simp, grind =]
theorem gradNorm_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    gradNorm f x = Real.sqrt (∑ i : Fin n, (partialDeriv f i x) ^ 2) := by rfl

/-- Nonnegativity of `gradNorm f x`. -/
theorem gradNorm_nonneg {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    0 ≤ gradNorm f x := by
  rw [gradNorm_apply]
  exact Real.sqrt_nonneg _

/-- Continuity of `gradNorm f` on a set `S` when every partial derivative is continuous on `S`. -/
theorem continuousOn_gradNorm {n : ℕ} {f : (Fin n → ℝ) → ℝ} {S : Set (Fin n → ℝ)}
    (hf : ∀ i, ContinuousOn (partialDeriv f i) S) :
    ContinuousOn (gradNorm f) S := by
  have hsum : ContinuousOn (fun x ↦ ∑ i : Fin n, (partialDeriv f i x) ^ 2) S :=
    continuousOn_sum_fin (fun i x ↦ (partialDeriv f i x) ^ 2) fun i ↦ (hf i).pow 2
  have hcomp : ContinuousOn (fun x ↦ Real.sqrt (∑ i : Fin n, (partialDeriv f i x) ^ 2)) S :=
    Real.continuous_sqrt.continuousOn.comp hsum fun _ _ ↦ Set.mem_univ _
  simpa only [gradNorm_def] using hcomp

section OperatorAbs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Operator absolute value `CFC.abs T` coincides with `CFC.sqrt (T.adjoint ∘L T)`. -/
theorem cfcAbs_eq_sqrt_adjoint_comp (T : H →L[ℂ] H) :
    CFC.abs T = CFC.sqrt (T.adjoint ∘L T) := by rfl

/-- Operator gradient norm `|f'(a)| = √(∑ i, (f^{(i)}(a))^2)` on commuting self-adjoint
operators `a : Fin n → H →L[ℂ] H`. -/
noncomputable def opAbsDeriv {n : ℕ} (f : (Fin n → ℝ) → ℝ) (a : Fin n → H →L[ℂ] H) :
    H →L[ℂ] H :=
  CFC.sqrt (∑ i : Fin n, (CStarAlgebra.jointCfc (partialDeriv f i) a) ^ 2)

/-- Definitional equation for `opAbsDeriv`. -/
theorem opAbsDeriv_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) (a : Fin n → H →L[ℂ] H) :
    opAbsDeriv f a = CFC.sqrt (∑ i : Fin n, (CStarAlgebra.jointCfc (partialDeriv f i) a) ^ 2) := by
  rfl

/-- Evaluation bridge `opAbsDeriv f a = jointCfc (gradNorm f) a` on commuting self-adjoint
operators. -/
theorem opAbsDeriv_eq_jointCfc {n : ℕ} {f : (Fin n → ℝ) → ℝ} {a : Fin n → H →L[ℂ] H}
    (ha_sa : ∀ i, IsSelfAdjoint (a i)) (ha_comm : ∀ i j, Commute (a i) (a j))
    (hf_deriv : ∀ i, ContinuousOn (partialDeriv f i) (CStarAlgebra.jointSpectrum a)) :
    opAbsDeriv f a = CStarAlgebra.jointCfc (gradNorm f) a := by
  rw [opAbsDeriv_def]
  have hsq : ∀ i, (CStarAlgebra.jointCfc (partialDeriv f i) a) ^ 2 =
      CStarAlgebra.jointCfc (fun x ↦ (partialDeriv f i x) ^ 2) a := by
    intro i
    rw [sq, ← CStarAlgebra.jointCfc_mul ha_sa ha_comm (hf_deriv i) (hf_deriv i)]
    refine CStarAlgebra.jointCfc_congr fun x _ ↦ (sq (partialDeriv f i x)).symm
  have hsum_eq : ∑ i : Fin n, (CStarAlgebra.jointCfc (partialDeriv f i) a) ^ 2 =
      CStarAlgebra.jointCfc (fun x ↦ ∑ i : Fin n, (partialDeriv f i x) ^ 2) a := by
    simp_rw [hsq]
    exact (CStarAlgebra.jointCfc_sum Finset.univ (fun i x ↦ (partialDeriv f i x) ^ 2) ha_sa
      ha_comm fun i _ ↦ (hf_deriv i).pow 2).symm
  have hsum_cont : ContinuousOn (fun x ↦ ∑ i : Fin n, (partialDeriv f i x) ^ 2)
      (CStarAlgebra.jointSpectrum a) :=
    continuousOn_sum_fin (fun i x ↦ (partialDeriv f i x) ^ 2) fun i ↦ (hf_deriv i).pow 2
  have hsum_nn : 0 ≤ CStarAlgebra.jointCfc (fun x ↦ ∑ i : Fin n, (partialDeriv f i x) ^ 2) a :=
    CStarAlgebra.jointCfc_nonneg fun x _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rw [hsum_eq, CFC.sqrt_eq_real_sqrt _ hsum_nn, cfcₙ_eq_cfc, gradNorm_def]
  exact CStarAlgebra.cfc_comp_jointCfc ha_sa ha_comm hsum_cont Real.continuous_sqrt.continuousOn

end OperatorAbs

end HypercomplexDerivatives

end Papers.arxiv_2405_17203
