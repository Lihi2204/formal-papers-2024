module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Heidari, Wojciech Szpankowski, "New
   Bounds on Quantum Sample Complexity of Measurement Classes", arXiv:2408.12683 (v1),
   https://arxiv.org/abs/2408.12683v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2408_12683.LearningModel
import Mathlib.Algebra.Order.Star.Basic
import Papers.arxiv_2408_12683.BoundedVariances
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Compatibility-Partition Quantum ERM and Sample Complexity Bounds

Joint measurement compatibility of quantum observable families, equivalence with pairwise
observable compatibility, incompatibility of qubit Pauli-$Z$ and Pauli-$X$ observables, joint
compatibility of finite commuting projective measurement families, compatibility partitions of
concept classes, and the compatibility-partition quantum empirical risk minimization (QERM) sample
complexity bound for finite measurement classes in `arXiv:2408.12683v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_12683.IsJointlyCompatibleFamily`,
  `Papers.arxiv_2408_12683.isJointlyCompatibleFamily_pair_iff`,
  `Papers.arxiv_2408_12683.not_isJointlyCompatibleFamily_pauliZ_pauliX`,
  `Papers.arxiv_2408_12683.IsProjectiveObservable`, and
  `Papers.arxiv_2408_12683.isJointlyCompatibleFamily_of_commute_projective`.
- `Papers.arxiv_2408_12683.CompatibilityPartition`,
  `Papers.arxiv_2408_12683.compatibilityPartitionBound`, and
  `Papers.arxiv_2408_12683.compatibilityQERMLearner`.
- `Papers.arxiv_2408_12683.agnoQPACLearnsAt_compatibilityQERMLearner`,
  `Papers.arxiv_2408_12683.quantumSampleComplexity_le_compatibilityPartitionBound`,
  `Papers.arxiv_2408_12683.quantumSampleComplexity_le_sInf_compatibilityPartition`,
  `Papers.arxiv_2408_12683.quantumSampleComplexity_le_of_isJointlyCompatibleFamily`, and
  `Papers.arxiv_2408_12683.quantumSampleComplexity_le_mul_of_finite`.

## Source correspondence

- Section II.B (`arXiv:2408.12683v1`, `main.tex:197–215`): measurement compatibility and
  compatibility partitions of measurement concept classes.
- Section II.B, Fact 1 (`arXiv:2408.12683v1`, `main.tex:216–222`):
  compatibility-partition QERM learner and quantum sample complexity upper bounds.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped CStarAlgebra ComplexOrder ENNReal Kronecker Matrix MatrixOrder
open MeasureTheory QuantumInformation

namespace Papers.arxiv_2408_12683

/-! ### 1. Joint Compatibility of Quantum Measurement Families -/
section JointCompatibility
variable {d Y : Type*} [Fintype d] [Fintype Y] [DecidableEq d]

/-- A family `S` of quantum observables on `d` with outcome space `Y` is jointly compatible
(simultaneously measurable) if there exist a finite outcome count `k`, a mother POVM
`G : QuantumObservable d (Fin k)`, and deterministic post-processing maps `post : S → Fin k → Y`
recovering every observable `M ∈ S` as a marginal of `G`. -/
def IsJointlyCompatibleFamily (S : Set (QuantumObservable d Y)) : Prop :=
  ∃ (k : ℕ) (G : QuantumObservable d (Fin k)) (post : S → Fin k → Y),
    ∀ (M : S) (ŷ : Y), M.1 ŷ = ∑ ω : Fin k, {ω' : Fin k | post M ω' = ŷ}.indicator G ω
theorem isJointlyCompatibleFamily_def (S : Set (QuantumObservable d Y)) :
    IsJointlyCompatibleFamily S = ∃ (k : ℕ) (G : QuantumObservable d (Fin k))
      (post : S → Fin k → Y), ∀ (M : S) (ŷ : Y),
        M.1 ŷ = ∑ ω : Fin k, {ω' : Fin k | post M ω' = ŷ}.indicator G ω := by rfl
@[simp, grind =] theorem isJointlyCompatibleFamily_iff {S : Set (QuantumObservable d Y)} :
    IsJointlyCompatibleFamily S ↔ ∃ (k : ℕ) (G : QuantumObservable d (Fin k))
      (post : S → Fin k → Y), ∀ (M : S) (ŷ : Y),
        M.1 ŷ = ∑ ω : Fin k, {ω' : Fin k | post M ω' = ŷ}.indicator G ω := by rfl

/-- Characterization of `IsJointlyCompatibleFamily` via `ite` sums when `DecidableEq Y` holds. -/
theorem isJointlyCompatibleFamily_iff_ite [DecidableEq Y] {S : Set (QuantumObservable d Y)} :
    IsJointlyCompatibleFamily S ↔ ∃ (k : ℕ) (G : QuantumObservable d (Fin k))
      (post : S → Fin k → Y), ∀ (M : S) (ŷ : Y),
        M.1 ŷ = ∑ ω : Fin k, if post M ω = ŷ then G ω else 0 := by
  rw [isJointlyCompatibleFamily_iff]; refine exists_congr fun k ↦ exists_congr fun G ↦
    exists_congr fun post ↦ forall_congr' fun M ↦ forall_congr' fun ŷ ↦ ?_
  rw [Finset.sum_congr rfl fun ω _ ↦ Set.indicator_apply {ω' : Fin k | post M ω' = ŷ} G ω]
  simp only [Set.mem_ofPred_eq]

/-- Joint compatibility is hereditary under subset inclusion. -/
theorem IsJointlyCompatibleFamily.mono {S T : Set (QuantumObservable d Y)}
    (hST : T ⊆ S) (hS : IsJointlyCompatibleFamily S) : IsJointlyCompatibleFamily T :=
  let ⟨k, G, post, hpost⟩ := hS
  ⟨k, G, fun M ↦ post ⟨M.1, hST M.2⟩, fun M ŷ ↦ hpost ⟨M.1, hST M.2⟩ ŷ⟩

/-- Every singleton observable family `{M}` is jointly compatible. -/
theorem isJointlyCompatibleFamily_singleton (M : QuantumObservable d Y) :
    IsJointlyCompatibleFamily ({M} : Set (QuantumObservable d Y)) := by
  classical
  let e := Fintype.equivFin Y; rw [isJointlyCompatibleFamily_iff_ite]
  refine ⟨Fintype.card Y, reindexObservable e M, fun _ ω ↦ e.symm ω, fun M' ŷ ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp M'.2, ← Equiv.sum_comp e]; simp [e]
private lemma sampleLoss_eq_sum_of_postProcess {Ω : Type*} [Fintype Ω]
    {M : QuantumObservable d Y} {G : QuantumObservable d Ω} {f : Ω → Y}
    (hM : ∀ ŷ : Y, M ŷ = ∑ ω : Ω, {ω' : Ω | f ω' = ŷ}.indicator G ω)
    (l : Y → Y → ℝ) (s : Matrix d d ℂ × Y) :
    sampleLoss l M s = ∑ ω : Ω, l s.2 (f ω) * bornProb G (CStarMatrix.ofMatrix s.1) ω := by
  classical
  have hof (g : Ω → CStarMatrix d d ℂ) :
      CStarMatrix.ofMatrix.symm (∑ ω : Ω, g ω) = ∑ ω : Ω, CStarMatrix.ofMatrix.symm (g ω) :=
    map_sum (CStarMatrix.ofMatrixₗ (R := ℂ)).symm g Finset.univ
  have hborn (ρ : CStarMatrix d d ℂ) (ŷ : Y) :
      bornProb M ρ ŷ = ∑ ω : Ω, if f ω = ŷ then bornProb G ρ ω else 0 := by
    rw [bornProb_apply, QuantumObservable.prob_apply, hM ŷ, Finset.mul_sum, CStarMatrix.trace_def,
      hof, Matrix.trace_sum, Complex.re_sum]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs
    · simp [bornProb_apply, QuantumObservable.prob_apply, CStarMatrix.trace_def]
    · rw [mul_zero]; change ((0 : Matrix d d ℂ).trace).re = 0; simp
  have hterm (ŷ : Y) : l s.2 ŷ * bornProb M (CStarMatrix.ofMatrix s.1) ŷ =
      ∑ ω : Ω, if f ω = ŷ then l s.2 ŷ * bornProb G (CStarMatrix.ofMatrix s.1) ω else 0 := by
    rw [hborn, Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> ring
  rw [sampleLoss_apply]; simp_rw [hterm]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ω _ ↦ by simp

/-- Pairwise joint compatibility of `{M₁, M₂}` is equivalent to
`QuantumInformation.AreCompatibleObservables M₁ M₂`. -/
theorem isJointlyCompatibleFamily_pair_iff (M₁ M₂ : QuantumObservable d Y) :
    IsJointlyCompatibleFamily ({M₁, M₂} : Set (QuantumObservable d Y)) ↔
      AreCompatibleObservables M₁ M₂ := by
  classical
  rw [isJointlyCompatibleFamily_iff_ite]; constructor
  · rintro ⟨k, G, post, hpost⟩
    let m₁ : ({M₁, M₂} : Set (QuantumObservable d Y)) := ⟨M₁, Set.mem_insert M₁ {M₂}⟩
    let m₂ : ({M₁, M₂} : Set (QuantumObservable d Y)) :=
      ⟨M₂, Set.mem_insert_of_mem M₁ (Set.mem_singleton M₂)⟩
    let H (p : Y × Y) := ∑ ω : Fin k, if post m₁ ω = p.1 ∧ post m₂ ω = p.2 then G ω else 0
    have hnn (p : Y × Y) : 0 ≤ H p :=
      Finset.sum_nonneg fun ω _ ↦ by split_ifs; exacts [G.nonneg ω, le_rfl]
    have hrow (ω : Fin k) (x : Y) :
        (∑ y : Y, if post m₁ ω = x ∧ post m₂ ω = y then G ω else 0) =
          if post m₁ ω = x then G ω else 0 := by by_cases hx : post m₁ ω = x <;> simp [hx]
    have hcol (ω : Fin k) (y : Y) :
        (∑ x : Y, if post m₁ ω = x ∧ post m₂ ω = y then G ω else 0) =
          if post m₂ ω = y then G ω else 0 := by by_cases hy : post m₂ ω = y <;> simp [hy]
    have hsum : ∑ p : Y × Y, H p = 1 := by
      dsimp only [H]; rw [Finset.sum_comm]
      have h1 (ω : Fin k) :
          (∑ p : Y × Y, if post m₁ ω = p.1 ∧ post m₂ ω = p.2 then G ω else 0) = G ω := by
        rw [Fintype.sum_prod_type]; simp_rw [hrow ω]; simp
      simp_rw [h1]; exact G.sum_eq_one
    refine ⟨QuantumObservable.mk H hnn hsum, fun x ↦ ?_, fun y ↦ ?_⟩
    · simp only [QuantumObservable.mk_apply, H]; rw [Finset.sum_comm]
      simp_rw [hrow]; exact (hpost m₁ x).symm
    · simp only [QuantumObservable.mk_apply, H]; rw [Finset.sum_comm]
      simp_rw [hcol]; exact (hpost m₂ y).symm
  · rintro ⟨J, hJ₁, hJ₂⟩; by_cases hEq : M₁ = M₂
    · subst hEq; rw [Set.pair_eq_singleton, ← isJointlyCompatibleFamily_iff_ite]
      exact isJointlyCompatibleFamily_singleton M₁
    · let e := Fintype.equivFin (Y × Y)
      refine ⟨Fintype.card (Y × Y), reindexObservable e J,
        fun M ω ↦ if M.1 = M₁ then (e.symm ω).1 else (e.symm ω).2, fun M ŷ ↦ ?_⟩
      dsimp only; rcases Set.mem_insert_iff.mp M.2 with hM₁ | hM₂
      · simp_rw [ite_eq_left_iff.mpr fun h : ¬ M.1 = M₁ ↦ False.elim (h hM₁)]
        rw [hM₁, ← Equiv.sum_comp e]; simp only [reindexObservable_apply, Equiv.symm_apply_apply]
        rw [Fintype.sum_prod_type]; simp_rw [fun x : Y ↦ (by by_cases hx : x = ŷ <;> simp [hx] :
          (∑ y : Y, if x = ŷ then J (x, y) else 0) = if x = ŷ then ∑ y : Y, J (x, y) else 0), hJ₁]
        simp
      · have hM₂_eq : M.1 = M₂ := Set.mem_singleton_iff.mp hM₂
        simp_rw [ite_eq_right_iff.mpr fun h : M.1 = M₁ ↦ False.elim (hEq (h.symm.trans hM₂_eq))]
        rw [hM₂_eq, ← Equiv.sum_comp e]
        simp only [reindexObservable_apply, Equiv.symm_apply_apply]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp_rw [fun y : Y ↦ (by by_cases hy : y = ŷ <;> simp [hy] :
          (∑ x : Y, if y = ŷ then J (x, y) else 0) = if y = ŷ then ∑ x : Y, J (x, y) else 0), hJ₂]
        simp

/-- Qubit Pauli-$Z$ and Pauli-$X$ observables form an incompatible two-element family. -/
theorem not_isJointlyCompatibleFamily_pauliZ_pauliX :
    ¬ IsJointlyCompatibleFamily ({QuantumObservable.pauliZ, QuantumObservable.pauliX} :
      Set (QuantumObservable (Fin 2) (Fin 2))) :=
  (isJointlyCompatibleFamily_pair_iff _ _).mp.mt not_areCompatibleObservables_pauliZ_pauliX

/-- A quantum observable `M` is projective (sharp) if every effect `M ŷ` is a self-adjoint
idempotent (`IsStarProjection`). -/
def IsProjectiveObservable (M : QuantumObservable d Y) : Prop := ∀ ŷ : Y, IsStarProjection (M ŷ)
theorem isProjectiveObservable_def (M : QuantumObservable d Y) :
    IsProjectiveObservable M = ∀ ŷ : Y, IsStarProjection (M ŷ) := by rfl
@[simp, grind =] theorem isProjectiveObservable_iff {M : QuantumObservable d Y} :
    IsProjectiveObservable M ↔ ∀ ŷ : Y, IsStarProjection (M ŷ) := by rfl

/-- Standard computational-basis measurement `stdBasisProj d` is a projective observable. -/
theorem isProjectiveObservable_stdBasisProj :
    IsProjectiveObservable (QuantumObservable.stdBasisProj d) := by
  intro i; rw [QuantumObservable.stdBasisProj_apply, isStarProjection_iff']; refine ⟨?_, ?_⟩
  · ext a b; simp only [CStarMatrix.mul_apply, CStarMatrix.stdBasis_apply]
    by_cases hab : i = a ∧ i = b
    · obtain ⟨rfl, rfl⟩ := hab; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hab h)]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : i = a ∧ i = k
      · obtain ⟨rfl, rfl⟩ := hk; simp [show ¬ (i = b) from fun hb ↦ hab ⟨rfl, hb⟩]
      · simp [hk]
  · ext a b; simp only [CStarMatrix.star_apply, CStarMatrix.stdBasis_apply]
    by_cases hab : i = b ∧ i = a
    · obtain ⟨rfl, rfl⟩ := hab; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hab h),
        ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ False.elim (hab ⟨h2, h1⟩)]; simp
private def prodEffects :
    {m : ℕ} → (Fin m → QuantumObservable d Y) → (Fin m → Y) → CStarMatrix d d ℂ
  | 0, _, _ => 1
  | _ + 1, Ms, f => Ms 0 (f 0) * prodEffects (fun j ↦ Ms j.succ) (fun j ↦ f j.succ)
private lemma commute_prodEffects {m : ℕ} (Ms : Fin m → QuantumObservable d Y)
    (f : Fin m → Y) (X : CStarMatrix d d ℂ) (hcomm : ∀ a : Fin m, Commute X (Ms a (f a))) :
    Commute X (prodEffects Ms f) := by
  induction m with | zero => exact Commute.one_right X | succ _ ih =>
    exact Commute.mul_right (hcomm 0) (ih _ _ fun j ↦ hcomm j.succ)
private lemma isStarProjection_prodEffects {m : ℕ} (Ms : Fin m → QuantumObservable d Y)
    (hproj : ∀ a : Fin m, IsProjectiveObservable (Ms a))
    (hcomm : ∀ a b : Fin m, ∀ y₁ y₂ : Y, Commute (Ms a y₁) (Ms b y₂)) (f : Fin m → Y) :
    IsStarProjection (prodEffects Ms f) := by
  induction m with | zero => exact IsStarProjection.one _ | succ _ ih =>
    exact (hproj 0 (f 0)).mul (ih _ (fun j ↦ hproj j.succ) (fun a b ↦ hcomm a.succ b.succ) _)
      (commute_prodEffects _ _ (Ms 0 (f 0)) fun j ↦ hcomm 0 j.succ (f 0) (f j.succ))
private lemma sum_prodEffects_eq_one {m : ℕ} (Ms : Fin m → QuantumObservable d Y) :
    ∑ f : Fin m → Y, prodEffects Ms f = 1 := by
  induction m with | zero => rw [Fintype.sum_unique]; rfl | succ m ih =>
    let ec := Fin.consEquiv (fun _ : Fin (m + 1) ↦ Y)
    rw [← Equiv.sum_comp ec, Fintype.sum_prod_type]
    have hstep (y₀ : Y) : (∑ g : Fin m → Y, prodEffects Ms (ec (y₀, g))) = Ms 0 y₀ := by
      change ∑ g : Fin m → Y, Ms 0 y₀ * prodEffects (fun j ↦ Ms j.succ) g = Ms 0 y₀
      rw [← Finset.mul_sum, ih (fun j ↦ Ms j.succ), mul_one]
    simp_rw [hstep]; exact (Ms 0).sum_eq_one
private lemma sum_prodEffects_filter_eq [DecidableEq Y] {m : ℕ}
    (Ms : Fin m → QuantumObservable d Y) (a : Fin m) (ŷ : Y) :
    (∑ f : Fin m → Y, if f a = ŷ then prodEffects Ms f else 0) = Ms a ŷ := by
  induction m with | zero => exact Fin.elim0 a | succ m ih =>
    let ec := Fin.consEquiv (fun _ : Fin (m + 1) ↦ Y)
    rw [← Equiv.sum_comp ec, Fintype.sum_prod_type]; refine Fin.cases ?_ (fun b ↦ ?_) a
    · have hrow (y₀ : Y) : (∑ g : Fin m → Y, if ec (y₀, g) 0 = ŷ then prodEffects Ms (ec (y₀, g))
          else 0) = if y₀ = ŷ then Ms 0 y₀ else 0 := by
        change (∑ g : Fin m → Y,
          if y₀ = ŷ then Ms 0 y₀ * prodEffects (fun j ↦ Ms j.succ) g else 0) = _
        by_cases hy : y₀ = ŷ
        · simp only [hy, ↓reduceIte, ← Finset.mul_sum, sum_prodEffects_eq_one, mul_one]
        · simp [hy]
      simp_rw [hrow]; simp
    · have hrow (y₀ : Y) : (∑ g : Fin m → Y, if ec (y₀, g) b.succ = ŷ then
          prodEffects Ms (ec (y₀, g)) else 0) = Ms 0 y₀ * Ms b.succ ŷ := by
        change (∑ g : Fin m → Y,
          if g b = ŷ then Ms 0 y₀ * prodEffects (fun j ↦ Ms j.succ) g else 0) = _
        simp_rw [fun g : Fin m → Y ↦ (by split_ifs; exacts [rfl, (mul_zero _).symm] :
          (if g b = ŷ then Ms 0 y₀ * prodEffects (fun j ↦ Ms j.succ) g else 0) =
            Ms 0 y₀ * (if g b = ŷ then prodEffects (fun j ↦ Ms j.succ) g else 0)),
          ← Finset.mul_sum, ih (fun j ↦ Ms j.succ) b]
      simp_rw [hrow, ← Finset.sum_mul, (Ms 0).sum_eq_one, one_mul]

/-- Any finite family of pairwise-commuting projective quantum observables is jointly compatible. -/
theorem isJointlyCompatibleFamily_of_commute_projective {S : Set (QuantumObservable d Y)}
    (hfin : S.Finite) (hproj : ∀ M ∈ S, IsProjectiveObservable M)
    (hcomm : ∀ M₁ ∈ S, ∀ M₂ ∈ S, ∀ y₁ y₂ : Y, Commute (M₁ y₁) (M₂ y₂)) :
    IsJointlyCompatibleFamily S := by
  classical
  rw [isJointlyCompatibleFamily_iff_ite]
  let _ : Fintype S := hfin.fintype; let eS := Fintype.equivFin S
  let Ms (a : Fin (Fintype.card S)) : QuantumObservable d Y := (eS.symm a).1
  let J : QuantumObservable d (Fin (Fintype.card S) → Y) := QuantumObservable.mk (prodEffects Ms)
    (fun f ↦ (isStarProjection_prodEffects Ms (fun a ↦ hproj _ (eS.symm a).2)
      (fun a b ↦ hcomm _ (eS.symm a).2 _ (eS.symm b).2) f).nonneg) (sum_prodEffects_eq_one Ms)
  let eΩ := Fintype.equivFin (Fin (Fintype.card S) → Y)
  refine ⟨Fintype.card (Fin (Fintype.card S) → Y), reindexObservable eΩ J,
    fun M ω ↦ (eΩ.symm ω) (eS M), fun M ŷ ↦ ?_⟩
  rw [← Equiv.sum_comp eΩ]; simp only [reindexObservable_apply, Equiv.symm_apply_apply]
  dsimp only [J]; simp_rw [QuantumObservable.mk_apply]
  rw [sum_prodEffects_filter_eq Ms (eS M) ŷ]; simp [Ms]
end JointCompatibility

/-! ### 2. Compatibility Partitions of a Finite Concept Class -/
section CompatibilityPartition
variable {d Y : Type*} [Fintype d] [Fintype Y] [DecidableEq d]

/-- A compatibility partition (cover) of a measurement concept class `C` into `numBins ≥ 1`
nonempty finite jointly compatible subclasses whose union equals `C`. -/
structure CompatibilityPartition (C : Set (QuantumObservable d Y)) where
  /-- Number of bins in the compatibility partition. -/
  numBins : ℕ
  /-- Positivity of the number of bins (`0 < numBins`). -/
  numBins_pos : 0 < numBins
  /-- Subclasses `C_r` indexed by `r : Fin numBins`. -/
  bins : Fin numBins → Set (QuantumObservable d Y)
  /-- Each bin is nonempty. -/
  bins_nonempty : ∀ r, (bins r).Nonempty
  /-- Each bin is finite. -/
  bins_finite : ∀ r, (bins r).Finite
  /-- Each bin forms a jointly compatible family of observables. -/
  bins_compatible : ∀ r, IsJointlyCompatibleFamily (bins r)
  /-- The union of all bins equals `C`. -/
  iUnion_bins : (⋃ r, bins r) = C

/-- Every bin of a compatibility partition of `C` is a subset of `C`. -/
theorem CompatibilityPartition.bins_subset {C : Set (QuantumObservable d Y)}
    (P : CompatibilityPartition C) (r : Fin P.numBins) : P.bins r ⊆ C :=
  fun _ hM ↦ P.iUnion_bins ▸ Set.mem_iUnion.mpr ⟨r, hM⟩

/-- Any concept class admitting a `CompatibilityPartition` is nonempty. -/
theorem CompatibilityPartition.nonempty {C : Set (QuantumObservable d Y)}
    (P : CompatibilityPartition C) : C.Nonempty :=
  (P.bins_nonempty ⟨0, P.numBins_pos⟩).mono (P.bins_subset ⟨0, P.numBins_pos⟩)

/-- Any concept class admitting a `CompatibilityPartition` is finite. -/
theorem CompatibilityPartition.finite {C : Set (QuantumObservable d Y)}
    (P : CompatibilityPartition C) : C.Finite :=
  P.iUnion_bins ▸ Set.finite_iUnion P.bins_finite

/-- Every bin of a compatibility partition has positive `Set.ncard`. -/
theorem CompatibilityPartition.ncard_bins_pos {C : Set (QuantumObservable d Y)}
    (P : CompatibilityPartition C) (r : Fin P.numBins) : 0 < (P.bins r).ncard :=
  (Set.ncard_pos (P.bins_finite r)).mpr (P.bins_nonempty r)

/-- Singleton compatibility partition of a nonempty finite concept class `C` into `C.ncard`
singleton bins `{M}`, witnessing that every nonempty finite concept class admits a compatibility
partition. -/
def CompatibilityPartition.singletonPartition {C : Set (QuantumObservable d Y)}
    (hC_ne : C.Nonempty) (hC_fin : C.Finite) : CompatibilityPartition C :=
  let e : hC_fin.toFinset ≃ Fin C.ncard := (Fintype.equivFin hC_fin.toFinset).trans
    (finCongr ((Fintype.card_coe _).trans (Set.ncard_eq_toFinset_card C hC_fin).symm))
  { numBins := C.ncard, numBins_pos := (Set.ncard_pos hC_fin).mpr hC_ne
    bins := fun r ↦ {(e.symm r).1}, bins_nonempty := fun _ ↦ Set.singleton_nonempty _
    bins_finite := fun _ ↦ Set.finite_singleton _
    bins_compatible := fun _ ↦ isJointlyCompatibleFamily_singleton _
    iUnion_bins := by
      ext M; simp only [Set.mem_iUnion, Set.mem_singleton_iff]
      exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ hC_fin.mem_toFinset.mp (e.symm r).2,
        fun hM ↦ ⟨e ⟨M, hC_fin.mem_toFinset.mpr hM⟩, by simp⟩⟩ }
@[simp, grind =] theorem CompatibilityPartition.singletonPartition_numBins
    {C : Set (QuantumObservable d Y)} (hC_ne : C.Nonempty) (hC_fin : C.Finite) :
    (CompatibilityPartition.singletonPartition hC_ne hC_fin).numBins = C.ncard := by rfl
@[simp, grind =] theorem CompatibilityPartition.ncard_singletonPartition_bins
    {C : Set (QuantumObservable d Y)} (hC_ne : C.Nonempty) (hC_fin : C.Finite)
    (r : Fin (CompatibilityPartition.singletonPartition hC_ne hC_fin).numBins) :
    ((CompatibilityPartition.singletonPartition hC_ne hC_fin).bins r).ncard = 1 :=
  Set.ncard_singleton _

/-- Single-bin compatibility partition (`numBins = 1`) of a nonempty finite jointly compatible
concept class `C`. -/
def CompatibilityPartition.singleBinPartition {C : Set (QuantumObservable d Y)}
    (hC_ne : C.Nonempty) (hC_fin : C.Finite) (hcomp : IsJointlyCompatibleFamily C) :
    CompatibilityPartition C where
  numBins := 1; numBins_pos := Nat.one_pos; bins := fun _ ↦ C
  bins_nonempty := fun _ ↦ hC_ne; bins_finite := fun _ ↦ hC_fin; bins_compatible := fun _ ↦ hcomp
  iUnion_bins := by ext M; simp
@[simp, grind =] theorem CompatibilityPartition.singleBinPartition_numBins
    {C : Set (QuantumObservable d Y)} (hC_ne : C.Nonempty) (hC_fin : C.Finite)
    (hcomp : IsJointlyCompatibleFamily C) :
    (CompatibilityPartition.singleBinPartition hC_ne hC_fin hcomp).numBins = 1 := by rfl
@[simp, grind =] theorem CompatibilityPartition.singleBinPartition_bins
    {C : Set (QuantumObservable d Y)} (hC_ne : C.Nonempty) (hC_fin : C.Finite)
    (hcomp : IsJointlyCompatibleFamily C)
    (r : Fin (CompatibilityPartition.singleBinPartition hC_ne hC_fin hcomp).numBins) :
    (CompatibilityPartition.singleBinPartition hC_ne hC_fin hcomp).bins r = C := by rfl

/-- Sample-complexity upper bound associated with a compatibility partition `P` at accuracy `ε`
and failure tolerance `δ`:
`∑ r : Fin P.numBins, ⌈(8 / ε ^ 2) * log (2 * P.numBins * |C_r| / δ)⌉₊`. -/
def compatibilityPartitionBound {C : Set (QuantumObservable d Y)}
    (P : CompatibilityPartition C) (ε δ : ℝ) : ℕ :=
  ∑ r : Fin P.numBins,
    Nat.ceil ((8 / ε ^ 2) * Real.log (2 * (P.numBins : ℝ) * ((P.bins r).ncard : ℝ) / δ))
theorem compatibilityPartitionBound_def {C : Set (QuantumObservable d Y)}
    (P : CompatibilityPartition C) : compatibilityPartitionBound P = fun ε δ : ℝ ↦
      ∑ r : Fin P.numBins, Nat.ceil
        ((8 / ε ^ 2) * Real.log (2 * (P.numBins : ℝ) * ((P.bins r).ncard : ℝ) / δ)) := by rfl
@[simp, grind =] theorem compatibilityPartitionBound_apply {C : Set (QuantumObservable d Y)}
    (P : CompatibilityPartition C) (ε δ : ℝ) : compatibilityPartitionBound P ε δ =
      ∑ r : Fin P.numBins, Nat.ceil
        ((8 / ε ^ 2) * Real.log (2 * (P.numBins : ℝ) * ((P.bins r).ncard : ℝ) / δ)) := by rfl

/-- Evaluation of `compatibilityPartitionBound` on `singleBinPartition` (`b = 1`). -/
theorem compatibilityPartitionBound_singleBinPartition {C : Set (QuantumObservable d Y)}
    (hC_ne : C.Nonempty) (hC_fin : C.Finite) (hcomp : IsJointlyCompatibleFamily C) (ε δ : ℝ) :
    compatibilityPartitionBound (CompatibilityPartition.singleBinPartition hC_ne hC_fin hcomp) ε δ =
      Nat.ceil ((8 / ε ^ 2) * Real.log (2 * (C.ncard : ℝ) / δ)) := by
  simp [compatibilityPartitionBound_apply]

/-- Evaluation of `compatibilityPartitionBound` on `singletonPartition` (`b = C.ncard`). -/
theorem compatibilityPartitionBound_singletonPartition {C : Set (QuantumObservable d Y)}
    (hC_ne : C.Nonempty) (hC_fin : C.Finite) (ε δ : ℝ) :
    compatibilityPartitionBound (CompatibilityPartition.singletonPartition hC_ne hC_fin) ε δ =
      C.ncard * Nat.ceil ((8 / ε ^ 2) * Real.log (2 * (C.ncard : ℝ) / δ)) := by
  simp [compatibilityPartitionBound_apply]
end CompatibilityPartition

/-! ### 3. Compatibility-Partition QERM Learner & Sample Complexity Bounds -/
section CompatibilityQERM
section LearnerConstruction
variable {d Y : Type*} [Fintype d] [Fintype Y] [DecidableEq d]
private def binSampleSize {C : Set (QuantumObservable d Y)}
    (P : CompatibilityPartition C) (ε δ : ℝ) (r : Fin P.numBins) : ℕ :=
  Nat.ceil ((8 / ε ^ 2) * Real.log (2 * (P.numBins : ℝ) * ((P.bins r).ncard : ℝ) / δ))
private def binOffset {C : Set (QuantumObservable d Y)}
    (P : CompatibilityPartition C) (ε δ : ℝ) (r : Fin P.numBins) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < r), binSampleSize P ε δ j
private lemma binOffset_add_le_of_lt {C : Set (QuantumObservable d Y)}
    (P : CompatibilityPartition C) (ε δ : ℝ) {r₁ r₂ : Fin P.numBins} (hlt : r₁ < r₂) :
    binOffset P ε δ r₁ + binSampleSize P ε δ r₁ ≤ binOffset P ε δ r₂ := by
  have hnotmem : r₁ ∉ Finset.univ.filter (· < r₁) := by simp
  have hsub : insert r₁ (Finset.univ.filter (· < r₁)) ⊆ Finset.univ.filter (· < r₂) := by
    intro j hj; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hj with rfl | hjlt; exacts [hlt, hjlt.trans hlt]
  rw [binOffset, Nat.add_comm, ← Finset.sum_insert hnotmem]
  exact Finset.sum_le_sum_of_subset hsub
private lemma binOffset_add_le_bound {C : Set (QuantumObservable d Y)}
    (P : CompatibilityPartition C) (ε δ : ℝ) (r : Fin P.numBins) :
    binOffset P ε δ r + binSampleSize P ε δ r ≤ compatibilityPartitionBound P ε δ := by
  have hnotmem : r ∉ Finset.univ.filter (· < r) := by simp
  rw [binOffset, Nat.add_comm, ← Finset.sum_insert hnotmem, compatibilityPartitionBound_apply]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
private def inBinBlock {C : Set (QuantumObservable d Y)}
    (P : CompatibilityPartition C) (ε δ : ℝ) (r : Fin P.numBins) (i : ℕ) : Prop :=
  binOffset P ε δ r ≤ i ∧ i < binOffset P ε δ r + binSampleSize P ε δ r
private lemma inBinBlock_unique {C : Set (QuantumObservable d Y)}
    (P : CompatibilityPartition C) (ε δ : ℝ) {r₁ r₂ : Fin P.numBins} {i : ℕ}
    (h₁ : inBinBlock P ε δ r₁ i) (h₂ : inBinBlock P ε δ r₂ i) : r₁ = r₂ := by
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact False.elim (Nat.not_le.mpr h₁.2 ((binOffset_add_le_of_lt P ε δ hlt).trans h₂.1))
  · rfl
  · exact False.elim (Nat.not_le.mpr h₂.2 ((binOffset_add_le_of_lt P ε δ hgt).trans h₁.1))
private def sampleBin {C : Set (QuantumObservable d Y)}
    (P : CompatibilityPartition C) (ε δ : ℝ) (i : ℕ) : Fin P.numBins := by
  classical exact if h : ∃ r, inBinBlock P ε δ r i then h.choose else ⟨0, P.numBins_pos⟩
private lemma sampleBin_offset_add {C : Set (QuantumObservable d Y)}
    (P : CompatibilityPartition C) (ε δ : ℝ) (r : Fin P.numBins)
    (j : Fin (binSampleSize P ε δ r)) : sampleBin P ε δ (binOffset P ε δ r + j.1) = r := by
  classical
  have hi : inBinBlock P ε δ r (binOffset P ε δ r + j.1) :=
    ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.2 _⟩
  rw [sampleBin]; split_ifs with h
  exacts [inBinBlock_unique P ε δ h.choose_spec hi, False.elim (h ⟨r, hi⟩)]
private def binSampleIdx {C : Set (QuantumObservable d Y)} (P : CompatibilityPartition C)
    (ε δ : ℝ) {n : ℕ} (hn : compatibilityPartitionBound P ε δ ≤ n) (r : Fin P.numBins) :
    Fin (binSampleSize P ε δ r) ↪ Fin n where
  toFun j := ⟨binOffset P ε δ r + j.1,
    lt_of_lt_of_le (Nat.add_lt_add_left j.2 _) ((binOffset_add_le_bound P ε δ r).trans hn)⟩
  inj' _ _ h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
private def binNumOutcomes {C : Set (QuantumObservable d Y)}
    (P : CompatibilityPartition C) (r : Fin P.numBins) : ℕ := (P.bins_compatible r).choose
private def binMotherPOVM {C : Set (QuantumObservable d Y)} (P : CompatibilityPartition C)
    (r : Fin P.numBins) : QuantumObservable d (Fin (binNumOutcomes P r)) :=
  (P.bins_compatible r).choose_spec.choose
private def binPostProcess {C : Set (QuantumObservable d Y)} (P : CompatibilityPartition C)
    (r : Fin P.numBins) : P.bins r → Fin (binNumOutcomes P r) → Y :=
  (P.bins_compatible r).choose_spec.choose_spec.choose
private lemma binMotherPOVM_spec {C : Set (QuantumObservable d Y)} (P : CompatibilityPartition C)
    (r : Fin P.numBins) (M : P.bins r) (ŷ : Y) : M.1 ŷ = ∑ ω : Fin (binNumOutcomes P r),
      {ω' | binPostProcess P r M ω' = ŷ}.indicator (binMotherPOVM P r) ω :=
  (P.bins_compatible r).choose_spec.choose_spec.choose_spec M ŷ
private abbrev SampleOutcome {C : Set (QuantumObservable d Y)}
    (P : CompatibilityPartition C) (ε δ : ℝ) (i : ℕ) := Fin (binNumOutcomes P (sampleBin P ε δ i))
private def samplePOVM {C : Set (QuantumObservable d Y)} (P : CompatibilityPartition C)
    (ε δ : ℝ) (i : ℕ) : QuantumObservable d (SampleOutcome P ε δ i) :=
  binMotherPOVM P (sampleBin P ε δ i)
private abbrev CandidateIdx {C : Set (QuantumObservable d Y)} (P : CompatibilityPartition C) :=
  Σ r : Fin P.numBins, (P.bins_finite r).toFinset
private lemma nonempty_candidateIdx {C : Set (QuantumObservable d Y)}
    (P : CompatibilityPartition C) : Nonempty (CandidateIdx P) :=
  let ⟨M₀, hM₀⟩ := P.bins_nonempty ⟨0, P.numBins_pos⟩
  ⟨⟨⟨0, P.numBins_pos⟩, ⟨M₀, (P.bins_finite _).mem_toFinset.mpr hM₀⟩⟩⟩
private def binEmpLoss {C : Set (QuantumObservable d Y)} (P : CompatibilityPartition C)
    (l : Y → Y → ℝ) (ε δ : ℝ) {n : ℕ} (hn : compatibilityPartitionBound P ε δ ≤ n)
    (ys : Fin n → Y) (ω : ∀ i : Fin n, SampleOutcome P ε δ i.1)
    (r : Fin P.numBins) (M : P.bins r) : ℝ :=
  (binSampleSize P ε δ r : ℝ)⁻¹ * ∑ j : Fin (binSampleSize P ε δ r),
    l (ys (binSampleIdx P ε δ hn r j)) (binPostProcess P r M
      (finCongr (congrArg (binNumOutcomes P) (sampleBin_offset_add P ε δ r j))
        (ω (binSampleIdx P ε δ hn r j))))
private def candidateLoss {C : Set (QuantumObservable d Y)} (P : CompatibilityPartition C)
    (l : Y → Y → ℝ) (ε δ : ℝ) {n : ℕ} (hn : compatibilityPartitionBound P ε δ ≤ n)
    (ys : Fin n → Y) (ω : ∀ i : Fin n, SampleOutcome P ε δ i.1) (c : CandidateIdx P) : ℝ :=
  binEmpLoss P l ε δ hn ys ω c.1 ⟨c.2.1, (P.bins_finite c.1).mem_toFinset.mp c.2.2⟩
private def selectMinCandidate {C : Set (QuantumObservable d Y)} (P : CompatibilityPartition C)
    (l : Y → Y → ℝ) (ε δ : ℝ) {n : ℕ} (hn : compatibilityPartitionBound P ε δ ≤ n)
    (ys : Fin n → Y) (ω : ∀ i : Fin n, SampleOutcome P ε δ i.1) : CandidateIdx P :=
  have := nonempty_candidateIdx P
  (Finset.exists_min_image Finset.univ (candidateLoss P l ε δ hn ys ω) Finset.univ_nonempty).choose
private lemma selectMinCandidate_le {C : Set (QuantumObservable d Y)}
    (P : CompatibilityPartition C) (l : Y → Y → ℝ) (ε δ : ℝ) {n : ℕ}
    (hn : compatibilityPartitionBound P ε δ ≤ n) (ys : Fin n → Y)
    (ω : ∀ i : Fin n, SampleOutcome P ε δ i.1) (r : Fin P.numBins) (M : P.bins r) :
    candidateLoss P l ε δ hn ys ω (selectMinCandidate P l ε δ hn ys ω) ≤
      binEmpLoss P l ε δ hn ys ω r M := by
  have := nonempty_candidateIdx P; exact (Finset.exists_min_image Finset.univ
    (candidateLoss P l ε δ hn ys ω) Finset.univ_nonempty).choose_spec.2
    ⟨r, ⟨M.1, (P.bins_finite r).mem_toFinset.mpr M.2⟩⟩ (Finset.mem_univ _)
private def compatibilitySingleCopyLearner {C : Set (QuantumObservable d Y)}
    (P : CompatibilityPartition C) (l : Y → Y → ℝ) (ε δ : ℝ) :
    SingleCopyQuantumLearner d Y (fun n (i : Fin n) ↦ SampleOutcome P ε δ i.1) where
  singleMeas _ _ i := samplePOVM P ε δ i.1
  select n ys ω := if hn : compatibilityPartitionBound P ε δ ≤ n then
    (selectMinCandidate P l ε δ hn ys ω).2.1 else P.nonempty.some

/-- Compatibility-partition quantum empirical risk minimization (QERM) learner: divides the
samples into disjoint blocks of size `⌈(8 / ε ^ 2) * log (2 * b * |C_r| / δ)⌉₊` for each
compatible bin `C_r` of `P`, measures each bin's mother POVM single-copy-wise on its block,
reconstructs empirical losses via post-processing, and outputs a global empirical risk minimizer
in `C`. -/
def compatibilityQERMLearner {C : Set (QuantumObservable d Y)}
    (P : CompatibilityPartition C) (l : Y → Y → ℝ) (ε δ : ℝ) : QuantumLearner d Y :=
  (compatibilitySingleCopyLearner P l ε δ).toQuantumLearner

/-- Every predictor returned by `compatibilityQERMLearner` belongs to the concept class `C`. -/
theorem compatibilityQERMLearner_select_mem {C : Set (QuantumObservable d Y)}
    (P : CompatibilityPartition C) (l : Y → Y → ℝ) (ε δ : ℝ) (n : ℕ) (ys : Fin n → Y)
    (k : Fin ((compatibilityQERMLearner P l ε δ).numOutcomes n)) :
    (compatibilityQERMLearner P l ε δ).select n ys k ∈ C := by
  let e := Fintype.equivFin (∀ i : Fin n, SampleOutcome P ε δ i.1)
  change (compatibilitySingleCopyLearner P l ε δ).select n ys (e.symm k) ∈ C
  dsimp only [compatibilitySingleCopyLearner]; split_ifs with hn
  · let ĉ := selectMinCandidate P l ε δ hn ys (e.symm k)
    exact P.bins_subset ĉ.1 ((P.bins_finite ĉ.1).mem_toFinset.mp ĉ.2.2)
  · exact P.nonempty.some_mem
private lemma one_lt_two_mul_bins_div {C : Set (QuantumObservable d Y)}
    (P : CompatibilityPartition C) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (r : Fin P.numBins) :
    1 < 2 * (P.numBins : ℝ) * ((P.bins r).ncard : ℝ) / δ := by
  have hbmr : (1 : ℝ) ≤ (P.numBins : ℝ) * ((P.bins r).ncard : ℝ) :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr P.numBins_pos)
      (Nat.one_le_cast.mpr (P.ncard_bins_pos r))
  rw [one_lt_div hδ.1]; linarith [hδ.2]
private lemma binSampleSize_pos {C : Set (QuantumObservable d Y)} (P : CompatibilityPartition C)
    {ε δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (r : Fin P.numBins) :
    0 < binSampleSize P ε δ r :=
  Nat.ceil_pos.mpr (mul_pos (div_pos (by norm_num) (pow_pos hε.1 2))
    (Real.log_pos (one_lt_two_mul_bins_div P hδ r)))
private lemma two_mul_exp_binSampleSize_le {C : Set (QuantumObservable d Y)}
    (P : CompatibilityPartition C) {ε δ : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (r : Fin P.numBins) :
    2 * Real.exp (-2 * (binSampleSize P ε δ r : ℝ) * (ε / 3) ^ 2) ≤
      δ / ((P.numBins : ℝ) * ((P.bins r).ncard : ℝ)) := by
  let b : ℝ := P.numBins; let mr : ℝ := (P.bins r).ncard
  have hb_pos : 0 < b := Nat.cast_pos.mpr P.numBins_pos
  have hmr_pos : 0 < mr := Nat.cast_pos.mpr (P.ncard_bins_pos r)
  have hratio_gt1 : 1 < 2 * b * mr / δ := one_lt_two_mul_bins_div P hδ r
  have hmul : 8 * Real.log (2 * b * mr / δ) ≤ (binSampleSize P ε δ r : ℝ) * ε ^ 2 := by
    have hceil : (8 / ε ^ 2) * Real.log (2 * b * mr / δ) ≤ binSampleSize P ε δ r := Nat.le_ceil _
    have := mul_le_mul_of_nonneg_right hceil (pow_pos hε.1 2).le
    rwa [show (8 / ε ^ 2) * Real.log (2 * b * mr / δ) * ε ^ 2 =
      8 * Real.log (2 * b * mr / δ) by field_simp [hε.1.ne']] at this
  have hlog_le : Real.log (2 * b * mr / δ) ≤ 2 * (binSampleSize P ε δ r : ℝ) * (ε / 3) ^ 2 := by
    have := Real.log_pos hratio_gt1; rw [show 2 * (binSampleSize P ε δ r : ℝ) * (ε / 3) ^ 2 =
      (2 / 9 : ℝ) * ((binSampleSize P ε δ r : ℝ) * ε ^ 2) by ring]; linarith
  have hexp : Real.exp (-2 * (binSampleSize P ε δ r : ℝ) * (ε / 3) ^ 2) ≤ δ / (2 * b * mr) := by
    refine (Real.exp_le_exp.mpr (by linarith : _ ≤ -Real.log (2 * b * mr / δ))).trans_eq ?_
    rw [Real.exp_neg, Real.exp_log (zero_lt_one.trans hratio_gt1), inv_div]
  refine (mul_le_mul_of_nonneg_left hexp zero_le_two).trans_eq ?_
  dsimp only [b, mr]; field_simp [hb_pos.ne', hmr_pos.ne']
end LearnerConstruction
section BornSampleMeasureHelpers
private lemma fintype_sum_measure_apply {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : ι → Measure α) (s : Set α) : (∑ i : ι, μ i) s = ∑ i : ι, μ i s := by
  rw [← Measure.sum_fintype, Measure.sum_apply_of_countable, tsum_fintype]
private lemma lintegral_fintype_sum_measure {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (f : α → ℝ≥0∞) (μ : ι → Measure α) : (∫⁻ a, f a ∂∑ i : ι, μ i) = ∑ i : ι, ∫⁻ a, f a ∂μ i := by
  rw [← Measure.sum_fintype, lintegral_sum_measure, tsum_fintype]
private lemma lintegral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ a, ∑ i ∈ s, f i a ∂μ) = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]; rw [lintegral_add_left (hf i (Finset.mem_insert_self i s)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]
private lemma continuous_ofMatrix {d : Type*} :
    Continuous (CStarMatrix.ofMatrix : Matrix d d ℂ → CStarMatrix d d ℂ) :=
  CStarMatrix.ofMatrix_eq_ofMatrixL (m := d) (n := d) (A := ℂ) ▸ CStarMatrix.ofMatrixL.continuous
variable {d Y : Type*} [Fintype d] [DecidableEq d]
private def bornWeight {k : ℕ} (G : QuantumObservable d (Fin k)) (ω : Fin k)
    (s : Matrix d d ℂ × Y) : ℝ≥0∞ := ENNReal.ofReal (bornProb G (CStarMatrix.ofMatrix s.1) ω)
variable [MeasurableSpace Y]
private lemma measurable_bornWeight {k : ℕ} (G : QuantumObservable d (Fin k)) (ω : Fin k) :
    Measurable (bornWeight G ω : Matrix d d ℂ × Y → ℝ≥0∞) :=
  ENNReal.measurable_ofReal.comp
    (((continuous_bornProb G ω).comp continuous_ofMatrix).measurable.comp measurable_fst)
private lemma isFiniteMeasure_withDensity_bornWeight {k : ℕ} {D : Measure (Matrix d d ℂ × Y)}
    (hD : IsQuantumSampleDistribution D) (G : QuantumObservable d (Fin k)) (ω : Fin k) :
    IsFiniteMeasure (D.withDensity (bornWeight G ω)) := by
  have := hD.isProbabilityMeasure
  refine isFiniteMeasure_withDensity
    (ne_of_lt ((lintegral_mono_ae (g := fun _ ↦ (1 : ℝ≥0∞)) ?_).trans_lt (by simp)))
  filter_upwards [hD.ae_cstarIsDensityMatrix] with s hs
  exact ENNReal.ofReal_le_one.mpr (bornProb_le_one G hs ω)
private def bornSampleMeasure {k : ℕ} (D : Measure (Matrix d d ℂ × Y))
    (G : QuantumObservable d (Fin k)) : Measure ((Matrix d d ℂ × Y) × Fin k) :=
  ∑ ω : Fin k, (D.withDensity (bornWeight G ω)).map (fun s ↦ (s, ω))
private lemma isProbabilityMeasure_bornSampleMeasure {k : ℕ} {D : Measure (Matrix d d ℂ × Y)}
    (hD : IsQuantumSampleDistribution D) (G : QuantumObservable d (Fin k)) :
    IsProbabilityMeasure (bornSampleMeasure D G) := by
  have := hD.isProbabilityMeasure; refine ⟨?_⟩; rw [bornSampleMeasure, fintype_sum_measure_apply]
  have hterm (ω : Fin k) : ((D.withDensity (bornWeight G ω)).map (fun s ↦ (s, ω))) Set.univ =
      ∫⁻ s, bornWeight G ω s ∂D := by
    have hm : Measurable fun s : Matrix d d ℂ × Y ↦ (s, ω) := measurable_id.prodMk measurable_const
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  simp_rw [hterm, ← lintegral_sum_finset _ fun ω _ ↦ measurable_bornWeight G ω]
  have hae : (fun s ↦ ∑ ω : Fin k, bornWeight G ω s) =ᵐ[D] fun _ ↦ (1 : ℝ≥0∞) := by
    filter_upwards [hD.ae_cstarIsDensityMatrix] with s hs; simp only [bornWeight]
    rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ ↦ bornProb_nonneg G hs ω,
      sum_bornProb_eq_one G hs, ENNReal.ofReal_one]
  rw [lintegral_congr_ae hae]; simp
private lemma pi_bornSampleMeasure_eq {n : ℕ} {κ : Fin n → ℕ} {D : Measure (Matrix d d ℂ × Y)}
    (hD : IsQuantumSampleDistribution D) (Gs : (i : Fin n) → QuantumObservable d (Fin (κ i))) :
    Measure.pi (fun i : Fin n ↦ bornSampleMeasure D (Gs i)) =
      ∑ ω : (∀ i : Fin n, Fin (κ i)), ((Measure.pi fun _ : Fin n ↦ D).withDensity
        (fun s ↦ ∏ i : Fin n, bornWeight (Gs i) (ω i) (s i))).map (fun s i ↦ (s i, ω i)) := by
  have := hD.isProbabilityMeasure
  have := fun i : Fin n ↦ isProbabilityMeasure_bornSampleMeasure hD (Gs i)
  refine Measure.pi_eq fun A hA ↦ ?_; rw [fintype_sum_measure_apply]
  let F (i : Fin n) (ωi : Fin (κ i)) : ℝ≥0∞ :=
    ((D.withDensity (bornWeight (Gs i) ωi)).map (fun s ↦ (s, ωi))) (A i)
  have hterm (ω : ∀ i : Fin n, Fin (κ i)) : (((Measure.pi fun _ : Fin n ↦ D).withDensity
      (fun s ↦ ∏ i : Fin n, bornWeight (Gs i) (ω i) (s i))).map
        (fun s i ↦ (s i, ω i))) (Set.univ.pi A) = ∏ i : Fin n, F i (ω i) := by
    have := fun i : Fin n ↦ isFiniteMeasure_withDensity_bornWeight hD (Gs i) (ω i)
    have hm : Measurable fun (s : Fin n → Matrix d d ℂ × Y) (i : Fin n) ↦ (s i, ω i) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).prodMk measurable_const
    have hpre : (fun (s : Fin n → Matrix d d ℂ × Y) (i : Fin n) ↦ (s i, ω i)) ⁻¹'
        Set.univ.pi A = Set.univ.pi (fun i ↦ (fun s ↦ (s, ω i)) ⁻¹' A i) := by ext s; simp
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hA), hpre,
      ← TauCeti.pi_withDensity (fun _ : Fin n ↦ D) (fun i ↦ measurable_bornWeight (Gs i) (ω i)),
      Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ (Measure.map_apply
      (measurable_id.prodMk measurable_const : Measurable fun s ↦ (s, ω i)) (hA i)).symm
  simp_rw [hterm]; rw [← Fintype.prod_sum]
  exact Finset.prod_congr rfl fun _ _ ↦ (fintype_sum_measure_apply _ _).symm
private lemma measureReal_pi_bornSampleMeasure {n : ℕ} {κ : Fin n → ℕ}
    {D : Measure (Matrix d d ℂ × Y)} (hD : IsQuantumSampleDistribution D)
    (Gs : (i : Fin n) → QuantumObservable d (Fin (κ i)))
    {E : Set (∀ i : Fin n, (Matrix d d ℂ × Y) × Fin (κ i))} (hE : MeasurableSet E) :
    (Measure.pi (fun i : Fin n ↦ bornSampleMeasure D (Gs i))).real E =
      ∫ s : Fin n → Matrix d d ℂ × Y, (∑ ω : (∀ i : Fin n, Fin (κ i)),
        ((fun s' i ↦ (s' i, ω i)) ⁻¹' E).indicator
          (fun s' ↦ ∏ i : Fin n, bornProb (Gs i) (CStarMatrix.ofMatrix (s' i).1) (ω i)) s)
        ∂Measure.pi (fun _ : Fin n ↦ D) := by
  have := hD.isProbabilityMeasure; let μ := Measure.pi (fun _ : Fin n ↦ D)
  have hae : ∀ᵐ s : Fin n → Matrix d d ℂ × Y ∂μ,
      ∀ i : Fin n, CStarMatrix.IsDensityMatrix (CStarMatrix.ofMatrix (s i).1) :=
    Filter.eventually_all.mpr fun i ↦
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ D) i).ae hD.ae_cstarIsDensityMatrix
  rw [measureReal_def, pi_bornSampleMeasure_eq hD Gs, fintype_sum_measure_apply]
  have hm (ω : ∀ i : Fin n, Fin (κ i)) :
      Measurable fun (s : Fin n → Matrix d d ℂ × Y) (i : Fin n) ↦ (s i, ω i) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).prodMk measurable_const
  have hterm (ω : ∀ i : Fin n, Fin (κ i)) :
      ((μ.withDensity (fun s ↦ ∏ i : Fin n, bornWeight (Gs i) (ω i) (s i))).map
        (fun s i ↦ (s i, ω i))) E = ∫⁻ s, ((fun s' i ↦ (s' i, ω i)) ⁻¹' E).indicator
          (fun s' ↦ ∏ i : Fin n, bornWeight (Gs i) (ω i) (s' i)) s ∂μ := by
    rw [Measure.map_apply (hm ω) hE, withDensity_apply _ (hE.preimage (hm ω)),
      lintegral_indicator (hE.preimage (hm ω))]
  have hmeas_ind (ω : ∀ i : Fin n, Fin (κ i)) :
      Measurable (((fun s' i ↦ (s' i, ω i)) ⁻¹' E).indicator
        (fun s' : Fin n → Matrix d d ℂ × Y ↦ ∏ i : Fin n, bornWeight (Gs i) (ω i) (s' i))) :=
    (Finset.measurable_prod _ fun i _ ↦ (measurable_bornWeight (Gs i) (ω i)).comp
      (measurable_pi_apply i)).indicator (hE.preimage (hm ω))
  rw [Finset.sum_congr rfl fun ω _ ↦ hterm ω, ← lintegral_sum_finset _ fun ω _ ↦ hmeas_ind ω]
  let g (s : Fin n → Matrix d d ℂ × Y) : ℝ := ∑ ω : (∀ i : Fin n, Fin (κ i)),
    ((fun s' i ↦ (s' i, ω i)) ⁻¹' E).indicator
      (fun s' ↦ ∏ i : Fin n, bornProb (Gs i) (CStarMatrix.ofMatrix (s' i).1) (ω i)) s
  have hg_meas : Measurable g := Finset.measurable_sum _ fun ω _ ↦
    (Finset.measurable_prod _ fun i _ ↦
      ((continuous_bornProb (Gs i) (ω i)).comp continuous_ofMatrix).measurable.comp
        (measurable_fst.comp (measurable_pi_apply i))).indicator (hE.preimage (hm ω))
  have hae_eq : (fun s ↦ ∑ ω : (∀ i : Fin n, Fin (κ i)),
      ((fun s' i ↦ (s' i, ω i)) ⁻¹' E).indicator
        (fun s' ↦ ∏ i : Fin n, bornWeight (Gs i) (ω i) (s' i)) s) =ᵐ[μ]
      fun s ↦ ENNReal.ofReal (g s) := by
    filter_upwards [hae] with s hs; dsimp only [g]
    rw [ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
      (f := fun ω : (∀ i : Fin n, Fin (κ i)) ↦ ((fun s' i ↦ (s' i, ω i)) ⁻¹' E).indicator
        (fun s' ↦ ∏ i : Fin n, bornProb (Gs i) (CStarMatrix.ofMatrix (s' i).1) (ω i)) s)
      (fun ω _ ↦ Set.indicator_apply_nonneg fun _ ↦
        Finset.prod_nonneg fun i _ ↦ bornProb_nonneg (Gs i) (hs i) (ω i))]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hmem : s ∈ (fun s' i ↦ (s' i, ω i)) ⁻¹' E
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
        ENNReal.ofReal_prod_of_nonneg fun i _ ↦ bornProb_nonneg (Gs i) (hs i) (ω i)]; rfl
    · simp [Set.indicator_of_notMem hmem]
  have hg_nn : ∀ᵐ s ∂μ, 0 ≤ g s := by
    filter_upwards [hae] with s hs; exact Finset.sum_nonneg fun ω _ ↦ Set.indicator_apply_nonneg
      fun _ ↦ Finset.prod_nonneg fun i _ ↦ bornProb_nonneg (Gs i) (hs i) (ω i)
  rw [lintegral_congr_ae hae_eq,
    ← integral_eq_lintegral_of_nonneg_ae hg_nn hg_meas.aestronglyMeasurable]
end BornSampleMeasureHelpers
section ConcentrationProof
variable {d Y : Type*} [Fintype d] [Fintype Y] [DecidableEq d] [MeasurableSpace Y]
private lemma integral_bornSampleMeasure_cast {C : Set (QuantumObservable d Y)}
    (P : CompatibilityPartition C) {D : Measure (Matrix d d ℂ × Y)}
    (l : Y → Y → ℝ) {r' r : Fin P.numBins} (h : r' = r) (M : P.bins r) :
    (∫ z, l z.1.2 (binPostProcess P r M (finCongr (congrArg (binNumOutcomes P) h) z.2))
      ∂bornSampleMeasure D (binMotherPOVM P r')) =
    ∫ z, l z.1.2 (binPostProcess P r M z.2) ∂bornSampleMeasure D (binMotherPOVM P r) := by
  subst h; rfl
variable [MeasurableSingletonClass Y]
private lemma integral_bornSampleMeasure_postProcess {k : ℕ}
    {D : Measure (Matrix d d ℂ × Y)} (hD : IsQuantumSampleDistribution D)
    {M : QuantumObservable d Y} {G : QuantumObservable d (Fin k)} {f : Fin k → Y}
    (hM : ∀ ŷ : Y, M ŷ = ∑ ω : Fin k, {ω' : Fin k | f ω' = ŷ}.indicator G ω)
    {l : Y → Y → ℝ} (hl : IsUnitBoundedLoss l) :
    (∫ z, l z.1.2 (f z.2) ∂bornSampleMeasure D G) = genLoss D l M := by
  have := hD.isProbabilityMeasure; have := isProbabilityMeasure_bornSampleMeasure hD G
  have hl' : IsBoundedLoss l 1 := isUnitBoundedLoss_iff.mp hl
  let φ (z : (Matrix d d ℂ × Y) × Fin k) : ℝ := l z.1.2 (f z.2)
  have hφ_meas : Measurable φ := (measurable_of_finite fun q : Y × Fin k ↦ l q.1 (f q.2)).comp
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hφ_nn : (0 : (Matrix d d ℂ × Y) × Fin k → ℝ) ≤ᵐ[bornSampleMeasure D G] φ :=
    Filter.Eventually.of_forall fun z ↦ hl'.nonneg z.1.2 (f z.2)
  change (∫ z, φ z ∂bornSampleMeasure D G) = genLoss D l M
  rw [integral_eq_lintegral_of_nonneg_ae hφ_nn hφ_meas.aestronglyMeasurable,
    bornSampleMeasure, lintegral_fintype_sum_measure]
  have hofR : Measurable fun z : (Matrix d d ℂ × Y) × Fin k ↦ ENNReal.ofReal (φ z) :=
    ENNReal.measurable_ofReal.comp hφ_meas
  have hofR_s (ω : Fin k) : Measurable fun s : Matrix d d ℂ × Y ↦ ENNReal.ofReal (l s.2 (f ω)) :=
    ENNReal.measurable_ofReal.comp ((measurable_of_finite fun y ↦ l y (f ω)).comp measurable_snd)
  have hterm (ω : Fin k) :
      (∫⁻ z, ENNReal.ofReal (φ z) ∂(D.withDensity (bornWeight G ω)).map (fun s ↦ (s, ω))) =
        ∫⁻ s, ENNReal.ofReal (l s.2 (f ω)) * bornWeight G ω s ∂D := by
    have hm : Measurable fun s : Matrix d d ℂ × Y ↦ (s, ω) := measurable_id.prodMk measurable_const
    rw [lintegral_map hofR hm,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_bornWeight G ω) (hofR_s ω)]
    exact lintegral_congr fun s ↦ mul_comm (bornWeight G ω s) (ENNReal.ofReal (l s.2 (f ω)))
  rw [Finset.sum_congr rfl fun ω _ ↦ hterm ω, ← lintegral_sum_finset Finset.univ
    (f := fun (ω : Fin k) (s : Matrix d d ℂ × Y) ↦ ENNReal.ofReal (l s.2 (f ω)) * bornWeight G ω s)
    (fun ω _ ↦ (hofR_s ω).mul (measurable_bornWeight G ω))]
  have hae : (fun s : Matrix d d ℂ × Y ↦
      ∑ ω : Fin k, ENNReal.ofReal (l s.2 (f ω)) * bornWeight G ω s) =ᵐ[D]
      fun s ↦ ENNReal.ofReal (sampleLoss l M s) := by
    filter_upwards [hD.ae_cstarIsDensityMatrix] with s hs; simp only [bornWeight]
    simp_rw [fun ω : Fin k ↦ (ENNReal.ofReal_mul (hl'.nonneg s.2 (f ω))).symm,
      ← ENNReal.ofReal_sum_of_nonneg fun ω _ ↦
        mul_nonneg (hl'.nonneg s.2 (f ω)) (bornProb_nonneg G hs ω),
      sampleLoss_eq_sum_of_postProcess hM l s]
  rw [lintegral_congr_ae hae, genLoss_apply,
    integral_eq_lintegral_of_nonneg_ae _ (measurable_sampleLoss l M).aestronglyMeasurable]
  filter_upwards [hD.ae_isDensityMatrix] with s hs
  exact sampleLoss_nonneg_of_nonneg hl'.nonneg M hs

/-- The compatibility-partition QERM learner agnostically QPAC learns `C` at accuracy `ε`,
confidence `1 - δ`, and sample threshold `compatibilityPartitionBound P ε δ`. -/
theorem agnoQPACLearnsAt_compatibilityQERMLearner {C : Set (QuantumObservable d Y)}
    (P : CompatibilityPartition C) {l : Y → Y → ℝ} (hl : IsUnitBoundedLoss l)
    {ε δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    AgnoQPACLearnsAt (compatibilityQERMLearner P l ε δ) C l ε δ
      (compatibilityPartitionBound P ε δ) := by
  have hl' : IsBoundedLoss l 1 := isUnitBoundedLoss_iff.mp hl; rw [agnoQPACLearnsAt_iff]
  intro n hn_gt D hD; have hn : compatibilityPartitionBound P ε δ ≤ n := hn_gt.le
  let L := compatibilitySingleCopyLearner P l ε δ
  let ν (i : Fin n) := bornSampleMeasure D (samplePOVM P ε δ i.1)
  have := fun i : Fin n ↦ isProbabilityMeasure_bornSampleMeasure hD (samplePOVM P ε δ i.1)
  let E : Set (∀ i : Fin n, (Matrix d d ℂ × Y) × SampleOutcome P ε δ i.1) :=
    {z | optLoss D l C + ε ≤ genLoss D l (L.select n (fun i ↦ (z i).1.2) (fun i ↦ (z i).2))}
  have hfail : learnerFailProb (compatibilityQERMLearner P l ε δ) D l C ε n =
      (Measure.pi ν).real E := by
    have hE : MeasurableSet E := measurableSet_Ici.preimage ((measurable_of_finite
      fun p : (Fin n → Y) × (∀ i : Fin n, SampleOutcome P ε δ i.1) ↦
        genLoss D l (L.select n p.1 p.2)).comp
      ((measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_fst.comp
        (measurable_pi_apply i))).prodMk
        (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))))
    rw [measureReal_pi_bornSampleMeasure hD (fun i : Fin n ↦ samplePOVM P ε δ i.1) hE]
    have := hD.isProbabilityMeasure
    have hae : ∀ᵐ s : Fin n → Matrix d d ℂ × Y ∂Measure.pi (fun _ : Fin n ↦ D),
        ∀ i : Fin n, (s i).1.IsDensityMatrix := Filter.eventually_all.mpr fun i ↦
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ D) i).ae hD.ae_isDensityMatrix
    rw [learnerFailProb_apply]; refine integral_congr_ae ?_; filter_upwards [hae] with s hs
    let e := Fintype.equivFin (∀ i : Fin n, SampleOutcome P ε δ i.1)
    change (∑ k : Fin (Fintype.card (∀ i : Fin n, SampleOutcome P ε δ i.1)),
      {k' : Fin (Fintype.card (∀ i : Fin n, SampleOutcome P ε δ i.1)) |
        optLoss D l C + ε ≤ genLoss D l (L.select n (fun i ↦ (s i).2) (e.symm k'))}.indicator
        (fun k' ↦ bornProb (reindexObservable e (piProductObservable
          (fun i : Fin n ↦ samplePOVM P ε δ i.1))) (nSampleState (fun i ↦ (s i).1)) k') k) = _
    rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h : optLoss D l C + ε ≤ genLoss D l (L.select n (fun i ↦ (s i).2) ω)
    · have hk : e ω ∈ {k' : Fin (Fintype.card (∀ i : Fin n, SampleOutcome P ε δ i.1)) |
          optLoss D l C + ε ≤ genLoss D l (L.select n (fun i ↦ (s i).2) (e.symm k'))} := by
        simpa [e] using h
      rw [Set.indicator_of_mem hk, Set.indicator_of_mem (h : s ∈ (fun s' i ↦ (s' i, ω i)) ⁻¹' E),
        bornProb_reindexObservable, Equiv.symm_apply_apply]
      exact bornProb_piProductObservable_nSampleState
        (fun i : Fin n ↦ samplePOVM P ε δ i.1) (fun i ↦ (hs i).isHermitian) ω
    · have hk : e ω ∉ {k' : Fin (Fintype.card (∀ i : Fin n, SampleOutcome P ε δ i.1)) |
          optLoss D l C + ε ≤ genLoss D l (L.select n (fun i ↦ (s i).2) (e.symm k'))} := by
        simpa [e] using h
      rw [Set.indicator_of_notMem hk,
        Set.indicator_of_notMem (h : s ∉ (fun s' i ↦ (s' i, ω i)) ⁻¹' E)]
  rw [one_sub_le_learnerSuccessProb_iff (compatibilityQERMLearner P l ε δ) hD l C ε δ n, hfail]
  let Bad (c : CandidateIdx P) : Set (∀ i : Fin n, (Matrix d d ℂ × Y) × SampleOutcome P ε δ i.1) :=
    {z | ε / 3 ≤ |candidateLoss P l ε δ hn (fun i ↦ (z i).1.2) (fun i ↦ (z i).2) c -
      genLoss D l c.2.1|}
  have hsub : E ⊆ ⋃ c ∈ (Finset.univ : Finset (CandidateIdx P)), Bad c := by
    intro z hz; rw [Set.mem_ofPred_eq] at hz; by_contra hnot
    have hall (r : Fin P.numBins) (M : P.bins r) :
        |binEmpLoss P l ε δ hn (fun i ↦ (z i).1.2) (fun i ↦ (z i).2) r M -
          genLoss D l M.1| < ε / 3 := lt_of_not_ge fun hge ↦ hnot
      (Set.mem_iUnion₂.mpr ⟨⟨r, ⟨M.1, (P.bins_finite r).mem_toFinset.mpr M.2⟩⟩,
        Finset.mem_univ _, hge⟩)
    obtain ⟨_, ⟨Mstar, hMstar_C, rfl⟩, hMstar_lt⟩ :=
      exists_lt_of_csInf_lt (P.nonempty.image (genLoss D l))
        (by rw [← optLoss_apply]; linarith [hε.1] : sInf (genLoss D l '' C) < optLoss D l C + ε / 3)
    obtain ⟨rstar, hMstar_bin⟩ := Set.mem_iUnion.mp (P.iUnion_bins ▸ hMstar_C)
    let ys (i : Fin n) := (z i).1.2; let ω (i : Fin n) := (z i).2
    let ĉ := selectMinCandidate P l ε δ hn ys ω
    let mhat : P.bins ĉ.1 := ⟨ĉ.2.1, (P.bins_finite ĉ.1).mem_toFinset.mp ĉ.2.2⟩
    have hsel_eq : L.select n ys ω = mhat.1 := by
      dsimp only [L, compatibilitySingleCopyLearner]; split_ifs; rfl
    have hmin := selectMinCandidate_le P l ε δ hn ys ω rstar ⟨Mstar, hMstar_bin⟩
    dsimp only [candidateLoss] at hmin; rw [hsel_eq] at hz
    linarith [(abs_lt.mp (hall ĉ.1 mhat)).1, (abs_lt.mp (hall rstar ⟨Mstar, hMstar_bin⟩)).2]
  have hEach (c : CandidateIdx P) :
      (Measure.pi ν).real (Bad c) ≤ δ / ((P.numBins : ℝ) * ((P.bins c.1).ncard : ℝ)) := by
    let r := c.1; let M : P.bins r := ⟨c.2.1, (P.bins_finite r).mem_toFinset.mp c.2.2⟩
    let nr := binSampleSize P ε δ r; have hnr : 0 < nr := binSampleSize_pos P hε hδ r
    let idx := binSampleIdx P ε δ hn r
    have hbin (j : Fin nr) : sampleBin P ε δ (idx j).1 = r := sampleBin_offset_add P ε δ r j
    let g (j : Fin nr) (w : (Matrix d d ℂ × Y) × SampleOutcome P ε δ (idx j).1) : ℝ :=
      l w.1.2 (binPostProcess P r M (finCongr (congrArg (binNumOutcomes P) (hbin j)) w.2))
    have hg_meas (j : Fin nr) : Measurable (g j) :=
      (measurable_of_finite fun q : Y × SampleOutcome P ε δ (idx j).1 ↦
        l q.1 (binPostProcess P r M (finCongr (congrArg (binNumOutcomes P) (hbin j)) q.2))).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hg_01 (j : Fin nr) (w : (Matrix d d ℂ × Y) × SampleOutcome P ε δ (idx j).1) :
        0 ≤ g j w ∧ g j w ≤ 1 := isBoundedLoss_iff.mp hl' w.1.2 _
    have hg_mean (j : Fin nr) : (∫ w, g j w ∂ν (idx j)) = genLoss D l M.1 := by
      change (∫ w, l w.1.2 (binPostProcess P r M
          (finCongr (congrArg (binNumOutcomes P) (hbin j)) w.2))
        ∂bornSampleMeasure D (binMotherPOVM P (sampleBin P ε δ (idx j).1))) = genLoss D l M.1
      rw [integral_bornSampleMeasure_cast P (D := D) l (hbin j) M]
      exact integral_bornSampleMeasure_postProcess hD (binMotherPOVM_spec P r M) hl
    have havg_mean : (nr : ℝ)⁻¹ * (∑ j : Fin nr, ∫ w, g j w ∂ν (idx j)) = genLoss D l M.1 := by
      simp_rw [hg_mean]; simp [Finset.sum_const, (Nat.cast_ne_zero.mpr hnr.ne' : (nr : ℝ) ≠ 0)]
    let Target : Set (∀ j : Fin nr, (Matrix d d ℂ × Y) × SampleOutcome P ε δ (idx j).1) :=
      {w | ε / 3 ≤ |(nr : ℝ)⁻¹ * (∑ j : Fin nr, g j (w j)) -
        (nr : ℝ)⁻¹ * (∑ j : Fin nr, ∫ u, g j u ∂ν (idx j))|}
    have hTarget_meas : MeasurableSet Target := measurableSet_Ici.preimage
      (continuous_abs.measurable.comp ((measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
        (hg_meas j).comp (measurable_pi_apply j))).sub measurable_const))
    have hBad_eq : Bad c = (fun z (j : Fin nr) ↦ z (idx j)) ⁻¹' Target := by
      ext z; simp only [Bad, Target, Set.mem_ofPred_eq, Set.mem_preimage, havg_mean,
        candidateLoss, binEmpLoss, g, r, M, nr, idx]; exact Iff.rfl
    have hmp := TauCeti.measurePreserving_pi_comp_embedding ν idx
    rw [hBad_eq, measureReal_def, hmp.measure_preimage hTarget_meas.nullMeasurableSet,
      ← measureReal_def]
    exact (empiricalMean_unitInterval_abs_sub_ge_le hnr (fun j ↦ ν (idx j)) hg_meas hg_01
      (div_nonneg hε.1.le (by norm_num))).trans (two_mul_exp_binSampleSize_le P hε hδ r)
  have hb_ne : (P.numBins : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.numBins_pos.ne'
  calc (Measure.pi ν).real E
      ≤ (Measure.pi ν).real (⋃ c ∈ (Finset.univ : Finset (CandidateIdx P)), Bad c) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ c ∈ (Finset.univ : Finset (CandidateIdx P)), (Measure.pi ν).real (Bad c) :=
        measureReal_biUnion_finset_le Finset.univ Bad
    _ ≤ ∑ c : CandidateIdx P, δ / ((P.numBins : ℝ) * ((P.bins c.1).ncard : ℝ)) :=
        Finset.sum_le_sum fun c _ ↦ hEach c
    _ = ∑ r : Fin P.numBins, ∑ _m : (P.bins_finite r).toFinset,
        δ / ((P.numBins : ℝ) * ((P.bins r).ncard : ℝ)) := Fintype.sum_sigma _
    _ = ∑ _r : Fin P.numBins, δ / (P.numBins : ℝ) := Finset.sum_congr rfl fun r _ ↦ by
        have hmr_ne : ((P.bins r).ncard : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (P.ncard_bins_pos r).ne'
        have hcard : Fintype.card (P.bins_finite r).toFinset = (P.bins r).ncard := by
          rw [Fintype.card_coe, Set.ncard_eq_toFinset_card _ (P.bins_finite r)]
        simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        field_simp [hb_ne, hmr_ne]
    _ = δ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hb_ne]

/-- For any compatibility partition `P` of a concept class `C` and any `[0, 1]`-bounded loss `l`,
the agnostic quantum sample complexity `quantumSampleComplexity C l ε δ` is at most
`compatibilityPartitionBound P ε δ`. -/
theorem quantumSampleComplexity_le_compatibilityPartitionBound {C : Set (QuantumObservable d Y)}
    (P : CompatibilityPartition C) {l : Y → Y → ℝ} (hl : IsUnitBoundedLoss l)
    {ε δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    quantumSampleComplexity C l ε δ ≤ compatibilityPartitionBound P ε δ :=
  quantumSampleComplexity_le_of_agnoQPACLearnsAt
    (agnoQPACLearnsAt_compatibilityQERMLearner P hl hε hδ)

/-- Compatibility-partition upper bound on the agnostic quantum sample complexity of a nonempty
finite measurement concept class `C`: `quantumSampleComplexity C l ε δ` is bounded by the minimum
of `compatibilityPartitionBound P ε δ` over all compatibility partitions `P` of `C`. -/
theorem quantumSampleComplexity_le_sInf_compatibilityPartition {C : Set (QuantumObservable d Y)}
    (hC_ne : C.Nonempty) (hC_fin : C.Finite) {l : Y → Y → ℝ} (hl : IsUnitBoundedLoss l)
    {ε δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    quantumSampleComplexity C l ε δ ≤
      sInf (Set.range fun P : CompatibilityPartition C ↦ compatibilityPartitionBound P ε δ) := by
  let P₀ := CompatibilityPartition.singletonPartition hC_ne hC_fin
  refine le_csInf ⟨compatibilityPartitionBound P₀ ε δ, P₀, rfl⟩ fun _ ⟨P, hP⟩ ↦ hP ▸ ?_
  exact quantumSampleComplexity_le_compatibilityPartitionBound P hl hε hδ

/-- Fully compatible extreme (`b = 1`): any nonempty finite jointly compatible measurement concept
class `C` has agnostic quantum sample complexity at most `⌈(8 / ε ^ 2) * log (2 * |C| / δ)⌉₊`. -/
theorem quantumSampleComplexity_le_of_isJointlyCompatibleFamily {C : Set (QuantumObservable d Y)}
    (hC_ne : C.Nonempty) (hC_fin : C.Finite) (hcomp : IsJointlyCompatibleFamily C)
    {l : Y → Y → ℝ} (hl : IsUnitBoundedLoss l) {ε δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) : quantumSampleComplexity C l ε δ ≤
      Nat.ceil ((8 / ε ^ 2) * Real.log (2 * (C.ncard : ℝ) / δ)) := by
  simpa using quantumSampleComplexity_le_compatibilityPartitionBound
    (CompatibilityPartition.singleBinPartition hC_ne hC_fin hcomp) hl hε hδ

/-- Commuting projective corollary: any nonempty finite family of pairwise-commuting projective
quantum observables has agnostic quantum sample complexity at most
`⌈(8 / ε ^ 2) * log (2 * |C| / δ)⌉₊`. -/
theorem quantumSampleComplexity_le_of_commute_projective {C : Set (QuantumObservable d Y)}
    (hC_ne : C.Nonempty) (hC_fin : C.Finite) (hproj : ∀ M ∈ C, IsProjectiveObservable M)
    (hcomm : ∀ M₁ ∈ C, ∀ M₂ ∈ C, ∀ y₁ y₂ : Y, Commute (M₁ y₁) (M₂ y₂))
    {l : Y → Y → ℝ} (hl : IsUnitBoundedLoss l) {ε δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) : quantumSampleComplexity C l ε δ ≤
      Nat.ceil ((8 / ε ^ 2) * Real.log (2 * (C.ncard : ℝ) / δ)) :=
  quantumSampleComplexity_le_of_isJointlyCompatibleFamily hC_ne hC_fin
    (isJointlyCompatibleFamily_of_commute_projective hC_fin hproj hcomm) hl hε hδ

/-- General finite class (`b = |C|` singleton bins): any nonempty finite measurement concept class
`C` has agnostic quantum sample complexity at most `|C| * ⌈(8 / ε ^ 2) * log (2 * |C| / δ)⌉₊`. -/
theorem quantumSampleComplexity_le_mul_of_finite {C : Set (QuantumObservable d Y)}
    (hC_ne : C.Nonempty) (hC_fin : C.Finite) {l : Y → Y → ℝ} (hl : IsUnitBoundedLoss l)
    {ε δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    quantumSampleComplexity C l ε δ ≤
      C.ncard * Nat.ceil ((8 / ε ^ 2) * Real.log (2 * (C.ncard : ℝ) / δ)) := by
  simpa using quantumSampleComplexity_le_compatibilityPartitionBound
    (CompatibilityPartition.singletonPartition hC_ne hC_fin) hl hε hδ
end ConcentrationProof
end CompatibilityQERM
end Papers.arxiv_2408_12683
