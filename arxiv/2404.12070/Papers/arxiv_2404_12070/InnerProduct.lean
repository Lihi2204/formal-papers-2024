module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Anyszka, "Towards an Approximation
   Theory of Observable Operator Models", arXiv:2404.12070, https://arxiv.org/abs/2404.12070.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2404_12070.Appendix
public import Papers.arxiv_2404_12070.Basic

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The Inner Product Construction for Observable Operator Models

Formalizes Section 4 ("The Inner Product Construction") of Wojciech Anyszka,
*Towards an Approximation Theory of Observable Operator Models* (`arXiv:2404.12070`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2404_12070.cylinderSet`, `Papers.arxiv_2404_12070.cylinderAlgebra`,
  `Papers.arxiv_2404_12070.isBooleanSetAlgebra_cylinderAlgebra`,
  `Papers.arxiv_2404_12070.generateFrom_cylinderAlgebra_eq_pi`: cylinder sets `E(b̄)` and the
  homogeneous cylinder algebra `E` generating `MeasurableSpace.pi` on `ℕ → O`.
* `Papers.arxiv_2404_12070.nested_partition_refinement`: refinement lemma for nested/disjoint
  partitions.
* `Papers.arxiv_2404_12070.cylinderPremeasure`,
  `Papers.arxiv_2404_12070.isFinitePremeasure_cylinderPremeasure`,
  `Papers.arxiv_2404_12070.cylinderMeasure`: cylinder pre-measure `μ̄_{ā}` and its unique
  Hahn–Kolmogorov extension `μ_{ā}` on `ℕ → O`.
* `Papers.arxiv_2404_12070.cylinderMeasure_majorizedBy`,
  `Papers.arxiv_2404_12070.futureDensity`, `Papers.arxiv_2404_12070.memLp_top_futureDensity`,
  `Papers.arxiv_2404_12070.memLp_futureDensity`: majorization `μ_{ā} ≤ P(ā)⁻¹ • μ_ε` and
  bounded Radon–Nikodym densities `γ(g_{ā}) ∈ L^q(μ_ε)` for all `q ≤ ∞`.
* `Papers.arxiv_2404_12070.futureEmbedding`, `Papers.arxiv_2404_12070.futureRep`,
  `Papers.arxiv_2404_12070.futureInner`, `Papers.arxiv_2404_12070.futureInnerCore`,
  `Papers.arxiv_2404_12070.FutureDistL2`: basis-independent linear embedding
  `φ : G →ₗ[ℝ] L²(μ_ε)` and the induced inner product space structure on `G`.

## Source correspondence

* `body.tex` lines 86–180: cylinder sets, homogeneous algebra `E`, and partition refinement lemma.
* `body.tex` lines 126–134, 183–233: cylinder pre-measure and Hahn–Kolmogorov extension.
* `body.tex` lines 235–349: majorization, densities
  `γ(g_{ā}) ∈ L^q`, linear embedding `φ : G → L²(μ_ε)`, and inner product on `G`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Function ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2404_12070

section NonemptyObs

/-- Any probability space supporting a process `X : ℤ → Ω → O` forces `O` to be nonempty. -/
theorem nonempty_obs_of_isProbabilityMeasure {Ω O : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O) : Nonempty O := by
  by_contra h; rw [not_nonempty_iff] at h
  have hΩ : IsEmpty Ω := ⟨fun ω ↦ h.false (X 0 ω)⟩
  have h0 : P Set.univ = 0 := by simp [Set.eq_empty_of_isEmpty (Set.univ : Set Ω)]
  exact one_ne_zero (measure_univ (μ := P) ▸ h0)

end NonemptyObs

/-! ### Cylinder Sets and the Homogeneous Cylinder Algebra -/

section CylinderAlgebra

variable {O : Type*}

/-- Cylinder set `E(b̄)` of infinite sequences `x : ℕ → O` with prefix `b`. -/
def cylinderSet (b : List O) : Set (ℕ → O) := {x : ℕ → O | pathPrefix x b.length = b}

/-- Unfolding characterization of `cylinderSet`. -/
theorem cylinderSet_def (b : List O) :
    cylinderSet b = {x : ℕ → O | pathPrefix x b.length = b} := rfl

/-- Membership characterization for `cylinderSet`. -/
@[simp, grind =] theorem mem_cylinderSet_iff (x : ℕ → O) (b : List O) :
    x ∈ cylinderSet b ↔ pathPrefix x b.length = b := Iff.rfl

/-- Pointwise coordinate characterization of membership in `cylinderSet`. -/
theorem mem_cylinderSet_iff_forall (x : ℕ → O) (b : List O) :
    x ∈ cylinderSet b ↔ ∀ (i : ℕ) (hi : i < b.length), x i = b[i] := by
  rw [mem_cylinderSet_iff]; constructor
  · intro hx i hi
    have hopt := congrArg (fun l : List O ↦ l[i]?) hx
    have hi' : i < (pathPrefix x b.length).length := by simpa [length_pathPrefix] using hi
    rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi,
      pathPrefix_getElem x b.length hi] at hopt
    exact Option.some.inj hopt
  · intro h; refine List.ext_getElem (length_pathPrefix x b.length) fun i _ h2 ↦ ?_
    rw [pathPrefix_getElem x b.length h2]; exact h i h2

/-- Finite-index coordinate characterization of membership in `cylinderSet`. -/
theorem mem_cylinderSet_iff_fin (x : ℕ → O) (b : List O) :
    x ∈ cylinderSet b ↔ ∀ i : Fin b.length, x i = b.get i := by
  rw [mem_cylinderSet_iff_forall]
  exact ⟨fun h i ↦ by rw [List.get_eq_getElem]; exact h i.1 i.2,
    fun h i hi ↦ by simpa [List.get_eq_getElem] using h ⟨i, hi⟩⟩

/-- The cylinder set of the empty word is the entire path space `Set.univ`. -/
@[simp] theorem cylinderSet_nil (O : Type*) : cylinderSet ([] : List O) = Set.univ := by
  ext x; simp [cylinderSet_def]

/-- Every cylinder set is nonempty when the observation alphabet `O` is nonempty. -/
theorem cylinderSet_nonempty [Nonempty O] (b : List O) : (cylinderSet b).Nonempty := by
  let o₀ : O := Classical.arbitrary O
  refine ⟨fun i ↦ if hi : i < b.length then b[i] else o₀, ?_⟩
  rw [mem_cylinderSet_iff_forall]; exact fun i hi ↦ by simp [hi]

/-- Every cylinder set is non-empty (`≠ ∅`) when `O` is nonempty. -/
theorem cylinderSet_ne_empty [Nonempty O] (b : List O) : cylinderSet b ≠ ∅ :=
  (cylinderSet_nonempty b).ne_empty

/-- Equal-length cylinder sets determine their defining words when `O` is nonempty. -/
theorem cylinderSet_inj_of_length_eq [Nonempty O] {b₁ b₂ : List O}
    (hlen : b₁.length = b₂.length) (h : cylinderSet b₁ = cylinderSet b₂) : b₁ = b₂ := by
  obtain ⟨x, hx₁⟩ := cylinderSet_nonempty b₁; have hx₂ : x ∈ cylinderSet b₂ := h ▸ hx₁
  rw [mem_cylinderSet_iff] at hx₁ hx₂; rw [← hx₁, ← hx₂, hlen]

/-- Distinct words of the same length yield disjoint cylinder sets. -/
theorem disjoint_cylinderSet_of_ne_of_length_eq {b₁ b₂ : List O}
    (hlen : b₁.length = b₂.length) (hne : b₁ ≠ b₂) :
    Disjoint (cylinderSet b₁) (cylinderSet b₂) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  rw [mem_cylinderSet_iff] at hx₁ hx₂; exact hne (by rw [← hx₁, ← hx₂, hlen])

/-- For equal-length words over a nonempty alphabet, cylinder sets are disjoint iff distinct. -/
theorem disjoint_cylinderSet_iff_of_length_eq [Nonempty O] {b₁ b₂ : List O}
    (hlen : b₁.length = b₂.length) : Disjoint (cylinderSet b₁) (cylinderSet b₂) ↔ b₁ ≠ b₂ :=
  ⟨fun hd heq ↦ by subst heq; exact cylinderSet_ne_empty b₁ (disjoint_self.mp hd),
    disjoint_cylinderSet_of_ne_of_length_eq hlen⟩

/-- If `a` is a prefix of `b`, then `cylinderSet b ⊆ cylinderSet a`. -/
theorem cylinderSet_subset_of_prefix {a b : List O} (h : a <+: b) :
    cylinderSet b ⊆ cylinderSet a := by
  intro x hx; rw [mem_cylinderSet_iff_forall] at hx ⊢; obtain ⟨c, rfl⟩ := h
  intro i hi; simpa [List.getElem_append_left hi] using hx i (Nat.lt_of_lt_of_le hi (by simp))

/-- When `a` is a prefix of `b`, `cylinderSet b ∩ cylinderSet a = cylinderSet b`. -/
theorem cylinderSet_inter_eq_of_prefix {a b : List O} (hp : a <+: b) :
    cylinderSet b ∩ cylinderSet a = cylinderSet b :=
  Set.inter_eq_left.mpr (cylinderSet_subset_of_prefix hp)

/-- When `a.length ≤ b.length` and `a` is not a prefix of `b`, the cylinders are disjoint. -/
theorem cylinderSet_inter_eq_empty_of_not_prefix {a b : List O}
    (hlen : a.length ≤ b.length) (hp : ¬ a <+: b) : cylinderSet b ∩ cylinderSet a = ∅ := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hxb hxa; rw [mem_cylinderSet_iff_forall] at hxb hxa; apply hp
  refine ⟨b.drop a.length, List.ext_getElem (by simp [hlen]) fun i _ _ ↦ ?_⟩
  by_cases hi : i < a.length
  · rw [List.getElem_append_left hi]; exact (hxa i hi).symm.trans (hxb i (lt_of_lt_of_le hi hlen))
  · have hge : a.length ≤ i := Nat.le_of_not_lt hi
    rw [List.getElem_append_right hge]; simp [Nat.add_sub_cancel' hge]

/-- Any two cylinder sets are either disjoint or nested. -/
theorem cylinderSet_subset_or_disjoint (a b : List O) :
    Disjoint (cylinderSet a) (cylinderSet b) ∨
      cylinderSet a ⊆ cylinderSet b ∨ cylinderSet b ⊆ cylinderSet a := by
  rcases le_total a.length b.length with hle | hle
  · by_cases hp : a <+: b
    · exact Or.inr (Or.inr (cylinderSet_subset_of_prefix hp))
    · exact Or.inl (Set.disjoint_iff_inter_eq_empty.mpr
        (by rw [Set.inter_comm]; exact cylinderSet_inter_eq_empty_of_not_prefix hle hp))
  · by_cases hp : b <+: a
    · exact Or.inr (Or.inl (cylinderSet_subset_of_prefix hp))
    · exact Or.inl (Set.disjoint_iff_inter_eq_empty.mpr
        (cylinderSet_inter_eq_empty_of_not_prefix hle hp))

/-- Cylinder sets of any fixed length `k` cover the entire path space `ℕ → O`. -/
theorem iUnion_cylinderSet_length (O : Type*) (k : ℕ) :
    (⋃ b : {w : List O // w.length = k}, cylinderSet b.1) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨⟨pathPrefix x k, length_pathPrefix x k⟩, by simp [cylinderSet_def]⟩

/-- The collection `E` of homogeneous unions of cylinder sets over word lengths `k ≥ 1`. -/
def cylinderAlgebra (O : Type*) : Set (Set (ℕ → O)) :=
  {S : Set (ℕ → O) | ∃ (k : ℕ) (K : Set {w : List O // w.length = k}),
    1 ≤ k ∧ S = ⋃ b ∈ K, cylinderSet b.1}

/-- Unfolding characterization of `cylinderAlgebra`. -/
theorem cylinderAlgebra_def (O : Type*) :
    cylinderAlgebra O = {S : Set (ℕ → O) | ∃ (k : ℕ) (K : Set {w : List O // w.length = k}),
      1 ≤ k ∧ S = ⋃ b ∈ K, cylinderSet b.1} := rfl

/-- Membership characterization for `cylinderAlgebra`. -/
theorem mem_cylinderAlgebra_iff (O : Type*) (S : Set (ℕ → O)) :
    S ∈ cylinderAlgebra O ↔ ∃ (k : ℕ) (K : Set {w : List O // w.length = k}),
      1 ≤ k ∧ S = ⋃ b ∈ K, cylinderSet b.1 := Iff.rfl

/-- Equivalence between `1 ≤ k` and unrestricted `k : ℕ` in `cylinderAlgebra`. -/
theorem mem_cylinderAlgebra_iff_unrestricted (O : Type*) (S : Set (ℕ → O)) :
    S ∈ cylinderAlgebra O ↔
      ∃ (k : ℕ) (K : Set {w : List O // w.length = k}), S = ⋃ b ∈ K, cylinderSet b.1 := by
  constructor
  · rintro ⟨k, K, _, hS⟩; exact ⟨k, K, hS⟩
  · rintro ⟨k, K, hS⟩; rcases k with _ | k
    · by_cases hK : K.Nonempty
      · obtain ⟨b, hb⟩ := hK; have hb0 : b.1 = [] := List.length_eq_zero_iff.mp b.2
        have huniv : (⋃ c ∈ K, cylinderSet c.1) = Set.univ := Set.eq_univ_iff_forall.mpr fun _ ↦
          Set.mem_biUnion hb (by rw [hb0, cylinderSet_nil]; trivial)
        exact ⟨1, Set.univ, le_rfl, by
          rw [hS, huniv]; simpa using (iUnion_cylinderSet_length O 1).symm⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hK; exact ⟨1, ∅, le_rfl, by simp [hS, hK]⟩
    · exact ⟨k + 1, K, Nat.succ_le_succ (Nat.zero_le k), hS⟩

/-- Every cylinder set `cylinderSet b` belongs to `cylinderAlgebra O`. -/
theorem cylinderSet_mem_cylinderAlgebra (b : List O) : cylinderSet b ∈ cylinderAlgebra O :=
  (mem_cylinderAlgebra_iff_unrestricted O _).mpr ⟨b.length, {⟨b, rfl⟩}, by simp⟩
/-- The empty set belongs to `cylinderAlgebra O`. -/
theorem empty_mem_cylinderAlgebra (O : Type*) : (∅ : Set (ℕ → O)) ∈ cylinderAlgebra O :=
  ⟨1, ∅, le_rfl, by simp⟩
/-- The full path space belongs to `cylinderAlgebra O`. -/
theorem univ_mem_cylinderAlgebra (O : Type*) : (Set.univ : Set (ℕ → O)) ∈ cylinderAlgebra O :=
  ⟨1, Set.univ, le_rfl, by simpa using (iUnion_cylinderSet_length O 1).symm⟩

/-- `cylinderAlgebra O` is closed under complements. -/
theorem compl_mem_cylinderAlgebra {S : Set (ℕ → O)} (hS : S ∈ cylinderAlgebra O) :
    Sᶜ ∈ cylinderAlgebra O := by
  obtain ⟨k, K, hk, rfl⟩ := hS; refine ⟨k, Kᶜ, hk, ?_⟩
  ext x; simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]; constructor
  · intro hx; exact ⟨⟨pathPrefix x k, length_pathPrefix x k⟩,
      fun hmem ↦ hx ⟨pathPrefix x k, length_pathPrefix x k⟩ hmem (by simp), by simp⟩
  · rintro ⟨b, hbK, hxb⟩ b' hb'K hxb'; rw [mem_cylinderSet_iff] at hxb hxb'
    exact hbK ((Subtype.ext (by rw [← hxb, ← hxb', b.2.trans b'.2.symm]) : b = b') ▸ hb'K)

/-- `cylinderAlgebra O` is closed under finite intersections. -/
theorem inter_mem_cylinderAlgebra {S T : Set (ℕ → O)}
    (hS : S ∈ cylinderAlgebra O) (hT : T ∈ cylinderAlgebra O) : S ∩ T ∈ cylinderAlgebra O := by
  obtain ⟨k, K, hk, rfl⟩ := hS; obtain ⟨l, M, hl, rfl⟩ := hT
  have aux : ∀ {m n : ℕ} (hm : 1 ≤ m) (A : Set {w : List O // w.length = m})
      (B : Set {w : List O // w.length = n}), n ≤ m →
      (⋃ c ∈ A, cylinderSet c.1) ∩ (⋃ a ∈ B, cylinderSet a.1) ∈ cylinderAlgebra O := by
    intro m n hm A B hnm; refine ⟨m, {c ∈ A | ∃ a ∈ B, a.1 <+: c.1}, hm, ?_⟩
    ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq]; constructor
    · rintro ⟨⟨c, hcA, hxc⟩, ⟨a, haB, hxa⟩⟩; refine ⟨c, ⟨hcA, a, haB, ?_⟩, hxc⟩
      by_contra hnot
      exact (Set.ext_iff.mp (cylinderSet_inter_eq_empty_of_not_prefix
        (by simpa [a.2, c.2] using hnm) hnot) x).mp ⟨hxc, hxa⟩
    · rintro ⟨c, ⟨hcA, a, haB, hp⟩, hxc⟩
      exact ⟨⟨c, hcA, hxc⟩, ⟨a, haB, cylinderSet_subset_of_prefix hp hxc⟩⟩
  rcases le_total l k with hlk | hkl
  · exact aux hk K M hlk
  · rw [Set.inter_comm]; exact aux hl M K hkl

/-- `cylinderAlgebra O` is closed under finite unions. -/
theorem union_mem_cylinderAlgebra {S T : Set (ℕ → O)}
    (hS : S ∈ cylinderAlgebra O) (hT : T ∈ cylinderAlgebra O) : S ∪ T ∈ cylinderAlgebra O := by
  rw [show S ∪ T = (Sᶜ ∩ Tᶜ)ᶜ by simp]
  exact compl_mem_cylinderAlgebra
    (inter_mem_cylinderAlgebra (compl_mem_cylinderAlgebra hS) (compl_mem_cylinderAlgebra hT))

/-- The homogeneous cylinder collection `E` is a Boolean algebra of sets on `ℕ → O`. -/
theorem isBooleanSetAlgebra_cylinderAlgebra (O : Type*) :
    IsBooleanSetAlgebra (cylinderAlgebra O) where
  empty_mem := empty_mem_cylinderAlgebra O; compl_mem _ h := compl_mem_cylinderAlgebra h
  union_mem _ _ hS hT := union_mem_cylinderAlgebra hS hT

/-- The homogeneous cylinder collection `E` is a `MeasureTheory.IsSetAlgebra` on `ℕ → O`. -/
theorem isSetAlgebra_cylinderAlgebra (O : Type*) : IsSetAlgebra (cylinderAlgebra O) :=
  (isBooleanSetAlgebra_cylinderAlgebra O).isSetAlgebra

/-- Every cylinder set `cylinderSet b` is measurable in `MeasurableSpace.pi`. -/
theorem measurableSet_cylinderSet [MeasurableSpace O] [MeasurableSingletonClass O]
    (b : List O) : MeasurableSet (cylinderSet b) := by
  rw [show cylinderSet b = ⋂ i : Fin b.length, (fun x : ℕ → O ↦ x i) ⁻¹' {b.get i} from by
    ext x; rw [mem_cylinderSet_iff_fin]; simp]
  exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply (i : ℕ)) (measurableSet_singleton _)

/-- Every set in `cylinderAlgebra O` is measurable in `MeasurableSpace.pi` when `O` is countable. -/
theorem measurableSet_of_mem_cylinderAlgebra [Countable O] [MeasurableSpace O]
    [MeasurableSingletonClass O] {S : Set (ℕ → O)} (hS : S ∈ cylinderAlgebra O) :
    MeasurableSet S := by
  obtain ⟨k, K, _, rfl⟩ := hS; rw [Set.biUnion_eq_iUnion]
  exact MeasurableSet.iUnion fun b ↦ measurableSet_cylinderSet b.1.1

/-- The `σ`-algebra `σ(E)` generated by `E` coincides with `MeasurableSpace.pi` on `ℕ → O`. -/
theorem generateFrom_cylinderAlgebra_eq_pi (O : Type*) [Countable O] [MeasurableSpace O]
    [MeasurableSingletonClass O] :
    MeasurableSpace.generateFrom (cylinderAlgebra O) =
      (MeasurableSpace.pi : MeasurableSpace (ℕ → O)) := by
  refine le_antisymm
    (MeasurableSpace.generateFrom_le fun _ hS ↦ measurableSet_of_mem_cylinderAlgebra hS) ?_
  refine iSup_le fun i _ h ↦ ?_; rcases h with ⟨A, _, rfl⟩
  apply MeasurableSpace.measurableSet_generateFrom
  refine ⟨i + 1, {w : {w : List O // w.length = i + 1} | w.1[i]'(by simp [w.2]) ∈ A},
    Nat.succ_le_succ (Nat.zero_le i), ?_⟩
  ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨fun hx ↦ ⟨⟨pathPrefix x (i + 1), length_pathPrefix x (i + 1)⟩, by
    simpa [pathPrefix_getElem x (i + 1) (Nat.lt_succ_self i)] using hx, by simp⟩,
    fun ⟨w, hwA, hxw⟩ ↦ ?_⟩
  rw [mem_cylinderSet_iff_forall] at hxw; rwa [hxw i (by simp [w.2])]

end CylinderAlgebra

/-! ### Nested/Disjoint Partition Refinement Lemma -/

section PartitionRefinement

/-- Partition refinement lemma: given two partitions `{A_i}_{i ∈ I}` and `{B_j}_{j ∈ J}` of `S`
whose blocks are pairwise either disjoint or nested, `I` partitions into `I₀` and
`{I_part λ}_{λ ∈ J₀}`, `J` partitions into `J₀` and `{J_part γ}_{γ ∈ I₀}`, each `A_i` for
`i ∈ I₀` equals `⋃ j ∈ J_part i, B j`, and each `B_j` for `j ∈ J₀` equals
`⋃ i ∈ I_part j, A i`. -/
theorem nested_partition_refinement {α I J : Type*} {S : Set α}
    {A : I → Set α} {B : J → Set α}
    (hA_nonempty : ∀ i, (A i).Nonempty) (hA_disj : Pairwise (Disjoint on A))
    (hA_cov : (⋃ i, A i) = S)
    (hB_nonempty : ∀ j, (B j).Nonempty) (hB_disj : Pairwise (Disjoint on B))
    (hB_cov : (⋃ j, B j) = S)
    (hnest : ∀ i j, Disjoint (A i) (B j) ∨ A i ⊆ B j ∨ B j ⊆ A i) :
    ∃ (I₀ : Set I) (J₀ : Set J) (I_part : J₀ → Set I) (J_part : I₀ → Set J),
      Disjoint I₀ (⋃ lam : J₀, I_part lam) ∧ Pairwise (Disjoint on I_part) ∧
      (∀ lam : J₀, (I_part lam).Nonempty) ∧ I₀ ∪ (⋃ lam : J₀, I_part lam) = Set.univ ∧
      Disjoint J₀ (⋃ gam : I₀, J_part gam) ∧ Pairwise (Disjoint on J_part) ∧
      (∀ gam : I₀, (J_part gam).Nonempty) ∧ J₀ ∪ (⋃ gam : I₀, J_part gam) = Set.univ ∧
      (∀ i : I₀, A i.1 = ⋃ j ∈ J_part i, B j) ∧
      (∀ j : J₀, B j.1 = ⋃ i ∈ I_part j, A i) := by
  classical
  let I₀ : Set I := {i : I | ∃ j : J, B j ⊆ A i}
  let J₀ : Set J := {j : J | ∃ i : I, A i ⊂ B j}
  let J_part : I₀ → Set J := fun i ↦ {j : J | (B j ∩ A i.1).Nonempty}
  let I_part : J₀ → Set I := fun j ↦ {i : I | (B j.1 ∩ A i).Nonempty}
  have htrich : ∀ i j, (A i ∩ B j).Nonempty → A i ⊂ B j ∨ B j ⊆ A i := fun i j hne ↦ by
    rcases hnest i j with hdisj | hAB | hBA
    · exact False.elim (Set.not_disjoint_iff_nonempty_inter.mpr hne hdisj)
    · exact if hBA : B j ⊆ A i then Or.inr hBA else Or.inl ⟨hAB, hBA⟩
    · exact Or.inr hBA
  have hI₀_not_ssub : ∀ {i : I}, i ∈ I₀ → ∀ j : J, ¬ (A i ⊂ B j) := fun ⟨j', hj'⟩ j hsub ↦ by
    obtain ⟨x, hx⟩ := hB_nonempty j'
    have heq : j' = j := by_contra fun h ↦
      Set.not_disjoint_iff_nonempty_inter.mpr ⟨x, hx, hsub.1 (hj' hx)⟩ (hB_disj h)
    exact (heq ▸ hsub.2) hj'
  have hJ₀_not_sup : ∀ {j : J}, j ∈ J₀ → ∀ i : I, ¬ (B j ⊆ A i) := fun ⟨i', hi'⟩ i hsub ↦ by
    obtain ⟨x, hx⟩ := hA_nonempty i'
    have heq : i' = i := by_contra fun h ↦
      Set.not_disjoint_iff_nonempty_inter.mpr ⟨x, hx, hsub (hi'.1 hx)⟩ (hA_disj h)
    exact hi'.2 (heq ▸ hsub)
  refine ⟨I₀, J₀, I_part, J_part, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; intro i hi hU
    simp only [Set.mem_iUnion, I_part, Set.mem_ofPred_eq] at hU; obtain ⟨⟨j, hj₀⟩, hij⟩ := hU
    rcases htrich i j (by rwa [Set.inter_comm]) with hsub | hsup
    · exact hI₀_not_ssub hi j hsub
    · exact hJ₀_not_sup hj₀ i hsup
  · intro j₁ j₂ hne; dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro i hi₁ hi₂
    simp only [I_part, Set.mem_ofPred_eq] at hi₁ hi₂
    have h1 := (htrich i j₁.1 (by rwa [Set.inter_comm])).resolve_right (hJ₀_not_sup j₁.2 i)
    have h2 := (htrich i j₂.1 (by rwa [Set.inter_comm])).resolve_right (hJ₀_not_sup j₂.2 i)
    obtain ⟨x, hx⟩ := hA_nonempty i
    exact Set.not_disjoint_iff_nonempty_inter.mpr ⟨x, h1.1 hx, h2.1 hx⟩
      (hB_disj fun heq ↦ hne (Subtype.ext heq))
  · rintro ⟨j, i, hij⟩; obtain ⟨x, hx⟩ := hA_nonempty i; exact ⟨i, x, hij.1 hx, hx⟩
  · ext i; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨x, hxA⟩ := hA_nonempty i
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hB_cov.symm ▸ hA_cov ▸ Set.mem_iUnion_of_mem i hxA)
    rcases htrich i j ⟨x, hxA, hj⟩ with hsub | hsup
    · exact Or.inr ⟨⟨j, i, hsub⟩, x, hj, hxA⟩
    · exact Or.inl ⟨j, hsup⟩
  · rw [Set.disjoint_left]; intro j hj hU
    simp only [Set.mem_iUnion, J_part, Set.mem_ofPred_eq] at hU; obtain ⟨⟨i, hi₀⟩, hij⟩ := hU
    rcases htrich i j (by rwa [Set.inter_comm]) with hsub | hsup
    · exact hI₀_not_ssub hi₀ j hsub
    · exact hJ₀_not_sup hj i hsup
  · intro i₁ i₂ hne; dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro j hj₁ hj₂
    simp only [J_part, Set.mem_ofPred_eq] at hj₁ hj₂
    have h1 := (htrich i₁.1 j (by rwa [Set.inter_comm])).resolve_left (hI₀_not_ssub i₁.2 j)
    have h2 := (htrich i₂.1 j (by rwa [Set.inter_comm])).resolve_left (hI₀_not_ssub i₂.2 j)
    obtain ⟨x, hx⟩ := hB_nonempty j
    exact Set.not_disjoint_iff_nonempty_inter.mpr ⟨x, h1 hx, h2 hx⟩
      (hA_disj fun heq ↦ hne (Subtype.ext heq))
  · rintro ⟨i, j, hji⟩; obtain ⟨x, hx⟩ := hB_nonempty j; exact ⟨j, x, hx, hji hx⟩
  · ext j; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨x, hxB⟩ := hB_nonempty j
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hA_cov.symm ▸ hB_cov ▸ Set.mem_iUnion_of_mem j hxB)
    rcases htrich i j ⟨x, hi, hxB⟩ with hsub | hsup
    · exact Or.inl ⟨i, hsub⟩
    · exact Or.inr ⟨⟨i, j, hsup⟩, x, hxB, hi⟩
  · intro i; ext x; simp only [Set.mem_iUnion, J_part, Set.mem_ofPred_eq]
    refine ⟨fun hxA ↦ ?_, fun ⟨j, _, hxB⟩ ↦
      ((htrich i.1 j (by rwa [Set.inter_comm])).resolve_left (hI₀_not_ssub i.2 j)) hxB⟩
    obtain ⟨j, hxB⟩ := Set.mem_iUnion.mp (hB_cov.symm ▸ hA_cov ▸ Set.mem_iUnion_of_mem i.1 hxA)
    exact ⟨j, ⟨x, hxB, hxA⟩, hxB⟩
  · intro j; ext x; simp only [Set.mem_iUnion, I_part, Set.mem_ofPred_eq]
    refine ⟨fun hxB ↦ ?_, fun ⟨i, _, hxA⟩ ↦
      ((htrich i j.1 (by rwa [Set.inter_comm])).resolve_right (hJ₀_not_sup j.2 i)).1 hxA⟩
    obtain ⟨i, hxA⟩ := Set.mem_iUnion.mp (hA_cov.symm ▸ hB_cov ▸ Set.mem_iUnion_of_mem j.1 hxB)
    exact ⟨i, ⟨x, hxB, hxA⟩, hxA⟩

end PartitionRefinement

/-! ### Cylinder Pre-measure and Hahn–Kolmogorov Measure -/

section CylinderPremeasure

variable {Ω O : Type*} [MeasurableSpace Ω]

/-- Cylinder pre-measure `μ̄_{ā}` on the homogeneous cylinder algebra `cylinderAlgebra O`,
mapping `⋃ b ∈ K, cylinderSet b.1` to `∑' b : K, ENNReal.ofReal (futureDist P X a b.1.1)`
and sets outside `cylinderAlgebra O` to `0`. -/
noncomputable def cylinderPremeasure (P : Measure Ω) (X : ℤ → Ω → O) (a : List O)
    (S : Set (ℕ → O)) : ℝ≥0∞ :=
  @dite _ (∃ (k : ℕ) (K : Set {w : List O // w.length = k}), 1 ≤ k ∧ S = ⋃ b ∈ K, cylinderSet b.1)
    (Classical.propDecidable _)
    (fun h ↦ ∑' b : h.choose_spec.choose, ENNReal.ofReal (futureDist P X a b.1.1)) (fun _ ↦ 0)

/-- Unfolding characterization of `cylinderPremeasure`. -/
theorem cylinderPremeasure_def (P : Measure Ω) (X : ℤ → Ω → O) (a : List O) (S : Set (ℕ → O)) :
    cylinderPremeasure P X a S = @dite _ (∃ (k : ℕ) (K : Set {w : List O // w.length = k}),
        1 ≤ k ∧ S = ⋃ b ∈ K, cylinderSet b.1) (Classical.propDecidable _)
      (fun h ↦ ∑' b : h.choose_spec.choose, ENNReal.ofReal (futureDist P X a b.1.1)) (fun _ ↦ 0) :=
  rfl

private theorem tsum_ofReal_futureDist_eq_of_iUnion_eq [MeasurableSpace O] [Countable O]
    [MeasurableSingletonClass O] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℤ → Ω → O} (hstat : IsStationaryProcess P X) (a : List O)
    {k₁ k₂ : ℕ} {K₁ : Set {w : List O // w.length = k₁}}
    {K₂ : Set {w : List O // w.length = k₂}}
    (heq : (⋃ b ∈ K₁, cylinderSet b.1) = ⋃ c ∈ K₂, cylinderSet c.1) :
    (∑' b : K₁, ENNReal.ofReal (futureDist P X a b.1.1)) =
      ∑' c : K₂, ENNReal.ofReal (futureDist P X a c.1.1) := by
  have : Nonempty O := nonempty_obs_of_isProbabilityMeasure P X
  have aux : ∀ {m n : ℕ} {A : Set {w : List O // w.length = m}}
      {B : Set {w : List O // w.length = n}}, m ≤ n →
      (⋃ b ∈ A, cylinderSet b.1) = (⋃ c ∈ B, cylinderSet c.1) →
      (∑' b : A, ENNReal.ofReal (futureDist P X a b.1.1)) =
        ∑' c : B, ENNReal.ofReal (futureDist P X a c.1.1) := by
    intro m n A B hmn hU; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmn
    have hsplit : ∀ (b : {w : List O // w.length = m}) (u : {w : List O // w.length = d}),
        b ∈ A ↔ (⟨b.1 ++ u.1, by simp [b.2, u.2, hd]⟩ : {w : List O // w.length = n}) ∈ B := by
      intro b u; obtain ⟨x, hx⟩ := cylinderSet_nonempty (b.1 ++ u.1)
      have hxb : x ∈ cylinderSet b.1 := cylinderSet_subset_of_prefix (List.prefix_append b.1 u.1) hx
      constructor
      · intro hbA; rcases Set.mem_iUnion₂.mp (hU ▸ Set.mem_biUnion hbA hxb) with ⟨c, hcB, hxc⟩
        rw [mem_cylinderSet_iff] at hx hxc
        have hlen : (b.1 ++ u.1).length = c.1.length := by simp [b.2, u.2, c.2, hd]
        exact (Subtype.ext (by dsimp; rw [← hx, ← hxc, hlen]) :
          (⟨b.1 ++ u.1, by simp [b.2, u.2, hd]⟩ : {w : List O // w.length = n}) = c) ▸ hcB
      · intro hbuB
        rcases Set.mem_iUnion₂.mp (hU.symm ▸ Set.mem_biUnion hbuB hx) with ⟨b', hb'A, hxb'⟩
        rw [mem_cylinderSet_iff] at hxb hxb'
        exact (Subtype.ext (by rw [← hxb, ← hxb', b.2, b'.2]) : b = b') ▸ hb'A
    let e : B ≃ A × {u : List O // u.length = d} :=
      { toFun := fun c ↦ (⟨⟨c.1.1.take m, by simp [c.1.2, hmn]⟩,
            (hsplit ⟨c.1.1.take m, by simp [c.1.2, hmn]⟩
              ⟨c.1.1.drop m, by simp [c.1.2, hd]⟩).mpr
              (by simp only [List.take_append_drop]; exact c.2)⟩,
          ⟨c.1.1.drop m, by simp [c.1.2, hd]⟩)
        invFun := fun p ↦ ⟨⟨p.1.1.1 ++ p.2.1, by simp [p.1.1.2, p.2.2, hd]⟩,
          (hsplit p.1.1 p.2).mp p.1.2⟩
        left_inv := fun c ↦ Subtype.ext (Subtype.ext (List.take_append_drop m c.1.1))
        right_inv := fun p ↦ Prod.ext (Subtype.ext (Subtype.ext (List.take_left' p.1.1.2)))
          (Subtype.ext (List.drop_left' p.1.1.2)) }
    have htsum_eq := e.symm.tsum_eq (fun c : B ↦ ENNReal.ofReal (futureDist P X a c.1.1))
    rw [← htsum_eq, tsum_prod']; refine tsum_congr fun b ↦ ?_
    by_cases ha : wordProb P X a = 0
    · simp [futureDist_of_wordProb_eq_zero P X ha]
    · have hdiv := (hasSum_wordProb_append_length (P := P) hstat.measurable_coord
        (a ++ b.1.1) d).div_const (wordProb P X a)
      have hcongr : (fun u : {u : List O // u.length = d} ↦
          wordProb P X ((a ++ b.1.1) ++ u.1) / wordProb P X a) =
          fun u : {u : List O // u.length = d} ↦ futureDist P X a (b.1.1 ++ u.1) := by
        ext u; rw [List.append_assoc, ← hstat.futureDist_eq_div a (b.1.1 ++ u.1)]
      rw [hcongr, ← hstat.futureDist_eq_div a b.1.1] at hdiv
      have hsum_enn : HasSum
          (fun u : {u : List O // u.length = d} ↦ ENNReal.ofReal (futureDist P X a (b.1.1 ++ u.1)))
          (ENNReal.ofReal (futureDist P X a b.1.1)) := by
        simp only [HasSum]; refine (ENNReal.tendsto_ofReal hdiv).congr fun s ↦ ?_
        exact ENNReal.ofReal_sum_of_nonneg fun u _ ↦ futureDist_nonneg P X a (b.1.1 ++ u.1)
      exact hsum_enn.tsum_eq.symm
  rcases le_total k₁ k₂ with h | h
  · exact aux h heq
  · exact (aux h heq.symm).symm

/-- `cylinderPremeasure` vanishes on the empty set. -/
@[simp] theorem cylinderPremeasure_empty (P : Measure Ω) (X : ℤ → Ω → O) (a : List O) :
    cylinderPremeasure P X a ∅ = 0 := by
  rw [cylinderPremeasure_def]; split_ifs with h
  · have he : IsEmpty h.choose_spec.choose := by
      refine ⟨fun ⟨⟨w, hwlen⟩, hw⟩ ↦ ?_⟩
      have hsub : cylinderSet w ⊆ ∅ := calc
        cylinderSet w ⊆ ⋃ c ∈ h.choose_spec.choose, cylinderSet c.1 :=
          Set.subset_biUnion_of_mem
            (u := fun c : {w : List O // w.length = h.choose} ↦ cylinderSet c.1) hw
        _ = ∅ := h.choose_spec.choose_spec.2.symm
      rcases w with _ | ⟨o, _⟩
      · have h1 := h.choose_spec.choose_spec.1; rw [List.length_nil] at hwlen; omega
      · have : Nonempty O := ⟨o⟩; obtain ⟨_, hx⟩ := cylinderSet_nonempty (o :: _); exact hsub hx
    simp
  · rfl

/-- Value of `cylinderPremeasure` on any homogeneous union of cylinder sets (including `k = 0`). -/
theorem cylinderPremeasure_iUnion_homogeneous [MeasurableSpace O] [Countable O]
    [MeasurableSingletonClass O] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) (a : List O)
    {k : ℕ} (K : Set {w : List O // w.length = k}) :
    cylinderPremeasure P X a (⋃ b ∈ K, cylinderSet b.1) =
      ∑' b : K, ENNReal.ofReal (futureDist P X a b.1.1) := by
  have hmem : (⋃ b ∈ K, cylinderSet b.1) ∈ cylinderAlgebra O :=
    (mem_cylinderAlgebra_iff_unrestricted O _).mpr ⟨k, K, rfl⟩
  rw [cylinderPremeasure_def]; split_ifs with h
  · exact tsum_ofReal_futureDist_eq_of_iUnion_eq hstat a h.choose_spec.choose_spec.2.symm
  · exact False.elim (h hmem)

/-- On every cylinder set `cylinderSet b`, `cylinderPremeasure P X a` equals
`ENNReal.ofReal (futureDist P X a b)`. -/
@[simp] theorem cylinderPremeasure_cylinderSet [MeasurableSpace O] [Countable O]
    [MeasurableSingletonClass O] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) (a b : List O) :
    cylinderPremeasure P X a (cylinderSet b) = ENNReal.ofReal (futureDist P X a b) := by
  let K : Set {w : List O // w.length = b.length} := {⟨b, rfl⟩}
  have heq : cylinderSet b = ⋃ c ∈ K, cylinderSet c.1 := by simp [K]
  rw [heq, cylinderPremeasure_iUnion_homogeneous P X hstat a K]
  exact tsum_eq_single (⟨⟨b, rfl⟩, rfl⟩ : K) fun c hc ↦ False.elim (hc (Subtype.ext c.2))

/-- Total mass of `cylinderPremeasure P X a` on `Set.univ`. -/
theorem cylinderPremeasure_univ [MeasurableSpace O] [Countable O]
    [MeasurableSingletonClass O] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) (a : List O) :
    cylinderPremeasure P X a Set.univ = if wordProb P X a ≠ 0 then 1 else 0 := by
  rw [← cylinderSet_nil O, cylinderPremeasure_cylinderSet P X hstat a [],
    hstat.futureDist_nil_right]; split_ifs <;> simp

private noncomputable def shiftedPathLaw [MeasurableSpace O]
    (P : Measure Ω) (X : ℤ → Ω → O) (a : List O) : Measure (ℕ → O) :=
  Measure.map (fun ω n ↦ X ((a.length : ℤ) + (n : ℤ)) ω)
    (if wordProb P X a ≠ 0 then P[|wordEvent X 0 a] else 0)

private theorem shiftedPathLaw_cylinderSet [MeasurableSpace O] [MeasurableSingletonClass O]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℤ → Ω → O}
    (hstat : IsStationaryProcess P X) (a b : List O) :
    shiftedPathLaw P X a (cylinderSet b) = ENNReal.ofReal (futureDist P X a b) := by
  let Ψ : Ω → ℕ → O := fun ω n ↦ X ((a.length : ℤ) + (n : ℤ)) ω
  have hΨ : Measurable Ψ := measurable_pi_iff.mpr fun n ↦ hstat.measurable_coord _
  have hpre : Ψ ⁻¹' cylinderSet b = wordEvent X (a.length : ℤ) b := by
    ext ω; simp only [Set.mem_preimage, mem_cylinderSet_iff_fin, mem_wordEvent_iff, Ψ]
  rw [shiftedPathLaw]; split_ifs with ha
  · rw [Measure.map_apply hΨ (measurableSet_cylinderSet b), hpre,
      ProbabilityTheory.cond_apply (measurableSet_wordEvent hstat.measurable_coord 0 a),
      show wordEvent X 0 a ∩ wordEvent X (a.length : ℤ) b = wordEvent X 0 (a ++ b) from by
        rw [wordEvent_append, zero_add]]
    have hdiv : ENNReal.ofReal (futureDist P X a b) =
        ENNReal.ofReal (wordProb P X (a ++ b)) / ENNReal.ofReal (wordProb P X a) := by
      rw [hstat.futureDist_eq_div a b, ENNReal.ofReal_div_of_pos (wordProb_pos_iff.mpr ha)]
    have hp1 : ENNReal.ofReal (wordProb P X a) = P (wordEvent X 0 a) := by
      rw [wordProb_def, Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]
    have hp2 : ENNReal.ofReal (wordProb P X (a ++ b)) = P (wordEvent X 0 (a ++ b)) := by
      rw [wordProb_def, Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]
    rw [hdiv, hp1, hp2, ENNReal.div_eq_inv_mul]
  · simp [futureDist_of_wordProb_eq_zero P X (not_not.mp ha)]

private theorem cylinderPremeasure_cylinderSet_eq_tsum [MeasurableSpace O] [Countable O]
    [MeasurableSingletonClass O] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℤ → Ω → O} (hstat : IsStationaryProcess P X) (a : List O)
    {ι : Type*} [Countable ι] {w : ι → List O} {c : List O}
    (hdisj : Pairwise (Disjoint on fun j ↦ cylinderSet (w j)))
    (hcov : cylinderSet c = ⋃ j, cylinderSet (w j)) :
    cylinderPremeasure P X a (cylinderSet c) =
      ∑' j, cylinderPremeasure P X a (cylinderSet (w j)) := by
  rw [cylinderPremeasure_cylinderSet P X hstat a c, ← shiftedPathLaw_cylinderSet hstat a c, hcov,
    measure_iUnion hdisj fun j ↦ measurableSet_cylinderSet (w j)]
  exact tsum_congr fun j ↦ by
    rw [shiftedPathLaw_cylinderSet hstat a (w j), cylinderPremeasure_cylinderSet P X hstat a (w j)]

private theorem tsum_ennreal_partition {α β : Type*} (S₀ : Set α) (S_part : β → Set α)
    (f : α → ℝ≥0∞) (h0 : Disjoint S₀ (⋃ b : β, S_part b))
    (hd : Pairwise (Disjoint on S_part)) (hc : S₀ ∪ (⋃ b : β, S_part b) = Set.univ) :
    (∑' x : α, f x) = (∑' x : S₀, f x.1) + ∑' b : β, ∑' x : S_part b, f x.1 := by
  classical
  have hcompl : (⋃ b : β, S_part b) = S₀ᶜ := by
    ext x; refine ⟨fun hxU hx0 ↦ Set.disjoint_left.mp h0 hx0 hxU, fun hnx0 ↦
      ((Set.mem_union x S₀ _).mp (hc.symm ▸ Set.mem_univ x)).resolve_left hnx0⟩
  let e : (Σ b : β, S_part b) ≃ ↥(S₀ᶜ) :=
    { toFun := fun ⟨b, x⟩ ↦ ⟨x.1, hcompl ▸ Set.mem_iUnion.mpr ⟨b, x.2⟩⟩
      invFun := fun x ↦
        let hxU : x.1 ∈ ⋃ b : β, S_part b := hcompl.symm ▸ x.2
        ⟨(Set.mem_iUnion.mp hxU).choose, ⟨x.1, (Set.mem_iUnion.mp hxU).choose_spec⟩⟩
      left_inv := fun ⟨b, x, hx⟩ ↦ by
        have hxU : x ∈ ⋃ b' : β, S_part b' := Set.mem_iUnion.mpr ⟨b, hx⟩
        have hbeq : (Set.mem_iUnion.mp hxU).choose = b := by_contra fun hne ↦
          Set.disjoint_left.mp (hd hne) (Set.mem_iUnion.mp hxU).choose_spec hx
        exact Sigma.ext hbeq (by subst hbeq; rfl)
      right_inv := fun _ ↦ rfl }
  have hc_sum := (CompleteLattice.summable (f := fun x : S₀ ↦ f x.1)).tsum_add_tsum_compl
    (CompleteLattice.summable (f := fun x : ↥(S₀ᶜ) ↦ f x.1)) |>.symm
  have he : (fun p : (Σ b : β, S_part b) ↦ f (e p).1) = fun p ↦ f p.2.1 := by
    ext p; rcases p with ⟨_, _⟩; rfl
  rw [← e.tsum_eq (fun x : ↥(S₀ᶜ) ↦ f x.1), he] at hc_sum
  exact hc_sum.trans (congrArg _ (tsum_sigma' (fun p : Σ b : β, S_part b ↦ f p.2.1)))

/-- `cylinderPremeasure P X a` is a pre-measure on `cylinderAlgebra O`. -/
theorem isPremeasure_cylinderPremeasure [MeasurableSpace O] [Countable O]
    [MeasurableSingletonClass O] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) (a : List O) :
    IsPremeasure (cylinderAlgebra O) (cylinderPremeasure P X a) := by
  classical
  refine ⟨cylinderPremeasure_empty P X a, ?_⟩
  intro A hA_mem hA_disj hUnion_mem
  have : Nonempty O := nonempty_obs_of_isProbabilityMeasure P X
  choose k K _ hA_eq using fun n ↦ hA_mem n; obtain ⟨l, L, _, hUnion_eq⟩ := hUnion_mem
  let I := L; let J := Σ n : ℕ, K n
  let AI : I → Set (ℕ → O) := fun c ↦ cylinderSet c.1.1
  let BJ : J → Set (ℕ → O) := fun j ↦ cylinderSet j.2.1.1
  have hAI_disj : Pairwise (Disjoint on AI) := fun c₁ c₂ hne ↦
    disjoint_cylinderSet_of_ne_of_length_eq (c₁.1.2.trans c₂.1.2.symm)
      fun heq ↦ hne (Subtype.ext (Subtype.ext heq))
  have hAI_cov : (⋃ c : I, AI c) = ⋃ n, A n := by rw [hUnion_eq]; ext x; simp [AI, I]
  have hBJ_disj : Pairwise (Disjoint on BJ) := by
    rintro ⟨m, b₁⟩ ⟨n, b₂⟩ hne; by_cases hmn : m = n
    · subst hmn
      exact disjoint_cylinderSet_of_ne_of_length_eq (b₁.1.2.trans b₂.1.2.symm)
        fun heq ↦ hne (congrArg (Sigma.mk m) (Subtype.ext (Subtype.ext heq)))
    · have hsub₁ : BJ ⟨m, b₁⟩ ⊆ A m := by
        rw [hA_eq m]; exact Set.subset_biUnion_of_mem
          (u := fun b : {w : List O // w.length = k m} ↦ cylinderSet b.1) b₁.2
      have hsub₂ : BJ ⟨n, b₂⟩ ⊆ A n := by
        rw [hA_eq n]; exact Set.subset_biUnion_of_mem
          (u := fun b : {w : List O // w.length = k n} ↦ cylinderSet b.1) b₂.2
      exact (hA_disj hmn).mono hsub₁ hsub₂
  have hBJ_cov : (⋃ j : J, BJ j) = ⋃ n, A n := by
    ext x; simp only [Set.mem_iUnion, BJ]
    exact ⟨fun ⟨⟨n, b⟩, hx⟩ ↦ ⟨n, by rw [hA_eq n]; exact Set.mem_biUnion b.2 hx⟩, fun ⟨n, hx⟩ ↦ by
      rw [hA_eq n] at hx; rcases Set.mem_iUnion₂.mp hx with ⟨b, hb, hxb⟩
      exact ⟨⟨n, ⟨b, hb⟩⟩, hxb⟩⟩
  obtain ⟨I₀, J₀, I_part, J_part, hI_disj0, hI_disj, _, hI_cov,
    hJ_disj0, hJ_disj, _, hJ_cov, hprop1, hprop2⟩ :=
    nested_partition_refinement (fun c : I ↦ cylinderSet_nonempty c.1.1) hAI_disj hAI_cov
      (fun j : J ↦ cylinderSet_nonempty j.2.1.1) hBJ_disj hBJ_cov
      (fun (c : I) (j : J) ↦ cylinderSet_subset_or_disjoint c.1.1 j.2.1.1)
  have hlhs : cylinderPremeasure P X a (⋃ n, A n) =
      ∑' c : I, cylinderPremeasure P X a (AI c) := by
    rw [hUnion_eq, cylinderPremeasure_iUnion_homogeneous P X hstat a]
    exact tsum_congr fun c ↦ (cylinderPremeasure_cylinderSet P X hstat a c.1.1).symm
  have hrhs : (∑' n, cylinderPremeasure P X a (A n)) =
      ∑' j : J, cylinderPremeasure P X a (BJ j) := by
    have hn : ∀ n, cylinderPremeasure P X a (A n) =
        ∑' b : K n, cylinderPremeasure P X a (cylinderSet b.1.1) := fun n ↦ by
      rw [hA_eq n, cylinderPremeasure_iUnion_homogeneous P X hstat a]
      exact tsum_congr fun b ↦ (cylinderPremeasure_cylinderSet P X hstat a b.1.1).symm
    simp_rw [hn]; exact (tsum_sigma' (fun j : J ↦ cylinderPremeasure P X a (BJ j))).symm
  rw [hlhs, hrhs, tsum_ennreal_partition I₀ I_part (fun c ↦ cylinderPremeasure P X a (AI c))
      hI_disj0 hI_disj hI_cov,
    tsum_ennreal_partition J₀ J_part (fun j ↦ cylinderPremeasure P X a (BJ j))
      hJ_disj0 hJ_disj hJ_cov]
  have h1 : (∑' c : I₀, cylinderPremeasure P X a (AI c.1)) =
      ∑' c : I₀, ∑' j : J_part c, cylinderPremeasure P X a (BJ j.1) := tsum_congr fun c ↦
    cylinderPremeasure_cylinderSet_eq_tsum hstat a (w := fun j : J_part c ↦ j.1.2.1.1)
      (fun j₁ j₂ hne ↦ hBJ_disj (Subtype.coe_ne_coe.mpr hne))
      ((hprop1 c).trans (Set.biUnion_eq_iUnion (J_part c) fun j _ ↦ cylinderSet j.2.1.1))
  have h2 : (∑' lam : J₀, ∑' c : I_part lam, cylinderPremeasure P X a (AI c.1)) =
      ∑' lam : J₀, cylinderPremeasure P X a (BJ lam.1) := tsum_congr fun lam ↦
    (cylinderPremeasure_cylinderSet_eq_tsum hstat a (w := fun c : I_part lam ↦ c.1.1.1)
      (fun c₁ c₂ hne ↦ hAI_disj (Subtype.coe_ne_coe.mpr hne))
      ((hprop2 lam).trans (Set.biUnion_eq_iUnion (I_part lam) fun c _ ↦ cylinderSet c.1.1))).symm
  rw [h1, h2, add_comm]

/-- `cylinderPremeasure P X a` is a finite pre-measure on `cylinderAlgebra O`. -/
theorem isFinitePremeasure_cylinderPremeasure [MeasurableSpace O] [Countable O]
    [MeasurableSingletonClass O] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) (a : List O) :
    IsFinitePremeasure (cylinderAlgebra O) (cylinderPremeasure P X a) := by
  refine isFinitePremeasure_iff.mpr ⟨isPremeasure_cylinderPremeasure P X hstat a, ?_⟩
  rw [cylinderPremeasure_univ P X hstat a]; split_ifs <;> simp

private lemma eqRec_measure_apply {α : Type*} {m₁ m₂ : MeasurableSpace α}
    (h : m₁ = m₂) (μ : @Measure α m₁) (A : Set α) : (h ▸ μ) A = μ A := by subst h; rfl

private lemma isFiniteMeasure_eqRec {α : Type*} {m₁ m₂ : MeasurableSpace α}
    (h : m₁ = m₂) {μ : @Measure α m₁} (hμ : @IsFiniteMeasure α m₁ μ) :
    @IsFiniteMeasure α m₂ (h ▸ μ) := by subst h; exact hμ

private lemma eqRec_symm_eqRec {α : Type*} {m₁ m₂ : MeasurableSpace α}
    (h : m₁ = m₂) (μ : @Measure α m₂) : h ▸ (h.symm ▸ μ) = μ := by subst h; rfl

/-- The unique finite measure `μ_{ā}` on `(ℕ → O, MeasurableSpace.pi)` extending
`cylinderPremeasure P X a` via the Hahn–Kolmogorov theorem. -/
noncomputable def cylinderMeasure [MeasurableSpace O] [Countable O]
    [MeasurableSingletonClass O] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) (a : List O) : Measure (ℕ → O) :=
  generateFrom_cylinderAlgebra_eq_pi O ▸ hahnKolmogorovMeasure (isSetAlgebra_cylinderAlgebra O)
    (isPremeasure_cylinderPremeasure P X hstat a)

/-- `cylinderMeasure P X hstat a` is a finite measure on `ℕ → O`. -/
instance isFiniteMeasure_cylinderMeasure [MeasurableSpace O] [Countable O]
    [MeasurableSingletonClass O] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) (a : List O) :
    IsFiniteMeasure (cylinderMeasure P X hstat a) :=
  isFiniteMeasure_eqRec (generateFrom_cylinderAlgebra_eq_pi O)
    (isFiniteMeasure_hahnKolmogorovMeasure (isSetAlgebra_cylinderAlgebra O)
      (isFinitePremeasure_cylinderPremeasure P X hstat a))

/-- `cylinderMeasure P X hstat a` coincides with `cylinderPremeasure P X a` on `E`. -/
@[simp] theorem cylinderMeasure_apply_of_mem [MeasurableSpace O] [Countable O]
    [MeasurableSingletonClass O] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) (a : List O)
    {A : Set (ℕ → O)} (hA : A ∈ cylinderAlgebra O) :
    cylinderMeasure P X hstat a A = cylinderPremeasure P X a A := by
  rw [cylinderMeasure, eqRec_measure_apply (generateFrom_cylinderAlgebra_eq_pi O),
    hahnKolmogorovMeasure_apply_of_mem _ _ hA]

/-- `cylinderMeasure P X hstat []` is a probability measure on `ℕ → O`. -/
instance isProbabilityMeasure_cylinderMeasure_nil [MeasurableSpace O] [Countable O]
    [MeasurableSingletonClass O] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) :
    IsProbabilityMeasure (cylinderMeasure P X hstat []) := ⟨by
  rw [cylinderMeasure_apply_of_mem P X hstat [] (univ_mem_cylinderAlgebra O),
    cylinderPremeasure_univ P X hstat []]; simp [wordProb_nil]⟩

/-- On every `cylinderSet b`, `cylinderMeasure P X hstat a` equals `ENNReal.ofReal (g_{ā}(b̄))`. -/
@[simp] theorem cylinderMeasure_cylinderSet [MeasurableSpace O] [Countable O]
    [MeasurableSingletonClass O] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) (a b : List O) :
    cylinderMeasure P X hstat a (cylinderSet b) = ENNReal.ofReal (futureDist P X a b) := by
  rw [cylinderMeasure_apply_of_mem P X hstat a (cylinderSet_mem_cylinderAlgebra b),
    cylinderPremeasure_cylinderSet P X hstat a b]

/-- Real-valued measure of `cylinderSet b` under `cylinderMeasure P X hstat a`. -/
@[simp] theorem cylinderMeasure_real_cylinderSet [MeasurableSpace O] [Countable O]
    [MeasurableSingletonClass O] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) (a b : List O) :
    (cylinderMeasure P X hstat a).real (cylinderSet b) = futureDist P X a b := by
  rw [Measure.real, cylinderMeasure_cylinderSet, ENNReal.toReal_ofReal (futureDist_nonneg P X a b)]

/-- If `wordProb P X a = 0`, then `cylinderMeasure P X hstat a` is the zero measure. -/
theorem cylinderMeasure_eq_zero_of_wordProb_eq_zero [MeasurableSpace O] [Countable O]
    [MeasurableSingletonClass O] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) {a : List O} (ha : wordProb P X a = 0) :
    cylinderMeasure P X hstat a = 0 := by
  rw [← Measure.measure_univ_eq_zero,
    cylinderMeasure_apply_of_mem P X hstat a (univ_mem_cylinderAlgebra O),
    cylinderPremeasure_univ P X hstat a]; simp [ha]

/-- Outer-measure infimum formula for `cylinderMeasure P X hstat a` on every measurable set `A`. -/
theorem cylinderMeasure_apply_eq_iInf [MeasurableSpace O] [Countable O]
    [MeasurableSingletonClass O] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) (a : List O)
    {A : Set (ℕ → O)} (hA : MeasurableSet A) :
    cylinderMeasure P X hstat a A =
      ⨅ (cover : ℕ → Set (ℕ → O)) (_ : ∀ i, cover i ∈ cylinderAlgebra O)
        (_ : A ⊆ ⋃ i, cover i), ∑' i, cylinderPremeasure P X a (cover i) := by
  have hA' : @MeasurableSet (ℕ → O) (MeasurableSpace.generateFrom (cylinderAlgebra O)) A := by
    rwa [generateFrom_cylinderAlgebra_eq_pi O]
  rw [cylinderMeasure, eqRec_measure_apply (generateFrom_cylinderAlgebra_eq_pi O)]
  exact hahnKolmogorovMeasure_apply_eq_iInf (isSetAlgebra_cylinderAlgebra O)
    (isPremeasure_cylinderPremeasure P X hstat a) hA'

/-- Existence and uniqueness of the finite measure `μ_{ā}` on `MeasurableSpace.pi` extending
`cylinderPremeasure P X a`, together with the outer-measure infimum formula. -/
theorem existsUnique_cylinderMeasure [MeasurableSpace O] [Countable O]
    [MeasurableSingletonClass O] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) (a : List O) :
    ∃! μ : Measure (ℕ → O),
      (∀ A ∈ cylinderAlgebra O, μ A = cylinderPremeasure P X a A) ∧ IsFiniteMeasure μ ∧
      ∀ A : Set (ℕ → O), MeasurableSet A →
        μ A = ⨅ (cover : ℕ → Set (ℕ → O)) (_ : ∀ i, cover i ∈ cylinderAlgebra O)
          (_ : A ⊆ ⋃ i, cover i), ∑' i, cylinderPremeasure P X a (cover i) := by
  refine ⟨cylinderMeasure P X hstat a,
    ⟨fun _ hA ↦ cylinderMeasure_apply_of_mem P X hstat a hA,
      isFiniteMeasure_cylinderMeasure P X hstat a,
      fun _ hA ↦ cylinderMeasure_apply_eq_iInf P X hstat a hA⟩, ?_⟩
  rintro μ ⟨hμ_ext, _, _⟩; let hgen := generateFrom_cylinderAlgebra_eq_pi O
  have huniq := hahnKolmogorovMeasure_unique (isSetAlgebra_cylinderAlgebra O)
    (isFinitePremeasure_cylinderPremeasure P X hstat a) (μ := hgen.symm ▸ μ)
    (fun A hA ↦ by rw [eqRec_measure_apply hgen.symm]; exact hμ_ext A hA)
  rw [← eqRec_symm_eqRec hgen μ, huniq]; rfl

end CylinderPremeasure

/-! ### Majorization, Radon–Nikodym Densities, and `L^q` Membership -/

section MajorizationAndDensity

variable {Ω O : Type*} [MeasurableSpace Ω] [MeasurableSpace O] [Countable O]
  [MeasurableSingletonClass O]

/-- Majorization lemma: if `P(ā) ≠ 0`, then `μ_{ā}` is majorized by `(1 / P(ā)) • μ_ε`. -/
theorem cylinderMeasure_majorizedBy (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) {a : List O} (ha : wordProb P X a ≠ 0) :
    IsMajorizedBy (cylinderMeasure P X hstat a)
      (ENNReal.ofReal (1 / wordProb P X a) • cylinderMeasure P X hstat []) := by
  rw [isMajorizedBy_iff]; intro A hA
  have hpos : 0 < ENNReal.ofReal (1 / wordProb P X a) :=
    ENNReal.ofReal_pos.mpr (one_div_pos.mpr (wordProb_pos_iff.mpr ha))
  have hne_top : ENNReal.ofReal (1 / wordProb P X a) ≠ ∞ := ENNReal.ofReal_ne_top
  simp only [smul_apply, smul_eq_mul]
  rw [cylinderMeasure_apply_eq_iInf P X hstat [] hA, mul_comm (ENNReal.ofReal _),
    ← ENNReal.div_le_iff_le_mul (Or.inl hpos.ne') (Or.inl hne_top)]
  refine le_iInf fun cover ↦ le_iInf fun hcov ↦ le_iInf fun hsub ↦ ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl hpos.ne') (Or.inl hne_top), mul_comm _ (ENNReal.ofReal _)]
  have hle_sum : cylinderMeasure P X hstat a A ≤ ∑' i, cylinderPremeasure P X a (cover i) := by
    rw [cylinderMeasure_apply_eq_iInf P X hstat a hA]
    exact iInf_le_of_le cover (iInf_le_of_le hcov (iInf_le _ hsub))
  refine hle_sum.trans ?_; rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun i ↦ ?_
  obtain ⟨k, K, _, hKi⟩ := hcov i
  rw [hKi, cylinderPremeasure_iUnion_homogeneous P X hstat a,
    cylinderPremeasure_iUnion_homogeneous P X hstat [], ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun b ↦ ?_
  rw [← ENNReal.ofReal_mul (one_div_nonneg.mpr (wordProb_nonneg P X a))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hstat.futureDist_eq_div a b.1.1, hstat.futureDist_nil_left b.1.1, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right (hstat.wordProb_append_le_right a b.1.1) (wordProb_nonneg P X a)

/-- Setwise `ℝ≥0∞` majorization inequality for all sets `A : Set (ℕ → O)`. -/
theorem cylinderMeasure_le_inv_wordProb_mul (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) {a : List O}
    (ha : wordProb P X a ≠ 0) (A : Set (ℕ → O)) :
    cylinderMeasure P X hstat a A ≤
      ENNReal.ofReal (1 / wordProb P X a) * cylinderMeasure P X hstat [] A :=
  ((isMajorizedBy_def.mp (cylinderMeasure_majorizedBy P X hstat ha)) A).trans_eq (by simp)

/-- Setwise real-valued majorization inequality for all sets `A : Set (ℕ → O)`. -/
theorem cylinderMeasure_real_le_inv_wordProb_mul (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) {a : List O}
    (ha : wordProb P X a ≠ 0) (A : Set (ℕ → O)) :
    (cylinderMeasure P X hstat a).real A ≤
      (1 / wordProb P X a) * (cylinderMeasure P X hstat []).real A := by
  have hne : ENNReal.ofReal (1 / wordProb P X a) * cylinderMeasure P X hstat [] A ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ A)
  have htoReal := ENNReal.toReal_mono hne (cylinderMeasure_le_inv_wordProb_mul P X hstat ha A)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (one_div_nonneg.mpr (wordProb_nonneg P X a))]
    at htoReal

private theorem isFiniteMeasure_scaledEmpty (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) (a : List O) :
    IsFiniteMeasure (ENNReal.ofReal (1 / wordProb P X a) • cylinderMeasure P X hstat []) :=
  ⟨by simp⟩

/-- Radon–Nikodym density `γ(g_{ā}) : (ℕ → O) → ℝ` of `μ_{ā}` with respect to `μ_ε`. -/
noncomputable def futureDensity (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (a : List O) : (ℕ → O) → ℝ :=
  if wordProb P X a = 0 then 0
  else fun x ↦ (1 / wordProb P X a) * majorizedRnDeriv (cylinderMeasure P X hstat a)
    (ENNReal.ofReal (1 / wordProb P X a) • cylinderMeasure P X hstat []) x

/-- Unfolding characterization of `futureDensity`. -/
theorem futureDensity_def (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (a : List O) :
    futureDensity P X hstat a = if wordProb P X a = 0 then 0
      else fun x ↦ (1 / wordProb P X a) * majorizedRnDeriv (cylinderMeasure P X hstat a)
        (ENNReal.ofReal (1 / wordProb P X a) • cylinderMeasure P X hstat []) x := rfl
/-- When `P(ā) = 0`, `futureDensity P X hstat a` is identically `0`. -/
@[simp] theorem futureDensity_of_wordProb_eq_zero (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) {a : List O} (ha : wordProb P X a = 0) :
    futureDensity P X hstat a = 0 := by rw [futureDensity_def]; split_ifs; rfl
/-- Formula for `futureDensity` when `P(ā) ≠ 0`. -/
theorem futureDensity_of_wordProb_ne_zero (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) {a : List O}
    (ha : wordProb P X a ≠ 0) (x : ℕ → O) :
    futureDensity P X hstat a x = (1 / wordProb P X a) * majorizedRnDeriv
      (cylinderMeasure P X hstat a)
      (ENNReal.ofReal (1 / wordProb P X a) • cylinderMeasure P X hstat []) x := by
  rw [futureDensity_def]; split_ifs with h
  · exact False.elim (ha h)
  · rfl
/-- `futureDensity P X hstat a` is measurable on `ℕ → O`. -/
theorem measurable_futureDensity (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (a : List O) : Measurable (futureDensity P X hstat a) := by
  by_cases ha : wordProb P X a = 0
  · simp [ha, measurable_zero]
  · rw [futureDensity_def]; split_ifs; exact (measurable_majorizedRnDeriv _ _).const_mul _
/-- `futureDensity P X hstat a` is `AEStronglyMeasurable` with respect to `μ_ε`. -/
theorem aestronglyMeasurable_futureDensity (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) (a : List O) :
    AEStronglyMeasurable (futureDensity P X hstat a) (cylinderMeasure P X hstat []) :=
  (measurable_futureDensity P X hstat a).aestronglyMeasurable
/-- `futureDensity P X hstat a` is non-negative everywhere. -/
theorem futureDensity_nonneg (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (a : List O) (x : ℕ → O) :
    0 ≤ futureDensity P X hstat a x := by
  by_cases ha : wordProb P X a = 0
  · simp [ha]
  · rw [futureDensity_of_wordProb_ne_zero P X hstat ha]
    exact mul_nonneg (one_div_nonneg.mpr (wordProb_nonneg P X a)) (majorizedRnDeriv_nonneg _ _ x)

/-- When `P(ā) ≠ 0`, `0 ≤ γ(g_{ā}) ≤ 1 / P(ā)` almost everywhere with respect to `μ_ε`. -/
theorem ae_nonneg_and_le_inv_futureDensity (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) {a : List O} (ha : wordProb P X a ≠ 0) :
    ∀ᵐ x ∂cylinderMeasure P X hstat [],
      0 ≤ futureDensity P X hstat a x ∧ futureDensity P X hstat a x ≤ 1 / wordProb P X a := by
  let ν := ENNReal.ofReal (1 / wordProb P X a) • cylinderMeasure P X hstat []
  have hfin := isFiniteMeasure_scaledEmpty P X hstat a
  have hae_ν := ae_nonneg_and_le_one_majorizedRnDeriv (cylinderMeasure_majorizedBy P X hstat ha)
  have hc_ne : ENNReal.ofReal (1 / wordProb P X a) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (one_div_pos.mpr (wordProb_pos_iff.mpr ha))).ne'
  rw [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero] at hae_ν
  have hae_μ : ∀ᵐ x ∂cylinderMeasure P X hstat [],
      0 ≤ majorizedRnDeriv (cylinderMeasure P X hstat a) ν x ∧
        majorizedRnDeriv (cylinderMeasure P X hstat a) ν x ≤ 1 :=
    ae_iff.mpr (hae_ν.resolve_left hc_ne)
  filter_upwards [hae_μ] with x hx
  dsimp only [ν] at hx
  rw [futureDensity_of_wordProb_ne_zero P X hstat ha x]
  have hpos : 0 ≤ 1 / wordProb P X a := one_div_nonneg.mpr (wordProb_nonneg P X a)
  exact ⟨mul_nonneg hpos hx.1, by simpa using mul_le_mul_of_nonneg_left hx.2 hpos⟩

/-- For every `ā ∈ O^*`, the Radon–Nikodym density `γ(g_{ā})` belongs to `L^∞(μ_ε)`. -/
theorem memLp_top_futureDensity (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (a : List O) :
    MemLp (futureDensity P X hstat a) ∞ (cylinderMeasure P X hstat []) := by
  by_cases ha : wordProb P X a = 0
  · rw [futureDensity_of_wordProb_eq_zero P X hstat ha]; exact MemLp.zero
  · refine memLp_top_of_bound (aestronglyMeasurable_futureDensity P X hstat a)
      (1 / wordProb P X a) ?_
    filter_upwards [ae_nonneg_and_le_inv_futureDensity P X hstat ha] with x hx
    rw [Real.norm_of_nonneg hx.1]; exact hx.2
/-- For every `ā ∈ O^*` and every `q < ∞`, the density `γ(g_{ā})` belongs to `L^q(μ_ε)`. -/
theorem memLp_futureDensity (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (a : List O) {q : ℝ≥0∞} (hq : q < ∞) :
    MemLp (futureDensity P X hstat a) q (cylinderMeasure P X hstat []) :=
  (memLp_top_futureDensity P X hstat a).mono_exponent hq.le
/-- Convenience specialization: `γ(g_{ā}) ∈ L²(μ_ε)` for every word `ā ∈ O^*`. -/
theorem memLp_two_futureDensity (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (a : List O) :
    MemLp (futureDensity P X hstat a) 2 (cylinderMeasure P X hstat []) :=
  memLp_futureDensity P X hstat a ENNReal.ofNat_lt_top
/-- `futureDensity P X hstat a` is integrable with respect to `μ_ε`. -/
theorem integrable_futureDensity (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (a : List O) :
    Integrable (futureDensity P X hstat a) (cylinderMeasure P X hstat []) :=
  memLp_one_iff_integrable.mp ((memLp_top_futureDensity P X hstat a).mono_exponent le_top)

/-- Set-integral characterization: `∫ x in A, γ(g_{ā})(x) dμ_ε = μ_{ā}(A)` for every `A`. -/
theorem setIntegral_futureDensity_eq (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (a : List O) (A : Set (ℕ → O)) :
    ∫ x in A, futureDensity P X hstat a x ∂(cylinderMeasure P X hstat []) =
      (cylinderMeasure P X hstat a).real A := by
  by_cases ha : wordProb P X a = 0
  · rw [futureDensity_of_wordProb_eq_zero P X hstat ha,
      cylinderMeasure_eq_zero_of_wordProb_eq_zero P X hstat ha]; simp
  · let ν := ENNReal.ofReal (1 / wordProb P X a) • cylinderMeasure P X hstat []
    have hfin := isFiniteMeasure_scaledEmpty P X hstat a
    have hset := setIntegral_majorizedRnDeriv_eq (cylinderMeasure_majorizedBy P X hstat ha) A
    have hsmul : ∫ x in A, majorizedRnDeriv (cylinderMeasure P X hstat a) ν x ∂ν =
        (ENNReal.ofReal (1 / wordProb P X a)).toReal •
          ∫ x in A, majorizedRnDeriv (cylinderMeasure P X hstat a) ν x
            ∂(cylinderMeasure P X hstat []) := by
      rw [Measure.restrict_smul]; exact integral_smul_measure _ _
    have hc_real : (ENNReal.ofReal (1 / wordProb P X a)).toReal = 1 / wordProb P X a :=
      ENNReal.toReal_ofReal (one_div_nonneg.mpr (wordProb_nonneg P X a))
    rw [hsmul, hc_real, smul_eq_mul] at hset
    calc ∫ x in A, futureDensity P X hstat a x ∂(cylinderMeasure P X hstat [])
        = ∫ x in A, (1 / wordProb P X a) * majorizedRnDeriv (cylinderMeasure P X hstat a) ν x
            ∂(cylinderMeasure P X hstat []) := by
          simp_rw [futureDensity_of_wordProb_ne_zero P X hstat ha]; rfl
      _ = (1 / wordProb P X a) * ∫ x in A, majorizedRnDeriv (cylinderMeasure P X hstat a) ν x
            ∂(cylinderMeasure P X hstat []) := integral_const_mul _ _
      _ = (cylinderMeasure P X hstat a).real A := hset

/-- On every cylinder set `cylinderSet b`, `∫ x in E(b̄), γ(g_{ā}) dμ_ε = g_{ā}(b̄)`. -/
@[simp] theorem setIntegral_futureDensity_cylinderSet (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) (a b : List O) :
    ∫ x in cylinderSet b, futureDensity P X hstat a x ∂(cylinderMeasure P X hstat []) =
      futureDist P X a b := by rw [setIntegral_futureDensity_eq, cylinderMeasure_real_cylinderSet]

/-- Uniqueness up to `μ_ε`-null sets of any integrable density reproducing `μ_{ā}`. -/
theorem ae_eq_futureDensity_of_setIntegral_eq (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) (a : List O)
    {f : (ℕ → O) → ℝ} (hf : Integrable f (cylinderMeasure P X hstat []))
    (heq : ∀ A : Set (ℕ → O), MeasurableSet A →
      ∫ x in A, f x ∂(cylinderMeasure P X hstat []) = (cylinderMeasure P X hstat a).real A) :
    f =ᵐ[cylinderMeasure P X hstat []] futureDensity P X hstat a := by
  refine Integrable.ae_eq_of_forall_setIntegral_eq f (futureDensity P X hstat a) hf
    (integrable_futureDensity P X hstat a) fun A hA _ ↦ ?_
  rw [heq A hA, setIntegral_futureDensity_eq]

end MajorizationAndDensity

/-! ### Linear Embedding into `L²(μ_ε)` and Inner Product on `G` -/

section EmbeddingAndInnerProduct

variable {Ω O : Type*} [MeasurableSpace Ω] [MeasurableSpace O] [Countable O]
  [MeasurableSingletonClass O]

omit [Countable O] [MeasurableSingletonClass O] in
private theorem integrable_finset_sum_mul {ι : Type*} {μ : Measure (ℕ → O)}
    (s : Finset ι) (α : ι → ℝ) (f : ι → (ℕ → O) → ℝ) (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, α i * f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]; exact ((hf i).const_mul (α i)).add ih

omit [Countable O] [MeasurableSingletonClass O] in
private theorem setIntegral_finset_sum_mul {ι : Type*} {μ : Measure (ℕ → O)}
    (s : Finset ι) (α : ι → ℝ) (f : ι → (ℕ → O) → ℝ)
    (hf : ∀ i, Integrable (f i) μ) (A : Set (ℕ → O)) :
    ∫ x in A, (∑ i ∈ s, α i * f i x) ∂μ = ∑ i ∈ s, α i * ∫ x in A, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add ((hf i).const_mul (α i)).integrableOn
      (integrable_finset_sum_mul t α f hf).integrableOn, integral_const_mul, ih]

/-- Indexed version of `ae_eq_zero_linear_comb_futureDensity`. -/
theorem ae_eq_zero_linear_comb_futureDensity_indexed (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) {ι : Type*}
    (s : Finset ι) (α : ι → ℝ) (w : ι → List O)
    (hlin : (∑ i ∈ s, α i • futureDist P X (w i)) = 0) :
    (fun x ↦ ∑ i ∈ s, α i * futureDensity P X hstat (w i) x) =ᵐ[cylinderMeasure P X hstat []]
      0 := by
  classical
  let μ_ε := cylinderMeasure P X hstat []
  let h : (ℕ → O) → ℝ := fun x ↦ ∑ i ∈ s, α i * futureDensity P X hstat (w i) x
  have hh_int : Integrable h μ_ε := integrable_finset_sum_mul s α
    (fun i ↦ futureDensity P X hstat (w i)) (fun i ↦ integrable_futureDensity P X hstat (w i))
  have hcyl : ∀ b : List O, ∫ x in cylinderSet b, h x ∂μ_ε = 0 := fun b ↦ by
    rw [setIntegral_finset_sum_mul s α (fun i ↦ futureDensity P X hstat (w i))
      (fun i ↦ integrable_futureDensity P X hstat (w i)) (cylinderSet b)]
    simp_rw [setIntegral_futureDensity_cylinderSet]; simpa [smul_eq_mul] using congrFun hlin b
  have halg : ∀ S ∈ cylinderAlgebra O, ∫ x in S, h x ∂μ_ε = 0 := by
    rintro S ⟨k, K, _, rfl⟩
    have hdisj : Pairwise (Disjoint on fun b : K ↦ cylinderSet b.1.1) := fun b₁ b₂ hne ↦
      disjoint_cylinderSet_of_ne_of_length_eq (b₁.1.2.trans b₂.1.2.symm)
        fun heq ↦ hne (Subtype.ext (Subtype.ext heq))
    rw [Set.biUnion_eq_iUnion, integral_iUnion (s := fun b : K ↦ cylinderSet b.1.1)
      (fun b ↦ measurableSet_cylinderSet b.1.1) hdisj hh_int.integrableOn]; simp [hcyl]
  let hp : (ℕ → O) → ℝ := fun x ↦ max (h x) 0; let hm : (ℕ → O) → ℝ := fun x ↦ max (-h x) 0
  have hhp_nn : ∀ x, 0 ≤ hp x := fun _ ↦ le_max_right _ _
  have hhm_nn : ∀ x, 0 ≤ hm x := fun _ ↦ le_max_right _ _
  have hhp_int := hh_int.pos_part; have hhm_int := hh_int.neg_part
  let μ_plus := μ_ε.withDensity (fun x ↦ ENNReal.ofReal (hp x))
  let μ_minus := μ_ε.withDensity (fun x ↦ ENNReal.ofReal (hm x))
  have hfin_p : IsFiniteMeasure μ_plus := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hhp_int (Eventually.of_forall hhp_nn)]
    exact ENNReal.ofReal_lt_top⟩
  have hfin_m : IsFiniteMeasure μ_minus := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hhm_int (Eventually.of_forall hhm_nn)]
    exact ENNReal.ofReal_lt_top⟩
  have hagree : ∀ S ∈ cylinderAlgebra O, μ_plus S = μ_minus S := fun S hS ↦ by
    have hmS : MeasurableSet S := measurableSet_of_mem_cylinderAlgebra hS
    rw [withDensity_apply _ hmS, withDensity_apply _ hmS,
      ← ofReal_integral_eq_lintegral_ofReal hhp_int.restrict (Eventually.of_forall hhp_nn),
      ← ofReal_integral_eq_lintegral_ofReal hhm_int.restrict (Eventually.of_forall hhm_nn)]
    have hdiff : ∫ x in S, hp x ∂μ_ε - ∫ x in S, hm x ∂μ_ε = ∫ x in S, h x ∂μ_ε := by
      rw [← integral_sub hhp_int.integrableOn hhm_int.integrableOn]
      exact setIntegral_congr_fun hmS fun x _ ↦ max_zero_sub_max_neg_zero_eq_self (h x)
    rw [halg S hS, sub_eq_zero] at hdiff; rw [hdiff]
  have hmeas_eq := ext_of_generate_finite (cylinderAlgebra O)
    (generateFrom_cylinderAlgebra_eq_pi O).symm (isBooleanSetAlgebra_cylinderAlgebra O).isPiSystem
    hagree (hagree Set.univ (univ_mem_cylinderAlgebra O))
  refine Integrable.ae_eq_zero_of_forall_setIntegral_eq_zero hh_int fun A hA _ ↦ ?_
  have hA_eq := congrArg (fun μ : Measure (ℕ → O) ↦ μ A) hmeas_eq
  rw [withDensity_apply _ hA, withDensity_apply _ hA,
    ← ofReal_integral_eq_lintegral_ofReal hhp_int.restrict (Eventually.of_forall hhp_nn),
    ← ofReal_integral_eq_lintegral_ofReal hhm_int.restrict (Eventually.of_forall hhm_nn)] at hA_eq
  have heq_int := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hhp_nn)
    (integral_nonneg hhm_nn)).mp hA_eq
  have hsub : ∫ x in A, h x ∂μ_ε = ∫ x in A, hp x ∂μ_ε - ∫ x in A, hm x ∂μ_ε := by
    rw [← integral_sub hhp_int.integrableOn hhm_int.integrableOn]
    exact setIntegral_congr_fun hA fun x _ ↦ (max_zero_sub_max_neg_zero_eq_self (h x)).symm
  rw [hsub, heq_int, sub_self]

/-- Linear relations among future distributions `g_{ā}` induce `μ_ε`-almost-everywhere vanishing
linear combinations of the densities `γ(g_{ā})`. -/
theorem ae_eq_zero_linear_comb_futureDensity (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) (c : Finset (List O)) (α : List O → ℝ)
    (hlin : (∑ a ∈ c, α a • futureDist P X a) = 0) :
    (fun x ↦ ∑ a ∈ c, α a * futureDensity P X hstat a x) =ᵐ[cylinderMeasure P X hstat []] 0 :=
  ae_eq_zero_linear_comb_futureDensity_indexed P X hstat c α id hlin

omit [Countable O] [MeasurableSingletonClass O] in
private theorem toLp_finset_sum_mul {ι : Type*} {μ : Measure (ℕ → O)}
    (s : Finset ι) (α : ι → ℝ) (f : ι → (ℕ → O) → ℝ) (hf : ∀ i, MemLp (f i) 2 μ) :
    ∃ hmem : MemLp (fun x ↦ ∑ i ∈ s, α i * f i x) 2 μ,
      hmem.toLp (fun x ↦ ∑ i ∈ s, α i * f i x) = ∑ i ∈ s, α i • (hf i).toLp (f i) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨by simp, Lp.ext ((MemLp.coeFn_toLp _).trans (Lp.coeFn_zero ℝ 2 μ).symm)⟩
  | @insert i s hi ih =>
    obtain ⟨hs_mem, hs_eq⟩ := ih
    have hmem : MemLp (fun x ↦ ∑ j ∈ insert i s, α j * f j x) 2 μ := by
      simp_rw [Finset.sum_insert hi]; exact ((hf i).const_mul (α i)).add hs_mem
    refine ⟨hmem, Lp.ext ?_⟩; conv_rhs => rw [Finset.sum_insert hi, ← hs_eq]
    filter_upwards [hmem.coeFn_toLp, Lp.coeFn_add (α i • (hf i).toLp (f i)) _,
      Lp.coeFn_smul (α i) ((hf i).toLp (f i)), (hf i).coeFn_toLp, hs_mem.coeFn_toLp]
      with x h1 h2 h3 h4 h5
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2 h3
    rw [Finset.sum_insert hi] at h1; rw [h1, h2, h3, h4, h5]

/-- Canonical linear map `φ : G →ₗ[ℝ] L²(μ_ε)` sending `g_{ā}` to `[γ(g_{ā})]`. -/
noncomputable def futureEmbedding (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) :
    FutureDistSpace P X →ₗ[ℝ] Lp ℝ 2 (cylinderMeasure P X hstat []) :=
  (exists_word_basis P X).choose_spec.choose.constr ℝ fun c ↦
    (memLp_two_futureDensity P X hstat c.1).toLp (futureDensity P X hstat c.1)

/-- For every word `ā ∈ O^*` (including when `P(ā) = 0`), `φ(g_{ā}) = [γ(g_{ā})]`. -/
@[simp] theorem futureEmbedding_futureDistVec (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) (a : List O) :
    futureEmbedding P X hstat (futureDistVec P X a) =
      (memLp_two_futureDensity P X hstat a).toLp (futureDensity P X hstat a) := by
  classical
  let Λ₀ := (exists_word_basis P X).choose; let hB₀ := (exists_word_basis P X).choose_spec
  let B₀ := hB₀.choose; have hB₀_eq : ∀ c : Λ₀, B₀ c = futureDistVec P X c.1 := hB₀.choose_spec
  let r := B₀.repr (futureDistVec P X a)
  have hsum_vec : (∑ c ∈ r.support, r c • B₀ c) = futureDistVec P X a := by
    have hrep := B₀.linearCombination_repr (futureDistVec P X a)
    rwa [Finsupp.linearCombination_apply, Finsupp.sum] at hrep
  let s : Finset (Option Λ₀) := insert none (r.support.image some)
  let α : Option Λ₀ → ℝ := fun o ↦ Option.elim o 1 (fun d ↦ -r d)
  let w : Option Λ₀ → List O := fun o ↦ Option.elim o a Subtype.val
  have hnone : (none : Option Λ₀) ∉ r.support.image some := by simp
  have hlin : (∑ i ∈ s, α i • futureDist P X (w i)) = 0 := by
    rw [Finset.sum_insert hnone, Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
    simp only [α, w, Option.elim_none, Option.elim_some, one_smul, neg_smul, Finset.sum_neg_distrib]
    have hcoe := congrArg (Subtype.val : FutureDistSpace P X → List O → ℝ) hsum_vec
    rw [Submodule.coe_sum] at hcoe; simp_rw [SetLike.val_smul, hB₀_eq, coe_futureDistVec] at hcoe
    rw [hcoe, add_neg_cancel]
  have hae_eq : futureDensity P X hstat a =ᵐ[cylinderMeasure P X hstat []]
      fun x ↦ ∑ d ∈ r.support, r d * futureDensity P X hstat d.1 x := by
    filter_upwards [ae_eq_zero_linear_comb_futureDensity_indexed P X hstat s α w hlin] with x hx
    simp only [Pi.zero_apply] at hx
    rw [Finset.sum_insert hnone, Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)] at hx
    simp only [α, w, Option.elim_none, Option.elim_some, one_mul, neg_mul,
      Finset.sum_neg_distrib] at hx; linarith
  obtain ⟨hmem_rhs, hrhs_eq⟩ := toLp_finset_sum_mul r.support (fun d : Λ₀ ↦ r d)
    (fun d : Λ₀ ↦ futureDensity P X hstat d.1) (fun d ↦ memLp_two_futureDensity P X hstat d.1)
  have htoLp_eq :=
    (MemLp.toLp_eq_toLp_iff (memLp_two_futureDensity P X hstat a) hmem_rhs).mpr hae_eq
  have hemb : futureEmbedding P X hstat (futureDistVec P X a) = ∑ d ∈ r.support, r d •
      (memLp_two_futureDensity P X hstat d.1).toLp (futureDensity P X hstat d.1) := by
    calc futureEmbedding P X hstat (futureDistVec P X a)
        = futureEmbedding P X hstat (∑ d ∈ r.support, r d • B₀ d) := by rw [hsum_vec]
      _ = ∑ d ∈ r.support, r d • futureEmbedding P X hstat (B₀ d) := by simp [map_sum, map_smul]
      _ = _ := Finset.sum_congr rfl fun d _ ↦ by rw [futureEmbedding, Module.Basis.constr_basis]
  exact hemb.trans (htoLp_eq.trans hrhs_eq).symm

/-- For every word-indexed Hamel basis `(Λ, B)` of `FutureDistSpace P X`, the basis-induced
linear extension `B.constr ℝ (fun c ↦ [γ(g_{c̄})])` equals `futureEmbedding P X hstat`. -/
theorem futureEmbedding_eq_constr (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) {Λ : Set (List O)}
    (B : Module.Basis Λ ℝ (FutureDistSpace P X)) (hB : ∀ c : Λ, B c = futureDistVec P X c.1) :
    B.constr ℝ (fun c : Λ ↦
        (memLp_two_futureDensity P X hstat c.1).toLp (futureDensity P X hstat c.1)) =
      futureEmbedding P X hstat := by
  apply B.ext; intro c; rw [Module.Basis.constr_basis, hB c, futureEmbedding_futureDistVec]

/-- Basis independence of the linear embedding `φ : G → L²(μ_ε)`: any two word-indexed Hamel
bases `(Λ₁, B₁)` and `(Λ₂, B₂)` produce the exact same linear map. -/
theorem futureEmbedding_basis_independent (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) {Λ₁ Λ₂ : Set (List O)}
    (B₁ : Module.Basis Λ₁ ℝ (FutureDistSpace P X)) (B₂ : Module.Basis Λ₂ ℝ (FutureDistSpace P X))
    (hB₁ : ∀ c : Λ₁, B₁ c = futureDistVec P X c.1) (hB₂ : ∀ c : Λ₂, B₂ c = futureDistVec P X c.1) :
    B₁.constr ℝ (fun c : Λ₁ ↦
        (memLp_two_futureDensity P X hstat c.1).toLp (futureDensity P X hstat c.1)) =
      B₂.constr ℝ (fun c : Λ₂ ↦
        (memLp_two_futureDensity P X hstat c.1).toLp (futureDensity P X hstat c.1)) := by
  rw [futureEmbedding_eq_constr P X hstat B₁ hB₁, futureEmbedding_eq_constr P X hstat B₂ hB₂]

/-- Representative function `γ(g) : (ℕ → O) → ℝ` of `φ(g) ∈ L²(μ_ε)`. -/
noncomputable def futureRep (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (g : FutureDistSpace P X) : (ℕ → O) → ℝ :=
  (futureEmbedding P X hstat g : (ℕ → O) → ℝ)
/-- Unfolding characterization of `futureRep`. -/
theorem futureRep_def (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (g : FutureDistSpace P X) :
    futureRep P X hstat g = (futureEmbedding P X hstat g : (ℕ → O) → ℝ) := rfl

/-- For every word `ā ∈ O^*`, `γ(g_{ā})` agrees `μ_ε`-a.e. with `futureDensity P X hstat a`. -/
theorem futureRep_ae_eq_futureDensity (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (a : List O) :
    futureRep P X hstat (futureDistVec P X a) =ᵐ[cylinderMeasure P X hstat []]
      futureDensity P X hstat a := by
  rw [futureRep_def, futureEmbedding_futureDistVec]
  exact (memLp_two_futureDensity P X hstat a).coeFn_toLp

/-- `futureRep P X hstat g` belongs to `L²(μ_ε)`. -/
theorem memLp_two_futureRep (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (g : FutureDistSpace P X) :
    MemLp (futureRep P X hstat g) 2 (cylinderMeasure P X hstat []) :=
  Lp.memLp (futureEmbedding P X hstat g)
/-- `futureRep P X hstat g` is `AEStronglyMeasurable` with respect to `μ_ε`. -/
theorem aestronglyMeasurable_futureRep (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (g : FutureDistSpace P X) :
    AEStronglyMeasurable (futureRep P X hstat g) (cylinderMeasure P X hstat []) :=
  (memLp_two_futureRep P X hstat g).aestronglyMeasurable
/-- `futureRep P X hstat g` is `μ_ε`-integrable. -/
theorem integrable_futureRep (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (g : FutureDistSpace P X) :
    Integrable (futureRep P X hstat g) (cylinderMeasure P X hstat []) :=
  memLp_one_iff_integrable.mp ((memLp_two_futureRep P X hstat g).mono_exponent one_le_two)

/-- `futureRep P X hstat (g₁ + g₂) = futureRep P X hstat g₁ + futureRep P X hstat g₂` `μ_ε`-a.e. -/
theorem futureRep_add_ae_eq (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (g₁ g₂ : FutureDistSpace P X) :
    futureRep P X hstat (g₁ + g₂) =ᵐ[cylinderMeasure P X hstat []]
      futureRep P X hstat g₁ + futureRep P X hstat g₂ := by
  rw [futureRep_def, map_add]
  exact Lp.coeFn_add (futureEmbedding P X hstat g₁) (futureEmbedding P X hstat g₂)

/-- `futureRep P X hstat (r • g) = r • futureRep P X hstat g` `μ_ε`-a.e. -/
theorem futureRep_smul_ae_eq (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (r : ℝ) (g : FutureDistSpace P X) :
    futureRep P X hstat (r • g) =ᵐ[cylinderMeasure P X hstat []] r • futureRep P X hstat g := by
  rw [futureRep_def, map_smul]; exact Lp.coeFn_smul r (futureEmbedding P X hstat g)

/-- `futureRep P X hstat g` for `∑ a ∈ s, α a • g_{ā}` agrees `μ_ε`-a.e. with
`∑ a ∈ s, α a * γ(g_{ā})`. -/
theorem futureRep_ae_eq_linearComb (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) {ι : Type*} (s : Finset ι) (α : ι → ℝ) (w : ι → List O) :
    futureRep P X hstat (∑ i ∈ s, α i • futureDistVec P X (w i)) =ᵐ[cylinderMeasure P X hstat []]
      fun x ↦ ∑ i ∈ s, α i * futureDensity P X hstat (w i) x := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, futureRep_def, map_zero]
    exact Lp.coeFn_zero ℝ 2 (cylinderMeasure P X hstat [])
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [futureRep_add_ae_eq P X hstat (α i • futureDistVec P X (w i))
      (∑ j ∈ s, α j • futureDistVec P X (w j)),
      futureRep_smul_ae_eq P X hstat (α i) (futureDistVec P X (w i)),
      futureRep_ae_eq_futureDensity P X hstat (w i), ih] with x hxa hxs hxd hxi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxa hxs; rw [hxa, hxs, hxd, hxi]

/-- For every `g ∈ G` and word `b̄ ∈ O^*`, `∫ x in E(b̄), γ(g)(x) dμ_ε = g(b̄)`. -/
theorem setIntegral_futureRep_cylinderSet (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (g : FutureDistSpace P X) (b : List O) :
    ∫ x in cylinderSet b, futureRep P X hstat g x ∂(cylinderMeasure P X hstat []) =
      (g : List O → ℝ) b := by
  let μ_ε := cylinderMeasure P X hstat []
  have hspan : ∀ (f : List O → ℝ) (hf : f ∈ FutureDistSpace P X),
      ∫ x in cylinderSet b, futureRep P X hstat ⟨f, hf⟩ x ∂μ_ε = f b := by
    intro f hf; rw [futureDistSpace_def] at hf
    induction hf using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨a, rfl⟩
      rw [show (⟨futureDist P X a, _⟩ : FutureDistSpace P X) = futureDistVec P X a from rfl,
        setIntegral_congr_ae (measurableSet_cylinderSet b)
          ((futureRep_ae_eq_futureDensity P X hstat a).mono fun _ h _ ↦ h)]
      exact setIntegral_futureDensity_cylinderSet P X hstat a b
    | zero =>
      have hz : futureRep P X hstat 0 =ᵐ[μ_ε] 0 := by
        rw [futureRep_def, map_zero]; exact Lp.coeFn_zero ℝ 2 μ_ε
      rw [show (⟨0, Submodule.zero_mem _⟩ : FutureDistSpace P X) = 0 from rfl,
        setIntegral_congr_ae (measurableSet_cylinderSet b) (hz.mono fun _ h _ ↦ h)]; simp
    | add u v hu hv ihu ihv =>
      let gu : FutureDistSpace P X := ⟨u, hu⟩; let gv : FutureDistSpace P X := ⟨v, hv⟩
      rw [show (⟨u + v, _⟩ : FutureDistSpace P X) = gu + gv from rfl,
        setIntegral_congr_ae (measurableSet_cylinderSet b)
          ((futureRep_add_ae_eq P X hstat gu gv).mono fun _ h _ ↦ h), Pi.add_def, integral_add
          (integrable_futureRep P X hstat gu).integrableOn
          (integrable_futureRep P X hstat gv).integrableOn, ihu hu, ihv hv]; rfl
    | smul r u hu ihu =>
      let gu : FutureDistSpace P X := ⟨u, hu⟩
      rw [show (⟨r • u, _⟩ : FutureDistSpace P X) = r • gu from rfl,
        setIntegral_congr_ae (measurableSet_cylinderSet b)
          ((futureRep_smul_ae_eq P X hstat r gu).mono fun _ h _ ↦ h),
        Pi.smul_def, integral_smul, ihu hu]; rfl
  exact hspan g.1 g.2

/-- The linear map `φ : G →ₗ[ℝ] L²(μ_ε)` is injective. -/
theorem injective_futureEmbedding (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) : Function.Injective (futureEmbedding P X hstat) := by
  rw [injective_iff_map_eq_zero]; intro g hg
  have hae : futureRep P X hstat g =ᵐ[cylinderMeasure P X hstat []] 0 := by
    rw [futureRep_def, hg]; exact Lp.coeFn_zero ℝ 2 (cylinderMeasure P X hstat [])
  ext b; rw [← setIntegral_futureRep_cylinderSet P X hstat g b,
    setIntegral_congr_ae (measurableSet_cylinderSet b) (hae.mono fun _ h _ ↦ h)]; simp

/-- Inner product on `FutureDistSpace P X` induced by the embedding `φ : G →ₗ[ℝ] L²(μ_ε)`. -/
noncomputable def futureInner (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (g₁ g₂ : FutureDistSpace P X) : ℝ :=
  ⟪futureEmbedding P X hstat g₁, futureEmbedding P X hstat g₂⟫_ℝ
/-- Unfolding characterization of `futureInner`. -/
theorem futureInner_def (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (g₁ g₂ : FutureDistSpace P X) :
    futureInner P X hstat g₁ g₂ =
      ⟪futureEmbedding P X hstat g₁, futureEmbedding P X hstat g₂⟫_ℝ := rfl

/-- Integral formula for `futureInner` in terms of `futureRep`. -/
theorem futureInner_eq_integral (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (g₁ g₂ : FutureDistSpace P X) :
    futureInner P X hstat g₁ g₂ =
      ∫ x, futureRep P X hstat g₁ x * futureRep P X hstat g₂ x ∂(cylinderMeasure P X hstat []) := by
  rw [futureInner_def, L2.inner_def]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [Real.inner_apply, futureRep_def, futureRep_def]

/-- Integral formula for `futureInner` on finite linear combinations of `futureDensity`. -/
theorem futureInner_eq_integral_linearComb (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) {ι₁ ι₂ : Type*}
    (s₁ : Finset ι₁) (α : ι₁ → ℝ) (w₁ : ι₁ → List O)
    (s₂ : Finset ι₂) (β : ι₂ → ℝ) (w₂ : ι₂ → List O) :
    futureInner P X hstat (∑ i ∈ s₁, α i • futureDistVec P X (w₁ i))
        (∑ j ∈ s₂, β j • futureDistVec P X (w₂ j)) =
      ∫ x, (∑ i ∈ s₁, α i * futureDensity P X hstat (w₁ i) x) *
        (∑ j ∈ s₂, β j * futureDensity P X hstat (w₂ j) x) ∂(cylinderMeasure P X hstat []) := by
  rw [futureInner_eq_integral]; refine integral_congr_ae ?_
  filter_upwards [futureRep_ae_eq_linearComb P X hstat s₁ α w₁,
    futureRep_ae_eq_linearComb P X hstat s₂ β w₂] with x hx₁ hx₂; rw [hx₁, hx₂]

/-- Integral formula for `futureInner` expanded in any word-indexed Hamel basis `(Λ, B)` of `G`. -/
theorem futureInner_eq_integral_basis (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) {Λ : Set (List O)}
    (B : Module.Basis Λ ℝ (FutureDistSpace P X))
    (hB : ∀ c : Λ, B c = futureDistVec P X c.1) (g₁ g₂ : FutureDistSpace P X) :
    futureInner P X hstat g₁ g₂ =
      ∫ x, (∑ c ∈ (B.repr g₁).support, (B.repr g₁ c) * futureDensity P X hstat c.1 x) *
        (∑ d ∈ (B.repr g₂).support, (B.repr g₂ d) * futureDensity P X hstat d.1 x)
          ∂(cylinderMeasure P X hstat []) := by
  have hg₁ : (∑ c ∈ (B.repr g₁).support, (B.repr g₁ c) • futureDistVec P X c.1) = g₁ := by
    have hs := B.linearCombination_repr g₁
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hs; simpa [hB] using hs
  have hg₂ : (∑ d ∈ (B.repr g₂).support, (B.repr g₂ d) • futureDistVec P X d.1) = g₂ := by
    have hs := B.linearCombination_repr g₂
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hs; simpa [hB] using hs
  conv_lhs => rw [← hg₁, ← hg₂]
  exact futureInner_eq_integral_linearComb P X hstat (B.repr g₁).support (B.repr g₁) Subtype.val
    (B.repr g₂).support (B.repr g₂) Subtype.val

/-- `futureInner P X hstat` endows `FutureDistSpace P X` with an `InnerProductSpace.Core ℝ`. -/
@[instance_reducible] noncomputable def futureInnerCore (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) :
    InnerProductSpace.Core ℝ (FutureDistSpace P X) where
  inner := futureInner P X hstat
  conj_inner_symm g₁ g₂ := by simp [futureInner_def, real_inner_comm]
  re_inner_nonneg g := by simp [futureInner_def]
  add_left g₁ g₂ g₃ := by simp [futureInner_def, inner_add_left]
  smul_left g₁ g₂ r := by simp [futureInner_def, real_inner_smul_left]
  definite g hg := injective_futureEmbedding P X hstat
    ((inner_self_eq_zero.mp hg).trans (map_zero _).symm)
end EmbeddingAndInnerProduct

section FutureDistL2Section
/-- Tagged copy of `FutureDistSpace P X` carrying the `L²(μ_ε)` norm and inner product space
instances without colliding with the ambient product topology on `Submodule ℝ (List O → ℝ)`. -/
@[ext] structure FutureDistL2 {Ω O : Type*} [MeasurableSpace Ω] [MeasurableSpace O]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) where
  /-- Underlying future-distribution vector in `FutureDistSpace P X`. -/
  toFutureDistSpace : FutureDistSpace P X

namespace FutureDistL2
section Algebraic

section Instances
variable {Ω O : Type*} [MeasurableSpace Ω] [MeasurableSpace O] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℤ → Ω → O} {hstat : IsStationaryProcess P X}
/-- Zero element of `FutureDistL2 P X hstat`. -/
noncomputable instance : Zero (FutureDistL2 P X hstat) := ⟨⟨0⟩⟩
/-- Addition on `FutureDistL2 P X hstat`. -/
noncomputable instance : Add (FutureDistL2 P X hstat) := ⟨fun g₁ g₂ ↦ ⟨g₁.1 + g₂.1⟩⟩
/-- Negation on `FutureDistL2 P X hstat`. -/
noncomputable instance : Neg (FutureDistL2 P X hstat) := ⟨fun g ↦ ⟨-g.1⟩⟩
/-- Subtraction on `FutureDistL2 P X hstat`. -/
noncomputable instance : Sub (FutureDistL2 P X hstat) := ⟨fun g₁ g₂ ↦ ⟨g₁.1 - g₂.1⟩⟩
/-- Real scalar multiplication on `FutureDistL2 P X hstat`. -/
noncomputable instance : SMul ℝ (FutureDistL2 P X hstat) := ⟨fun r g ↦ ⟨r • g.1⟩⟩
@[simp] theorem toFutureDistSpace_zero : (0 : FutureDistL2 P X hstat).toFutureDistSpace = 0 := rfl
@[simp] theorem toFutureDistSpace_add (g₁ g₂ : FutureDistL2 P X hstat) :
    (g₁ + g₂).toFutureDistSpace = g₁.toFutureDistSpace + g₂.toFutureDistSpace := rfl
@[simp] theorem toFutureDistSpace_neg (g : FutureDistL2 P X hstat) :
    (-g).toFutureDistSpace = -g.toFutureDistSpace := rfl
@[simp] theorem toFutureDistSpace_sub (g₁ g₂ : FutureDistL2 P X hstat) :
    (g₁ - g₂).toFutureDistSpace = g₁.toFutureDistSpace - g₂.toFutureDistSpace := rfl
@[simp] theorem toFutureDistSpace_smul (r : ℝ) (g : FutureDistL2 P X hstat) :
    (r • g).toFutureDistSpace = r • g.toFutureDistSpace := rfl
/-- Additive commutative group structure on `FutureDistL2 P X hstat`. -/
noncomputable instance : AddCommGroup (FutureDistL2 P X hstat) where
  add_assoc a b c := by ext : 1; exact add_assoc a.1 b.1 c.1
  zero_add a := by ext : 1; exact zero_add a.1
  add_zero a := by ext : 1; exact add_zero a.1
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel a := by ext : 1; exact neg_add_cancel a.1
  add_comm a b := by ext : 1; exact add_comm a.1 b.1
  sub_eq_add_neg a b := by ext : 1; exact sub_eq_add_neg a.1 b.1
/-- Real vector space structure on `FutureDistL2 P X hstat`. -/
noncomputable instance : Module ℝ (FutureDistL2 P X hstat) where
  one_smul a := by ext : 1; exact one_smul ℝ a.1
  mul_smul r s a := by ext : 1; exact mul_smul r s a.1
  smul_zero r := by ext : 1; simp
  smul_add r a b := by ext : 1; exact smul_add r a.1 b.1
  add_smul r s a := by ext : 1; exact add_smul r s a.1
  zero_smul a := by ext : 1; exact zero_smul ℝ a.1
end Instances

variable {Ω O : Type*} [MeasurableSpace Ω] [MeasurableSpace O]
/-- Canonical linear equivalence `FutureDistL2 P X hstat ≃ₗ[ℝ] FutureDistSpace P X`. -/
noncomputable def equiv (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) : FutureDistL2 P X hstat ≃ₗ[ℝ] FutureDistSpace P X where
  toFun := toFutureDistSpace; invFun := mk; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Canonical vector in `FutureDistL2 P X hstat` corresponding to `g_{ā}`. -/
noncomputable def vec (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (a : List O) : FutureDistL2 P X hstat := ⟨futureDistVec P X a⟩
@[simp] theorem toFutureDistSpace_vec {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → O}
    {hstat : IsStationaryProcess P X} (a : List O) :
    (vec P X hstat a).toFutureDistSpace = futureDistVec P X a := rfl
/-- Evaluation functional `σ : FutureDistL2 P X hstat →ₗ[ℝ] ℝ`. -/
noncomputable def evalEmpty (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) : FutureDistL2 P X hstat →ₗ[ℝ] ℝ :=
  (Papers.arxiv_2404_12070.evalEmpty P X).comp (equiv P X hstat).toLinearMap
theorem evalEmpty_apply {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → O}
    {hstat : IsStationaryProcess P X} (g : FutureDistL2 P X hstat) :
    evalEmpty P X hstat g = Papers.arxiv_2404_12070.evalEmpty P X g.toFutureDistSpace := rfl
@[simp] theorem evalEmpty_apply_coe {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → O}
    {hstat : IsStationaryProcess P X} (g : FutureDistL2 P X hstat) :
    evalEmpty P X hstat g = (g.toFutureDistSpace : List O → ℝ) [] := rfl
end Algebraic

section Operators
variable {Ω O : Type*} [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSingletonClass O]
/-- Observable operator `t_a` lifted to `FutureDistL2 P X hstat`. -/
noncomputable def obsOp (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (a : O) :
    FutureDistL2 P X hstat →ₗ[ℝ] FutureDistL2 P X hstat :=
  (equiv P X hstat).symm.toLinearMap.comp
    ((Papers.arxiv_2404_12070.obsOp P X hstat a).comp (equiv P X hstat).toLinearMap)
@[simp] theorem toFutureDistSpace_obsOp {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → O}
    {hstat : IsStationaryProcess P X} (a : O) (g : FutureDistL2 P X hstat) :
    (obsOp P X hstat a g).toFutureDistSpace =
      Papers.arxiv_2404_12070.obsOp P X hstat a g.toFutureDistSpace := rfl
/-- Multi-symbol observable operator `t_{w}` lifted to `FutureDistL2 P X hstat`. -/
noncomputable def obsOpWord (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (w : List O) :
    FutureDistL2 P X hstat →ₗ[ℝ] FutureDistL2 P X hstat :=
  (equiv P X hstat).symm.toLinearMap.comp
    ((Papers.arxiv_2404_12070.obsOpWord P X hstat w).comp (equiv P X hstat).toLinearMap)
@[simp] theorem toFutureDistSpace_obsOpWord {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℤ → Ω → O} {hstat : IsStationaryProcess P X} (w : List O) (g : FutureDistL2 P X hstat) :
    (obsOpWord P X hstat w g).toFutureDistSpace =
      Papers.arxiv_2404_12070.obsOpWord P X hstat w g.toFutureDistSpace := rfl
end Operators

section HilbertGeometry
variable {Ω O : Type*} [MeasurableSpace Ω] [MeasurableSpace O] [Countable O]
  [MeasurableSingletonClass O]
/-- Underlying linear embedding `FutureDistL2 P X hstat →ₗ[ℝ] Lp ℝ 2 μ_ε`. -/
noncomputable def toLpLM (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) :
    FutureDistL2 P X hstat →ₗ[ℝ] Lp ℝ 2 (cylinderMeasure P X hstat []) :=
  (futureEmbedding P X hstat).comp (equiv P X hstat).toLinearMap
/-- The linear embedding `toLpLM P X hstat` into `Lp ℝ 2 μ_ε` is injective. -/
theorem toLpLM_injective (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) : Function.Injective (toLpLM P X hstat) :=
  (injective_futureEmbedding P X hstat).comp (equiv P X hstat).injective

section HilbertInstances
variable {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → O} {hstat : IsStationaryProcess P X}
/-- `L²(μ_ε)`-induced normed additive commutative group structure on `FutureDistL2 P X hstat`. -/
noncomputable instance : NormedAddCommGroup (FutureDistL2 P X hstat) :=
  NormedAddCommGroup.induced (FutureDistL2 P X hstat)
    (Lp ℝ 2 (cylinderMeasure P X hstat [])) (toLpLM P X hstat) (toLpLM_injective P X hstat)
/-- `L²(μ_ε)`-induced real inner product space structure on `FutureDistL2 P X hstat`. -/
noncomputable instance : InnerProductSpace ℝ (FutureDistL2 P X hstat) :=
  InnerProductSpace.induced (toLpLM P X hstat)
end HilbertInstances

/-- Isometric embedding `FutureDistL2 P X hstat →ₗᵢ[ℝ] Lp ℝ 2 μ_ε`. -/
noncomputable def toLp (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) :
    FutureDistL2 P X hstat →ₗᵢ[ℝ] Lp ℝ 2 (cylinderMeasure P X hstat []) where
  toLinearMap := toLpLM P X hstat; norm_map' _ := rfl

section HilbertSimp
variable {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → O} {hstat : IsStationaryProcess P X}
@[simp] theorem toLp_apply (g : FutureDistL2 P X hstat) :
    toLp P X hstat g = futureEmbedding P X hstat g.toFutureDistSpace := rfl
/-- The norm on `FutureDistL2 P X hstat` coincides with the `L²(μ_ε)` norm of `toLp`. -/
theorem norm_eq_toLp (g : FutureDistL2 P X hstat) : ‖g‖ = ‖toLp P X hstat g‖ := rfl
@[simp] theorem norm_eq_futureEmbedding (g : FutureDistL2 P X hstat) :
    ‖g‖ = ‖futureEmbedding P X hstat g.toFutureDistSpace‖ := rfl
@[simp] theorem inner_eq_futureInner (g₁ g₂ : FutureDistL2 P X hstat) :
    ⟪g₁, g₂⟫_ℝ = futureInner P X hstat g₁.toFutureDistSpace g₂.toFutureDistSpace := rfl
end HilbertSimp
end HilbertGeometry
end FutureDistL2
end FutureDistL2Section
end Papers.arxiv_2404_12070
