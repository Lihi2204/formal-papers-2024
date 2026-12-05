module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongru Zhao, Aaron J. Molstad, Adam J.
   Rothman, "Subspace decompositions for association structure learning in multivariate
   categorical response regression", arXiv:2410.04356 (v1), https://arxiv.org/abs/2410.04356.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04356.SubspaceDecomposition
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Association Structure Characterization, Penalty Reparameterization, and Basis Invariance

Formalization of `arXiv:2410.04356v1` (Sections 2.3, 3, and 4.2) under standard Lean axioms.

## Main declarations

* `subIndexProj`, `marginalMass`, `condMass`, `IsPartitionFamily`, `jointIndepAssocSet`,
  `condIndepAssocSet`, `thm_structure_joint_indep`, `thm_structure_cond_indep`: marginal and
  conditional PMFs and Theorem 1 characterizing mutual, joint, and conditional independence.
* `example2_mutual_indep`, `example2_joint_indep`, `example2_cond_indep`: Example 2 cases.
* `stackedBasis_mul_stackBeta_eq_iff`, `reparamGroupLassoPenalty_eq_sInf`,
  `convexOn_overlapGroupLassoPenalty`, `convexOn_reparamOverlapPenalty`, `activeOverlapSupport`,
  `hierarchical_support_of_overlapGroupLassoPenalty`: penalty equivalence, convexity, hierarchy.
* `contrastBasis_exists_orthogonal_change`, `contrastBasis_invariance`,
  `cornerInteractionBasis_not_invariant`: contrast-basis invariance vs. corner non-invariance.

## Source correspondence

Corresponds to `arXivDraft_main.tex` (`arXiv:2410.04356v1`):
* Section 2.3 (`\label{sec:Reparameterization}`): Theorem 1 (`\label{thm:structure}`),
  Example 2 (`\label{example:3scheme}`).
* Section 3 (`\label{sec:pen_L_E}`): `\label{equ:Phi_def}`, `\label{def:beta_OGL}`,
  `\label{def:theta_OGL}`, hierarchical support enforcement.
* Section 4.2 (`\label{sebsec:inv}`, `\label{def:H_k_prime}`): contrast-basis invariance and
  corner-point log-linear non-invariance.
-/

public section

namespace Papers.arxiv_2410_04356

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace BigOperators

/-! ### 1. Marginal and conditional probability mass functions and Theorem 1 -/

section MarginalAndConditional

/-- Project a multi-index `j : (k : Fin q) → Fin (J k)` onto the response coordinates in `A`. -/
def subIndexProj {q : ℕ} {J : Fin q → ℕ} (A : Finset (Fin q))
    (j : (k : Fin q) → Fin (J k)) : (k : A) → Fin (J k) := fun k ↦ j k.1
theorem subIndexProj_def {q : ℕ} {J : Fin q → ℕ} (A : Finset (Fin q)) :
    subIndexProj (J := J) A = fun j (k : A) ↦ j k.1 := by rfl
@[simp, grind =] theorem subIndexProj_apply {q : ℕ} {J : Fin q → ℕ} (A : Finset (Fin q))
    (j : (k : Fin q) → Fin (J k)) (k : A) : subIndexProj A j k = j k.1 := by rfl

/-- Marginal probability mass $\pi_{j_A, +}$ summed over all `j` matching `jA` on `A`. -/
def marginalMass {q : ℕ} {J : Fin q → ℕ} (A : Finset (Fin q))
    (p : ((k : Fin q) → Fin (J k)) → ℝ) (jA : (k : A) → Fin (J k)) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j ↦ subIndexProj A j = jA), p j
theorem marginalMass_def {q : ℕ} {J : Fin q → ℕ} (A : Finset (Fin q))
    (p : ((k : Fin q) → Fin (J k)) → ℝ) : marginalMass A p =
      fun jA ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ subIndexProj A j = jA), p j := by rfl
@[simp, grind =] theorem marginalMass_apply {q : ℕ} {J : Fin q → ℕ} (A : Finset (Fin q))
    (p : ((k : Fin q) → Fin (J k)) → ℝ) (jA : (k : A) → Fin (J k)) : marginalMass A p jA =
      ∑ j ∈ Finset.univ.filter (fun j ↦ subIndexProj A j = jA), p j := by rfl

private def extendSubIndex {q : ℕ} {J : Fin q → ℕ} (hJ : ∀ k, 0 < J k) (A : Finset (Fin q))
    (jA : (k : A) → Fin (J k)) : (k : Fin q) → Fin (J k) :=
  fun k ↦ if hk : k ∈ A then jA ⟨k, hk⟩ else ⟨0, hJ k⟩

private lemma subIndexProj_extendSubIndex {q : ℕ} {J : Fin q → ℕ} (hJ : ∀ k, 0 < J k)
    (A : Finset (Fin q)) (jA : (k : A) → Fin (J k)) :
    subIndexProj A (extendSubIndex hJ A jA) = jA := by
  ext ⟨k, hk⟩; simp [extendSubIndex, hk]

/-- Every marginal mass is strictly positive when `∀ k, 0 < J k` and `∀ j, 0 < p j`. -/
theorem marginalMass_pos {q : ℕ} {J : Fin q → ℕ} (hJ : ∀ k, 0 < J k) (A : Finset (Fin q))
    {p : ((k : Fin q) → Fin (J k)) → ℝ} (hp : ∀ j, 0 < p j) (jA : (k : A) → Fin (J k)) :
    0 < marginalMass A p jA := by
  rw [marginalMass_apply]
  exact Finset.sum_pos (fun j _ ↦ hp j)
    ⟨extendSubIndex hJ A jA, by simp [subIndexProj_extendSubIndex]⟩

/-- Marginal mass of `∅` equals the total mass `∑ j, p j`. -/
theorem marginalMass_empty {q : ℕ} {J : Fin q → ℕ}
    (p : ((k : Fin q) → Fin (J k)) → ℝ) (j₀ : (k : (∅ : Finset (Fin q))) → Fin (J k)) :
    marginalMass ∅ p j₀ = ∑ j : (k : Fin q) → Fin (J k), p j := by
  rw [marginalMass_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ite_eq_left_iff.mpr fun h ↦
    absurd (by ext ⟨_, hk⟩; exact absurd hk (Finset.notMem_empty _)) h

/-- Conditional probability mass $\pi_{j_A,+\mid j_B} = \pi_{j_{A\cup B},+}/\pi_{j_B,+}$. -/
noncomputable def condMass {q : ℕ} {J : Fin q → ℕ} (A B : Finset (Fin q))
    (p : ((k : Fin q) → Fin (J k)) → ℝ) (jA : (k : A) → Fin (J k))
    (jB : (k : B) → Fin (J k)) : ℝ :=
  marginalMass (A ∪ B) p (fun k ↦ if hk : k.1 ∈ A then jA ⟨k.1, hk⟩
    else jB ⟨k.1, (Finset.mem_union.mp k.2).resolve_left hk⟩) / marginalMass B p jB
theorem condMass_def {q : ℕ} {J : Fin q → ℕ} (A B : Finset (Fin q))
    (p : ((k : Fin q) → Fin (J k)) → ℝ) : condMass A B p = fun jA jB ↦
      marginalMass (A ∪ B) p (fun k ↦ if hk : k.1 ∈ A then jA ⟨k.1, hk⟩
        else jB ⟨k.1, (Finset.mem_union.mp k.2).resolve_left hk⟩) / marginalMass B p jB := by rfl
@[simp, grind =] theorem condMass_apply {q : ℕ} {J : Fin q → ℕ} (A B : Finset (Fin q))
    (p : ((k : Fin q) → Fin (J k)) → ℝ) (jA : (k : A) → Fin (J k))
    (jB : (k : B) → Fin (J k)) : condMass A B p jA jB =
      marginalMass (A ∪ B) p (fun k ↦ if hk : k.1 ∈ A then jA ⟨k.1, hk⟩
        else jB ⟨k.1, (Finset.mem_union.mp k.2).resolve_left hk⟩) / marginalMass B p jB := by rfl

/-- Every conditional mass is strictly positive when `∀ k, 0 < J k` and `∀ j, 0 < p j`. -/
theorem condMass_pos {q : ℕ} {J : Fin q → ℕ} (hJ : ∀ k, 0 < J k) (A B : Finset (Fin q))
    {p : ((k : Fin q) → Fin (J k)) → ℝ} (hp : ∀ j, 0 < p j)
    (jA : (k : A) → Fin (J k)) (jB : (k : B) → Fin (J k)) : 0 < condMass A B p jA jB :=
  div_pos (marginalMass_pos hJ (A ∪ B) hp _) (marginalMass_pos hJ B hp jB)

/-- Predicate stating that `I : Fin m → Finset (Fin q)` partitions `Fin q`. -/
def IsPartitionFamily {q m : ℕ} (I : Fin m → Finset (Fin q)) : Prop :=
  (Pairwise fun l₁ l₂ ↦ Disjoint (I l₁) (I l₂)) ∧ ∀ k : Fin q, ∃ l : Fin m, k ∈ I l
theorem isPartitionFamily_def {q m : ℕ} (I : Fin m → Finset (Fin q)) : IsPartitionFamily I =
    ((Pairwise fun l₁ l₂ ↦ Disjoint (I l₁) (I l₂)) ∧ ∀ k : Fin q, ∃ l : Fin m, k ∈ I l) := by
  rfl
@[simp, grind =] theorem isPartitionFamily_iff {q m : ℕ} {I : Fin m → Finset (Fin q)} :
    IsPartitionFamily I ↔
      (Pairwise fun l₁ l₂ ↦ Disjoint (I l₁) (I l₂)) ∧ ∀ k : Fin q, ∃ l : Fin m, k ∈ I l := by
  rfl

/-- Association subset $\mathcal{S}_{\mathrm{joint}} = \{S \in \mathcal{K} : \exists l,
S \subseteq \mathcal{I}_l\}$ characterizing mutual/joint independence. -/
def jointIndepAssocSet {q m : ℕ} (d : ℕ) (I : Fin m → Finset (Fin q)) :
    Finset (Finset (Fin q)) :=
  (assocSpace q d).filter fun S ↦ ∃ l : Fin m, S ⊆ I l
theorem jointIndepAssocSet_def {q m : ℕ} (d : ℕ) (I : Fin m → Finset (Fin q)) :
    jointIndepAssocSet d I = (assocSpace q d).filter fun S ↦ ∃ l : Fin m, S ⊆ I l := by rfl
@[simp, grind =] theorem mem_jointIndepAssocSet {q m : ℕ} {d : ℕ}
    {I : Fin m → Finset (Fin q)} {S : Finset (Fin q)} :
    S ∈ jointIndepAssocSet d I ↔ S ∈ assocSpace q d ∧ ∃ l : Fin m, S ⊆ I l := by
  simp [jointIndepAssocSet_def]

/-- Association subset $\mathcal{S}_{\mathrm{joint} \mid \mathcal{I}_{l_0}}$ characterizing
conditional independence given block `l₀`. -/
def condIndepAssocSet {q m : ℕ} (d : ℕ) (I : Fin m → Finset (Fin q)) (l₀ : Fin m) :
    Finset (Finset (Fin q)) :=
  (assocSpace q d).filter fun S ↦ ∃ l : Fin m, l ≠ l₀ ∧ S ⊆ I l ∪ I l₀
theorem condIndepAssocSet_def {q m : ℕ} (d : ℕ) (I : Fin m → Finset (Fin q)) (l₀ : Fin m) :
    condIndepAssocSet d I l₀ =
      (assocSpace q d).filter fun S ↦ ∃ l : Fin m, l ≠ l₀ ∧ S ⊆ I l ∪ I l₀ := by rfl
@[simp, grind =] theorem mem_condIndepAssocSet {q m : ℕ} {d : ℕ}
    {I : Fin m → Finset (Fin q)} {l₀ : Fin m} {S : Finset (Fin q)} :
    S ∈ condIndepAssocSet d I l₀ ↔
      S ∈ assocSpace q d ∧ ∃ l : Fin m, l ≠ l₀ ∧ S ⊆ I l ∪ I l₀ := by
  simp [condIndepAssocSet_def]

private lemma mergeSubIndex_subIndexProj {q : ℕ} {J : Fin q → ℕ} (A B : Finset (Fin q))
    (j : (k : Fin q) → Fin (J k)) :
    (fun (k : ↥(A ∪ B)) ↦ if hk : k.1 ∈ A then subIndexProj A j ⟨k.1, hk⟩
      else subIndexProj B j ⟨k.1, (Finset.mem_union.mp k.2).resolve_left hk⟩) =
      subIndexProj (A ∪ B) j := by
  ext ⟨k, hk⟩; split_ifs <;> rfl

private noncomputable def blockOf {q m : ℕ} {I : Fin m → Finset (Fin q)}
    (hI : IsPartitionFamily I) (k : Fin q) : Fin m := Classical.choose (hI.2 k)

private lemma blockOf_eq {q m : ℕ} {I : Fin m → Finset (Fin q)} (hI : IsPartitionFamily I)
    {k : Fin q} {l : Fin m} (hk : k ∈ I l) : blockOf hI k = l := by
  by_contra hne
  exact Finset.disjoint_left.mp (hI.1 hne) (Classical.choose_spec (hI.2 k)) hk

private noncomputable def coordPartitionEquiv {q m : ℕ} {J : Fin q → ℕ}
    {I : Fin m → Finset (Fin q)} (hI : IsPartitionFamily I) :
    ((k : Fin q) → Fin (J k)) ≃ ((l : Fin m) → (k : I l) → Fin (J k)) where
  toFun j l := subIndexProj (I l) j
  invFun y k := y (blockOf hI k) ⟨k, Classical.choose_spec (hI.2 k)⟩
  left_inv _ := rfl
  right_inv y := by ext l ⟨k, hk⟩; have hl := blockOf_eq hI hk; subst hl; rfl

private lemma coordPartitionEquiv_symm_mem {q m : ℕ} {J : Fin q → ℕ}
    {I : Fin m → Finset (Fin q)} (hI : IsPartitionFamily I)
    (y : (l : Fin m) → (k : I l) → Fin (J k)) {k : Fin q} {l : Fin m} (hk : k ∈ I l) :
    (coordPartitionEquiv hI).symm y k = y l ⟨k, hk⟩ := by
  change y (blockOf hI k) ⟨k, Classical.choose_spec (hI.2 k)⟩ = y l ⟨k, hk⟩
  have hl := blockOf_eq hI hk; subst hl; rfl

private lemma subIndexProj_coordPartitionEquiv_symm {q m : ℕ} {J : Fin q → ℕ}
    {I : Fin m → Finset (Fin q)} (hI : IsPartitionFamily I)
    (y : (l : Fin m) → (k : I l) → Fin (J k)) (l : Fin m) :
    subIndexProj (I l) ((coordPartitionEquiv hI).symm y) = y l :=
  congr_fun ((coordPartitionEquiv (J := J) hI).right_inv y) l

private lemma sum_prod_univ_eq {q m : ℕ} {J : Fin q → ℕ} {I : Fin m → Finset (Fin q)}
    (hI : IsPartitionFamily I) (g : (l : Fin m) → ((k : I l) → Fin (J k)) → ℝ) :
    (∑ j : (k : Fin q) → Fin (J k), ∏ l : Fin m, g l (subIndexProj (I l) j)) =
      ∏ l : Fin m, ∑ jl : (k : I l) → Fin (J k), g l jl := by
  rw [← (coordPartitionEquiv hI).symm.sum_comp]
  simp_rw [subIndexProj_coordPartitionEquiv_symm hI]
  exact (Fintype.prod_sum g).symm

private lemma sum_prod_subIndexProj_biUnion {q m : ℕ} {J : Fin q → ℕ}
    {I : Fin m → Finset (Fin q)} (hI : IsPartitionFamily I) (A : Finset (Fin m))
    (S_q : Finset (Fin q)) (hSq : S_q = A.biUnion I) (j₀ : (k : Fin q) → Fin (J k))
    (g : (l : Fin m) → ((k : I l) → Fin (J k)) → ℝ) :
    (∑ j : (k : Fin q) → Fin (J k),
        if subIndexProj S_q j = subIndexProj S_q j₀ then
          ∏ l : Fin m, g l (subIndexProj (I l) j) else 0) =
      (∏ l ∈ A, g l (subIndexProj (I l) j₀)) *
        ∏ l ∈ Finset.univ \ A, ∑ jl : (k : I l) → Fin (J k), g l jl := by
  classical
  subst hSq
  have hiff : ∀ y : (l : Fin m) → (k : I l) → Fin (J k),
      subIndexProj (A.biUnion I) ((coordPartitionEquiv hI).symm y) =
        subIndexProj (A.biUnion I) j₀ ↔ ∀ l ∈ A, y l = subIndexProj (I l) j₀ := by
    intro y; refine ⟨fun h l hl ↦ ?_, fun hy ↦ ?_⟩
    · ext ⟨k, hk⟩
      have hpt := congr_arg Fin.val (congr_fun h ⟨k, Finset.mem_biUnion.mpr ⟨l, hl, hk⟩⟩)
      rwa [subIndexProj_apply, coordPartitionEquiv_symm_mem hI y hk, subIndexProj_apply] at hpt
    · ext ⟨k, hk⟩; obtain ⟨l, hlA, hkl⟩ := Finset.mem_biUnion.mp hk
      rw [subIndexProj_apply, coordPartitionEquiv_symm_mem hI y hkl, hy l hlA]; rfl
  rw [← (coordPartitionEquiv hI).symm.sum_comp]
  have hterm : ∀ y, (if subIndexProj (A.biUnion I) ((coordPartitionEquiv hI).symm y) =
      subIndexProj (A.biUnion I) j₀ then
      ∏ l : Fin m, g l (subIndexProj (I l) ((coordPartitionEquiv hI).symm y)) else 0) =
      ∏ l : Fin m, if l ∈ A then
        (if y l = subIndexProj (I l) j₀ then g l (y l) else 0) else g l (y l) := by
    intro y; simp_rw [subIndexProj_coordPartitionEquiv_symm hI y, hiff y]
    by_cases hy : ∀ l ∈ A, y l = subIndexProj (I l) j₀
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
      exact Finset.prod_congr rfl fun l _ ↦ by by_cases hl : l ∈ A <;> simp [hl, hy]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
      push Not at hy; obtain ⟨l, hlA, hyl⟩ := hy
      exact (Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hlA, hyl])).symm
  simp_rw [hterm]
  rw [(Fintype.prod_sum fun l (jl : (k : I l) → Fin (J k)) ↦
      if l ∈ A then (if jl = subIndexProj (I l) j₀ then g l jl else 0) else g l jl).symm,
    ← Finset.prod_sdiff (Finset.subset_univ A), mul_comm]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun l hl ↦ by simp [hl])
    (Finset.prod_congr rfl fun l hl ↦ by simp [(Finset.mem_sdiff.mp hl).2])

private lemma interactionBasis_mul_mulVec_eq_of_subset {q P : ℕ} {J : Fin q → ℕ}
    (hJ : ∀ k, 0 < J k) (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ)
    {S A : Finset (Fin q)} (hSA : S ⊆ A)
    (M : Matrix (Fin (interactionParamCount J S)) (Fin P) ℝ) (x : Fin P → ℝ)
    (j : (k : Fin q) → Fin (J k)) :
    ((interactionBasis J U S * M) *ᵥ x) (Matrix.colMajorEquiv J j) =
      ((interactionBasis J U S * M) *ᵥ x)
        (Matrix.colMajorEquiv J (extendSubIndex hJ A (subIndexProj A j))) := by
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun c _ ↦ congrArg (· * (M *ᵥ x) c) ?_
  simp only [interactionBasis_apply, colMajorKron_apply, Equiv.symm_apply_apply]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  by_cases hkA : k ∈ A
  · simp [extendSubIndex, hkA]
  · simp [interactionFactor_of_notMem J U (fun hkS ↦ hkA (hSA hkS))]

private lemma softmax_eq_poisson_norm {q : ℕ} {J : Fin q → ℕ} (η : Fin (∏ k, J k) → ℝ) :
    (vecJ J).symm (softmaxProb η) =
      fun j ↦ (vecJ J).symm (poissonMean η) j / ∑ j', (vecJ J).symm (poissonMean η) j' := by
  ext j; simp only [vecJ_symm_apply, softmaxProb_apply, poissonMean_apply]
  congr 1; exact ((Matrix.colMajorEquiv J).sum_comp fun p ↦ Real.exp (η p)).symm

private lemma factorization_marginal_eq {q m : ℕ} {J : Fin q → ℕ}
    {I : Fin m → Finset (Fin q)} (hI : IsPartitionFamily I)
    (f : (l : Fin m) → ((k : I l) → Fin (J k)) → ℝ) (hf : ∀ l jl, 0 < f l jl)
    {μ : ((k : Fin q) → Fin (J k)) → ℝ}
    (hμ : ∀ j, μ j = ∏ l : Fin m, f l (subIndexProj (I l) j)) :
    let π := fun j ↦ μ j / ∑ j', μ j'
    ∀ j, π j = ∏ l : Fin m, marginalMass (I l) π (subIndexProj (I l) j) := by
  intro π j
  have hS_pos : ∀ l, 0 < ∑ jl : (k : I l) → Fin (J k), f l jl := fun l ↦
    Finset.sum_pos (fun jl _ ↦ hf l jl) ⟨subIndexProj (I l) j, Finset.mem_univ _⟩
  have hZ : (∑ j', μ j') = ∏ l : Fin m, ∑ jl : (k : I l) → Fin (J k), f l jl := by
    simpa [hμ] using sum_prod_univ_eq hI f
  have hZ_pos : 0 < ∑ j', μ j' := hZ ▸ Finset.prod_pos fun l _ ↦ hS_pos l
  have hmarg : ∀ l₁ : Fin m, marginalMass (I l₁) π (subIndexProj (I l₁) j) =
      f l₁ (subIndexProj (I l₁) j) / ∑ jl : (k : I l₁) → Fin (J k), f l₁ jl := by
    intro l₁; rw [marginalMass_apply]; simp_rw [π, ← Finset.sum_div, Finset.sum_filter]
    have hnum := sum_prod_subIndexProj_biUnion hI {l₁} (I l₁)
      Finset.singleton_biUnion.symm j f
    rw [Finset.prod_singleton, Finset.sdiff_singleton_eq_erase] at hnum
    rw [hZ]; simp_rw [hμ]; rw [hnum, ← Finset.mul_prod_erase Finset.univ
      (fun l ↦ ∑ jl : (k : I l) → Fin (J k), f l jl) (Finset.mem_univ l₁)]
    have hprod : (∏ l ∈ Finset.univ.erase l₁, ∑ jl : (k : I l) → Fin (J k), f l jl) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l _ ↦ (hS_pos l).ne'
    field_simp [hZ_pos.ne', (hS_pos l₁).ne', hprod]
  simp_rw [hmarg, Finset.prod_div_distrib, ← hZ, ← hμ]; rfl

/-- Theorem 1(1) (`\label{thm:structure}`): if `β` is supported on `jointIndepAssocSet d I`
for a partition `I` of `Fin q`, then for every covariate `x`, the multinomial softmax PMF,
normalized Poisson PMF, and Poisson means factor across the partition blocks `I l`. -/
theorem thm_structure_joint_indep {q m d P : ℕ} {J : Fin q → ℕ}
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ)
    {I : Fin m → Finset (Fin q)} (hI : IsPartitionFamily I) (hJ : ∀ k, 0 < J k)
    (β : (S : {S // S ∈ assocSpace q d}) → Matrix (Fin (interactionParamCount J S.1)) (Fin P) ℝ)
    (hβ : ∀ S : {S // S ∈ assocSpace q d}, S.1 ∉ jointIndepAssocSet d I → β S = 0)
    (x : Fin P → ℝ) :
    let Θ := stackedBasis J U d * stackBeta β
    let πMult := (vecJ J).symm (softmaxProb (Θ *ᵥ x))
    let μPois := (vecJ J).symm (poissonMean (Θ *ᵥ x))
    let πPois := fun j ↦ μPois j / ∑ j', μPois j'
    (∀ j, πMult j = ∏ l : Fin m, marginalMass (I l) πMult (subIndexProj (I l) j)) ∧
      (∀ j, πPois j = ∏ l : Fin m, marginalMass (I l) πPois (subIndexProj (I l) j)) ∧
      (∃ f : (l : Fin m) → ((k : I l) → Fin (J k)) → ℝ,
        (∀ l jl, 0 < f l jl) ∧ ∀ j, μPois j = ∏ l : Fin m, f l (subIndexProj (I l) j)) := by
  classical
  intro Θ πMult μPois πPois
  have hπ : πMult = πPois := softmax_eq_poisson_norm (Θ *ᵥ x)
  by_cases hm : m = 0
  · subst hm
    have hβ0 : β = 0 := funext fun S ↦ hβ S (by simp)
    have hzero : Θ = 0 := by simp [Θ, hβ0]
    let f : (l : Fin 0) → ((k : I l) → Fin (J k)) → ℝ := fun l ↦ l.elim0
    have hμ : ∀ j, μPois j = ∏ l : Fin 0, f l (subIndexProj (I l) j) := fun j ↦ by
      simp [μPois, hzero]
    have hfac := factorization_marginal_eq hI f (fun l ↦ l.elim0) hμ
    exact ⟨fun j ↦ hπ ▸ hfac j, hfac, ⟨f, fun l ↦ l.elim0, hμ⟩⟩
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    let owner : {S // S ∈ assocSpace q d} → Fin m := fun S ↦
      if hS : S.1 ∈ jointIndepAssocSet d I then Classical.choose (mem_jointIndepAssocSet.mp hS).2
      else ⟨0, hm_pos⟩
    have howner : ∀ S, S.1 ∈ jointIndepAssocSet d I → S.1 ⊆ I (owner S) := fun S hS ↦ by
      dsimp [owner]; split_ifs
      exact Classical.choose_spec (mem_jointIndepAssocSet.mp hS).2
    let f : (l : Fin m) → ((k : I l) → Fin (J k)) → ℝ := fun l jl ↦ Real.exp <|
      ∑ S : {S // S ∈ assocSpace q d},
        if owner S = l ∧ S.1 ∈ jointIndepAssocSet d I then
          ((interactionBasis J U S.1 * β S) *ᵥ x)
            (Matrix.colMajorEquiv J (extendSubIndex hJ (I l) jl)) else 0
    have hf : ∀ l jl, 0 < f l jl := fun _ _ ↦ Real.exp_pos _
    have hμ : ∀ j, μPois j = ∏ l : Fin m, f l (subIndexProj (I l) j) := by
      intro j; simp only [μPois, vecJ_symm_apply, poissonMean_apply, f, ← Real.exp_sum]
      congr 1
      rw [show Θ *ᵥ x = ∑ S : {S // S ∈ assocSpace q d}, (interactionBasis J U S.1 * β S) *ᵥ x
        from by rw [show Θ = _ from stackedBasis_mul_stackBeta J U β, Matrix.sum_mulVec],
        Finset.sum_apply, Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases hS : S.1 ∈ jointIndepAssocSet d I
      · rw [Finset.sum_eq_single (owner S) (fun l _ hl ↦ by simp [hl.symm])
          (fun hl ↦ absurd (Finset.mem_univ _) hl)]
        simp only [true_and, hS, ↓reduceIte]
        exact interactionBasis_mul_mulVec_eq_of_subset hJ U (howner S hS) (β S) x j
      · simp [hβ S hS, hS]
    have hfac := factorization_marginal_eq hI f hf hμ
    exact ⟨fun j ↦ hπ ▸ hfac j, hfac, ⟨f, hf, hμ⟩⟩

private lemma factorization_cond_eq {q m : ℕ} {J : Fin q → ℕ}
    {I : Fin m → Finset (Fin q)} (hI : IsPartitionFamily I) (l₀ : Fin m)
    (f₀ : ((k : I l₀) → Fin (J k)) → ℝ) (hf₀ : ∀ jl₀, 0 < f₀ jl₀)
    (f : (l : Fin m) → ((k : I l) → Fin (J k)) → ((k : I l₀) → Fin (J k)) → ℝ)
    (hf : ∀ l jl jl₀, 0 < f l jl jl₀) {μ : ((k : Fin q) → Fin (J k)) → ℝ}
    (hμ : ∀ j, μ j = f₀ (subIndexProj (I l₀) j) *
      ∏ l ∈ Finset.univ.erase l₀, f l (subIndexProj (I l) j) (subIndexProj (I l₀) j)) :
    let π := fun j ↦ μ j / ∑ j', μ j'
    ∀ j, π j / marginalMass (I l₀) π (subIndexProj (I l₀) j) =
      ∏ l ∈ Finset.univ.erase l₀,
        condMass (I l) (I l₀) π (subIndexProj (I l) j) (subIndexProj (I l₀) j) := by
  intro π j
  let Ssum : Fin m → ℝ := fun l ↦ ∑ jl : (k : I l) → Fin (J k), f l jl (subIndexProj (I l₀) j)
  have hS_pos : ∀ l, 0 < Ssum l := fun l ↦
    Finset.sum_pos (fun jl _ ↦ hf l jl _) ⟨subIndexProj (I l) j, Finset.mem_univ _⟩
  have hZ_pos : 0 < ∑ j', μ j' := Finset.sum_pos (fun j' _ ↦ by
    rw [hμ]; exact mul_pos (hf₀ _) (Finset.prod_pos fun l _ ↦ hf l _ _)) ⟨j, Finset.mem_univ j⟩
  let g : (l : Fin m) → ((k : I l) → Fin (J k)) → ℝ := fun l jl ↦
    if h : l = l₀ then f₀ (h ▸ jl) else f l jl (subIndexProj (I l₀) j)
  have hg₀ : ∀ jl₀, g l₀ jl₀ = f₀ jl₀ := fun jl₀ ↦ by simp [g]
  have hg_ne : ∀ {l}, l ≠ l₀ → ∀ jl, g l jl = f l jl (subIndexProj (I l₀) j) :=
    fun hne jl ↦ by simp [g, hne]
  have hμ_match : ∀ j', subIndexProj (I l₀) j' = subIndexProj (I l₀) j →
      μ j' = ∏ l : Fin m, g l (subIndexProj (I l) j') := fun j' hj' ↦ by
    rw [hμ j', ← Finset.mul_prod_erase Finset.univ (fun l ↦ g l (subIndexProj (I l) j'))
      (Finset.mem_univ l₀), hg₀, hj']
    exact congr_arg _ (Finset.prod_congr rfl fun l hl ↦ by
      rw [hg_ne (Finset.mem_erase.mp hl).1])
  have hsum_eq : ∀ {S : Finset (Fin q)}, I l₀ ⊆ S →
      (∑ j', if subIndexProj S j' = subIndexProj S j then μ j' else 0) =
        ∑ j', if subIndexProj S j' = subIndexProj S j then
          ∏ l : Fin m, g l (subIndexProj (I l) j') else 0 := fun hIS ↦
    Finset.sum_congr rfl fun j' _ ↦ by
      split_ifs with h
      · exact hμ_match j' (funext fun ⟨k, hk⟩ ↦ by
          simpa only [subIndexProj_apply] using congr_fun h ⟨k, hIS hk⟩)
      · rfl
  have hmarg₀ : marginalMass (I l₀) μ (subIndexProj (I l₀) j) =
      f₀ (subIndexProj (I l₀) j) * ∏ l ∈ Finset.univ.erase l₀, Ssum l := by
    rw [marginalMass_apply, Finset.sum_filter]
    have hsum := sum_prod_subIndexProj_biUnion hI {l₀} (I l₀) Finset.singleton_biUnion.symm j g
    rw [Finset.prod_singleton, Finset.sdiff_singleton_eq_erase, hg₀] at hsum
    rw [hsum_eq Finset.Subset.rfl, hsum]
    exact congr_arg _ (Finset.prod_congr rfl fun l hl ↦
      Finset.sum_congr rfl fun jl _ ↦ hg_ne (Finset.mem_erase.mp hl).1 jl)
  have hcond : ∀ l₁ ∈ Finset.univ.erase l₀,
      condMass (I l₁) (I l₀) π (subIndexProj (I l₁) j) (subIndexProj (I l₀) j) =
        f l₁ (subIndexProj (I l₁) j) (subIndexProj (I l₀) j) / Ssum l₁ := by
    intro l₁ hl₁; have hne₁ : l₁ ≠ l₀ := (Finset.mem_erase.mp hl₁).1
    rw [condMass_apply, mergeSubIndex_subIndexProj, marginalMass_apply, marginalMass_apply]
    simp_rw [π, ← Finset.sum_div, div_div_div_cancel_right₀ hZ_pos.ne']
    rw [← marginalMass_apply (I l₀), hmarg₀, Finset.sum_filter]
    have hsum₁ := sum_prod_subIndexProj_biUnion hI {l₁, l₀} (I l₁ ∪ I l₀)
      (by rw [Finset.biUnion_insert, Finset.singleton_biUnion]) j g
    rw [Finset.prod_pair hne₁, show Finset.univ \ ({l₁, l₀} : Finset (Fin m)) =
      (Finset.univ.erase l₀).erase l₁ from by ext l; simp [and_comm, ne_comm]] at hsum₁
    have hmatch₁ :
        (∑ j', if subIndexProj (I l₁ ∪ I l₀) j' = subIndexProj (I l₁ ∪ I l₀) j then μ j' else 0) =
          f₀ (subIndexProj (I l₀) j) * f l₁ (subIndexProj (I l₁) j) (subIndexProj (I l₀) j) *
            ∏ l ∈ (Finset.univ.erase l₀).erase l₁, Ssum l := by
      rw [hsum_eq Finset.subset_union_right, hsum₁, hg₀, hg_ne hne₁, Finset.prod_congr rfl
        fun l hl ↦ Finset.sum_congr rfl fun jl _ ↦
          hg_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1 jl]; ring
    rw [hmatch₁, ← Finset.mul_prod_erase (Finset.univ.erase l₀) Ssum hl₁]
    have hprod_ne : (∏ l ∈ (Finset.univ.erase l₀).erase l₁, Ssum l) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l _ ↦ (hS_pos l).ne'
    field_simp [(hf₀ _).ne', (hS_pos l₁).ne', hprod_ne]
  have hLHS : π j / marginalMass (I l₀) π (subIndexProj (I l₀) j) =
      μ j / marginalMass (I l₀) μ (subIndexProj (I l₀) j) := by
    rw [marginalMass_apply]; simp_rw [π, ← Finset.sum_div]
    rw [div_div_div_cancel_right₀ hZ_pos.ne', marginalMass_apply]
  rw [hLHS, Finset.prod_congr rfl hcond, Finset.prod_div_distrib, hμ j, hmarg₀]
  have hden : (∏ l ∈ Finset.univ.erase l₀, Ssum l) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ ↦ (hS_pos l).ne'
  field_simp [(hf₀ _).ne', hden]

/-- Theorem 1(2) (`\label{thm:structure}`): if `β` is supported on `condIndepAssocSet d I l₀`
for a partition `I` (`2 ≤ m`), then for every `x`, the conditional distribution given block `l₀`
factors as the product of the conditional marginals over `l ≠ l₀`. -/
theorem thm_structure_cond_indep {q m d P : ℕ} {J : Fin q → ℕ}
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ)
    {I : Fin m → Finset (Fin q)} (hI : IsPartitionFamily I) (hJ : ∀ k, 0 < J k)
    (hm : 2 ≤ m) (l₀ : Fin m)
    (β : (S : {S // S ∈ assocSpace q d}) → Matrix (Fin (interactionParamCount J S.1)) (Fin P) ℝ)
    (hβ : ∀ S : {S // S ∈ assocSpace q d}, S.1 ∉ condIndepAssocSet d I l₀ → β S = 0)
    (x : Fin P → ℝ) :
    let Θ := stackedBasis J U d * stackBeta β
    let πMult := (vecJ J).symm (softmaxProb (Θ *ᵥ x))
    let μPois := (vecJ J).symm (poissonMean (Θ *ᵥ x))
    let πPois := fun j ↦ μPois j / ∑ j', μPois j'
    (∀ j, πMult j / marginalMass (I l₀) πMult (subIndexProj (I l₀) j) =
        ∏ l ∈ Finset.univ.erase l₀,
          condMass (I l) (I l₀) πMult (subIndexProj (I l) j) (subIndexProj (I l₀) j)) ∧
      (∀ j, πPois j / marginalMass (I l₀) πPois (subIndexProj (I l₀) j) =
        ∏ l ∈ Finset.univ.erase l₀,
          condMass (I l) (I l₀) πPois (subIndexProj (I l) j) (subIndexProj (I l₀) j)) ∧
      (∃ (f₀ : ((k : I l₀) → Fin (J k)) → ℝ)
          (f : (l : Fin m) → ((k : I l) → Fin (J k)) → ((k : I l₀) → Fin (J k)) → ℝ),
        (∀ jl₀, 0 < f₀ jl₀) ∧ (∀ l jl jl₀, 0 < f l jl jl₀) ∧
          ∀ j, μPois j = f₀ (subIndexProj (I l₀) j) *
            ∏ l ∈ Finset.univ.erase l₀, f l (subIndexProj (I l) j) (subIndexProj (I l₀) j)) := by
  classical
  intro Θ πMult μPois πPois
  have hπ : πMult = πPois := softmax_eq_poisson_norm (Θ *ᵥ x)
  obtain ⟨l₁, hl₁⟩ : ∃ l : Fin m, l ≠ l₀ :=
    ⟨if l₀.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, fun h ↦ by
      split_ifs at h <;> simp [Fin.ext_iff] at h <;> omega⟩
  let owner : {S // S ∈ assocSpace q d} → Fin m := fun S ↦
    if hS : S.1 ∈ condIndepAssocSet d I l₀ then Classical.choose (mem_condIndepAssocSet.mp hS).2
    else l₁
  have howner_ne : ∀ S, owner S ≠ l₀ := fun S ↦ by
    dsimp [owner]; split_ifs with hS
    · exact (Classical.choose_spec (mem_condIndepAssocSet.mp hS).2).1
    · exact hl₁
  have howner_sub : ∀ S, S.1 ∈ condIndepAssocSet d I l₀ →
      S.1 ⊆ I (owner S) ∪ I l₀ := fun S hS ↦ by
    dsimp [owner]; split_ifs
    exact (Classical.choose_spec (mem_condIndepAssocSet.mp hS).2).2
  let f₀ : ((k : I l₀) → Fin (J k)) → ℝ := fun jl₀ ↦ Real.exp <|
    ∑ S : {S // S ∈ assocSpace q d},
      if S.1 ∈ condIndepAssocSet d I l₀ ∧ S.1 ⊆ I l₀ then
        ((interactionBasis J U S.1 * β S) *ᵥ x)
          (Matrix.colMajorEquiv J (extendSubIndex hJ (I l₀) jl₀)) else 0
  let f : (l : Fin m) → ((k : I l) → Fin (J k)) → ((k : I l₀) → Fin (J k)) → ℝ :=
    fun l jl jl₀ ↦ Real.exp <|
      ∑ S : {S // S ∈ assocSpace q d},
        if owner S = l ∧ S.1 ∈ condIndepAssocSet d I l₀ ∧ ¬ S.1 ⊆ I l₀ then
          ((interactionBasis J U S.1 * β S) *ᵥ x) (Matrix.colMajorEquiv J
            (extendSubIndex hJ (I l ∪ I l₀) (fun k ↦ if hk : k.1 ∈ I l then jl ⟨k.1, hk⟩
              else jl₀ ⟨k.1, (Finset.mem_union.mp k.2).resolve_left hk⟩))) else 0
  have hf₀ : ∀ jl₀, 0 < f₀ jl₀ := fun _ ↦ Real.exp_pos _
  have hf : ∀ l jl jl₀, 0 < f l jl jl₀ := fun _ _ _ ↦ Real.exp_pos _
  have hμ : ∀ j, μPois j = f₀ (subIndexProj (I l₀) j) *
      ∏ l ∈ Finset.univ.erase l₀, f l (subIndexProj (I l) j) (subIndexProj (I l₀) j) := by
    intro j; simp only [μPois, vecJ_symm_apply, poissonMean_apply, f₀, f, ← Real.exp_sum,
      ← Real.exp_add]
    congr 1
    rw [show Θ *ᵥ x = ∑ S : {S // S ∈ assocSpace q d}, (interactionBasis J U S.1 * β S) *ᵥ x
      from by rw [show Θ = _ from stackedBasis_mul_stackBeta J U β, Matrix.sum_mulVec],
      Finset.sum_apply, Finset.sum_comm (s := Finset.univ.erase l₀), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hS : S.1 ∈ condIndepAssocSet d I l₀
    · by_cases hsub : S.1 ⊆ I l₀
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hS, hsub⟩ h,
          Finset.sum_eq_zero fun l _ ↦ by simp [hsub], add_zero]
        exact interactionBasis_mul_mulVec_eq_of_subset hJ U hsub (β S) x j
      · have hmem : owner S ∈ Finset.univ.erase l₀ :=
          Finset.mem_erase.mpr ⟨howner_ne S, Finset.mem_univ _⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hsub, zero_add,
          Finset.sum_eq_single (owner S) (fun l _ hl ↦ by simp [hl.symm]) (fun h ↦ absurd hmem h)]
        simp only [true_and, hS, hsub, not_false_eq_true, ↓reduceIte, mergeSubIndex_subIndexProj]
        exact interactionBasis_mul_mulVec_eq_of_subset hJ U (howner_sub S hS) (β S) x j
    · simp [hβ S hS, hS]
  have hfac := factorization_cond_eq hI l₀ f₀ hf₀ f hf hμ
  exact ⟨fun j ↦ hπ ▸ hfac j, hfac, ⟨f₀, f, hf₀, hf, hμ⟩⟩

end MarginalAndConditional

/-! ### 2. Four-response specialization (Example 2) -/

section ExampleTwo

private lemma isPartition_mutual4 :
    IsPartitionFamily (![({0} : Finset (Fin 4)), {1}, {2}, {3}] : Fin 4 → Finset (Fin 4)) :=
  ⟨fun l₁ l₂ _ ↦ by fin_cases l₁ <;> fin_cases l₂ <;> simp_all, fun k ↦ by
    fin_cases k <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩;
      exact ⟨2, by simp⟩; exact ⟨3, by simp⟩]⟩

private lemma isPartition_joint4 :
    IsPartitionFamily (![({0} : Finset (Fin 4)), {1, 2, 3}] : Fin 2 → Finset (Fin 4)) :=
  ⟨fun l₁ l₂ _ ↦ by fin_cases l₁ <;> fin_cases l₂ <;> simp_all, fun k ↦ by
    fin_cases k <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩;
      exact ⟨1, by simp⟩; exact ⟨1, by simp⟩]⟩

private lemma isPartition_cond4 :
    IsPartitionFamily (![({0} : Finset (Fin 4)), {1, 2}, {3}] : Fin 3 → Finset (Fin 4)) :=
  ⟨fun l₁ l₂ _ ↦ by fin_cases l₁ <;> fin_cases l₂ <;> simp_all, fun k ↦ by
    fin_cases k <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩;
      exact ⟨1, by simp⟩; exact ⟨2, by simp⟩]⟩

/-- Example 2(1) (`\label{example:3scheme}`): for `q = 4`, coefficients supported on
`{∅, {0}, {1}, {2}, {3}}` yield mutual independence of all four responses. -/
theorem example2_mutual_indep {d P : ℕ} {J : Fin 4 → ℕ}
    (U : (k : Fin 4) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) (hJ : ∀ k, 0 < J k)
    (β : (S : {S // S ∈ assocSpace 4 d}) → Matrix (Fin (interactionParamCount J S.1)) (Fin P) ℝ)
    (hβ : ∀ S : {S // S ∈ assocSpace 4 d},
      S.1 ∉ ({∅, {0}, {1}, {2}, {3}} : Finset (Finset (Fin 4))) → β S = 0)
    (x : Fin P → ℝ) :
    let Θ := stackedBasis J U d * stackBeta β
    let πMult := (vecJ J).symm (softmaxProb (Θ *ᵥ x))
    let μPois := (vecJ J).symm (poissonMean (Θ *ᵥ x))
    let πPois := fun j ↦ μPois j / ∑ j', μPois j'
    (∀ j, πMult j = marginalMass {0} πMult (subIndexProj {0} j) *
        marginalMass {1} πMult (subIndexProj {1} j) *
        marginalMass {2} πMult (subIndexProj {2} j) *
        marginalMass {3} πMult (subIndexProj {3} j)) ∧
      (∀ j, πPois j = marginalMass {0} πPois (subIndexProj {0} j) *
        marginalMass {1} πPois (subIndexProj {1} j) *
        marginalMass {2} πPois (subIndexProj {2} j) *
        marginalMass {3} πPois (subIndexProj {3} j)) := by
  intro Θ πMult μPois πPois
  let I : Fin 4 → Finset (Fin 4) := ![{0}, {1}, {2}, {3}]
  have hβ' : ∀ S : {S // S ∈ assocSpace 4 d}, S.1 ∉ jointIndepAssocSet d I → β S = 0 := by
    intro S hS; apply hβ S; intro hmem; apply hS; rw [mem_jointIndepAssocSet]; refine ⟨S.2, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h <;> rw [h]
    · exact ⟨0, Finset.empty_subset _⟩
    all_goals first
      | exact ⟨0, Finset.Subset.rfl⟩ | exact ⟨1, Finset.Subset.rfl⟩
      | exact ⟨2, Finset.Subset.rfl⟩ | exact ⟨3, Finset.Subset.rfl⟩
  have hthm := thm_structure_joint_indep U isPartition_mutual4 hJ β hβ' x
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · have h := hthm.1 j
    let g : Fin 4 → ℝ := fun l ↦ marginalMass (I l) πMult (subIndexProj (I l) j)
    change πMult j = ∏ l : Fin 4, g l at h; rw [Fin.prod_univ_four] at h
    dsimp [g, I] at h; simpa only [mul_assoc] using h
  · have h := hthm.2.1 j
    let g : Fin 4 → ℝ := fun l ↦ marginalMass (I l) πPois (subIndexProj (I l) j)
    change πPois j = ∏ l : Fin 4, g l at h; rw [Fin.prod_univ_four] at h
    dsimp [g, I] at h; simpa only [mul_assoc] using h

/-- Example 2(2) (`\label{example:3scheme}`): for `q = 4`, coefficients supported on
`{∅, {0}, {1}, {2}, {3}, {1, 2}, {1, 3}, {2, 3}, {1, 2, 3}}` yield joint independence of `Z₀`
from `(Z₁, Z₂, Z₃)`. -/
theorem example2_joint_indep {d P : ℕ} {J : Fin 4 → ℕ}
    (U : (k : Fin 4) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) (hJ : ∀ k, 0 < J k)
    (β : (S : {S // S ∈ assocSpace 4 d}) → Matrix (Fin (interactionParamCount J S.1)) (Fin P) ℝ)
    (hβ : ∀ S : {S // S ∈ assocSpace 4 d},
      S.1 ∉ ({∅, {0}, {1}, {2}, {3}, {1, 2}, {1, 3}, {2, 3}, {1, 2, 3}} :
        Finset (Finset (Fin 4))) → β S = 0)
    (x : Fin P → ℝ) :
    let Θ := stackedBasis J U d * stackBeta β
    let πMult := (vecJ J).symm (softmaxProb (Θ *ᵥ x))
    let μPois := (vecJ J).symm (poissonMean (Θ *ᵥ x))
    let πPois := fun j ↦ μPois j / ∑ j', μPois j'
    (∀ j, πMult j = marginalMass {0} πMult (subIndexProj {0} j) *
        marginalMass {1, 2, 3} πMult (subIndexProj {1, 2, 3} j)) ∧
      (∀ j, πPois j = marginalMass {0} πPois (subIndexProj {0} j) *
        marginalMass {1, 2, 3} πPois (subIndexProj {1, 2, 3} j)) := by
  let I : Fin 2 → Finset (Fin 4) := ![{0}, {1, 2, 3}]
  have hβ' : ∀ S : {S // S ∈ assocSpace 4 d}, S.1 ∉ jointIndepAssocSet d I → β S = 0 := by
    intro S hS; apply hβ S; intro hmem; apply hS; rw [mem_jointIndepAssocSet]; refine ⟨S.2, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h <;> rw [h]
    · exact ⟨0, Finset.empty_subset _⟩
    · exact ⟨0, Finset.Subset.rfl⟩
    all_goals exact ⟨1, by dsimp [I]; decide⟩
  have hthm := thm_structure_joint_indep U isPartition_joint4 hJ β hβ' x
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · have h := hthm.1 j; rw [Fin.prod_univ_two] at h; exact h
  · have h := hthm.2.1 j; rw [Fin.prod_univ_two] at h; exact h

/-- Example 2(3) (`\label{example:3scheme}`): for `q = 4`, coefficients supported on
`{∅, {0}, {1}, {2}, {3}, {1, 2}, {1, 3}, {2, 3}, {1, 2, 3}, {0, 3}}` yield conditional
independence of `Z₀` and `(Z₁, Z₂)` given `Z₃`. -/
theorem example2_cond_indep {d P : ℕ} {J : Fin 4 → ℕ}
    (U : (k : Fin 4) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) (hJ : ∀ k, 0 < J k)
    (β : (S : {S // S ∈ assocSpace 4 d}) → Matrix (Fin (interactionParamCount J S.1)) (Fin P) ℝ)
    (hβ : ∀ S : {S // S ∈ assocSpace 4 d},
      S.1 ∉ ({∅, {0}, {1}, {2}, {3}, {1, 2}, {1, 3}, {2, 3}, {1, 2, 3}, {0, 3}} :
        Finset (Finset (Fin 4))) → β S = 0)
    (x : Fin P → ℝ) :
    let Θ := stackedBasis J U d * stackBeta β
    let πMult := (vecJ J).symm (softmaxProb (Θ *ᵥ x))
    let μPois := (vecJ J).symm (poissonMean (Θ *ᵥ x))
    let πPois := fun j ↦ μPois j / ∑ j', μPois j'
    (∀ j, πMult j / marginalMass {3} πMult (subIndexProj {3} j) =
        condMass {0} {3} πMult (subIndexProj {0} j) (subIndexProj {3} j) *
        condMass {1, 2} {3} πMult (subIndexProj {1, 2} j) (subIndexProj {3} j)) ∧
      (∀ j, πPois j / marginalMass {3} πPois (subIndexProj {3} j) =
        condMass {0} {3} πPois (subIndexProj {0} j) (subIndexProj {3} j) *
        condMass {1, 2} {3} πPois (subIndexProj {1, 2} j) (subIndexProj {3} j)) := by
  let I : Fin 3 → Finset (Fin 4) := ![{0}, {1, 2}, {3}]
  have hβ' : ∀ S : {S // S ∈ assocSpace 4 d}, S.1 ∉ condIndepAssocSet d I 2 → β S = 0 := by
    intro S hS; apply hβ S; intro hmem; apply hS; rw [mem_condIndepAssocSet]; refine ⟨S.2, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h <;> rw [h]
    · exact ⟨0, by decide, Finset.empty_subset _⟩
    all_goals first
      | exact ⟨1, by decide, by dsimp [I]; decide⟩
      | exact ⟨0, by decide, by dsimp [I]; decide⟩
  have hthm := thm_structure_cond_indep U isPartition_cond4 hJ (by decide) 2 β hβ' x
  have herase : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · have h := hthm.1 j; rw [herase, Finset.prod_pair (by decide)] at h; exact h
  · have h := hthm.2.1 j; rw [herase, Finset.prod_pair (by decide)] at h; exact h

end ExampleTwo

/-! ### 3. Section 3 penalties, reparameterization, convexity, and hierarchical support -/

section PenaltiesAndHierarchy

/-- Orthonormality of `stackedBasis J U d` identifies `B = (stackedBasis J U d)ᵀ * Θ` whenever
`stackedBasis J U d * B = Θ`. -/
theorem stackedBasis_mul_stackBeta_eq_iff {q d P : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ} (hU : ∀ k, IsContrastBasis (U k))
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin P) ℝ)
    (Θ : Matrix (Fin (∏ k, J k)) (Fin P) ℝ) :
    stackedBasis J U d * B = Θ ↔ Θ ∈ modelSubspace J U d ∧ B = (stackedBasis J U d)ᵀ * Θ := by
  have hU_orth := Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_stackedBasis hU d)
  constructor
  · intro h; refine ⟨mem_modelSubspace.mpr ⟨B, h⟩, ?_⟩
    rw [← h, ← Matrix.mul_assoc, hU_orth, Matrix.one_mul]
  · rintro ⟨hΘ, rfl⟩; obtain ⟨B₀, rfl⟩ := mem_modelSubspace.mp hΘ
    rw [← Matrix.mul_assoc (stackedBasis J U d)ᵀ, hU_orth, Matrix.one_mul]

/-- Characterization of `stackedBasis J U d * stackBeta β = Θ` in terms of `modelSubspace` and
`betaSlice`. -/
theorem stackedBasis_mul_stackBeta_iff {q d P : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ} (hU : ∀ k, IsContrastBasis (U k))
    (β : (S : {S // S ∈ assocSpace q d}) →
      Matrix (Fin (interactionParamCount J S.1)) (Fin P) ℝ)
    (Θ : Matrix (Fin (∏ k, J k)) (Fin P) ℝ) :
    stackedBasis J U d * stackBeta β = Θ ↔
      Θ ∈ modelSubspace J U d ∧ β = betaSlice ((stackedBasis J U d)ᵀ * Θ) := by
  rw [stackedBasis_mul_stackBeta_eq_iff hU]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ by rw [← h, betaSlice_stackBeta], fun h ↦ by rw [h, stackBeta_betaSlice]⟩

/-- Equivalence between the constrained group lasso infimum (`\label{equ:Phi_def}`) and
`reparamGroupLassoPenalty` when `Θ ∈ modelSubspace J U d`. -/
theorem reparamGroupLassoPenalty_eq_sInf {q d t : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ} (hU : ∀ k, IsContrastBasis (U k))
    (pBlk : Fin t → ℕ) (w : Finset (Fin q) → Fin t → ℝ)
    {Θ : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ} (hΘ : Θ ∈ modelSubspace J U d) :
    sInf (groupLassoPenalty J pBlk w '' {β | stackedBasis J U d * stackBeta β = Θ}) =
      reparamGroupLassoPenalty J U d pBlk w Θ := by
  have hset : {β | stackedBasis J U d * stackBeta β = Θ} =
      {betaSlice ((stackedBasis J U d)ᵀ * Θ)} := by
    ext β; simp [stackedBasis_mul_stackBeta_iff hU, hΘ]
  rw [hset, Set.image_singleton, csInf_singleton, reparamGroupLassoPenalty_apply]

/-- Matrix-level infimum formulation of `reparamGroupLassoPenalty_eq_sInf`. -/
theorem reparamGroupLassoPenalty_eq_sInf_matrix {q d t : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ} (hU : ∀ k, IsContrastBasis (U k))
    (pBlk : Fin t → ℕ) (w : Finset (Fin q) → Fin t → ℝ)
    {Θ : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ} (hΘ : Θ ∈ modelSubspace J U d) :
    sInf ((fun B ↦ groupLassoPenalty J pBlk w (betaSlice B)) ''
        {B | stackedBasis J U d * B = Θ}) =
      reparamGroupLassoPenalty J U d pBlk w Θ := by
  have hset : {B | stackedBasis J U d * B = Θ} = {(stackedBasis J U d)ᵀ * Θ} := by
    ext B; simp [stackedBasis_mul_stackBeta_eq_iff hU, hΘ]
  rw [hset, Set.image_singleton, csInf_singleton, reparamGroupLassoPenalty_apply]

/-- Nonnegativity of `groupLassoPenalty` under nonnegative weights. -/
theorem groupLassoPenalty_nonneg {q d t : ℕ} {J : Fin q → ℕ} {pBlk : Fin t → ℕ}
    {w : Finset (Fin q) → Fin t → ℝ} (hw : ∀ S j, 0 ≤ w S j)
    (β : (S : {S // S ∈ assocSpace q d}) →
      Matrix (Fin (interactionParamCount J S.1)) (Fin (∑ j, pBlk j)) ℝ) :
    0 ≤ groupLassoPenalty J pBlk w β :=
  groupLassoPenalty_apply (d := d) J pBlk w β ▸
    Finset.sum_nonneg fun S _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw S.1 j) (norm_nonneg _)

/-- Nonnegativity of `overlapGroupLassoPenalty` under nonnegative weights. -/
theorem overlapGroupLassoPenalty_nonneg {q d t : ℕ} {J : Fin q → ℕ} {pBlk : Fin t → ℕ}
    {w : Finset (Fin q) → Fin t → ℝ} (hw : ∀ S j, 0 ≤ w S j)
    (β : (S : {S // S ∈ assocSpace q d}) →
      Matrix (Fin (interactionParamCount J S.1)) (Fin (∑ j, pBlk j)) ℝ) :
    0 ≤ overlapGroupLassoPenalty J pBlk w β :=
  overlapGroupLassoPenalty_apply (d := d) J pBlk w β ▸ Finset.sum_nonneg fun S _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw S.1 j) (Real.sqrt_nonneg _)

/-- Nonnegativity of `reparamGroupLassoPenalty` under nonnegative weights. -/
theorem reparamGroupLassoPenalty_nonneg {q d t : ℕ} {J : Fin q → ℕ}
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) {pBlk : Fin t → ℕ}
    {w : Finset (Fin q) → Fin t → ℝ} (hw : ∀ S j, 0 ≤ w S j)
    (Θ : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ) :
    0 ≤ reparamGroupLassoPenalty J U d pBlk w Θ :=
  reparamGroupLassoPenalty_apply J U d pBlk w Θ ▸ groupLassoPenalty_nonneg hw _

/-- Nonnegativity of `reparamOverlapPenalty` under nonnegative weights. -/
theorem reparamOverlapPenalty_nonneg {q d t : ℕ} {J : Fin q → ℕ}
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) {pBlk : Fin t → ℕ}
    {w : Finset (Fin q) → Fin t → ℝ} (hw : ∀ S j, 0 ≤ w S j)
    (Θ : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ) :
    0 ≤ reparamOverlapPenalty J U d pBlk w Θ :=
  reparamOverlapPenalty_apply J U d pBlk w Θ ▸ overlapGroupLassoPenalty_nonneg hw _

private lemma convexOn_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set E)))
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x from
      funext fun x ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def colBlockLM {q d t : ℕ} (J : Fin q → ℕ) (pBlk : Fin t → ℕ)
    (S : {S // S ∈ assocSpace q d}) (j : Fin t) :
    ((S : {S // S ∈ assocSpace q d}) →
      Matrix (Fin (interactionParamCount J S.1)) (Fin (∑ j, pBlk j)) ℝ) →ₗ[ℝ]
      Matrix (Fin (interactionParamCount J S.1)) (Fin (pBlk j)) ℝ where
  toFun β := colBlock pBlk (β S) j
  map_add' _ _ := by ext r c; simp
  map_smul' _ _ := by ext r c'; simp

private noncomputable def overlapVecLM {q d t : ℕ} (J : Fin q → ℕ) (pBlk : Fin t → ℕ)
    (S : {S // S ∈ assocSpace q d}) (j : Fin t) :
    ((S : {S // S ∈ assocSpace q d}) →
      Matrix (Fin (interactionParamCount J S.1)) (Fin (∑ j, pBlk j)) ℝ) →ₗ[ℝ]
      EuclideanSpace ℝ (Σ S' : {S' // S' ∈ assocSpace q d},
        Fin (interactionParamCount J S'.1) × Fin (pBlk j)) where
  toFun β := WithLp.toLp 2 fun x ↦
    if S.1 ⊆ x.1.1 then colBlock pBlk (β x.1) j x.2.1 x.2.2 else 0
  map_add' β₁ β₂ := by
    ext ⟨S', r, c⟩
    change (if S.1 ⊆ S'.1 then colBlock pBlk (β₁ S' + β₂ S') j r c else 0) =
      (if S.1 ⊆ S'.1 then colBlock pBlk (β₁ S') j r c else 0) +
      (if S.1 ⊆ S'.1 then colBlock pBlk (β₂ S') j r c else 0)
    split_ifs <;> simp
  map_smul' a β := by
    ext ⟨S', r, c⟩
    change (if S.1 ⊆ S'.1 then colBlock pBlk (a • β S') j r c else 0) =
      a * (if S.1 ⊆ S'.1 then colBlock pBlk (β S') j r c else 0)
    split_ifs <;> simp

private lemma norm_overlapVecLM {q d t : ℕ} (J : Fin q → ℕ) (pBlk : Fin t → ℕ)
    (S : {S // S ∈ assocSpace q d}) (j : Fin t)
    (β : (S : {S // S ∈ assocSpace q d}) →
      Matrix (Fin (interactionParamCount J S.1)) (Fin (∑ j, pBlk j)) ℝ) :
    ‖overlapVecLM J pBlk S j β‖ = Real.sqrt (∑ S' : {S' // S' ∈ assocSpace q d},
      if S.1 ⊆ S'.1 then ‖colBlock pBlk (β S') j‖ ^ 2 else 0) := by
  rw [EuclideanSpace.norm_eq]; congr 1; rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun S' _ ↦ ?_
  by_cases hSS' : S.1 ⊆ S'.1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hSS' h, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    change ‖if S.1 ⊆ S'.1 then colBlock pBlk (β S') j r c else 0‖ ^ 2 = _
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hSS' h, Real.norm_eq_abs, sq_abs, sq]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hSS']
    exact Finset.sum_eq_zero fun rc _ ↦ by
      change ‖if S.1 ⊆ S'.1 then colBlock pBlk (β S') j rc.1 rc.2 else 0‖ ^ 2 = 0
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hSS', norm_zero, sq, mul_zero]

private noncomputable def reparamSliceLM {q d t : ℕ} (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) (pBlk : Fin t → ℕ) :
    Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ →ₗ[ℝ]
      ((S : {S // S ∈ assocSpace q d}) →
        Matrix (Fin (interactionParamCount J S.1)) (Fin (∑ j, pBlk j)) ℝ) where
  toFun Θ := betaSlice ((stackedBasis J U d)ᵀ * Θ)
  map_add' _ _ := funext fun _ ↦ by rw [Matrix.mul_add, betaSlice_add]; rfl
  map_smul' _ _ := funext fun _ ↦ by rw [Matrix.mul_smul, betaSlice_smul]; rfl

/-- Convexity of `groupLassoPenalty` on the full parameter space when weights are nonnegative. -/
theorem convexOn_groupLassoPenalty {q d t : ℕ} {J : Fin q → ℕ} {pBlk : Fin t → ℕ}
    {w : Finset (Fin q) → Fin t → ℝ} (hw : ∀ S j, 0 ≤ w S j) :
    ConvexOn ℝ Set.univ (groupLassoPenalty (d := d) J pBlk w) := by
  have hfn : groupLassoPenalty (d := d) J pBlk w = fun β ↦
      ∑ S : {S // S ∈ assocSpace q d}, ∑ j : Fin t, w S.1 j * ‖colBlockLM J pBlk S j β‖ := by
    ext β; rw [groupLassoPenalty_apply]; rfl
  rw [hfn]; refine convexOn_sum _ _ fun S _ ↦ convexOn_sum _ _ fun j _ ↦ ?_
  exact ((convexOn_norm convex_univ).comp_linearMap (colBlockLM J pBlk S j)).smul (hw S.1 j)

/-- Convexity of `reparamGroupLassoPenalty` when weights are nonnegative. -/
theorem convexOn_reparamGroupLassoPenalty {q d t : ℕ} {J : Fin q → ℕ}
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) {pBlk : Fin t → ℕ}
    {w : Finset (Fin q) → Fin t → ℝ} (hw : ∀ S j, 0 ≤ w S j) :
    ConvexOn ℝ Set.univ (reparamGroupLassoPenalty J U d pBlk w) :=
  reparamGroupLassoPenalty_def J U d pBlk w ▸
    (convexOn_groupLassoPenalty hw).comp_linearMap (reparamSliceLM J U pBlk)

/-- Convexity of `overlapGroupLassoPenalty` on the full parameter space when weights are
nonnegative. -/
theorem convexOn_overlapGroupLassoPenalty {q d t : ℕ} {J : Fin q → ℕ} {pBlk : Fin t → ℕ}
    {w : Finset (Fin q) → Fin t → ℝ} (hw : ∀ S j, 0 ≤ w S j) :
    ConvexOn ℝ Set.univ (overlapGroupLassoPenalty (d := d) J pBlk w) := by
  have hfn : overlapGroupLassoPenalty (d := d) J pBlk w = fun β ↦
      ∑ S : {S // S ∈ assocSpace q d}, ∑ j : Fin t, w S.1 j * ‖overlapVecLM J pBlk S j β‖ := by
    ext β; simp [overlapGroupLassoPenalty_apply, norm_overlapVecLM]
  rw [hfn]; refine convexOn_sum _ _ fun S _ ↦ convexOn_sum _ _ fun j _ ↦ ?_
  exact ((convexOn_norm convex_univ).comp_linearMap (overlapVecLM J pBlk S j)).smul (hw S.1 j)

/-- Convexity of `reparamOverlapPenalty` when weights are nonnegative. -/
theorem convexOn_reparamOverlapPenalty {q d t : ℕ} {J : Fin q → ℕ}
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) {pBlk : Fin t → ℕ}
    {w : Finset (Fin q) → Fin t → ℝ} (hw : ∀ S j, 0 ≤ w S j) :
    ConvexOn ℝ Set.univ (reparamOverlapPenalty J U d pBlk w) :=
  reparamOverlapPenalty_def J U d pBlk w ▸
    (convexOn_overlapGroupLassoPenalty hw).comp_linearMap (reparamSliceLM J U pBlk)

/-- Downward-closed active support induced by `β` across all predictor columns. -/
noncomputable def activeOverlapSupport {q d : ℕ} {J : Fin q → ℕ} {col : Type*}
    (β : (S : {S // S ∈ assocSpace q d}) →
      Matrix (Fin (interactionParamCount J S.1)) col ℝ) : Finset (Finset (Fin q)) :=
  @Finset.filter _ (fun S ↦ ∃ S' : {S' // S' ∈ assocSpace q d}, S ⊆ S'.1 ∧ β S' ≠ 0)
    (Classical.decPred _) (assocSpace q d)
theorem activeOverlapSupport_def {q d : ℕ} {J : Fin q → ℕ} {col : Type*}
    (β : (S : {S // S ∈ assocSpace q d}) →
      Matrix (Fin (interactionParamCount J S.1)) col ℝ) : activeOverlapSupport β =
    @Finset.filter _ (fun S ↦ ∃ S' : {S' // S' ∈ assocSpace q d}, S ⊆ S'.1 ∧ β S' ≠ 0)
      (Classical.decPred _) (assocSpace q d) := by
  rfl
@[simp, grind =] theorem mem_activeOverlapSupport {q d : ℕ} {J : Fin q → ℕ} {col : Type*}
    {β : (S : {S // S ∈ assocSpace q d}) →
      Matrix (Fin (interactionParamCount J S.1)) col ℝ} {S : Finset (Fin q)} :
    S ∈ activeOverlapSupport β ↔
      S ∈ assocSpace q d ∧ ∃ S' : {S' // S' ∈ assocSpace q d}, S ⊆ S'.1 ∧ β S' ≠ 0 := by
  rw [activeOverlapSupport_def, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- Downward-closed active support induced by `β` on predictor block `j`. -/
noncomputable def activeBlockOverlapSupport {q d t : ℕ} {J : Fin q → ℕ} (pBlk : Fin t → ℕ)
    (β : (S : {S // S ∈ assocSpace q d}) →
      Matrix (Fin (interactionParamCount J S.1)) (Fin (∑ j, pBlk j)) ℝ) (j : Fin t) :
    Finset (Finset (Fin q)) :=
  @Finset.filter _
    (fun S ↦ ∃ S' : {S' // S' ∈ assocSpace q d}, S ⊆ S'.1 ∧ colBlock pBlk (β S') j ≠ 0)
    (Classical.decPred _) (assocSpace q d)
theorem activeBlockOverlapSupport_def {q d t : ℕ} {J : Fin q → ℕ} (pBlk : Fin t → ℕ)
    (β : (S : {S // S ∈ assocSpace q d}) →
      Matrix (Fin (interactionParamCount J S.1)) (Fin (∑ j, pBlk j)) ℝ) (j : Fin t) :
    activeBlockOverlapSupport pBlk β j = @Finset.filter _
      (fun S ↦ ∃ S' : {S' // S' ∈ assocSpace q d}, S ⊆ S'.1 ∧ colBlock pBlk (β S') j ≠ 0)
      (Classical.decPred _) (assocSpace q d) := by rfl
@[simp, grind =] theorem mem_activeBlockOverlapSupport {q d t : ℕ} {J : Fin q → ℕ}
    {pBlk : Fin t → ℕ} {β : (S : {S // S ∈ assocSpace q d}) →
      Matrix (Fin (interactionParamCount J S.1)) (Fin (∑ j, pBlk j)) ℝ}
    {j : Fin t} {S : Finset (Fin q)} :
    S ∈ activeBlockOverlapSupport pBlk β j ↔ S ∈ assocSpace q d ∧
      ∃ S' : {S' // S' ∈ assocSpace q d}, S ⊆ S'.1 ∧ colBlock pBlk (β S') j ≠ 0 := by
  rw [activeBlockOverlapSupport_def, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- Each overlapping group lasso norm term vanishes iff all superset coefficient blocks
`β_{S', j}` with `S ⊆ S'` vanish. -/
theorem overlapTerm_eq_zero_iff {q d t : ℕ} {J : Fin q → ℕ} {pBlk : Fin t → ℕ}
    (β : (S : {S // S ∈ assocSpace q d}) →
      Matrix (Fin (interactionParamCount J S.1)) (Fin (∑ j, pBlk j)) ℝ)
    (S : {S // S ∈ assocSpace q d}) (j : Fin t) :
    Real.sqrt (∑ S' : {S' // S' ∈ assocSpace q d},
        if S.1 ⊆ S'.1 then ‖colBlock pBlk (β S') j‖ ^ 2 else 0) = 0 ↔
      ∀ S' : {S' // S' ∈ assocSpace q d}, S.1 ⊆ S'.1 → colBlock pBlk (β S') j = 0 := by
  have hnn : ∀ S' : {S' // S' ∈ assocSpace q d},
      0 ≤ if S.1 ⊆ S'.1 then ‖colBlock pBlk (β S') j‖ ^ 2 else 0 := fun S' ↦ by
    split_ifs <;> positivity
  rw [Real.sqrt_eq_zero (Finset.sum_nonneg fun S' _ ↦ hnn S'),
    Finset.sum_eq_zero_iff_of_nonneg fun S' _ ↦ hnn S']
  refine ⟨fun h S' hSS' ↦ ?_, fun h S' _ ↦ ?_⟩
  · have hsq := h S' (Finset.mem_univ S')
    rwa [ite_eq_left_iff.mpr fun h' ↦ absurd hSS' h', sq_eq_zero_iff, norm_eq_zero] at hsq
  · split_ifs with hSS'
    · rw [h S' hSS', norm_zero, sq, mul_zero]
    · rfl

/-- Hierarchical support enforcement for the overlapping group lasso: `activeOverlapSupport β` and
each `activeBlockOverlapSupport pBlk β j` are valid hierarchical association spaces
(`IsHierarchicalSpace d`), and any nonzero term in `S'` keeps every ancestor subset `S ⊆ S'`
nonzero in the penalty and in the active support. -/
theorem hierarchical_support_of_overlapGroupLassoPenalty {q d t : ℕ} {J : Fin q → ℕ}
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) (pBlk : Fin t → ℕ)
    (β : (S : {S // S ∈ assocSpace q d}) →
      Matrix (Fin (interactionParamCount J S.1)) (Fin (∑ j, pBlk j)) ℝ) :
    IsHierarchicalSpace d (activeOverlapSupport β) ∧
      (∀ j : Fin t, IsHierarchicalSpace d (activeBlockOverlapSupport pBlk β j)) ∧
      (∀ (S : {S // S ∈ assocSpace q d}) (j : Fin t),
        S.1 ∈ activeBlockOverlapSupport pBlk β j ↔
          Real.sqrt (∑ S' : {S' // S' ∈ assocSpace q d},
            if S.1 ⊆ S'.1 then ‖colBlock pBlk (β S') j‖ ^ 2 else 0) ≠ 0) ∧
      LinearMap.range (stackedBasis J U d * stackBeta β).mulVecLin ≤
        ⨆ S ∈ activeOverlapSupport β, LinearMap.range (interactionBasis J U S).mulVecLin := by
  refine ⟨isHierarchicalSpace_iff.mpr ⟨fun _ hS ↦ (mem_activeOverlapSupport.mp hS).1,
        fun S hS S₀ hS₀ ↦ ?_⟩,
      fun j ↦ isHierarchicalSpace_iff.mpr ⟨fun _ hS ↦ (mem_activeBlockOverlapSupport.mp hS).1,
        fun S hS S₀ hS₀ ↦ ?_⟩,
      fun S j ↦ ?_, ?_⟩
  · obtain ⟨hSm, S', hSS', hne⟩ := mem_activeOverlapSupport.mp hS
    exact mem_activeOverlapSupport.mpr
      ⟨mem_assocSpace.mpr ((Finset.card_le_card hS₀).trans (mem_assocSpace.mp hSm)),
        S', hS₀.trans hSS', hne⟩
  · obtain ⟨hSm, S', hSS', hne⟩ := mem_activeBlockOverlapSupport.mp hS
    exact mem_activeBlockOverlapSupport.mpr
      ⟨mem_assocSpace.mpr ((Finset.card_le_card hS₀).trans (mem_assocSpace.mp hSm)),
        S', hS₀.trans hSS', hne⟩
  · rw [ne_eq, overlapTerm_eq_zero_iff, mem_activeBlockOverlapSupport]
    push Not; exact ⟨fun h ↦ h.2, fun h ↦ ⟨S.2, h⟩⟩
  · rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, stackedBasis_mul_stackBeta, Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun S _ ↦ ?_
    by_cases h0 : β S = 0
    · simp [h0]
    · refine Submodule.mem_iSup_of_mem S.1 (Submodule.mem_iSup_of_mem
        (mem_activeOverlapSupport.mpr ⟨S.2, S, Finset.Subset.rfl, h0⟩) ?_)
      rw [← Matrix.mulVec_mulVec]; exact ⟨β S *ᵥ x, rfl⟩

end PenaltiesAndHierarchy

/-! ### 4. Contrast-basis invariance and corner-point non-invariance -/

section InvarianceAndCornerNonInvariance

/-- For any contrast basis `U`, `U * Uᵀ` equals the zero-sum projection
`identifiabilityProj m`. -/
theorem IsContrastBasis.mul_transpose {m r : ℕ} {U : Matrix (Fin m) (Fin r) ℝ}
    (hU : IsContrastBasis U) : U * Uᵀ = identifiabilityProj m := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr hU.pos
  let W : Matrix (Fin m) (Option (Fin r)) ℝ := Matrix.of fun i ↦ fun
    | none => (Real.sqrt (m : ℝ))⁻¹ | some j => U i j
  have hcard : Fintype.card (Fin m) = Fintype.card (Option (Fin r)) := by
    rw [Fintype.card_fin, Fintype.card_option, Fintype.card_fin, (isContrastBasis_iff.mp hU).2.2]
  have hWtW : Wᵀ * W = 1 := by
    ext o₁ o₂; rw [Matrix.mul_apply, Matrix.one_apply]
    rcases o₁ with _ | j₁ <;> rcases o₂ with _ | j₂
    · simp [W, ← mul_inv, Real.mul_self_sqrt hm.le, hm.ne']
    · simp [W, ← Finset.mul_sum, (isContrastBasis_iff.mp hU).2.1 j₂]
    · simp [W, ← Finset.sum_mul, (isContrastBasis_iff.mp hU).2.1 j₁]
    · simpa [W, Matrix.mul_apply, Matrix.one_apply] using congr_arg
        (fun M : Matrix (Fin r) (Fin r) ℝ ↦ M j₁ j₂)
        (Matrix.isOrthonormalCols_iff.mp (isContrastBasis_iff.mp hU).1)
  have hWWt := (Matrix.mul_eq_one_comm_of_card_eq _ _ ℝ hcard.symm).mp hWtW
  ext i₁ i₂
  have hij := congr_arg (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M i₁ i₂) hWWt
  rw [Matrix.mul_apply, Fintype.sum_option, Matrix.one_apply] at hij
  simp only [W, Matrix.transpose_apply, Matrix.of_apply, ← mul_inv,
    Real.mul_self_sqrt hm.le] at hij
  rw [Matrix.mul_apply, identifiabilityProj_apply]; simp only [Matrix.transpose_apply]; linarith

/-- Any two contrast bases `U₁, U₂ : Matrix (Fin m) (Fin (m - 1)) ℝ` are related by the orthogonal
change-of-basis matrix `Q := U₁ᵀ * U₂`. -/
theorem contrastBasis_exists_orthogonal_change {m : ℕ}
    {U₁ U₂ : Matrix (Fin m) (Fin (m - 1)) ℝ}
    (hU₁ : IsContrastBasis U₁) (hU₂ : IsContrastBasis U₂) :
    let Q := U₁ᵀ * U₂
    Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ U₂ = U₁ * Q := by
  intro Q
  have h1 : U₁ * U₁ᵀ = U₂ * U₂ᵀ := by rw [hU₁.mul_transpose, hU₂.mul_transpose]
  have h1_orth : U₁ᵀ * U₁ = 1 := Matrix.isOrthonormalCols_iff.mp (isContrastBasis_iff.mp hU₁).1
  have h2_orth : U₂ᵀ * U₂ = 1 := Matrix.isOrthonormalCols_iff.mp (isContrastBasis_iff.mp hU₂).1
  refine ⟨?_, ?_, ?_⟩
  · calc Qᵀ * Q = U₂ᵀ * (U₁ * U₁ᵀ) * U₂ := by
          simp only [Q, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [h1]; simp only [Matrix.mul_assoc, h2_orth, Matrix.mul_one]
  · calc Q * Qᵀ = U₁ᵀ * (U₂ * U₂ᵀ) * U₁ := by
          simp only [Q, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [← h1]; simp only [Matrix.mul_assoc, h1_orth, Matrix.mul_one]
  · calc U₂ = (U₂ * U₂ᵀ) * U₂ := by rw [Matrix.mul_assoc, h2_orth, Matrix.mul_one]
      _ = U₁ * Q := by rw [← h1, Matrix.mul_assoc]

private lemma reindex_mul_reindex {α β γ α' β' γ' : Type*} [Fintype β] [Fintype β']
    (eα : α ≃ α') (eβ : β ≃ β') (eγ : γ ≃ γ') (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    A.reindex eα eβ * B.reindex eβ eγ = (A * B).reindex eα eγ := by
  ext a c; simp [Matrix.mul_apply, ← eβ.sum_comp]

private lemma reindex_one_eq {α α' : Type*} [DecidableEq α] [DecidableEq α'] (e : α ≃ α') :
    (1 : Matrix α α ℝ).reindex e e = 1 := by
  ext a b; simp [Matrix.one_apply, e.symm.apply_eq_iff_eq]

private noncomputable def blockOrthoFactor {q : ℕ} (J : Fin q → ℕ)
    (U₁ U₂ : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) (S : Finset (Fin q))
    (k : Fin q) :
    Matrix (Fin (if k ∈ S then J k - 1 else 1)) (Fin (if k ∈ S then J k - 1 else 1)) ℝ :=
  if hk : k ∈ S then
    ((U₁ k)ᵀ * U₂ k).reindex (finCongr (by simp [hk])) (finCongr (by simp [hk]))
  else 1

private noncomputable def blockOrthoChange {q : ℕ} (J : Fin q → ℕ)
    (U₁ U₂ : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) (S : Finset (Fin q)) :
    Matrix (Fin (interactionParamCount J S)) (Fin (interactionParamCount J S)) ℝ :=
  (colMajorKron (blockOrthoFactor J U₁ U₂ S)).reindex
    (finCongr (interactionParamCount_def J S).symm)
    (finCongr (interactionParamCount_def J S).symm)

private lemma interactionBasis_mul_blockOrthoChange {q : ℕ} {J : Fin q → ℕ}
    {U₁ U₂ : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU₁ : ∀ k, IsContrastBasis (U₁ k)) (hU₂ : ∀ k, IsContrastBasis (U₂ k))
    (S : Finset (Fin q)) :
    interactionBasis J U₁ S * blockOrthoChange J U₁ U₂ S = interactionBasis J U₂ S := by
  have hfac : (fun k ↦ interactionFactor J U₁ S k * blockOrthoFactor J U₁ U₂ S k) =
      interactionFactor J U₂ S := funext fun k ↦ by
    by_cases hk : k ∈ S
    · simp only [interactionFactor_of_mem J U₁ hk, interactionFactor_of_mem J U₂ hk,
        blockOrthoFactor, hk, ↓reduceDIte, reindex_mul_reindex,
        ← (contrastBasis_exists_orthogonal_change (hU₁ k) (hU₂ k)).2.2]
    · simp only [interactionFactor_of_notMem J U₁ hk, interactionFactor_of_notMem J U₂ hk,
        blockOrthoFactor, hk, ↓reduceDIte, Matrix.mul_one]
  rw [interactionBasis_def, blockOrthoChange, interactionBasis_def, reindex_mul_reindex,
    colMajorKron_mul, hfac]

private lemma blockOrthoChange_isOrthogonal {q : ℕ} {J : Fin q → ℕ}
    {U₁ U₂ : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU₁ : ∀ k, IsContrastBasis (U₁ k)) (hU₂ : ∀ k, IsContrastBasis (U₂ k))
    (S : Finset (Fin q)) :
    (blockOrthoChange J U₁ U₂ S)ᵀ * blockOrthoChange J U₁ U₂ S = 1 ∧
      blockOrthoChange J U₁ U₂ S * (blockOrthoChange J U₁ U₂ S)ᵀ = 1 := by
  have hQ := fun k ↦ contrastBasis_exists_orthogonal_change (hU₁ k) (hU₂ k)
  have hL : (fun k ↦ (blockOrthoFactor J U₁ U₂ S k)ᵀ * blockOrthoFactor J U₁ U₂ S k) =
      fun _ ↦ 1 := funext fun k ↦ by
    by_cases hk : k ∈ S
    · have h1 : ((U₁ k)ᵀ * U₂ k)ᵀ * ((U₁ k)ᵀ * U₂ k) = 1 := (hQ k).1
      simp only [blockOrthoFactor, hk, ↓reduceDIte]
      rw [Matrix.transpose_reindex, reindex_mul_reindex, h1, reindex_one_eq]
    · simp [blockOrthoFactor, hk]
  have hR : (fun k ↦ blockOrthoFactor J U₁ U₂ S k * (blockOrthoFactor J U₁ U₂ S k)ᵀ) =
      fun _ ↦ 1 := funext fun k ↦ by
    by_cases hk : k ∈ S
    · have h2 : ((U₁ k)ᵀ * U₂ k) * ((U₁ k)ᵀ * U₂ k)ᵀ = 1 := (hQ k).2.1
      simp only [blockOrthoFactor, hk, ↓reduceDIte]
      rw [Matrix.transpose_reindex, reindex_mul_reindex, h2, reindex_one_eq]
    · simp [blockOrthoFactor, hk]
  constructor
  · rw [blockOrthoChange, Matrix.transpose_reindex, reindex_mul_reindex, colMajorKron_transpose,
      colMajorKron_mul, hL, colMajorKron_one, reindex_one_eq]
  · rw [blockOrthoChange, Matrix.transpose_reindex, reindex_mul_reindex, colMajorKron_transpose,
      colMajorKron_mul, hR, colMajorKron_one, reindex_one_eq]

private lemma frobenius_norm_ortho_mul {m n : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Qᵀ * Q = 1) (A : Matrix (Fin m) (Fin n) ℝ) : ‖Q * A‖ = ‖A‖ := by
  have hsq : ‖Q * A‖ ^ 2 = ‖A‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q A, hQ, Matrix.one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Contrast-basis invariance (`\label{sebsec:inv}`): replacing any family of contrast bases `U₁`
by `U₂` preserves `modelSubspace`, every orthogonal block projection `H_S * (H_Sᵀ * Θ)`,
`reparamGroupLassoPenalty`, and `reparamOverlapPenalty`. -/
theorem contrastBasis_invariance {q d P t : ℕ} {J : Fin q → ℕ}
    {U₁ U₂ : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU₁ : ∀ k, IsContrastBasis (U₁ k)) (hU₂ : ∀ k, IsContrastBasis (U₂ k))
    (pBlk : Fin t → ℕ) (w : Finset (Fin q) → Fin t → ℝ) :
    modelSubspace (P := P) J U₁ d = modelSubspace (P := P) J U₂ d ∧
      (∀ (S : Finset (Fin q)) (Θ : Matrix (Fin (∏ k, J k)) (Fin P) ℝ),
        interactionBasis J U₁ S * ((interactionBasis J U₁ S)ᵀ * Θ) =
          interactionBasis J U₂ S * ((interactionBasis J U₂ S)ᵀ * Θ)) ∧
      (∀ Θ : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ,
        reparamGroupLassoPenalty J U₁ d pBlk w Θ = reparamGroupLassoPenalty J U₂ d pBlk w Θ) ∧
      (∀ Θ : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ,
        reparamOverlapPenalty J U₁ d pBlk w Θ = reparamOverlapPenalty J U₂ d pBlk w Θ) := by
  have hnorm_eq : ∀ (P' : ℕ) (S : Finset (Fin q)) (M : Matrix (Fin (∏ k, J k)) (Fin P') ℝ),
      ‖(interactionBasis J U₁ S)ᵀ * M‖ = ‖(interactionBasis J U₂ S)ᵀ * M‖ := by
    intro P' S M
    rw [← interactionBasis_mul_blockOrthoChange hU₁ hU₂ S, Matrix.transpose_mul, Matrix.mul_assoc]
    exact (frobenius_norm_ortho_mul (blockOrthoChange_isOrthogonal hU₁ hU₂ S).2
      ((interactionBasis J U₁ S)ᵀ * M)).symm
  refine ⟨?_, fun S Θ ↦ ?_, fun Θ ↦ ?_, fun Θ ↦ ?_⟩
  · ext Θ; simp only [mem_modelSubspace]; constructor
    · rintro ⟨B, rfl⟩
      refine ⟨stackBeta fun S ↦ (blockOrthoChange J U₁ U₂ S.1)ᵀ * betaSlice B S, ?_⟩
      rw [stackedBasis_mul_stackBeta]; symm
      conv_lhs => rw [← stackBeta_betaSlice B, stackedBasis_mul_stackBeta]
      exact Finset.sum_congr rfl fun S _ ↦ by
        rw [← interactionBasis_mul_blockOrthoChange hU₁ hU₂ S.1, Matrix.mul_assoc,
          ← Matrix.mul_assoc (blockOrthoChange J U₁ U₂ S.1),
          (blockOrthoChange_isOrthogonal hU₁ hU₂ S.1).2, Matrix.one_mul]
    · rintro ⟨B, rfl⟩
      refine ⟨stackBeta fun S ↦ blockOrthoChange J U₁ U₂ S.1 * betaSlice B S, ?_⟩
      rw [stackedBasis_mul_stackBeta]; symm
      conv_lhs => rw [← stackBeta_betaSlice B, stackedBasis_mul_stackBeta]
      exact Finset.sum_congr rfl fun S _ ↦ by
        rw [← Matrix.mul_assoc, interactionBasis_mul_blockOrthoChange hU₁ hU₂ S.1]
  · symm
    simp only [← interactionBasis_mul_blockOrthoChange hU₁ hU₂ S, Matrix.transpose_mul,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (blockOrthoChange J U₁ U₂ S),
      (blockOrthoChange_isOrthogonal hU₁ hU₂ S).2, Matrix.one_mul]
  · simp only [reparamGroupLassoPenalty_eq_sum]
    exact Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hnorm_eq]
  · simp only [reparamOverlapPenalty_eq_sum]
    refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2; exact Finset.sum_congr rfl fun S' _ ↦ by split_ifs <;> simp [hnorm_eq]

private def augContrast {m : ℕ} (U : Matrix (Fin m) (Fin (m - 1)) ℝ) :
    Matrix (Fin m) (Fin 1 ⊕ Fin (m - 1)) ℝ :=
  Matrix.of fun i o ↦ match o with | Sum.inl _ => 1 | Sum.inr j => U i j

private def firstRefLeftInv (m : ℕ) : Matrix (Fin 1 ⊕ Fin (m - 1)) (Fin m) ℝ :=
  Matrix.of fun o i ↦ match o with
    | Sum.inl _ => if (i : ℕ) = 0 then 1 else 0
    | Sum.inr j => (if (i : ℕ) = (j : ℕ) + 1 then 1 else 0) - (if (i : ℕ) = 0 then 1 else 0)

private def lastRefLeftInv (m : ℕ) : Matrix (Fin 1 ⊕ Fin (m - 1)) (Fin m) ℝ :=
  Matrix.of fun o i ↦ match o with
    | Sum.inl _ => if (i : ℕ) = m - 1 then 1 else 0
    | Sum.inr j => (if (i : ℕ) = (j : ℕ) then 1 else 0) - (if (i : ℕ) = m - 1 then 1 else 0)

private lemma sum_ite_eq_nat_one {m k : ℕ} (hk : k < m) :
    (∑ i : Fin m, if (i : ℕ) = k then (1 : ℝ) else 0) = 1 := by
  rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin m)
    (fun i _ hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hi)
    (fun h ↦ absurd (Finset.mem_univ _) h)]; simp

private lemma firstRefLeftInv_mul {m : ℕ} (hm : 1 ≤ m) :
    firstRefLeftInv m * augContrast (firstRefContrast m) = 1 := by
  ext o₁ o₂; rw [Matrix.mul_apply, Matrix.one_apply]
  rcases o₁ with a₁ | j₁ <;> rcases o₂ with a₂ | j₂
  · fin_cases a₁; fin_cases a₂; simp [firstRefLeftInv, augContrast, sum_ite_eq_nat_one hm]
  · rw [Finset.sum_eq_single ⟨(j₂ : ℕ) + 1, by omega⟩
      (fun i _ hi ↦ by
        have hne : (i : ℕ) ≠ (j₂ : ℕ) + 1 := fun h ↦ hi (Fin.ext h)
        simp [firstRefLeftInv, augContrast, firstRefContrast_apply, hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [firstRefLeftInv, augContrast, firstRefContrast_apply]
  · simp [firstRefLeftInv, augContrast, Finset.sum_sub_distrib,
      sum_ite_eq_nat_one (by omega : (j₁ : ℕ) + 1 < m), sum_ite_eq_nat_one hm]
  · rw [Finset.sum_eq_single ⟨(j₂ : ℕ) + 1, by omega⟩
      (fun i _ hi ↦ by
        have hne : (i : ℕ) ≠ (j₂ : ℕ) + 1 := fun h ↦ hi (Fin.ext h)
        simp [firstRefLeftInv, augContrast, firstRefContrast_apply, hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [firstRefLeftInv, augContrast, Matrix.of_apply, firstRefContrast_apply, ↓reduceIte,
      mul_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, sub_zero, Sum.inr.injEq, Fin.ext_iff]
    by_cases hj : (j₁ : ℕ) = (j₂ : ℕ) <;> simp [hj, eq_comm]

private lemma lastRefLeftInv_mul {m : ℕ} (hm : 1 ≤ m) :
    lastRefLeftInv m * augContrast (lastRefContrast m) = 1 := by
  ext o₁ o₂; rw [Matrix.mul_apply, Matrix.one_apply]
  rcases o₁ with a₁ | j₁ <;> rcases o₂ with a₂ | j₂
  · fin_cases a₁; fin_cases a₂
    simp [lastRefLeftInv, augContrast, sum_ite_eq_nat_one (by omega : m - 1 < m)]
  · rw [Finset.sum_eq_single ⟨(j₂ : ℕ), by omega⟩
      (fun i _ hi ↦ by
        have hne : (i : ℕ) ≠ (j₂ : ℕ) := fun h ↦ hi (Fin.ext h)
        simp [lastRefLeftInv, augContrast, lastRefContrast_apply, hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [lastRefLeftInv, augContrast, lastRefContrast_apply, Nat.ne_of_lt j₂.isLt]
  · simp [lastRefLeftInv, augContrast, Finset.sum_sub_distrib,
      sum_ite_eq_nat_one (by omega : (j₁ : ℕ) < m), sum_ite_eq_nat_one (by omega : m - 1 < m)]
  · rw [Finset.sum_eq_single ⟨(j₂ : ℕ), by omega⟩
      (fun i _ hi ↦ by
        have hne : (i : ℕ) ≠ (j₂ : ℕ) := fun h ↦ hi (Fin.ext h)
        simp [lastRefLeftInv, augContrast, lastRefContrast_apply, hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [lastRefLeftInv, augContrast, Matrix.of_apply, lastRefContrast_apply, ↓reduceIte,
      mul_one, Nat.ne_of_lt j₂.isLt, sub_zero, Sum.inr.injEq, Fin.ext_iff]
    by_cases hj : (j₁ : ℕ) = (j₂ : ℕ) <;> simp [hj, eq_comm]

private def cornerColIdx {q : ℕ} (J : Fin q → ℕ) (S : Finset (Fin q))
    (c : Fin (interactionParamCount J S)) (k : Fin q) : Fin 1 ⊕ Fin (J k - 1) :=
  if hk : k ∈ S then
    Sum.inr (Fin.cast (by simp [hk])
      ((Matrix.colMajorEquiv _).symm (finCongr (interactionParamCount_def J S) c) k))
  else Sum.inl 0

private lemma cornerColIdx_inj_set {q : ℕ} (J : Fin q → ℕ)
    {S₁ S₂ : Finset (Fin q)} {c₁ : Fin (interactionParamCount J S₁)}
    {c₂ : Fin (interactionParamCount J S₂)}
    (h : cornerColIdx J S₁ c₁ = cornerColIdx J S₂ c₂) : S₁ = S₂ := by
  ext k; have hk := congr_arg Sum.isRight (congr_fun h k)
  by_cases h1 : k ∈ S₁ <;> by_cases h2 : k ∈ S₂ <;> simp [cornerColIdx, h1, h2] at hk ⊢

private lemma cornerColIdx_inj_col {q : ℕ} (J : Fin q → ℕ) {S : Finset (Fin q)}
    {c₁ c₂ : Fin (interactionParamCount J S)}
    (h : cornerColIdx J S c₁ = cornerColIdx J S c₂) : c₁ = c₂ := by
  apply (finCongr (interactionParamCount_def J S)).injective
  apply (Matrix.colMajorEquiv _).symm.injective; ext k; have hk := congr_fun h k
  by_cases h1 : k ∈ S
  · simp only [cornerColIdx, h1, ↓reduceDIte, Sum.inr.injEq] at hk
    simpa using congr_arg Fin.val hk
  · have hm1 := ((Matrix.colMajorEquiv fun k ↦ if k ∈ S then J k - 1 else 1).symm
      (finCongr (interactionParamCount_def J S) c₁) k).isLt
    have hm2 := ((Matrix.colMajorEquiv fun k ↦ if k ∈ S then J k - 1 else 1).symm
      (finCongr (interactionParamCount_def J S) c₂) k).isLt
    simp only [h1, ↓reduceIte] at hm1 hm2
    exact (Nat.lt_one_iff.mp hm1).trans (Nat.lt_one_iff.mp hm2).symm

private lemma cornerInteractionFactor_dot_leftInv {q : ℕ} {J : Fin q → ℕ}
    {Uref : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    {B : (k : Fin q) → Matrix (Fin 1 ⊕ Fin (J k - 1)) (Fin (J k)) ℝ}
    (hB : ∀ k, B k * augContrast (Uref k) = 1)
    {S₀ S : Finset (Fin q)} (c₀ : Fin (interactionParamCount J S₀))
    (c : Fin (interactionParamCount J S)) (k : Fin q) :
    (∑ i : Fin (J k), B k (cornerColIdx J S₀ c₀ k) i * cornerInteractionFactor J Uref S k i
        ((Matrix.colMajorEquiv _).symm (finCongr (interactionParamCount_def J S) c) k)) =
      if cornerColIdx J S₀ c₀ k = cornerColIdx J S c k then 1 else 0 := by
  have hmul : (∑ i : Fin (J k), B k (cornerColIdx J S₀ c₀ k) i *
      cornerInteractionFactor J Uref S k i ((Matrix.colMajorEquiv _).symm
        (finCongr (interactionParamCount_def J S) c) k)) =
      (B k * augContrast (Uref k)) (cornerColIdx J S₀ c₀ k) (cornerColIdx J S c k) := by
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hk : k ∈ S <;> simp [augContrast, cornerColIdx, hk]
  rw [hmul, hB k, Matrix.one_apply]

private lemma cornerInteractionBasis_unique_of_leftInv {q d P : ℕ} {J : Fin q → ℕ}
    {Uref : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    {B : (k : Fin q) → Matrix (Fin 1 ⊕ Fin (J k - 1)) (Fin (J k)) ℝ}
    (hB : ∀ k, B k * augContrast (Uref k) = 1)
    {β₁ β₂ : (S : {S // S ∈ assocSpace q d}) →
      Matrix (Fin (interactionParamCount J S.1)) (Fin P) ℝ}
    (heq : (∑ S : {S // S ∈ assocSpace q d}, cornerInteractionBasis J Uref S.1 * β₁ S) =
      ∑ S : {S // S ∈ assocSpace q d}, cornerInteractionBasis J Uref S.1 * β₂ S) :
    β₁ = β₂ := by
  classical
  have extract_eq : ∀ (β : (S : {S // S ∈ assocSpace q d}) →
      Matrix (Fin (interactionParamCount J S.1)) (Fin P) ℝ)
      (S₀ : {S // S ∈ assocSpace q d}) (c₀ : Fin (interactionParamCount J S₀.1)) (p : Fin P),
      (∑ r : Fin (∏ k, J k),
        (∏ k : Fin q, B k (cornerColIdx J S₀.1 c₀ k) ((Matrix.colMajorEquiv J).symm r k)) *
          (∑ S : {S // S ∈ assocSpace q d}, cornerInteractionBasis J Uref S.1 * β S) r p) =
        β S₀ c₀ p := by
    intro β S₀ c₀ p
    have hdot : ∀ (S : {S // S ∈ assocSpace q d}) (c : Fin (interactionParamCount J S.1)),
        (∑ r : Fin (∏ k, J k),
          (∏ k : Fin q, B k (cornerColIdx J S₀.1 c₀ k) ((Matrix.colMajorEquiv J).symm r k)) *
            cornerInteractionBasis J Uref S.1 r c) =
          if cornerColIdx J S₀.1 c₀ = cornerColIdx J S.1 c then 1 else 0 := by
      intro S c; rw [← (Matrix.colMajorEquiv J).sum_comp]
      simp_rw [cornerInteractionBasis_apply, colMajorKron_apply, Equiv.symm_apply_apply,
        ← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum fun k i ↦ B k (cornerColIdx J S₀.1 c₀ k) i *
        cornerInteractionFactor J Uref S.1 k i
          ((Matrix.colMajorEquiv _).symm (finCongr (interactionParamCount_def J S.1) c) k)]
      simp_rw [cornerInteractionFactor_dot_leftInv hB c₀ c]
      by_cases hfc : cornerColIdx J S₀.1 c₀ = cornerColIdx J S.1 c
      · simp [hfc]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hfc]
        obtain ⟨k, hk⟩ := Function.ne_iff.mp hfc
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
    simp_rw [Matrix.sum_apply, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single S₀ _ (fun h ↦ absurd (Finset.mem_univ S₀) h)]
    · rw [Finset.sum_comm, Finset.sum_eq_single c₀ _ (fun h ↦ absurd (Finset.mem_univ c₀) h)]
      · simp_rw [← mul_assoc, ← Finset.sum_mul, hdot S₀ c₀]; simp
      · intro c _ hc; simp_rw [← mul_assoc, ← Finset.sum_mul, hdot S₀ c]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (cornerColIdx_inj_col J h).symm hc, zero_mul]
    · intro S _ hSne; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun c _ ↦ ?_
      simp_rw [← mul_assoc, ← Finset.sum_mul, hdot S c]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext (cornerColIdx_inj_set J h)).symm hSne,
        zero_mul]
  ext S₀ c₀ p; rw [← extract_eq β₁ S₀ c₀ p, ← extract_eq β₂ S₀ c₀ p, heq]

/-- Uniqueness of corner-point expansion under `firstRefContrast`. -/
theorem firstRefContrast_cornerInteractionBasis_unique {q d P : ℕ} {J : Fin q → ℕ}
    (hJ : ∀ k, 1 ≤ J k)
    {β₁ β₂ : (S : {S // S ∈ assocSpace q d}) →
      Matrix (Fin (interactionParamCount J S.1)) (Fin P) ℝ}
    (heq : (∑ S : {S // S ∈ assocSpace q d},
        cornerInteractionBasis J (fun k ↦ firstRefContrast (J k)) S.1 * β₁ S) =
      ∑ S : {S // S ∈ assocSpace q d},
        cornerInteractionBasis J (fun k ↦ firstRefContrast (J k)) S.1 * β₂ S) :
    β₁ = β₂ :=
  cornerInteractionBasis_unique_of_leftInv (fun k ↦ firstRefLeftInv_mul (hJ k)) heq

/-- Uniqueness of corner-point expansion under `lastRefContrast`. -/
theorem lastRefContrast_cornerInteractionBasis_unique {q d P : ℕ} {J : Fin q → ℕ}
    (hJ : ∀ k, 1 ≤ J k)
    {β₁ β₂ : (S : {S // S ∈ assocSpace q d}) →
      Matrix (Fin (interactionParamCount J S.1)) (Fin P) ℝ}
    (heq : (∑ S : {S // S ∈ assocSpace q d},
        cornerInteractionBasis J (fun k ↦ lastRefContrast (J k)) S.1 * β₁ S) =
      ∑ S : {S // S ∈ assocSpace q d},
        cornerInteractionBasis J (fun k ↦ lastRefContrast (J k)) S.1 * β₂ S) :
    β₁ = β₂ :=
  cornerInteractionBasis_unique_of_leftInv (fun k ↦ lastRefLeftInv_mul (hJ k)) heq

private lemma cornerInteractionBasis_singleton_apply {q : ℕ} {J : Fin q → ℕ}
    (Uref : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) (k₀ : Fin q)
    (j : (k : Fin q) → Fin (J k)) (c : Fin (interactionParamCount J {k₀})) :
    cornerInteractionBasis J Uref {k₀} (Matrix.colMajorEquiv J j) c =
      Uref k₀ (j k₀) (Fin.cast (by simp)
        ((Matrix.colMajorEquiv _).symm (finCongr (interactionParamCount_def J {k₀}) c) k₀)) := by
  rw [cornerInteractionBasis_apply, colMajorKron_apply, Equiv.symm_apply_apply,
    Finset.prod_eq_single k₀ _ (fun hk ↦ absurd (Finset.mem_univ k₀) hk)]
  · simp
  · intro k _ hk
    simp [cornerInteractionFactor_of_notMem J Uref (Finset.mem_singleton.not.mpr hk)]

/-- Non-invariance of unnormalized corner-point log-linear decompositions (`\label{sebsec:inv}`,
`\label{def:H_k_prime}`): whenever `1 ≤ d`, `∀ k, 1 ≤ J k`, and `∃ k₀, 2 < J k₀`,
there exists a parameter matrix `Θ` whose unique corner-point expansions `β'` (first category
reference) and `β''` (last category reference) differ componentwise (`H'_S β'_S ≠ H''_S β''_S`)
and have strictly different group-norm sums `∑ S, ‖β' S‖ ≠ ∑ S, ‖β'' S‖`. -/
theorem cornerInteractionBasis_not_invariant {q d : ℕ} {J : Fin q → ℕ}
    (hd : 1 ≤ d) (hJ : ∀ k, 1 ≤ J k) (hk₀ : ∃ k₀ : Fin q, 2 < J k₀) :
    ∃ (Θ : Matrix (Fin (∏ k, J k)) (Fin 1) ℝ)
      (β' β'' : (S : {S // S ∈ assocSpace q d}) →
        Matrix (Fin (interactionParamCount J S.1)) (Fin 1) ℝ),
      Θ = (∑ S : {S // S ∈ assocSpace q d},
        cornerInteractionBasis J (fun k ↦ firstRefContrast (J k)) S.1 * β' S) ∧
      Θ = (∑ S : {S // S ∈ assocSpace q d},
        cornerInteractionBasis J (fun k ↦ lastRefContrast (J k)) S.1 * β'' S) ∧
      (∀ β₁', Θ = (∑ S : {S // S ∈ assocSpace q d},
        cornerInteractionBasis J (fun k ↦ firstRefContrast (J k)) S.1 * β₁' S) → β₁' = β') ∧
      (∀ β₁'', Θ = (∑ S : {S // S ∈ assocSpace q d},
        cornerInteractionBasis J (fun k ↦ lastRefContrast (J k)) S.1 * β₁'' S) → β₁'' = β'') ∧
      (∃ S : {S // S ∈ assocSpace q d},
        cornerInteractionBasis J (fun k ↦ firstRefContrast (J k)) S.1 * β' S ≠
          cornerInteractionBasis J (fun k ↦ lastRefContrast (J k)) S.1 * β'' S) ∧
      (∑ S : {S // S ∈ assocSpace q d}, ‖β' S‖) ≠
        (∑ S : {S // S ∈ assocSpace q d}, ‖β'' S‖) := by
  classical
  obtain ⟨k₀, hJk₀⟩ := hk₀
  let S₀ : {S // S ∈ assocSpace q d} := ⟨∅, mem_assocSpace.mpr (by simp)⟩
  let S₁ : {S // S ∈ assocSpace q d} := ⟨{k₀}, mem_assocSpace.mpr (by simpa using hd)⟩
  have hS₀₁ : S₀ ≠ S₁ := fun h ↦ (Finset.singleton_ne_empty k₀).symm (congr_arg Subtype.val h)
  let e : Fin (interactionParamCount J {k₀}) ≃ Fin (J k₀ - 1) :=
    { toFun := fun c ↦ Fin.cast (by simp)
        ((Matrix.colMajorEquiv _).symm (finCongr (interactionParamCount_def J {k₀}) c) k₀)
      invFun := fun m ↦ (finCongr (interactionParamCount_def J {k₀})).symm
        (Matrix.colMajorEquiv _ fun k ↦ if hk : k = k₀ then Fin.cast (by simp [hk]) m
          else ⟨0, by simp [hk]⟩)
      left_inv := fun c ↦ by
        apply (finCongr (interactionParamCount_def J {k₀})).injective
        apply (Matrix.colMajorEquiv _).symm.injective; ext k
        simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
        by_cases hk : k = k₀
        · subst hk; simp
        · have hm := ((Matrix.colMajorEquiv fun k ↦
              if k ∈ ({k₀} : Finset (Fin q)) then J k - 1 else 1).symm
            (finCongr (interactionParamCount_def J {k₀}) c) k).isLt
          simp only [Finset.mem_singleton, hk, ↓reduceIte] at hm
          simp only [hk, ↓reduceDIte]; change 0 = _; exact (Nat.lt_one_iff.mp hm).symm
      right_inv := fun m ↦ by simp }
  let c₀ : Fin (interactionParamCount J {k₀}) := e.symm ⟨0, by omega⟩
  let β' : (S : {S // S ∈ assocSpace q d}) →
      Matrix (Fin (interactionParamCount J S.1)) (Fin 1) ℝ := fun S ↦
    Matrix.of fun _ _ ↦ if S = S₀ then 1 else if S = S₁ then -1 else 0
  let β'' : (S : {S // S ∈ assocSpace q d}) →
      Matrix (Fin (interactionParamCount J S.1)) (Fin 1) ℝ := fun S ↦
    Matrix.of fun c _ ↦ if S = S₁ ∧
      ((Matrix.colMajorEquiv _).symm (finCongr (interactionParamCount_def J S.1) c) k₀ : ℕ) = 0
      then 1 else 0
  let Θ : Matrix (Fin (∏ k, J k)) (Fin 1) ℝ :=
    Matrix.of fun r _ ↦ if ((Matrix.colMajorEquiv J).symm r k₀ : ℕ) = 0 then 1 else 0
  have hβ'_zero : ∀ S, S ≠ S₀ → S ≠ S₁ → β' S = 0 := fun S h0 h1 ↦ by
    ext c a; simp [β', h0, h1]
  have hβ''_zero : ∀ S, S ≠ S₁ → β'' S = 0 := fun S h1 ↦ by ext c a; simp [β'', h1]
  have hβ''₁_iff : ∀ c : Fin (interactionParamCount J {k₀}),
      ((Matrix.colMajorEquiv _).symm
        (finCongr (interactionParamCount_def J {k₀}) c) k₀ : ℕ) = 0 ↔ c = c₀ := fun c ↦
    (Fin.ext_iff (a := e c) (b := ⟨0, by omega⟩)).symm.trans
      (e.eq_symm_apply (x := ⟨0, by omega⟩) (y := c)).symm
  have hΘ₁ : Θ = ∑ S : {S // S ∈ assocSpace q d},
      cornerInteractionBasis J (fun k ↦ firstRefContrast (J k)) S.1 * β' S := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S₀),
      Finset.sum_eq_single S₁ (fun S hS h1 ↦ by
        rw [hβ'_zero S (Finset.mem_erase.mp hS).1 h1, Matrix.mul_zero])
        (fun h ↦ absurd (Finset.mem_erase.mpr ⟨hS₀₁.symm, Finset.mem_univ S₁⟩) h)]
    ext r a; fin_cases a; obtain ⟨j, rfl⟩ := (Matrix.colMajorEquiv J).surjective r
    simp only [Θ, Matrix.of_apply, Equiv.symm_apply_apply, Matrix.add_apply, Matrix.mul_apply,
      β', ↓reduceIte, hS₀₁.symm, cornerInteractionBasis_empty_apply, one_mul, S₀, S₁,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, interactionParamCount_empty,
      one_smul, cornerInteractionBasis_singleton_apply, firstRefContrast_apply]
    have h1 : (∑ c : Fin (interactionParamCount J {k₀}),
        (if (j k₀ : ℕ) = (e c : ℕ) + 1 then (1 : ℝ) else 0) * (-1)) =
        -(∑ m : Fin (J k₀ - 1), if (j k₀ : ℕ) = (m : ℕ) + 1 then (1 : ℝ) else 0) := by
      rw [← e.sum_comp]; simp only [mul_neg, mul_one, Finset.sum_neg_distrib]
    change (if (j k₀ : ℕ) = 0 then (1 : ℝ) else 0) =
      1 + ∑ c : Fin (interactionParamCount J {k₀}),
        (if (j k₀ : ℕ) = (e c : ℕ) + 1 then (1 : ℝ) else 0) * (-1)
    rw [h1]; by_cases hj0 : (j k₀ : ℕ) = 0
    · simp [hj0, Finset.sum_eq_zero]
    · have hone : (∑ m : Fin (J k₀ - 1),
          if (j k₀ : ℕ) = (m : ℕ) + 1 then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single (⟨(j k₀ : ℕ) - 1, by omega⟩ : Fin (J k₀ - 1))
          (fun m _ hm ↦ ite_eq_right_iff.mpr fun h ↦
            absurd (Fin.ext (by change (m : ℕ) = (j k₀ : ℕ) - 1; omega)) hm)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (by dsimp; omega))
      simp [hj0, hone]
  have hΘ₂ : Θ = ∑ S : {S // S ∈ assocSpace q d},
      cornerInteractionBasis J (fun k ↦ lastRefContrast (J k)) S.1 * β'' S := by
    rw [Finset.sum_eq_single S₁ (fun S _ h1 ↦ by rw [hβ''_zero S h1, Matrix.mul_zero])
      (fun h ↦ absurd (Finset.mem_univ S₁) h)]
    ext r a; fin_cases a; obtain ⟨j, rfl⟩ := (Matrix.colMajorEquiv J).surjective r
    simp only [Θ, Matrix.of_apply, Equiv.symm_apply_apply, Matrix.mul_apply]
    have hc_zero : ∀ c ≠ c₀, ∀ a : Fin 1, β'' S₁ c a = 0 := fun c hc a ↦ by
      dsimp [β'', S₁]; exact ite_eq_right_iff.mpr fun h ↦ absurd ((hβ''₁_iff c).mp h.2) hc
    rw [Finset.sum_eq_single c₀ (fun c _ hc ↦ by rw [hc_zero c hc, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ c₀) h)]
    simp only [β'', S₁, Matrix.of_apply, true_and, (hβ''₁_iff c₀).mpr rfl, ↓reduceIte, mul_one,
      cornerInteractionBasis_singleton_apply, lastRefContrast_apply]
    change (if (j k₀ : ℕ) = 0 then (1 : ℝ) else 0) = if (j k₀ : ℕ) = (e c₀ : ℕ) then 1 else 0
    rw [show (e c₀ : ℕ) = 0 from by simp [c₀]]
  refine ⟨Θ, β', β'', hΘ₁, hΘ₂,
    fun β₁' h ↦ firstRefContrast_cornerInteractionBasis_unique hJ (hΘ₁.symm.trans h).symm,
    fun β₁'' h ↦ lastRefContrast_cornerInteractionBasis_unique hJ (hΘ₂.symm.trans h).symm,
    ⟨S₀, ?_⟩, ?_⟩
  · intro h0
    have hentry := congr_arg (fun M : Matrix (Fin (∏ k, J k)) (Fin 1) ℝ ↦
      M (Matrix.colMajorEquiv J fun _ ↦ ⟨0, hJ _⟩) 0) h0
    simp only [hβ''_zero S₀ hS₀₁, Matrix.zero_apply, Matrix.mul_apply, β', ↓reduceIte,
      cornerInteractionBasis_empty_apply, one_mul, Matrix.of_apply, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, S₀, interactionParamCount_empty, one_smul] at hentry
    linarith
  · have norm_of_sq : ∀ {S : Finset (Fin q)}
        (A : Matrix (Fin (interactionParamCount J S)) (Fin 1) ℝ), ‖A‖ ^ 2 = 1 → ‖A‖ = 1 :=
      fun A hsq ↦ (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg A])
    have hnorm₀' : ‖β' S₀‖ = 1 := norm_of_sq _ (by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp [β', S₀])
    have hnorm₁' : ‖β' S₁‖ = Real.sqrt ((J k₀ - 1 : ℕ) : ℝ) := by
      rw [← Real.sqrt_sq (norm_nonneg (β' S₁)), ← real_inner_self_eq_norm_sq,
        Matrix.frobenius_real_inner_eq_sum_mul]
      simp [β', S₁, hS₀₁.symm, interactionParamCount_eq_prod_mem]
    have hnorm₁'' : ‖β'' S₁‖ = 1 := norm_of_sq _ (by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp only [β'', S₁, Matrix.of_apply, true_and, hβ''₁_iff, Fin.sum_univ_one]
      rw [Finset.sum_eq_single c₀ (fun c _ hc ↦ by simp [hc])
        (fun h ↦ absurd (Finset.mem_univ c₀) h)]; simp)
    have hsum' : (∑ S : {S // S ∈ assocSpace q d}, ‖β' S‖) =
        1 + Real.sqrt ((J k₀ - 1 : ℕ) : ℝ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S₀),
        Finset.sum_eq_single S₁ (fun S hS h1 ↦ by
          rw [hβ'_zero S (Finset.mem_erase.mp hS).1 h1, norm_zero])
          (fun h ↦ absurd (Finset.mem_erase.mpr ⟨hS₀₁.symm, Finset.mem_univ S₁⟩) h),
        hnorm₀', hnorm₁']
    have hsum'' : (∑ S : {S // S ∈ assocSpace q d}, ‖β'' S‖) = 1 := by
      rw [Finset.sum_eq_single S₁ (fun S _ h1 ↦ by rw [hβ''_zero S h1, norm_zero])
        (fun h ↦ absurd (Finset.mem_univ S₁) h), hnorm₁'']
    linarith [Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < J k₀ - 1))]

end InvarianceAndCornerNonInvariance

end Papers.arxiv_2410_04356
