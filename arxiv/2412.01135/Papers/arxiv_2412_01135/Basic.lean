module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cashous Bortner, John Gilliana, Dev Patel,
   Zaia Tamras, "Graph-Based Proofs of Indistinguishability of Linear Compartmental Models",
   arXiv:2412.01135, https://arxiv.org/abs/2412.01135. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01135.Defs

import PaperLib.LinearAlgebra.Charpoly.FaddeevLeVerrier
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Basic Properties, Input-Output Differential Elimination, and Elementary Symmetric Polynomials

Foundational lemmas, differential elimination from compartmental ODEs to the input-output
polynomial equation, equivalence-relation properties of permutation indistinguishability, and
elementary symmetric polynomial identities for Cashous Bortner, John Gilliana, Dev Patel, and
Zaia Tamras, *Graph-Based Proofs of Indistinguishability of Linear Compartmental Models*
(`arXiv:2412.01135`, submitted 2024-12-02).

## Main declarations

- `Papers.arxiv_2412_01135.isIncomingForest_empty`, `IsIncomingForest.anti`,
  `IsIncomingForest.ne_of_mem`, `IsIncomingForest.not_antiparallel`
- `Papers.arxiv_2412_01135.LinearCompartmentalModel.isLoopless_pathReturnGraph`,
  `LinearCompartmentalModel.isSkeletalPathModel_pathLeakModel`,
  `LinearCompartmentalModel.isSkeletalPathModel_pathCycleModel`,
  `LinearCompartmentalModel.compartmentalMatrix_map`,
  `LinearCompartmentalModel.compartmentalMatrix_apply_of_isLoopless`,
  `LinearCompartmentalModel.sum_col_compartmentalMatrix_of_leaks_empty`
- `Papers.arxiv_2412_01135.LinearCompartmentalModel.ioCoeffC_card`,
  `LinearCompartmentalModel.ioCoeffC_eq_zero_of_card_lt`,
  `LinearCompartmentalModel.ioCoeffDAt_eq_zero_of_card_le`,
  `LinearCompartmentalModel.eval_ioCoeffC`, `LinearCompartmentalModel.eval_ioCoeffDAt`,
  `LinearCompartmentalModel.map_ioCoeffC`, `LinearCompartmentalModel.map_ioCoeffDAt`,
  `LinearCompartmentalModel.satisfiesInputOutputODE_of_isCompartmentalTrajectory`
- `Papers.arxiv_2412_01135.LinearCompartmentalModel.isPermIndistinguishableVia_singleton_iff`,
  `LinearCompartmentalModel.IsPermIndistinguishable.card_eq`,
  `LinearCompartmentalModel.instEquivalenceIsPermIndistinguishable`,
  `LinearCompartmentalModel.isPermIndistinguishableVia_iff_coeffMapAt_real`
- `Papers.arxiv_2412_01135.elemSymmOn_of_nonneg`, `elemSymmOn_empty_of_ne_zero`,
  `elemSymmOn_univ`, `isHomogeneous_elemSymmOn`, `rename_elemSymmOn`, `elemSymmOn_insert`,
  `elemSymmOn_sub_mul_sdiff_pair`
- `Papers.arxiv_2412_01135.LinearCompartmentalModel.associatedGraphStar_eq_associatedGraph`

## Source correspondence

- `indist-ug.tex` (Section 1):
  - Section 1.1: `isIncomingForest_empty`, `IsIncomingForest.anti`,
    `IsIncomingForest.ne_of_mem`, `IsIncomingForest.not_antiparallel`.
  - Section 1.2 (Definition 1.8): `isSkeletalPathModel_pathLeakModel`,
    `isSkeletalPathModel_pathCycleModel`, `compartmentalMatrix_apply_of_isLoopless`,
    `satisfiesInputOutputODE_of_isCompartmentalTrajectory`.
  - Section 1.3: `isPermIndistinguishableVia_singleton_iff`,
    `IsPermIndistinguishable.refl`, `.symm`, `.trans`, `instEquivalenceIsPermIndistinguishable`,
    `isPermIndistinguishableVia_iff_coeffMapAt_real`.
  - Section 1.4 & Section 2: `elemSymmOn_of_nonneg`, `elemSymmOn_empty_of_ne_zero`,
    `elemSymmOn_sub_mul_sdiff_pair`, `associatedGraphStar_eq_associatedGraph`.
-/

public section

open scoped BigOperators Graph

namespace Papers.arxiv_2412_01135

/-! ### Section 1.1: Incoming-Forest Closure Properties -/

section IncomingForestLemmas

variable {V : Type*}

/-- The empty edge set is always an incoming forest. -/
@[simp]
theorem isIncomingForest_empty : IsIncomingForest (∅ : Finset (V × V)) := by
  rw [isIncomingForest_iff]
  refine ⟨Graph.isForest_def.mpr fun u c hc ↦ ?_, fun _ _ _ h ↦ (Finset.notMem_empty _ h).elim⟩
  cases c with
  | nil => exact hc.ne_nil rfl
  | cons e hlink _ =>
    exact Finset.notMem_empty e (((pairMultigraph V).restrictGraph_isLink ∅ e _ _).mp hlink).1

/-- Incoming forests are downward closed under subset inclusion of edge finsets. -/
theorem IsIncomingForest.anti {F₁ F₂ : Finset (V × V)} (hsub : F₁ ⊆ F₂)
    (hF : IsIncomingForest F₂) : IsIncomingForest F₁ := by
  rw [isIncomingForest_iff] at hF ⊢
  have hle : (pairMultigraph V).restrictGraph F₁ ≤ (pairMultigraph V).restrictGraph F₂ := by
    refine ⟨by simp, fun e x y hlink ↦ ?_⟩
    obtain ⟨he, hends⟩ := ((pairMultigraph V).restrictGraph_isLink F₁ e x y).mp hlink
    exact ((pairMultigraph V).restrictGraph_isLink F₂ e x y).mpr ⟨hsub he, hends⟩
  exact ⟨hF.1.anti hle, fun u v₁ v₂ h₁ h₂ ↦ hF.2 u v₁ v₂ (hsub h₁) (hsub h₂)⟩

/-- An incoming forest contains no self-loops `(u, u)`. -/
theorem IsIncomingForest.ne_of_mem {F : Finset (V × V)} (hF : IsIncomingForest F) {u v : V}
    (he : (u, v) ∈ F) : u ≠ v := by
  rw [isIncomingForest_iff] at hF
  rintro rfl
  have hlink := ((pairMultigraph V).restrictGraph_isLink F (u, u) u u).mpr
    ⟨he, .inl ⟨pairMultigraph_src V (u, u), pairMultigraph_tgt V (u, u)⟩⟩
  exact hF.1.loopless.not_isLoopAt (u, u) u (Graph.isLink_self_iff.mp hlink)

/-- An incoming forest cannot contain antiparallel edges `(u, v)` and `(v, u)`. -/
theorem IsIncomingForest.not_antiparallel {F : Finset (V × V)} (hF : IsIncomingForest F)
    {u v : V} (huv : (u, v) ∈ F) (hvu : (v, u) ∈ F) : False := by
  have hne := hF.ne_of_mem huv
  rw [isIncomingForest_iff] at hF
  have hlink₁ := ((pairMultigraph V).restrictGraph_isLink F (u, v) u v).mpr
    ⟨huv, .inl ⟨pairMultigraph_src V (u, v), pairMultigraph_tgt V (u, v)⟩⟩
  have hlink₂ := ((pairMultigraph V).restrictGraph_isLink F (v, u) u v).mpr
    ⟨hvu, .inr ⟨pairMultigraph_src V (v, u), pairMultigraph_tgt V (v, u)⟩⟩
  exact hne (Prod.mk.inj (hF.1.eq_of_isLink hlink₁ hlink₂)).1.symm

end IncomingForestLemmas

/-! ### Section 1.2: Skeletal Path Models and Compartmental Matrices -/

namespace LinearCompartmentalModel

section PathModelStructure

/-- `pathReturnGraph n hn` has no self-loops. -/
@[simp]
theorem isLoopless_pathReturnGraph (n : ℕ) (hn : 2 ≤ n) :
    (pathReturnGraph n hn).IsLoopless := by
  intro u hu; rcases (pathReturnGraph_adj n hn u u).mp hu with hpath | ⟨hu₁, hu₂⟩
  · exact isLoopless_orientedPath n u hpath
  · have hval : n - 1 = n - 2 := congrArg Fin.val (hu₁.symm.trans hu₂); omega

private lemma reflTransGen_mono {α : Type*} {r s : α → α → Prop} (hrs : ∀ a b, r a b → s a b)
    {x y : α} (h : Relation.ReflTransGen r x y) : Relation.ReflTransGen s x y := by
  induction h with | refl => exact .refl | tail _ hab ih => exact ih.tail (hrs _ _ hab)

/-- Every `pathLeakModel n hn i` is a skeletal path model. -/
theorem isSkeletalPathModel_pathLeakModel (n : ℕ) (hn : 0 < n) (i : Fin n) :
    (pathLeakModel n hn i).IsSkeletalPathModel := by
  rw [isSkeletalPathModel_iff]
  refine ⟨⟨0, hn⟩, ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, pathLeakModel_inputs n hn i,
    pathLeakModel_outputs n hn i, ?_⟩
  rw [pathLeakModel_graph,
    Digraph.isLoopless_iff_loopless_eq.mp (isLoopless_orientedPath n)]
  exact reflTransGen_orientedPath_of_le (Nat.zero_le _)

/-- Every `pathCycleModel n hn` is a skeletal path model. -/
theorem isSkeletalPathModel_pathCycleModel (n : ℕ) (hn : 2 ≤ n) :
    (pathCycleModel n hn).IsSkeletalPathModel := by
  rw [isSkeletalPathModel_iff]
  refine ⟨⟨0, by omega⟩, ⟨n - 1, by omega⟩, pathCycleModel_inputs n hn,
    pathCycleModel_outputs n hn, ?_⟩
  rw [pathCycleModel_graph,
    Digraph.isLoopless_iff_loopless_eq.mp (isLoopless_pathReturnGraph n hn)]
  exact reflTransGen_mono (fun _ _ h ↦ (pathReturnGraph_adj n hn _ _).mpr (.inl h))
    (reflTransGen_orientedPath_of_le (Nat.zero_le _))

end PathModelStructure

section CompartmentalMatrixProps

variable {V : Type*} [Fintype V] {R S : Type*} [CommRing R] [CommRing S]

private lemma map_dite_zero (φ : R →+* S) (P : Prop) (f : P → R) :
    φ (@dite R P (Classical.dec P) f (fun _ ↦ 0)) =
      @dite S P (Classical.dec P) (fun h ↦ φ (f h)) (fun _ ↦ 0) := by
  by_cases h : P <;> simp [h]

/-- Entrywise functoriality of `M.compartmentalMatrix` along `φ : R →+* S`. -/
@[simp]
theorem compartmentalMatrix_map (M : LinearCompartmentalModel V) (a : M.Param → R)
    (φ : R →+* S) : (M.compartmentalMatrix a).map φ = M.compartmentalMatrix (φ ∘ a) := by
  ext i j
  simp only [Matrix.map_apply, compartmentalMatrix_apply, map_sub, Function.comp_apply,
    map_dite_zero]
  congr 1; by_cases hij : i = j <;> simp [hij, map_dite_zero]

/-- Four-branch piecewise formula for `M.compartmentalMatrix a i j` when `M.graph.IsLoopless`. -/
theorem compartmentalMatrix_apply_of_isLoopless {M : LinearCompartmentalModel V}
    (hloop : M.graph.IsLoopless) (a : M.Param → R) (i j : V) :
    M.compartmentalMatrix a i j = @ite R (i = j) (Classical.dec _)
      (@dite R (i ∈ M.leaks) (Classical.dec _)
        (fun hi ↦ -a ⟨.leak i, M.leak_mem_paramFinset.mpr hi⟩ - ∑ k : V,
          @dite R (M.graph.Adj i k) (Classical.dec _)
            (fun hik ↦ a ⟨.edge i k, M.edge_mem_paramFinset.mpr hik⟩) (fun _ ↦ 0))
        (fun _ ↦ -∑ k : V, @dite R (M.graph.Adj i k) (Classical.dec _)
          (fun hik ↦ a ⟨.edge i k, M.edge_mem_paramFinset.mpr hik⟩) (fun _ ↦ 0)))
      (@dite R (M.graph.Adj j i) (Classical.dec _)
        (fun hji ↦ a ⟨.edge j i, M.edge_mem_paramFinset.mpr hji⟩) (fun _ ↦ 0)) := by
  rw [compartmentalMatrix_apply]; by_cases hij : i = j
  · subst hij; rw [dite_eq_right (hloop i), ite_eq_left rfl, ite_eq_left rfl]
    by_cases hi : i ∈ M.leaks <;> simp only [hi, ↓reduceDIte] <;> ring
  · simp [hij]

/-- In a leakless model (`M.leaks = ∅`), every column of `M.compartmentalMatrix a` sums to `0`. -/
theorem sum_col_compartmentalMatrix_of_leaks_empty {M : LinearCompartmentalModel V}
    (hleaks : M.leaks = ∅) (a : M.Param → R) (j : V) :
    ∑ i : V, M.compartmentalMatrix a i j = 0 := by
  simp only [compartmentalMatrix_apply, Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j (fun x _ hxj ↦ ite_eq_right hxj)
    (fun hj ↦ (hj (Finset.mem_univ j)).elim), ite_eq_left rfl]
  have hj_nmem : j ∉ M.leaks := by simp [hleaks]
  simp [hj_nmem]

end CompartmentalMatrixProps

/-! ### Universal Polynomial Properties and Differential Elimination -/

section CoeffPolyProps

variable {V : Type*} [Fintype V] (M : LinearCompartmentalModel V) (R : Type*) [CommRing R]

/-- The top characteristic coefficient `M.ioCoeffC R (Fintype.card V)` equals `1`. -/
@[simp]
theorem ioCoeffC_card : M.ioCoeffC R (Fintype.card V) = 1 := by
  let _ : DecidableEq V := Classical.decEq V; rw [ioCoeffC_def]
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · rw [← (M.universalMatrix R).charpoly_natDegree_eq_dim]
    exact (M.universalMatrix R).charpoly_monic.leadingCoeff

/-- Above degree `Fintype.card V`, `M.ioCoeffC R k` vanishes. -/
theorem ioCoeffC_eq_zero_of_card_lt {k : ℕ} (hk : Fintype.card V < k) :
    M.ioCoeffC R k = 0 := by
  let _ : DecidableEq V := Classical.decEq V; rw [ioCoeffC_def]
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [Matrix.charpoly_natDegree_eq_dim])

/-- At or above degree `Fintype.card V`, `M.ioCoeffDAt R vIn vOut k` vanishes. -/
theorem ioCoeffDAt_eq_zero_of_card_le (vIn vOut : V) {k : ℕ} (hk : Fintype.card V ≤ k) :
    M.ioCoeffDAt R vIn vOut k = 0 := by
  let _ : DecidableEq V := Classical.decEq V; rw [ioCoeffDAt_def]
  have hzero := (M.universalMatrix R).coeff_matPolyEquiv_adjugate_charmatrix_eq_zero hk
  simpa [matPolyEquiv_coeff_apply] using congrArg (fun Q ↦ Q vOut vIn) hzero

end CoeffPolyProps

private lemma ringHom_charmatrix_adjugate_coeff {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Type*} [CommRing A] [CommRing B] (ψ : A →+* B) (N : Matrix V V A) (i j : V)
    (k : ℕ) :
    ψ ((N.charmatrix.adjugate i j).coeff k) = ((N.map ψ).charmatrix.adjugate i j).coeff k := by
  let Φ : Polynomial A →+* Polynomial B := Polynomial.mapRingHom ψ
  have hcm : Φ.mapMatrix N.charmatrix = (N.map ψ).charmatrix := by
    ext u v; by_cases huv : u = v <;> simp [Φ, Matrix.charmatrix, huv]
  have hadj := congrArg (fun Q ↦ (Q i j).coeff k) (RingHom.map_adjugate Φ N.charmatrix)
  rw [hcm] at hadj; simpa [Φ, RingHom.mapMatrix_apply, Matrix.map_apply] using hadj

section EvalAndMap

variable {V : Type*} [Fintype V] {R S : Type*} [CommRing R] [CommRing S]
variable (M : LinearCompartmentalModel V)

private lemma universalMatrix_map_eval (a : M.Param → R) :
    (M.universalMatrix R).map (MvPolynomial.eval a) = M.compartmentalMatrix a := by
  rw [universalMatrix_def, compartmentalMatrix_map]; congr 1; ext p; simp

private lemma universalMatrix_map_map (f : R →+* S) :
    (M.universalMatrix R).map (MvPolynomial.map f) = M.universalMatrix S := by
  rw [universalMatrix_def, universalMatrix_def, compartmentalMatrix_map]; congr 1; ext p; simp

/-- Evaluating `M.ioCoeffC R k` at `a` yields `(M.compartmentalMatrix a).charpoly.coeff k`. -/
@[simp]
theorem eval_ioCoeffC [DecidableEq V] (a : M.Param → R) (k : ℕ) :
    MvPolynomial.eval a (M.ioCoeffC R k) = (M.compartmentalMatrix a).charpoly.coeff k := by
  rw [ioCoeffC_def, Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›,
    ← M.universalMatrix_map_eval a, Matrix.charpoly_map, Polynomial.coeff_map]

/-- Evaluating `M.ioCoeffDAt R vIn vOut k` at `a` yields
`[X^k] (adj(X I - A(a)))_{vOut, vIn}`. -/
@[simp]
theorem eval_ioCoeffDAt [DecidableEq V] (vIn vOut : V) (a : M.Param → R) (k : ℕ) :
    MvPolynomial.eval a (M.ioCoeffDAt R vIn vOut k) =
      ((M.compartmentalMatrix a).charmatrix.adjugate vOut vIn).coeff k := by
  rw [ioCoeffDAt_def, Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›,
    ringHom_charmatrix_adjugate_coeff (MvPolynomial.eval a), M.universalMatrix_map_eval a]

/-- Mapping scalar coefficients along `f : R →+* S` commutes with `M.ioCoeffC`. -/
@[simp]
theorem map_ioCoeffC (f : R →+* S) (k : ℕ) :
    MvPolynomial.map f (M.ioCoeffC R k) = M.ioCoeffC S k := by
  let _ : DecidableEq V := Classical.decEq V
  rw [ioCoeffC_def, ioCoeffC_def, ← M.universalMatrix_map_map f, Matrix.charpoly_map,
    Polynomial.coeff_map]

/-- Mapping scalar coefficients along `f : R →+* S` commutes with `M.ioCoeffDAt`. -/
@[simp]
theorem map_ioCoeffDAt (f : R →+* S) (vIn vOut : V) (k : ℕ) :
    MvPolynomial.map f (M.ioCoeffDAt R vIn vOut k) = M.ioCoeffDAt S vIn vOut k := by
  let _ : DecidableEq V := Classical.decEq V
  rw [ioCoeffDAt_def, ioCoeffDAt_def, ringHom_charmatrix_adjugate_coeff (MvPolynomial.map f),
    M.universalMatrix_map_map f]

end EvalAndMap

section DifferentialElimination

variable {V : Type*} [Fintype V]

private lemma iteratedDeriv_fun_add_univ {k : ℕ} {f g : ℝ → ℝ} (hf : ContDiff ℝ k f)
    (hg : ContDiff ℝ k g) (t : ℝ) :
    iteratedDeriv k (fun s ↦ f s + g s) t = iteratedDeriv k f t + iteratedDeriv k g t := by
  rw [← iteratedDerivWithin_univ, ← iteratedDerivWithin_univ, ← iteratedDerivWithin_univ]
  exact iteratedDerivWithin_fun_add (Set.mem_univ t) uniqueDiffOn_univ
    hf.contDiffAt.contDiffWithinAt hg.contDiffAt.contDiffWithinAt

private lemma iteratedDeriv_finset_sum {ι : Type*} (s : Finset ι) {k : ℕ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ContDiff ℝ k (f i)) (t : ℝ) :
    iteratedDeriv k (fun τ ↦ ∑ i ∈ s, f i τ) t = ∑ i ∈ s, iteratedDeriv k (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [iteratedDeriv_fun_add_univ (hf a (Finset.mem_insert_self a s))
      (ContDiff.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) t,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma matrix_mulVec_apply {R : Type*} [CommSemiring R] (B : Matrix V V R) (v : V → R)
    (i : V) : B.mulVec v i = ∑ j : V, B i j * v j := rfl

private lemma iteratedDeriv_state_eq [DecidableEq V] {M : LinearCompartmentalModel V}
    {a : M.Param → ℝ} {x u : ℝ → V → ℝ}
    (hode : ∀ (i : V) (t : ℝ),
      HasDerivAt (fun s ↦ x s i) (∑ j : V, M.compartmentalMatrix a i j * x t j + u t i) t)
    (hx : ∀ i, ContDiff ℝ (Fintype.card V) (fun t ↦ x t i))
    (hu : ∀ i, ContDiff ℝ (Fintype.card V) (fun t ↦ u t i)) {k : ℕ} (hk : k ≤ Fintype.card V)
    (i : V) (t : ℝ) :
    iteratedDeriv k (fun s ↦ x s i) t = (((M.compartmentalMatrix a) ^ k).mulVec (x t)) i +
      ∑ r ∈ Finset.range k, (((M.compartmentalMatrix a) ^ (k - 1 - r)).mulVec
        (fun j ↦ iteratedDeriv r (fun s ↦ u s j) t)) i := by
  set A := M.compartmentalMatrix a
  induction k generalizing i t with
  | zero => simp [Matrix.one_mulVec]
  | succ k ih =>
    have hxk : ∀ j : V, ContDiff ℝ k (fun s ↦ A i j * x s j) :=
      fun j ↦ contDiff_const.mul ((hx j).of_le (by exact_mod_cast Nat.le_of_succ_le hk))
    have huk : ContDiff ℝ k (fun s ↦ u s i) :=
      (hu i).of_le (by exact_mod_cast Nat.le_of_succ_le hk)
    rw [iteratedDeriv_succ', show deriv (fun s ↦ x s i) = fun s ↦ (∑ j : V, A i j * x s j) + u s i
        from funext fun s ↦ (hode i s).deriv,
      iteratedDeriv_fun_add_univ (ContDiff.sum fun j _ ↦ hxk j) huk t,
      iteratedDeriv_finset_sum Finset.univ (fun j _ ↦ hxk j) t,
      show (∑ j : V, iteratedDeriv k (fun s ↦ A i j * x s j) t) =
        ∑ j : V, A i j * iteratedDeriv k (fun s ↦ x s j) t from Finset.sum_congr rfl fun j _ ↦ by
          rw [← iteratedDerivWithin_univ, ← iteratedDerivWithin_univ,
            iteratedDerivWithin_const_mul_field]]
    simp_rw [fun j ↦ ih (Nat.le_of_succ_le hk) j t, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range k),
      show (∑ j : V, A i j * ((A ^ k).mulVec (x t)) j) = ((A ^ (k + 1)).mulVec (x t)) i by
        rw [← matrix_mulVec_apply, Matrix.mulVec_mulVec, ← pow_succ'], add_assoc]
    congr 1; rw [Finset.sum_range_succ]; congr 1
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrlt : r < k := Finset.mem_range.mp hr
      rw [← matrix_mulVec_apply, Matrix.mulVec_mulVec, ← pow_succ',
        show k + 1 - 1 - r = k - 1 - r + 1 by omega]
    · simp [Matrix.one_mulVec]

private lemma sum_range_succ_sum_range (n : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range k, f k r) =
      ∑ r ∈ Finset.range n, ∑ j ∈ Finset.range (n - r), f (n - j) r := by
  rw [← Finset.sum_range_reflect]; simp_rw [Nat.add_sub_cancel]
  have h1 : ∀ j ∈ Finset.range (n + 1), (∑ r ∈ Finset.range (n - j), f (n - j) r) =
      ∑ r ∈ Finset.range n, if r < n - j then f (n - j) r else 0 := fun j _ ↦ by
    rw [← Finset.sum_filter]; congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_lt : r < n := Finset.mem_range.mp hr
  rw [← Finset.sum_filter]; congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- **Analytic Input-Output Differential Elimination Theorem**: for any single-input model with
`M.inputs = {vIn}` and `vOut ∈ M.outputs`, every $C^n$ trajectory `(x, u, y)` (`n = Fintype.card V`)
satisfies `SatisfiesInputOutputODE` with coefficients `M.ioCoeffC ℝ` and `M.ioCoeffDAt ℝ vIn vOut`
evaluated at `a`. -/
theorem satisfiesInputOutputODE_of_isCompartmentalTrajectory
    {M : LinearCompartmentalModel V} {vIn vOut : V} {a : M.Param → ℝ} {x u y : ℝ → V → ℝ}
    (hIn : M.inputs = {vIn}) (hOut : vOut ∈ M.outputs) (htraj : M.IsCompartmentalTrajectory a x u y)
    (hx : ∀ i, ContDiff ℝ (Fintype.card V) (fun t ↦ x t i))
    (hu : ∀ i, ContDiff ℝ (Fintype.card V) (fun t ↦ u t i)) :
    SatisfiesInputOutputODE (Fintype.card V) (fun k ↦ MvPolynomial.eval a (M.ioCoeffC ℝ k))
      (fun k ↦ MvPolynomial.eval a (M.ioCoeffDAt ℝ vIn vOut k))
      (fun t ↦ u t vIn) (fun t ↦ y t vOut) := by
  classical
  let A := M.compartmentalMatrix a
  rw [isCompartmentalTrajectory_iff] at htraj
  obtain ⟨hu_off, hy_out, hode⟩ := htraj
  rw [satisfiesInputOutputODE_iff]
  intro t; rw [show (fun s ↦ y s vOut) = fun s ↦ x s vOut from funext (hy_out vOut hOut)]
  simp_rw [M.eval_ioCoeffC a, M.eval_ioCoeffDAt vIn vOut a]
  have hmonic : A.charpoly.coeff (Fintype.card V) = 1 := by
    rw [← A.charpoly_natDegree_eq_dim]; exact A.charpoly_monic.leadingCoeff
  rw [show iteratedDeriv (Fintype.card V) (fun s ↦ x s vOut) t +
      ∑ k ∈ Finset.range (Fintype.card V), A.charpoly.coeff k * iteratedDeriv k (fun s ↦ x s vOut) t
      = ∑ k ∈ Finset.range (Fintype.card V + 1),
          A.charpoly.coeff k * iteratedDeriv k (fun s ↦ x s vOut) t by
        rw [Finset.sum_range_succ, hmonic, one_mul, add_comm]]
  have hstate : ∀ k ∈ Finset.range (Fintype.card V + 1),
      A.charpoly.coeff k * iteratedDeriv k (fun s ↦ x s vOut) t =
        A.charpoly.coeff k * ((A ^ k).mulVec (x t)) vOut +
          ∑ r ∈ Finset.range k, A.charpoly.coeff k * (A ^ (k - 1 - r)) vOut vIn *
            iteratedDeriv r (fun s ↦ u s vIn) t := fun k hk ↦ by
    rw [iteratedDeriv_state_eq hode hx hu (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) vOut t,
      mul_add, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [matrix_mulVec_apply, Finset.sum_eq_single vIn (fun j _ hj ↦ by
        rw [show (fun s ↦ u s j) = fun _ ↦ 0 from funext (hu_off j (by simp [hIn, hj])),
          iteratedDeriv_fun_const_zero, mul_zero])
      (fun hv ↦ (hv (Finset.mem_univ vIn)).elim), mul_assoc]
  rw [Finset.sum_congr rfl hstate, Finset.sum_add_distrib]
  have hCH_zero : ∑ k ∈ Finset.range (Fintype.card V + 1),
      A.charpoly.coeff k * ((A ^ k).mulVec (x t)) vOut = 0 := by
    have hzero : ∑ k ∈ Finset.range (Fintype.card V + 1), A.charpoly.coeff k • A ^ k = 0 := by
      rw [← A.charpoly_natDegree_eq_dim, ← Polynomial.aeval_eq_sum_range,
        Matrix.aeval_self_charpoly]
    simp_rw [matrix_mulVec_apply, Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hentry : ∑ k ∈ Finset.range (Fintype.card V + 1), A.charpoly.coeff k * (A ^ k) vOut j =
        0 := by simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
          congrArg (fun Q : Matrix V V ℝ ↦ Q vOut j) hzero
    rw [← Finset.sum_mul, hentry, zero_mul]
  rw [hCH_zero, zero_add, sum_range_succ_sum_range (Fintype.card V)
    (fun k r ↦ A.charpoly.coeff k * (A ^ (k - 1 - r)) vOut vIn *
      iteratedDeriv r (fun s ↦ u s vIn) t)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [← Finset.sum_mul]; congr 1; have hr_lt : r < Fintype.card V := Finset.mem_range.mp hr
  rw [A.coeff_adjugate_charmatrix_apply hr_lt vOut vIn, Matrix.faddeevMatrix_def,
    show Fintype.card V - 1 - r + 1 = Fintype.card V - r by omega, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < Fintype.card V - r := Finset.mem_range.mp hj
  rw [show A.charpoly.coeff (Fintype.card V - j) = A.charpolyRev.coeff j by
      rw [Matrix.charpolyRev_eq_reflect, Polynomial.coeff_reflect, Polynomial.revAt_le (by omega)],
    show Fintype.card V - j - 1 - r = Fintype.card V - 1 - r - j by omega, Matrix.smul_apply,
    smul_eq_mul]

end DifferentialElimination

/-! ### Section 1.3: Permutation Indistinguishability Properties -/

section PermIndistinguishabilityProps

variable {V V₁ V₂ V₃ : Type*} [Fintype V] [Fintype V₁] [Fintype V₂] [Fintype V₃]

private def finsetSingletonEquiv {α β : Type*} {s : Finset α} {t : Finset β} {a : α} {b : β}
    (hs : s = {a}) (ht : t = {b}) : s ≃ t :=
  ⟨fun _ ↦ ⟨b, ht ▸ Finset.mem_singleton_self b⟩, fun _ ↦ ⟨a, hs ▸ Finset.mem_singleton_self a⟩,
    fun x ↦ Subtype.ext (Finset.mem_singleton.mp (hs ▸ x.2)).symm,
    fun y ↦ Subtype.ext (Finset.mem_singleton.mp (ht ▸ y.2)).symm⟩

/-- Characterization of `IsPermIndistinguishableVia` for single-input, single-output models. -/
theorem isPermIndistinguishableVia_singleton_iff {M₁ : LinearCompartmentalModel V₁}
    {M₂ : LinearCompartmentalModel V₂} {in₁ out₁ : V₁} {in₂ out₂ : V₂}
    (hIn₁ : M₁.inputs = {in₁}) (hOut₁ : M₁.outputs = {out₁})
    (hIn₂ : M₂.inputs = {in₂}) (hOut₂ : M₂.outputs = {out₂}) (Φ : M₁.Param ≃ M₂.Param) :
    M₁.IsPermIndistinguishableVia M₂ Φ ↔
      (∀ k : ℕ, MvPolynomial.rename Φ (M₁.ioCoeffC ℤ k) = M₂.ioCoeffC ℤ k) ∧
        ∀ k : ℕ, MvPolynomial.rename Φ (M₁.ioCoeffDAt ℤ in₁ out₁ k) =
          M₂.ioCoeffDAt ℤ in₂ out₂ k := by
  rw [isPermIndistinguishableVia_iff]
  refine ⟨fun ⟨eIn, eOut, hC, hD⟩ ↦ ⟨hC, fun k ↦ ?_⟩, fun ⟨hC, hD⟩ ↦
    ⟨finsetSingletonEquiv hIn₁ hIn₂, finsetSingletonEquiv hOut₁ hOut₂, hC, fun i o k ↦ ?_⟩⟩
  · let i₀ : M₁.inputs := ⟨in₁, hIn₁ ▸ Finset.mem_singleton_self in₁⟩
    let o₀ : M₁.outputs := ⟨out₁, hOut₁ ▸ Finset.mem_singleton_self out₁⟩
    have hi : (eIn i₀).1 = in₂ := Finset.mem_singleton.mp (hIn₂ ▸ (eIn i₀).2)
    have ho : (eOut o₀).1 = out₂ := Finset.mem_singleton.mp (hOut₂ ▸ (eOut o₀).2)
    simpa [i₀, o₀, hi, ho] using hD i₀ o₀ k
  · have hi : i.1 = in₁ := Finset.mem_singleton.mp (hIn₁ ▸ i.2)
    have ho : o.1 = out₁ := Finset.mem_singleton.mp (hOut₁ ▸ o.2)
    simpa [finsetSingletonEquiv, hi, ho] using hD k

/-- Scalar extension of `IsPermIndistinguishableVia` on `ioCoeffC` to any commutative ring `R`. -/
theorem IsPermIndistinguishableVia.rename_ioCoeffC {M₁ : LinearCompartmentalModel V₁}
    {M₂ : LinearCompartmentalModel V₂} {Φ : M₁.Param ≃ M₂.Param}
    (h : M₁.IsPermIndistinguishableVia M₂ Φ) (R : Type*) [CommRing R] (k : ℕ) :
    MvPolynomial.rename Φ (M₁.ioCoeffC R k) = M₂.ioCoeffC R k := by
  rw [isPermIndistinguishableVia_iff] at h
  obtain ⟨_, _, hC, _⟩ := h
  rw [← M₁.map_ioCoeffC (Int.castRingHom R) k, ← M₂.map_ioCoeffC (Int.castRingHom R) k,
    ← MvPolynomial.map_rename, hC k]

/-- Scalar extension of `IsPermIndistinguishableVia` on `ioCoeffDAt` for SISO models. -/
theorem IsPermIndistinguishableVia.rename_ioCoeffDAt_singleton
    {M₁ : LinearCompartmentalModel V₁} {M₂ : LinearCompartmentalModel V₂} {in₁ out₁ : V₁}
    {in₂ out₂ : V₂} {Φ : M₁.Param ≃ M₂.Param} (hIn₁ : M₁.inputs = {in₁})
    (hOut₁ : M₁.outputs = {out₁}) (hIn₂ : M₂.inputs = {in₂}) (hOut₂ : M₂.outputs = {out₂})
    (h : M₁.IsPermIndistinguishableVia M₂ Φ) (R : Type*) [CommRing R] (k : ℕ) :
    MvPolynomial.rename Φ (M₁.ioCoeffDAt R in₁ out₁ k) = M₂.ioCoeffDAt R in₂ out₂ k := by
  have hD := ((isPermIndistinguishableVia_singleton_iff hIn₁ hOut₁ hIn₂ hOut₂ Φ).mp h).2 k
  rw [← M₁.map_ioCoeffDAt (Int.castRingHom R) in₁ out₁ k,
    ← M₂.map_ioCoeffDAt (Int.castRingHom R) in₂ out₂ k, ← MvPolynomial.map_rename, hD]

/-- Permutation-indistinguishable models have the same number of compartments. -/
theorem IsPermIndistinguishable.card_eq {M₁ : LinearCompartmentalModel V₁}
    {M₂ : LinearCompartmentalModel V₂} (h : M₁.IsPermIndistinguishable M₂) :
    Fintype.card V₁ = Fintype.card V₂ := by
  rw [isPermIndistinguishable_iff] at h
  obtain ⟨Φ, hvia⟩ := h
  rw [isPermIndistinguishableVia_iff] at hvia
  obtain ⟨_, _, hC, _⟩ := hvia
  rcases lt_trichotomy (Fintype.card V₁) (Fintype.card V₂) with hlt | heq | hgt
  · have h0 := hC (Fintype.card V₂)
    rw [M₁.ioCoeffC_eq_zero_of_card_lt ℤ hlt, map_zero, M₂.ioCoeffC_card ℤ] at h0
    exact (one_ne_zero h0.symm).elim
  · exact heq
  · have h0 := hC (Fintype.card V₁)
    rw [M₁.ioCoeffC_card ℤ, map_one, M₂.ioCoeffC_eq_zero_of_card_lt ℤ hgt] at h0
    exact (one_ne_zero h0).elim

/-- Reflexivity of `LinearCompartmentalModel.IsPermIndistinguishable`. -/
@[refl]
theorem IsPermIndistinguishable.refl (M : LinearCompartmentalModel V) :
    M.IsPermIndistinguishable M := by
  rw [isPermIndistinguishable_iff]
  refine ⟨Equiv.refl _, ?_⟩
  rw [isPermIndistinguishableVia_iff]
  exact ⟨Equiv.refl _, Equiv.refl _,
    fun _ ↦ MvPolynomial.rename_id_apply _, fun _ _ _ ↦ MvPolynomial.rename_id_apply _⟩

/-- Symmetry of `LinearCompartmentalModel.IsPermIndistinguishable`. -/
@[symm]
theorem IsPermIndistinguishable.symm {M₁ : LinearCompartmentalModel V₁}
    {M₂ : LinearCompartmentalModel V₂} (h : M₁.IsPermIndistinguishable M₂) :
    M₂.IsPermIndistinguishable M₁ := by
  rw [isPermIndistinguishable_iff] at h ⊢
  obtain ⟨Φ, hvia⟩ := h
  rw [isPermIndistinguishableVia_iff] at hvia
  obtain ⟨eIn, eOut, hC, hD⟩ := hvia
  refine ⟨Φ.symm, ?_⟩
  rw [isPermIndistinguishableVia_iff]
  refine ⟨eIn.symm, eOut.symm, fun k ↦ ?_, fun i o k ↦ ?_⟩
  · rw [← hC k, MvPolynomial.rename_rename, Equiv.symm_comp_self, MvPolynomial.rename_id_apply]
  · have hD' := hD (eIn.symm i) (eOut.symm o) k; simp only [Equiv.apply_symm_apply] at hD'
    rw [← hD', MvPolynomial.rename_rename, Equiv.symm_comp_self, MvPolynomial.rename_id_apply]

/-- Transitivity of `LinearCompartmentalModel.IsPermIndistinguishable`. -/
@[trans]
theorem IsPermIndistinguishable.trans {M₁ : LinearCompartmentalModel V₁}
    {M₂ : LinearCompartmentalModel V₂} {M₃ : LinearCompartmentalModel V₃}
    (h₁₂ : M₁.IsPermIndistinguishable M₂) (h₂₃ : M₂.IsPermIndistinguishable M₃) :
    M₁.IsPermIndistinguishable M₃ := by
  rw [isPermIndistinguishable_iff] at h₁₂ h₂₃ ⊢
  obtain ⟨Φ₁, hvia₁⟩ := h₁₂; obtain ⟨Φ₂, hvia₂⟩ := h₂₃
  rw [isPermIndistinguishableVia_iff] at hvia₁ hvia₂
  obtain ⟨eIn₁, eOut₁, hC₁, hD₁⟩ := hvia₁; obtain ⟨eIn₂, eOut₂, hC₂, hD₂⟩ := hvia₂
  refine ⟨Φ₁.trans Φ₂, ?_⟩
  rw [isPermIndistinguishableVia_iff]
  refine ⟨eIn₁.trans eIn₂, eOut₁.trans eOut₂, fun k ↦ ?_, fun i o k ↦ ?_⟩
  · rw [Equiv.coe_trans, ← MvPolynomial.rename_rename, hC₁ k, hC₂ k]
  · rw [Equiv.coe_trans, ← MvPolynomial.rename_rename, hD₁ i o k, hD₂ (eIn₁ i) (eOut₁ o) k]; rfl

/-- Permutation indistinguishability is an equivalence relation on `LinearCompartmentalModel V`.
-/
theorem instEquivalenceIsPermIndistinguishable :
    Equivalence (IsPermIndistinguishable (V₁ := V) (V₂ := V)) :=
  ⟨IsPermIndistinguishable.refl, IsPermIndistinguishable.symm, IsPermIndistinguishable.trans⟩

private lemma rename_int_eq_iff_eval_real {σ τ : Type*} (Φ : σ ≃ τ)
    (p : MvPolynomial σ ℤ) (q : MvPolynomial τ ℤ) :
    MvPolynomial.rename Φ p = q ↔ ∀ a : τ → ℝ,
      MvPolynomial.eval (a ∘ Φ) (MvPolynomial.map (Int.castRingHom ℝ) p) =
        MvPolynomial.eval a (MvPolynomial.map (Int.castRingHom ℝ) q) := by
  have hinj := MvPolynomial.map_injective (σ := τ) (Int.castRingHom ℝ) Int.cast_injective
  rw [← hinj.eq_iff, MvPolynomial.map_rename, MvPolynomial.funext_iff]
  exact forall_congr' fun a ↦ by rw [MvPolynomial.eval_rename]

/-- Real coefficient-map characterization of `IsPermIndistinguishableVia` for SISO models. -/
theorem isPermIndistinguishableVia_iff_coeffMapAt_real
    {M₁ : LinearCompartmentalModel V₁} {M₂ : LinearCompartmentalModel V₂} {in₁ out₁ : V₁}
    {in₂ out₂ : V₂} (hIn₁ : M₁.inputs = {in₁}) (hOut₁ : M₁.outputs = {out₁})
    (hIn₂ : M₂.inputs = {in₂}) (hOut₂ : M₂.outputs = {out₂})
    (hcard : Fintype.card V₁ = Fintype.card V₂) (Φ : M₁.Param ≃ M₂.Param) :
    M₁.IsPermIndistinguishableVia M₂ Φ ↔ ∀ a : M₂.Param → ℝ,
      M₁.coeffMapAt ℝ in₁ out₁ (a ∘ Φ) =
        ((M₂.coeffMapAt ℝ in₂ out₂ a).1 ∘ Fin.cast hcard,
         (M₂.coeffMapAt ℝ in₂ out₂ a).2 ∘ Fin.cast hcard) := by
  rw [isPermIndistinguishableVia_singleton_iff hIn₁ hOut₁ hIn₂ hOut₂ Φ]; constructor
  · rintro ⟨hC, hD⟩ a
    ext k <;> simp only [coeffMapAt_fst, coeffMapAt_snd, Function.comp_apply, Fin.val_cast]
    · simpa [M₁.map_ioCoeffC, M₂.map_ioCoeffC] using (rename_int_eq_iff_eval_real Φ _ _).mp (hC k) a
    · simpa [M₁.map_ioCoeffDAt, M₂.map_ioCoeffDAt] using
        (rename_int_eq_iff_eval_real Φ _ _).mp (hD k) a
  · intro hall; refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · rcases lt_trichotomy k (Fintype.card V₁) with hlt | rfl | hgt
      · refine (rename_int_eq_iff_eval_real Φ _ _).mpr fun a ↦ ?_
        simpa [M₁.map_ioCoeffC, M₂.map_ioCoeffC, coeffMapAt_def] using
          congrArg (fun p ↦ p.1 ⟨k, hlt⟩) (hall a)
      · rw [M₁.ioCoeffC_card ℤ, map_one, hcard, M₂.ioCoeffC_card ℤ]
      · rw [M₁.ioCoeffC_eq_zero_of_card_lt ℤ hgt, map_zero,
          M₂.ioCoeffC_eq_zero_of_card_lt ℤ (hcard ▸ hgt)]
    · rcases lt_or_ge k (Fintype.card V₁) with hlt | hge
      · refine (rename_int_eq_iff_eval_real Φ _ _).mpr fun a ↦ ?_
        simpa [M₁.map_ioCoeffDAt, M₂.map_ioCoeffDAt, coeffMapAt_def] using
          congrArg (fun p ↦ p.2 ⟨k, hlt⟩) (hall a)
      · rw [M₁.ioCoeffDAt_eq_zero_of_card_le ℤ in₁ out₁ hge, map_zero,
          M₂.ioCoeffDAt_eq_zero_of_card_le ℤ in₂ out₂ (hcard ▸ hge)]

end PermIndistinguishabilityProps

section AssociatedGraphProps

/-- When no edge leaves `M.outputs`, `M.associatedGraphStar` equals `M.associatedGraph`. -/
theorem associatedGraphStar_eq_associatedGraph {V : Type*} {M : LinearCompartmentalModel V}
    (h : ∀ v ∈ M.outputs, ∀ y : Option V, ¬ M.associatedGraph.Adj (some v) y) :
    M.associatedGraphStar = M.associatedGraph := by
  ext x y; simp only [associatedGraphStar_adj, and_iff_left_iff_imp]
  rintro hxy v hv rfl; exact (h v hv y hxy).elim

end AssociatedGraphProps

end LinearCompartmentalModel

/-! ### Section 1.4: Elementary Symmetric Polynomials on Parameter Subsets -/

section ElemSymmOnSemiring

variable {σ τ : Type*} (R : Type*) [CommSemiring R]

/-- Explicit monomial-subset expansion of `elemSymmOn R k S` for nonnegative `k : ℤ`. -/
theorem elemSymmOn_of_nonneg {k : ℤ} (hk : 0 ≤ k) (S : Finset σ) :
    elemSymmOn R k S =
      ∑ T ∈ S.powersetCard k.toNat, ∏ x ∈ T, (MvPolynomial.X x : MvPolynomial σ R) := by
  rw [elemSymmOn_def, TauCeti.esymmInt_of_nonneg hk, MvPolynomial.esymm, map_sum]
  let emb : S ↪ σ := ⟨Subtype.val, Subtype.val_injective⟩
  conv_rhs => rw [← S.attach_map_val, Finset.powersetCard_map]
  rw [show (Finset.univ : Finset S) = S.attach by ext z; simp, Finset.sum_map]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [map_prod]
  change (∏ z ∈ t, MvPolynomial.rename Subtype.val (MvPolynomial.X z)) =
    ∏ x ∈ t.map emb, MvPolynomial.X x
  rw [Finset.prod_map]; exact Finset.prod_congr rfl fun z _ ↦ MvPolynomial.rename_X _ z

/-- On the empty variable subset `∅`, `elemSymmOn R k ∅ = 0` for every nonzero `k : ℤ`. -/
theorem elemSymmOn_empty_of_ne_zero {k : ℤ} (hk : k ≠ 0) :
    elemSymmOn R k (∅ : Finset σ) = 0 := by
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · exact elemSymmOn_of_neg R hneg ∅
  · rw [elemSymmOn_of_nonneg R hpos.le,
      Finset.powersetCard_eq_empty.mpr (by simp; omega), Finset.sum_empty]

/-- On `Finset.univ`, `elemSymmOn R k Finset.univ` agrees with `TauCeti.esymmInt σ R k`. -/
@[simp]
theorem elemSymmOn_univ [Fintype σ] (k : ℤ) :
    elemSymmOn R k (Finset.univ : Finset σ) = TauCeti.esymmInt σ R k := by
  let e : (Finset.univ : Finset σ) ≃ σ :=
    ⟨Subtype.val, fun x ↦ ⟨x, Finset.mem_univ x⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  simpa [elemSymmOn_def, e] using TauCeti.rename_esymmInt (R := R) k e

/-- For `0 ≤ k`, `elemSymmOn R k S` is homogeneous of degree `k.toNat`. -/
theorem isHomogeneous_elemSymmOn {k : ℤ} (hk : 0 ≤ k) (S : Finset σ) :
    MvPolynomial.IsHomogeneous (elemSymmOn R k S) k.toNat := by
  rw [elemSymmOn_of_nonneg R hk]; refine MvPolynomial.IsHomogeneous.sum _ _ _ fun T hT ↦ ?_
  rw [show k.toNat = ∑ _x ∈ T, 1 by
    rw [Finset.sum_const, smul_eq_mul, mul_one, (Finset.mem_powersetCard.mp hT).2]]
  exact MvPolynomial.IsHomogeneous.prod _ _ _ fun x _ ↦ MvPolynomial.isHomogeneous_X R x

/-- Renaming variables along `Φ : σ ≃ τ` maps `elemSymmOn R k S` to
`elemSymmOn R k (S.map Φ.toEmbedding)`. -/
theorem rename_elemSymmOn (Φ : σ ≃ τ) (k : ℤ) (S : Finset σ) :
    MvPolynomial.rename Φ (elemSymmOn R k S) = elemSymmOn R k (S.map Φ.toEmbedding) := by
  let eS : S ≃ S.map Φ.toEmbedding :=
    { toFun := fun x ↦ ⟨Φ x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨Φ.symm y.1, by
        obtain ⟨a, ha, hay⟩ := Finset.mem_map.mp y.2; simpa [← hay]⟩
      left_inv := fun x ↦ Subtype.ext (Φ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (Φ.apply_symm_apply y.1) }
  have hcomp : (Φ : σ → τ) ∘ (Subtype.val : S → σ) =
      (Subtype.val : S.map Φ.toEmbedding → τ) ∘ eS := rfl
  rw [elemSymmOn_def, elemSymmOn_def, MvPolynomial.rename_rename, hcomp,
    ← MvPolynomial.rename_rename, TauCeti.rename_esymmInt k eS]

/-- Recurrence $\sigma_k(S \cup \{x\}) = \sigma_k(S) + X_x \sigma_{k-1}(S)$ for `x ∉ S`. -/
theorem elemSymmOn_insert [DecidableEq σ] (k : ℤ) {x : σ} {S : Finset σ} (hx : x ∉ S) :
    elemSymmOn R k (insert x S) = elemSymmOn R k S + MvPolynomial.X x * elemSymmOn R (k - 1) S := by
  rcases lt_trichotomy k 0 with hneg | rfl | hpos
  · rw [elemSymmOn_of_neg R hneg, elemSymmOn_of_neg R hneg,
      elemSymmOn_of_neg R (by omega : k - 1 < 0), mul_zero, add_zero]
  · rw [elemSymmOn_zero, elemSymmOn_zero, elemSymmOn_of_neg R (by omega : (0 : ℤ) - 1 < 0),
      mul_zero, add_zero]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, k.toNat = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    rw [elemSymmOn_of_nonneg R hpos.le, elemSymmOn_of_nonneg R hpos.le,
      elemSymmOn_of_nonneg R (by omega : 0 ≤ k - 1), hm, show (k - 1).toNat = m by omega,
      Finset.powersetCard_succ_insert hx, Finset.sum_union
        (Finset.disjoint_iff_ne.mpr fun A hA B hB hAB ↦ by
          obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hB
          exact hx ((Finset.mem_powersetCard.mp hA).1 (hAB ▸ Finset.mem_insert_self x U)))]
    congr 1
    rw [Finset.sum_image (fun U₁ hU₁ U₂ hU₂ heq ↦ by
      have hx₁ : x ∉ U₁ := fun h ↦ hx ((Finset.mem_powersetCard.mp hU₁).1 h)
      have hx₂ : x ∉ U₂ := fun h ↦ hx ((Finset.mem_powersetCard.mp hU₂).1 h)
      simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using
        congrArg (fun T ↦ T.erase x) heq), Finset.mul_sum]
    exact Finset.sum_congr rfl fun U hU ↦
      Finset.prod_insert (fun h ↦ hx ((Finset.mem_powersetCard.mp hU).1 h))

end ElemSymmOnSemiring

/-- **Pair-exclusion identity**: for distinct `x, y ∈ S` and `0 ≤ k`, subtracting
$(X_x X_y) \sigma_{k-2}(S \setminus \{x, y\})$ from $\sigma_k(S)$ yields the sum of degree-`k`
squarefree monomials on `S` that do not contain both `x` and `y`. -/
theorem elemSymmOn_sub_mul_sdiff_pair {σ : Type*} [DecidableEq σ] (R : Type*) [CommRing R] {k : ℤ}
    (hk : 0 ≤ k) {x y : σ} {S : Finset σ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    elemSymmOn R k S - (MvPolynomial.X x * MvPolynomial.X y) * elemSymmOn R (k - 2) (S \ {x, y}) =
      ∑ T ∈ (S.powersetCard k.toNat).filter (fun T ↦ ¬ (x ∈ T ∧ y ∈ T)),
        ∏ z ∈ T, (MvPolynomial.X z : MvPolynomial σ R) := by
  set S' := S \ {x, y}
  have hx' : x ∉ S' := by simp [S']
  have hy' : y ∉ S' := by simp [S']
  have hSy : insert x S' = S.erase y := by
    ext z; simp only [S', Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton,
      Finset.mem_erase]; grind
  have hSx : insert y S' = S.erase x := by
    ext z; simp only [S', Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton,
      Finset.mem_erase]; grind
  have h1 := elemSymmOn_insert R k (show y ∉ insert x S' by simp [hxy.symm, hy'])
  have h2 := elemSymmOn_insert R (k - 1) hx'
  have h3 := elemSymmOn_insert R k hx'
  have h4 := elemSymmOn_insert R k hy'
  rw [show insert y (insert x S') = S by rw [hSy, Finset.insert_erase hy]] at h1
  rw [show k - 1 - 1 = k - 2 by omega] at h2; rw [hSy] at h1 h2 h3; rw [hSx] at h4
  have halg : elemSymmOn R k S - (MvPolynomial.X x * MvPolynomial.X y) * elemSymmOn R (k - 2) S' =
      elemSymmOn R k (S.erase x) + elemSymmOn R k (S.erase y) - elemSymmOn R k S' := by
    rw [h1, h2, h3, h4]; ring
  rw [halg, elemSymmOn_of_nonneg R hk, elemSymmOn_of_nonneg R hk, elemSymmOn_of_nonneg R hk]
  have her : ∀ a : σ, (S.erase a).powersetCard k.toNat =
      (S.powersetCard k.toNat).filter (a ∉ ·) := fun a ↦ by
    ext T; simp [Finset.mem_powersetCard, Finset.subset_erase]; tauto
  have herxy : S'.powersetCard k.toNat =
      (S.powersetCard k.toNat).filter (x ∉ ·) ∩ (S.powersetCard k.toNat).filter (y ∉ ·) := by
    ext T; simp only [S', Finset.mem_powersetCard, Finset.mem_inter, Finset.mem_filter,
      Finset.subset_iff, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; grind
  have hunion : (S.powersetCard k.toNat).filter (x ∉ ·) ∪ (S.powersetCard k.toNat).filter (y ∉ ·) =
      (S.powersetCard k.toNat).filter (fun T ↦ ¬ (x ∈ T ∧ y ∈ T)) := by
    ext T; simp only [Finset.mem_union, Finset.mem_filter]; grind
  rw [her x, her y, herxy, ← hunion, ← Finset.sum_union_inter]; ring

end Papers.arxiv_2412_01135
