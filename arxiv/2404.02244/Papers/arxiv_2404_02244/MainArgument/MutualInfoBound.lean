module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, Ben Green, Freddie Manners,
   Terence Tao, "Marton's Conjecture in abelian groups with bounded torsion", arXiv:2404.02244,
   https://arxiv.org/abs/2404.02244v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02244.Entropy.Defs
public import Papers.arxiv_2404_02244.Entropy.RuzsaCalculus
public import Papers.arxiv_2404_02244.Entropy.RuzsaBounds
public import Papers.arxiv_2404_02244.Multidistance.Basic
public import Papers.arxiv_2404_02244.Multidistance.ChainRule
public import Papers.arxiv_2404_02244.Applications.CombinatorialPFR

/-!
# Contrapositive Setup and Row-vs-Column Mutual Information Bound

Formalization of the Section 5 contrapositive setup and Section 5.1 (`\eqref{main-contra}` through
`Proposition \label{key}`) of `arXiv:2404.02244v2`:
- `Papers.arxiv_2404_02244.NoMultidistDecrement` and
  `Papers.arxiv_2404_02244.noMultidistDecrement_cond_perm`: the contrapositive no-decrement
  hypothesis `\eqref{main-contra}` and its conditional permutation-invariant form
  `\eqref{main-contra-cond}`, `\eqref{5.3-conv}`.
- `Papers.arxiv_2404_02244.key_mutualInfo_bound`: conditional mutual information bound for
  $m \times m$ independent matrices whose columns are permutations of $X_I$
  (`Proposition \label{key}`, `\eqref{I-ineq}`).

## Source correspondence
- `main.tex`: `\eqref{main-contra}`, `\eqref{main-contra-cond}`,
  `\eqref{5.3-conv}`, and `Proposition \label{key}` (`\eqref{I-ineq}`).

## Formalization Notes
None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Pointwise
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2404_02244

section IterSumSetSupportHelpers

variable {G : Type*} [AddCommGroup G]

/-- Iterated sumsets of a symmetric set are symmetric. -/
lemma iterSumSet_symm {S : Set G} (hS : ∀ x ∈ S, -x ∈ S) :
    ∀ (k : ℕ) {x : G}, x ∈ iterSumSet k S → -x ∈ iterSumSet k S
  | 0, x, hx => by rw [iterSumSet_zero, Set.mem_singleton_iff] at hx; simp [hx]
  | k + 1, x, hx => by
    rw [iterSumSet_succ] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    exact ⟨-u, iterSumSet_symm hS k hu, -v, hS v hv, (neg_add u v).symm⟩

/-- Scalar multiples `n • x` with `x ∈ S` lie in `iterSumSet n S`. -/
lemma nsmul_mem_iterSumSet {S : Set G} :
    ∀ (n : ℕ) {x : G}, x ∈ S → n • x ∈ iterSumSet n S
  | 0, _, _ => by simp
  | n + 1, x, hx => by
    rw [succ_nsmul, iterSumSet_succ]
    exact ⟨n • x, nsmul_mem_iterSumSet n hx, x, hx, rfl⟩

/-- Finite sums of elements of `iterSumSet k S` lie in `iterSumSet (s.card * k) S`. -/
lemma sum_mem_iterSumSet {ι : Type*} {S : Set G}
    {k : ℕ} {f : ι → G} (s : Finset ι) (hf : ∀ i ∈ s, f i ∈ iterSumSet k S) :
    ∑ i ∈ s, f i ∈ iterSumSet (s.card * k) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hrec : ∀ (l : ℕ) {u v : G}, u ∈ iterSumSet (s.card * k) S → v ∈ iterSumSet l S →
        u + v ∈ iterSumSet (s.card * k + l) S := by
      intro l
      induction l with
      | zero =>
        intro u v hu hv
        rw [iterSumSet_zero, Set.mem_singleton_iff] at hv
        simpa [hv] using hu
      | succ l ihl =>
        intro u v hu hv
        rw [iterSumSet_succ] at hv
        obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := hv
        rw [← Nat.add_assoc, iterSumSet_succ, ← add_assoc]
        exact ⟨u + v₁, ihl hu hv₁, v₂, hv₂, rfl⟩
    have hcard : (insert a s).card * k = s.card * k + k := by
      rw [Finset.card_insert_of_notMem ha]; ring
    rw [Finset.sum_insert ha, add_comm (f a), hcard]
    exact hrec k (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (hf a (Finset.mem_insert_self a s))

/-- Negating every coordinate distribution preserves `multidistPMF` for finitely supported
tuples. -/
lemma multidistPMF_map_neg {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → PMF G}
    (hp : ∀ i, IsFinSupp (p i)) :
    multidistPMF (fun i ↦ (p i).map Neg.neg) = multidistPMF p := by
  have hp' : ∀ i, IsFinSupp ((p i).map Neg.neg) := fun i ↦ (hp i).map Neg.neg
  have hprod : prodFinsetPMF hp' = (prodFinsetPMF hp).map (fun x i ↦ -x i) :=
    (prodFinsetPMF_map_coord hp (fun _ x ↦ -x)).symm
  have hsum : ((prodFinsetPMF hp').map fun x : ι → G ↦ ∑ i, x i) =
      ((prodFinsetPMF hp).map fun x : ι → G ↦ ∑ i, x i).map Neg.neg := by
    rw [hprod, PMF.map_comp, PMF.map_comp]
    congr 1; funext x; simp [Finset.sum_neg_distrib]
  rw [multidistPMF_eq hp', multidistPMF_eq hp, hsum, entropyPMF_map_neg]
  simp_rw [entropyPMF_map_neg]

/-- The real probabilities of a finitely supported `PMF` over `hp.toFinset` sum to `1`. -/
lemma sum_toReal_toFinset_eq_one {α : Type*} {p : PMF α} (hp : IsFinSupp p) :
    ∑ a ∈ hp.toFinset, (p a).toReal = 1 := by
  have h1 : ∑' a : α, (p a).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun a ↦ p.apply_ne_top a, p.tsum_coe, ENNReal.toReal_one]
  rw [← h1, tsum_eq_sum (s := hp.toFinset) (L := .unconditional _) (fun a ha ↦ by
    simp [(p.apply_eq_zero_iff a).mpr fun hm ↦ ha (hp.mem_toFinset.mpr hm)])]

end IterSumSetSupportHelpers

section ContrapositiveCond

variable {G : Type*} [AddCommGroup G]

/-- Contrapositive no-decrement hypothesis `\eqref{main-contra}`:
no tuple `p' : Fin m → PMF G` supported in `iterSumSet (m ^ 3) S` satisfies
`multidistPMF p' < (1 - η) * k - η * ∑ i, d[p_i; p'_i]`. -/
def NoMultidistDecrement {m : ℕ} (p : Fin m → PMF G) (S : Set G) (η k : ℝ) : Prop :=
  ∀ (p' : Fin m → PMF G), (∀ i, IsFinSupp (p' i)) →
    (∀ i, ((p' i).support : Set G) ⊆ iterSumSet (m ^ 3) S) →
    (1 - η) * k - η * ∑ i, ruzsaDistPMF (p i) (p' i) ≤ multidistPMF p'

/-- Definitional unfolding of `NoMultidistDecrement`. -/
theorem noMultidistDecrement_def {m : ℕ} (p : Fin m → PMF G) (S : Set G) (η k : ℝ) :
    NoMultidistDecrement p S η k ↔
      ∀ (p' : Fin m → PMF G), (∀ i, IsFinSupp (p' i)) →
        (∀ i, ((p' i).support : Set G) ⊆ iterSumSet (m ^ 3) S) →
        (1 - η) * k - η * ∑ i, ruzsaDistPMF (p i) (p' i) ≤ multidistPMF p' :=
  Iff.rfl

/-- Conditional permutation-invariant no-decrement inequality (`\eqref{main-contra-cond}`,
`\eqref{5.3-conv}`): if `NoMultidistDecrement p S η k` and `X' i` takes values in `m^3 S`, then
for any conditioning tuple `Y : Fin m → Ω → α` and any permutation `σ : Equiv.Perm (Fin m)`,
`k - D[X'_I | Y_I] ≤ η * (k + ∑ i, d[p_{σ(i)}; X'_i | Y_i])`. -/
theorem noMultidistDecrement_cond_perm {Ω α : Type*} {m : ℕ}
    {p : Fin m → PMF G} {S : Set G} {η k : ℝ}
    (hno : NoMultidistDecrement p S η k)
    {P : PMF Ω} (hP : IsFinSupp P) (X' : Fin m → Ω → G) (Y : Fin m → Ω → α)
    (hX'_supp : ∀ i ω, ω ∈ P.support → X' i ω ∈ iterSumSet (m ^ 3) S)
    (σ : Equiv.Perm (Fin m)) :
    k - condMultidistRV P X' Y ≤
      η * (k + ∑ i, condRuzsaDistRV (p (σ i)) id P hP (X' i) (Y i)) := by
  classical
  let hpY : ∀ i : Fin m, IsFinSupp (P.map (Y i)) := fun i ↦ hP.map (Y i)
  let sY : Finset (Fin m → α) := Fintype.piFinset fun i ↦ (hpY i).toFinset
  have hsY_sum : ∑ y ∈ sY, ∏ i : Fin m, ((P.map (Y i)) (y i)).toReal = 1 := by
    let ePi : (∀ i : Fin m, (hpY i).toFinset) ≃ sY :=
      { toFun := fun g ↦ ⟨fun i ↦ (g i).1, Fintype.mem_piFinset.mpr fun i ↦ (g i).2⟩
        invFun := fun y i ↦ ⟨y.1 i, Fintype.mem_piFinset.mp y.2 i⟩
        left_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [← Finset.sum_coe_sort sY, ← Equiv.sum_comp ePi]
    simp only [ePi, Equiv.coe_fn_mk]
    rw [← Fintype.prod_sum (fun (i : Fin m) (b : (hpY i).toFinset) ↦ ((P.map (Y i)) b.1).toReal)]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [Finset.sum_coe_sort (hpY i).toFinset fun b ↦ ((P.map (Y i)) b).toReal]
    exact sum_toReal_toFinset_eq_one (hpY i)
  have hy_supp : ∀ y ∈ sY, ∀ i : Fin m, ∃ ω ∈ (Y i) ⁻¹' {y i}, ω ∈ P.support := by
    intro y hy i
    have hy0 : (P.map (Y i)) (y i) ≠ 0 := ((P.map (Y i)).mem_support_iff (y i)).mp
      ((hpY i).mem_toFinset.mp (Fintype.mem_piFinset.mp hy i))
    obtain ⟨ω, hω, hYω⟩ := (PMF.mem_support_map_iff (Y i) P (y i)).1
      (((P.map (Y i)).mem_support_iff (y i)).2 hy0)
    exact ⟨ω, hYω, hω⟩
  let q_fib : (Fin m → α) → Fin m → PMF G := fun y i ↦
    @dite (PMF G) (∃ ω ∈ (Y i) ⁻¹' {y i}, ω ∈ P.support) (Classical.propDecidable _)
      (fun hy ↦ (P.filter ((Y i) ⁻¹' {y i}) hy).map (X' i)) (fun _ ↦ PMF.pure 0)
  have hfib_bound : ∀ y ∈ sY,
      (1 - η) * k - η * ∑ i : Fin m, ruzsaDistPMF (p (σ i)) (q_fib y i) ≤
        multidistPMF (q_fib y) := by
    intro y hy
    let p' : Fin m → PMF G := fun j ↦ q_fib y (σ.symm j)
    have hp'_fin : ∀ j : Fin m, IsFinSupp (p' j) := fun j ↦ by
      dsimp only [p', q_fib]
      simp only [hy_supp y hy (σ.symm j), ↓reduceDIte]
      exact (hP.filter _ _).map (X' (σ.symm j))
    have hp'_supp : ∀ j : Fin m, ((p' j).support : Set G) ⊆ iterSumSet (m ^ 3) S := by
      intro j x hx
      dsimp only [p', q_fib] at hx
      simp only [hy_supp y hy (σ.symm j), ↓reduceDIte, PMF.support_map, PMF.support_filter] at hx
      obtain ⟨ω, ⟨_, hω⟩, rfl⟩ := hx
      exact hX'_supp (σ.symm j) ω hω
    have h1 := (noMultidistDecrement_def p S η k).mp hno p' hp'_fin hp'_supp
    have hsum_perm : ∑ j : Fin m, ruzsaDistPMF (p j) (p' j) =
        ∑ i : Fin m, ruzsaDistPMF (p (σ i)) (q_fib y i) :=
      (Equiv.sum_comp (σ : Fin m ≃ Fin m) (fun j ↦ ruzsaDistPMF (p j) (p' j))).symm.trans
        (Finset.sum_congr rfl fun i _ ↦ by dsimp only [p']; rw [Equiv.symm_apply_apply])
    rw [hsum_perm, multidistPMF_reindex (q_fib y) (σ.symm : Fin m ≃ Fin m)] at h1
    exact h1
  have hsum_weighted :
      ∑ y ∈ sY, (∏ i : Fin m, ((P.map (Y i)) (y i)).toReal) *
        ((1 - η) * k - η * ∑ i : Fin m, ruzsaDistPMF (p (σ i)) (q_fib y i)) ≤
      condMultidistRV P X' Y := by
    rw [condMultidistRV_eq_sum_fiber hP X' Y]
    exact Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left (hfib_bound y hy)
      (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
  have hcond_each : ∀ i : Fin m,
      ∑ y ∈ sY, (∏ j : Fin m, ((P.map (Y j)) (y j)).toReal) *
        ruzsaDistPMF (p (σ i)) (q_fib y i) =
      condRuzsaDistRV (p (σ i)) id P hP (X' i) (Y i) := by
    intro i
    rw [condRuzsaDistRV_def]
    let e : (hpY i).toFinset ×
        (∀ j : (Finset.univ : Finset (Fin m)).erase i, (hpY j.1).toFinset) ≃ sY :=
      { toFun := fun ⟨yi, yrest⟩ ↦ ⟨fun j ↦ if hj : j = i then yi.1 else
            (yrest ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩).1,
          Fintype.mem_piFinset.mpr fun j ↦ by
            split_ifs with hj
            · exact hj ▸ yi.2
            · exact (yrest ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩).2⟩
        invFun := fun y ↦ ⟨⟨y.1 i, Fintype.mem_piFinset.mp y.2 i⟩,
          fun j ↦ ⟨y.1 j.1, Fintype.mem_piFinset.mp y.2 j.1⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext (Subtype.ext (by simp))
          (funext fun j ↦ Subtype.ext (by simp [Finset.ne_of_mem_erase j.2]))
        right_inv := fun y ↦ Subtype.ext (funext fun j ↦ by
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]) }
    rw [← Finset.sum_coe_sort sY, ← Equiv.sum_comp e]
    simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type]
    have hterm : ∀ (yi : (hpY i).toFinset)
        (yrest : ∀ j : (Finset.univ : Finset (Fin m)).erase i, (hpY j.1).toFinset),
        (∏ j : Fin m, ((P.map (Y j)) (if hj : j = i then yi.1 else
            (yrest ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩).1)).toReal) *
          ruzsaDistPMF (p (σ i)) (q_fib (fun j ↦ if hj : j = i then yi.1 else
            (yrest ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩).1) i) =
        (((P.map (Y i)) yi.1).toReal *
          ruzsaDistPMF (p (σ i)) (q_fib (fun _ ↦ yi.1) i)) *
          ∏ j : (Finset.univ : Finset (Fin m)).erase i, ((P.map (Y j.1)) (yrest j).1).toReal := by
      intro yi yrest
      have hprod_split : (∏ j : Fin m, ((P.map (Y j)) (if hj : j = i then yi.1 else
          (yrest ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩).1)).toReal) =
          ((P.map (Y i)) yi.1).toReal *
            ∏ j : (Finset.univ : Finset (Fin m)).erase i,
              ((P.map (Y j.1)) (yrest j).1).toReal := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceDIte]; congr 1
        rw [← Finset.prod_coe_sort (Finset.univ.erase i) (fun j : Fin m ↦
          ((P.map (Y j)) (if hj : j = i then yi.1 else
            (yrest ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩).1)).toReal)]
        exact Finset.prod_congr rfl fun j _ ↦ by simp [Finset.ne_of_mem_erase j.2]
      have hq_eq : q_fib (fun j ↦ if hj : j = i then yi.1 else
          (yrest ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩).1) i =
          q_fib (fun _ ↦ yi.1) i := by dsimp only [q_fib]; simp only [↓reduceDIte]
      rw [hprod_split, hq_eq]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hrest_one : ∑ yrest : ∀ j : (Finset.univ : Finset (Fin m)).erase i, (hpY j.1).toFinset,
        ∏ j : (Finset.univ : Finset (Fin m)).erase i, ((P.map (Y j.1)) (yrest j).1).toReal = 1 := by
      rw [← Fintype.prod_sum (fun (j : (Finset.univ : Finset (Fin m)).erase i)
        (b : (hpY j.1).toFinset) ↦ ((P.map (Y j.1)) b.1).toReal)]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      rw [Finset.sum_coe_sort (hpY j.1).toFinset fun b ↦ ((P.map (Y j.1)) b).toReal]
      exact sum_toReal_toFinset_eq_one (hpY j.1)
    simp_rw [hrest_one, mul_one]
    rw [Finset.sum_coe_sort (hpY i).toFinset fun yi ↦
      ((P.map (Y i)) yi).toReal * ruzsaDistPMF (p (σ i)) (q_fib (fun _ ↦ yi) i)]
    refine Finset.sum_congr rfl fun yi hyi ↦ ?_
    have hyi0 : (P.map (Y i)) yi ≠ 0 :=
      ((P.map (Y i)).mem_support_iff yi).mp ((hpY i).mem_toFinset.mp hyi)
    obtain ⟨ω₀, hω₀, hYω₀⟩ := (PMF.mem_support_map_iff (Y i) P yi).1
      (((P.map (Y i)).mem_support_iff yi).2 hyi0)
    have hne : ∃ ω ∈ (Y i) ⁻¹' {yi}, ω ∈ P.support := ⟨ω₀, hYω₀, hω₀⟩
    dsimp only [q_fib]
    simp only [hne, ↓reduceDIte, PMF.map_id]
  have hlhs_expand :
      ∑ y ∈ sY, (∏ i : Fin m, ((P.map (Y i)) (y i)).toReal) *
        ((1 - η) * k - η * ∑ i : Fin m, ruzsaDistPMF (p (σ i)) (q_fib y i)) =
      (1 - η) * k - η * ∑ i : Fin m, condRuzsaDistRV (p (σ i)) id P hP (X' i) (Y i) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsY_sum, one_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : ∀ i : Fin m,
        ∑ y ∈ sY, (∏ j : Fin m, ((P.map (Y j)) (y j)).toReal) *
          (η * ruzsaDistPMF (p (σ i)) (q_fib y i)) =
        η * condRuzsaDistRV (p (σ i)) id P hP (X' i) (Y i) := fun i ↦ by
      rw [← hcond_each i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    simp_rw [hswap]
  rw [hlhs_expand] at hsum_weighted
  linarith only [hsum_weighted]

end ContrapositiveCond

section IndepAndMutualInfoHelpers

/-- Coordinatewise composition of a jointly independent tuple on a finitely supported space
remains jointly independent. -/
lemma areJointlyIndepRV_comp_coord {Ω ι β γ : Type*} [Fintype ι]
    {P : PMF Ω} (hP : IsFinSupp P) {X : ι → Ω → β} (h : AreJointlyIndepRV P X)
    (φ : ι → β → γ) : AreJointlyIndepRV P (fun i ω ↦ φ i (X i ω)) := by
  classical
  rw [areJointlyIndepRV_def]
  intro g
  let hp : ∀ i, IsFinSupp (P.map (X i)) := fun i ↦ hP.map (X i)
  have hlaw : (P.map fun ω i ↦ X i ω) = prodFinsetPMF hp := by
    refine PMF.ext fun f ↦ ?_
    rw [(areJointlyIndepRV_def _ _).mp h f, prodFinsetPMF_apply]
  have hcomp : (P.map fun ω i ↦ φ i (X i ω)) =
      (prodFinsetPMF hp).map (fun f i ↦ φ i (f i)) := by
    rw [← hlaw, PMF.map_comp]; rfl
  rw [hcomp, prodFinsetPMF_map_coord hp φ, prodFinsetPMF_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [PMF.map_comp]; rfl

/-- Symmetry of unconditional mutual information `mutualInfoRV`. -/
lemma mutualInfoRV_comm {Ω α β : Type*} {P : PMF Ω} (hP : IsFinSupp P) (X : Ω → α) (Y : Ω → β) :
    mutualInfoRV P Y X = mutualInfoRV P X Y := by
  rw [mutualInfoRV_def, mutualInfoRV_def]
  have hswap : entropyRV P (fun ω ↦ (Y ω, X ω)) = entropyRV P (fun ω ↦ (X ω, Y ω)) :=
    entropyRV_comp_of_injOn P hP (X := fun ω ↦ (X ω, Y ω))
      (f := ⇑(Equiv.prodComm α β)) (Equiv.prodComm α β).injective.injOn
  rw [hswap]; ring

private lemma areJointlyIndepRV_row {Ω ι κ β : Type*} [Fintype ι] [Fintype κ]
    {P : PMF Ω} {X : ι → κ → Ω → β}
    (hInd : AreJointlyIndepRV P (fun p : ι × κ ↦ X p.1 p.2)) (i : ι) :
    AreJointlyIndepRV P (fun j ω ↦ X i j ω) := by
  classical
  have hre := hInd.reindex (Equiv.sumCompl (fun p : ι × κ ↦ p.1 = i))
  rw [show (fun u ↦ (fun p : ι × κ ↦ X p.1 p.2) (Equiv.sumCompl (fun p : ι × κ ↦ p.1 = i) u)) =
    Sum.elim (fun u : {p : ι × κ // p.1 = i} ↦ X u.1.1 u.1.2)
      (fun u : {p : ι × κ // ¬ p.1 = i} ↦ X u.1.1 u.1.2) from
    funext fun u ↦ by cases u <;> rfl] at hre
  exact (areJointlyIndepRV_sum_elim_decomp hre).1.reindex
    { toFun := fun j ↦ ⟨(i, j), rfl⟩
      invFun := fun u ↦ u.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun u ↦ Subtype.ext (Prod.ext (Eq.symm u.2) rfl) }

private lemma areJointlyIndepRV_prod_sum_elim {Ω₁ Ω₂ ι κ β : Type*} [Fintype ι] [Fintype κ]
    {P₁ : PMF Ω₁} {P₂ : PMF Ω₂} {X : ι → Ω₁ → β} {Y : κ → Ω₂ → β}
    (hX : AreJointlyIndepRV P₁ X) (hY : AreJointlyIndepRV P₂ Y) :
    AreJointlyIndepRV (P₁.prod P₂)
      (Sum.elim (fun i u ↦ X i u.1) (fun j u ↦ Y j u.2)) := by
  classical
  rw [areJointlyIndepRV_def]
  intro g
  have hmap : ((P₁.prod P₂).map fun u v ↦
      Sum.elim (fun i u ↦ X i u.1) (fun j u ↦ Y j u.2) v u) g =
      (P₁.map fun ω₁ i ↦ X i ω₁) (fun i ↦ g (Sum.inl i)) *
      (P₂.map fun ω₂ j ↦ Y j ω₂) (fun j ↦ g (Sum.inr j)) := by
    rw [PMF.map_apply, PMF.map_apply, PMF.map_apply, tsum_prod', ← ENNReal.tsum_mul_right]
    refine tsum_congr fun ω₁ ↦ ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun ω₂ ↦ ?_
    have hiff : g = (fun v ↦ Sum.elim (fun i u ↦ X i u.1)
        (fun j u ↦ Y j u.2) v (ω₁, ω₂)) ↔
        (fun i ↦ g (Sum.inl i)) = (fun i ↦ X i ω₁) ∧
        (fun j ↦ g (Sum.inr j)) = (fun j ↦ Y j ω₂) :=
      ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun j ↦ congrFun h (Sum.inr j)⟩,
       fun ⟨h1, h2⟩ ↦ funext fun v ↦ by
         rcases v with i | j
         · exact congrFun h1 i
         · exact congrFun h2 j⟩
    by_cases h1 : g = (fun v ↦ Sum.elim (fun i u ↦ X i u.1)
        (fun j u ↦ Y j u.2) v (ω₁, ω₂))
    · simp [h1, PMF.prod_apply]
    · by_cases ha : (fun i ↦ g (Sum.inl i)) = (fun i ↦ X i ω₁)
      · have hb : ¬((fun j ↦ g (Sum.inr j)) = (fun j ↦ Y j ω₂)) :=
          fun hb ↦ h1 (hiff.mpr ⟨ha, hb⟩)
        simp [h1, ha, hb]
      · simp [h1, ha]
  rw [hmap, (areJointlyIndepRV_def _ _).mp hX, (areJointlyIndepRV_def _ _).mp hY,
    Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
    (Finset.prod_congr rfl fun j _ ↦ ?_)
  · rw [show Sum.elim (fun i (u : Ω₁ × Ω₂) ↦ X i u.1) (fun j u ↦ Y j u.2) (Sum.inl i) =
      X i ∘ Prod.fst from rfl, ← PMF.map_comp, map_fst_prod_pmf]
  · rw [show Sum.elim (fun i (u : Ω₁ × Ω₂) ↦ X i u.1) (fun j u ↦ Y j u.2) (Sum.inr j) =
      Y j ∘ Prod.snd from rfl, ← PMF.map_comp, map_snd_prod_pmf]

private lemma areJointlyIndepRV_prod_sum_elim_univ {Ω₁ Ω₂ ι κ β : Type*} [Fintype ι] [Fintype κ]
    {P₁ : PMF Ω₁} {P₂ : PMF Ω₂} {X : ι → Ω₁ → β} {Y : κ → Ω₂ → β}
    (hX : AreJointlyIndepRV P₁ X) (hY : AreJointlyIndepRV P₂ Y) :
    AreJointlyIndepRV (P₂.prod P₁)
      (Sum.elim (fun i : (Finset.univ : Finset ι) ↦ fun u : Ω₂ × Ω₁ ↦ X i.1 u.2)
        (fun j : (Finset.univ : Finset κ) ↦ fun u : Ω₂ × Ω₁ ↦ Y j.1 u.1)) := by
  let eSwap : (Finset.univ : Finset ι) ⊕ (Finset.univ : Finset κ) ≃ κ ⊕ ι :=
    { toFun := fun s ↦ match s with | Sum.inl i => Sum.inr i.1 | Sum.inr j => Sum.inl j.1
      invFun := fun s ↦ match s with
        | Sum.inl j => Sum.inr ⟨j, Finset.mem_univ j⟩
        | Sum.inr i => Sum.inl ⟨i, Finset.mem_univ i⟩
      left_inv := fun s ↦ by rcases s with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
      right_inv := fun s ↦ by rcases s with _ | _ <;> rfl }
  have hre := (areJointlyIndepRV_prod_sum_elim hY hX).reindex eSwap
  convert hre using 1
  funext s u
  rcases s with i | j <;> rfl

/-- Application of `ruzsaDistRV_add_sum_le` (`Lemma \label{lem:cool-dist-fact}` (i)) to
`Y = f (X i₀)` and a jointly independent tuple `X` summed over `Finset.univ`. -/
lemma ruzsaDistRV_map_add_sum_le {Ω G ι : Type*} [AddCommGroup G] [Fintype ι]
    {P : PMF Ω} (hP : IsFinSupp P)
    (X : ι → Ω → G) (hX : AreJointlyIndepRV P X) (i₀ : ι) (f : G → G) :
    ruzsaDistRV P (fun ω ↦ f (X i₀ ω)) P (fun ω ↦ ∑ i ∈ Finset.univ, X i ω) ≤
      ruzsaDistRV P (fun ω ↦ f (X i₀ ω)) P (X i₀) +
        (1 / 2 : ℝ) * (entropyRV P (fun ω ↦ ∑ i ∈ Finset.univ, X i ω) - entropyRV P (X i₀)) := by
  have hX_univ : AreJointlyIndepRV P (fun i : (Finset.univ : Finset ι) ↦ X i.1) := by
    let e : (Finset.univ : Finset ι) ≃ ι :=
      { toFun := Subtype.val
        invFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ rfl }
    exact hX.reindex e
  exact ruzsaDistRV_add_sum_le hP (fun ω ↦ f (X i₀ ω)) hP X (Finset.mem_univ i₀) hX_univ

end IndepAndMutualInfoHelpers

section KeyMutualInfoBound

variable {Ω G : Type*} [AddCommGroup G]

/-- **Row-sum vs. column-sum conditional mutual information bound** (`Proposition \label{key}`,
`\eqref{I-ineq}`): for $m \ge 2$ and jointly independent $G$-valued random variables $X_{i,j}$
($1 \le i, j \le m$) whose columns are permutations in distribution of $p = (p_i)_{i=1}^m$
supported in a set $S \ni 0$, assuming `NoMultidistDecrement p S η k` with $k = \mathrm{D}[p]$,
$$
  \mathbf{I}\!\left[\Bigl(\sum_{i=1}^m X_{i,j}\Bigr)_{j=1}^m :
    \Bigl(\sum_{j=1}^m X_{i,j}\Bigr)_{i=1}^m \,\middle|\,
    \sum_{i=1}^m \sum_{j=1}^m X_{i,j}\right]
  \le 2 \eta m \biggl(k + \sum_{i=1}^m \mathrm{d}[p_i; p_i]\biggr)
  \le 2 m (2 m + 1) \eta k.
$$ -/
theorem key_mutualInfo_bound {m : ℕ} (hm : 2 ≤ m)
    {p : Fin m → PMF G} (hp : ∀ i, IsFinSupp (p i))
    {S : Set G} (h0 : (0 : G) ∈ S)
    (hp_supp : ∀ i, ((p i).support : Set G) ⊆ S)
    {η k : ℝ} (hη : 0 < η) (hk : k = multidistPMF p)
    (hno : NoMultidistDecrement p S η k)
    {P : PMF Ω} (hP : IsFinSupp P) {X : Fin m → Fin m → Ω → G}
    (hInd : AreJointlyIndepRV P (fun q : Fin m × Fin m ↦ X q.1 q.2))
    (hcol : ∀ j : Fin m, ∃ σ : Equiv.Perm (Fin m), ∀ i : Fin m, P.map (X i j) = p (σ i)) :
    condMutualInfoRV P (fun ω j ↦ ∑ i, X i j ω) (fun ω i ↦ ∑ j, X i j ω)
      (fun ω ↦ ∑ i, ∑ j, X i j ω) ≤
      2 * η * (m : ℝ) * (k + ∑ i, ruzsaDistPMF (p i) (p i)) ∧
    condMutualInfoRV P (fun ω j ↦ ∑ i, X i j ω) (fun ω i ↦ ∑ j, X i j ω)
      (fun ω ↦ ∑ i, ∑ j, X i j ω) ≤
      2 * (m : ℝ) * (2 * (m : ℝ) + 1) * η * k := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hcor := cor_multid hm hP hInd
  have hX_supp : ∀ i j ω, ω ∈ P.support → X i j ω ∈ S := fun i j ω hω ↦ by
    obtain ⟨σ, hσ⟩ := hcol j
    have hmem : X i j ω ∈ (P.map (X i j)).support :=
      (PMF.mem_support_map_iff (X i j) P (X i j ω)).2 ⟨ω, hω, rfl⟩
    rw [hσ i] at hmem
    exact hp_supp (σ i) hmem
  have hm_le_m3 : m ≤ m ^ 3 := by
    have : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (by omega)
    nlinarith
  have h1_le_m3 : 1 ≤ m ^ 3 := le_trans (by omega : 1 ≤ m) hm_le_m3
  have hcol_multi : ∀ j : Fin m, multidistRV P (fun i ↦ X i j) = k := fun j ↦ by
    obtain ⟨σ, hσ⟩ := hcol j
    rw [multidistRV_apply, funext hσ, multidistPMF_reindex p (σ : Fin m ≃ Fin m), hk]
  let tailSumNat : Fin m → ℕ → Ω → G := fun i d ω ↦
    ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ d ≤ r.1), X i r ω
  let V : Fin m → Ω → G := fun i ω ↦ ∑ j, X i j ω
  have hAj : ∀ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 + 1 < m),
      multidistRV P (fun i ↦ X i j) -
        condMultidistRV P (fun i ↦ X i j) (fun i ↦ tailSumNat i j.1) ≤
      η * (k + ∑ i : Fin m,
        (ruzsaDistRV P (X i j) P (X i j) +
          (1 / 2 : ℝ) * (entropyRV P (tailSumNat i j.1) -
            entropyRV P (tailSumNat i (j.1 + 1))))) := by
    intro j _
    obtain ⟨σ, hσ⟩ := hcol j
    have hnd := noMultidistDecrement_cond_perm hno hP (fun i ↦ X i j) (fun i ↦ tailSumNat i j.1)
      (fun i ω hω ↦ iterSumSet_mono_nat h0 h1_le_m3
        (by rw [iterSumSet_one]; exact hX_supp i j ω hω)) σ
    rw [hcol_multi j]
    have hterm_i : ∀ i : Fin m,
        condRuzsaDistRV (p (σ i)) id P hP (X i j) (tailSumNat i j.1) ≤
          ruzsaDistRV P (X i j) P (X i j) +
            (1 / 2 : ℝ) * (entropyRV P (tailSumNat i j.1) -
              entropyRV P (tailSumNat i (j.1 + 1))) := fun i ↦ by
      have hind_tail : AreIndepRV P (X i j) (tailSumNat i (j.1 + 1)) := by
        have hnot : j ∉ Finset.univ.filter (fun r : Fin m ↦ j.1 + 1 ≤ r.1) := by simp
        have hraw := (areJointlyIndepRV_row hInd i).indep_eval_finset hP hnot (fun x : G ↦ x)
          (fun v ↦ ∑ r : Finset.univ.filter (fun r : Fin m ↦ j.1 + 1 ≤ r.1), v r)
        convert hraw using 2
        exact (Finset.sum_coe_sort _ (fun r ↦ X i r _)).symm
      have hrc9 := condRuzsaDistRV_add_right_le (hp (σ i)) hP
        (id : G → G) (X i j) (tailSumNat i (j.1 + 1)) hind_tail
      have hsum_tail : (fun ω ↦ X i j ω + tailSumNat i (j.1 + 1) ω) = tailSumNat i j.1 := by
        funext ω
        dsimp only [tailSumNat]
        have hsplit : Finset.univ.filter (fun r : Fin m ↦ j.1 ≤ r.1) =
            insert j (Finset.univ.filter (fun r : Fin m ↦ j.1 + 1 ≤ r.1)) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        rw [hsplit, Finset.sum_insert (by simp)]
      have hd_eq : ruzsaDistRV (p (σ i)) id P (X i j) = ruzsaDistRV P (X i j) P (X i j) := by
        rw [ruzsaDistRV_def, ruzsaDistRV_def, PMF.map_id, hσ i]
      rw [hsum_tail, hd_eq] at hrc9
      exact hrc9
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm_i i
    nlinarith only [hnd, hsum_le, hη]
  let jlast : Fin m := ⟨m - 1, by omega⟩
  have hB : multidistRV P (fun i ↦ X i jlast) - multidistRV P V ≤
      η * (k + ∑ i : Fin m,
        (ruzsaDistRV P (X i jlast) P (X i jlast) +
          (1 / 2 : ℝ) * (entropyRV P (V i) - entropyRV P (X i jlast)))) := by
    obtain ⟨σ, hσ⟩ := hcol jlast
    have hV_supp : ∀ i ω, ω ∈ P.support → V i ω ∈ iterSumSet (m ^ 3) S := fun i ω hω ↦ by
      have h1 : V i ω ∈ iterSumSet (Finset.univ.card * 1) S :=
        sum_mem_iterSumSet Finset.univ fun j _ ↦ by
          rw [iterSumSet_one]; exact hX_supp i j ω hω
      rw [Finset.card_fin, mul_one] at h1
      exact iterSumSet_mono_nat h0 hm_le_m3 h1
    have hnd := noMultidistDecrement_cond_perm hno hP V (fun _ (_ : Ω) ↦ ()) hV_supp σ
    rw [condMultidistRV_of_subsingleton] at hnd
    rw [hcol_multi jlast]
    have hterm_i : ∀ i : Fin m,
        condRuzsaDistRV (p (σ i)) id P hP (V i) (fun _ : Ω ↦ ()) ≤
          ruzsaDistRV P (X i jlast) P (X i jlast) +
            (1 / 2 : ℝ) * (entropyRV P (V i) - entropyRV P (X i jlast)) := fun i ↦ by
      have hd_eq : ruzsaDistRV (p (σ i)) id P (V i) = ruzsaDistRV P (X i jlast) P (V i) := by
        rw [ruzsaDistRV_def, ruzsaDistRV_def, PMF.map_id, hσ i]
      rw [condRuzsaDistRV_const, hd_eq]
      exact ruzsaDistRV_map_add_sum_le hP (fun j ω ↦ X i j ω)
        (areJointlyIndepRV_row hInd i) jlast (fun x ↦ x)
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm_i i
    nlinarith only [hnd, hsum_le, hη]
  have htelescope : ∀ i : Fin m,
      (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 + 1 < m),
        (entropyRV P (tailSumNat i j.1) - entropyRV P (tailSumNat i (j.1 + 1)))) =
      entropyRV P (V i) - entropyRV P (X i jlast) := by
    intro i
    have hsum_idx :
        (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 + 1 < m),
          (entropyRV P (tailSumNat i j.1) - entropyRV P (tailSumNat i (j.1 + 1)))) =
        ∑ d ∈ Finset.range (m - 1),
          (entropyRV P (tailSumNat i d) - entropyRV P (tailSumNat i (d + 1))) :=
      Finset.sum_bij (fun (j : Fin m) _ ↦ j.1)
        (fun j hj ↦ Finset.mem_range.mpr (by
          have hj' := (Finset.mem_filter.mp hj).2; omega))
        (fun j₁ _ j₂ _ h ↦ Fin.ext h)
        (fun d hd ↦ ⟨⟨d, by have hd' := Finset.mem_range.mp hd; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by dsimp only; have hd' := Finset.mem_range.mp hd; omega⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsum_idx, Finset.sum_range_sub']
    have h0_eq : tailSumNat i 0 = V i := by
      funext ω
      dsimp only [tailSumNat, V]
      rw [show Finset.univ.filter (fun r : Fin m ↦ (0 : ℕ) ≤ r.1) = Finset.univ from by ext r; simp]
    have hlast_eq : tailSumNat i (m - 1) = X i jlast := by
      funext ω
      dsimp only [tailSumNat, jlast]
      rw [show Finset.univ.filter (fun r : Fin m ↦ m - 1 ≤ r.1) = {⟨m - 1, by omega⟩} from
        by ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; have hr := r.2; omega, Finset.sum_singleton]
    rw [h0_eq, hlast_eq]
  have hcard_lt :
      ((Finset.univ.filter (fun j : Fin m ↦ j.1 + 1 < m)).card : ℝ) = (m : ℝ) - 1 := by
    have hcard_nat : (Finset.univ.filter (fun j : Fin m ↦ j.1 + 1 < m)).card = m - 1 := by
      rw [← Finset.card_range (m - 1)]
      exact Finset.card_bij (fun (j : Fin m) _ ↦ j.1)
        (fun j hj ↦ Finset.mem_range.mpr (by have hj' := (Finset.mem_filter.mp hj).2; omega))
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun d hd ↦ ⟨⟨d, by have hd' := Finset.mem_range.mp hd; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by dsimp only; have hd' := Finset.mem_range.mp hd; omega⟩, rfl⟩)
    rw [hcard_nat, Nat.cast_sub (by omega), Nat.cast_one]
  have hsum_Aj :
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 + 1 < m),
        (multidistRV P (fun i ↦ X i j) -
          condMultidistRV P (fun i ↦ X i j) (fun i ↦ tailSumNat i j.1)) ≤
      η * (((m : ℝ) - 1) * k +
        (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 + 1 < m),
          ∑ i : Fin m, ruzsaDistRV P (X i j) P (X i j)) +
        (1 / 2 : ℝ) * ∑ i : Fin m, (entropyRV P (V i) - entropyRV P (X i jlast))) := by
    refine (Finset.sum_le_sum hAj).trans_eq ?_
    rw [← Finset.mul_sum]; congr 1
    have hinner : ∀ j : Fin m,
        k + ∑ i : Fin m, (ruzsaDistRV P (X i j) P (X i j) +
          (1 / 2 : ℝ) * (entropyRV P (tailSumNat i j.1) - entropyRV P (tailSumNat i (j.1 + 1)))) =
        k + (∑ i : Fin m, ruzsaDistRV P (X i j) P (X i j)) +
          (1 / 2 : ℝ) * ∑ i : Fin m,
            (entropyRV P (tailSumNat i j.1) - entropyRV P (tailSumNat i (j.1 + 1))) := fun j ↦ by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_assoc]
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_lt,
      ← Finset.mul_sum]
    congr 2
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ htelescope i
  have hcol_diag : ∀ j : Fin m,
      ∑ i : Fin m, ruzsaDistRV P (X i j) P (X i j) =
        ∑ i : Fin m, ruzsaDistPMF (p i) (p i) := fun j ↦ by
    obtain ⟨σ, hσ⟩ := hcol j
    have hterm : ∀ i : Fin m, ruzsaDistRV P (X i j) P (X i j) =
        ruzsaDistPMF (p (σ i)) (p (σ i)) := fun i ↦ by
      rw [ruzsaDistRV_def, hσ i]
    simp_rw [hterm]
    exact Equiv.sum_comp (σ : Fin m ≃ Fin m) (fun i ↦ ruzsaDistPMF (p i) (p i))
  have hsum_all_j :
      (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 + 1 < m),
        ∑ i : Fin m, ruzsaDistRV P (X i j) P (X i j)) +
      (∑ i : Fin m, ruzsaDistRV P (X i jlast) P (X i jlast)) =
      (m : ℝ) * ∑ i : Fin m, ruzsaDistPMF (p i) (p i) := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun j : Fin m ↦ ∑ i : Fin m, ruzsaDistRV P (X i j) P (X i j))
      (Finset.mem_univ jlast)
    have herase : Finset.univ.erase jlast =
        Finset.univ.filter (fun j : Fin m ↦ j.1 + 1 < m) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_filter]
      rw [ne_eq, Fin.ext_iff]
      change j.1 ≠ m - 1 ↔ j.1 + 1 < m
      have hj := j.2; omega
    rw [← herase, add_comm, hsplit]
    simp_rw [hcol_diag, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hcol_ent : ∑ i : Fin m, entropyRV P (X i jlast) = ∑ i : Fin m, entropyPMF (p i) := by
    obtain ⟨σ, hσ⟩ := hcol jlast
    simp_rw [fun i ↦ show entropyRV P (X i jlast) = entropyPMF (p (σ i)) by
      rw [entropyRV_def, hσ i]]
    exact Equiv.sum_comp (σ : Fin m ≃ Fin m) (fun i ↦ entropyPMF (p i))
  let Q := prodFinsetPMF hp
  have hQ : IsFinSupp Q := isFinSupp_prodFinsetPMF hp
  let PQ := P.prod Q
  have hPQ : IsFinSupp PQ := hP.prod hQ
  have hVi_le : ∀ i : Fin m,
      entropyRV P (V i) ≤
        entropyPMF ((prodFinsetPMF hp).map fun x : Fin m → G ↦ ∑ j, x j) +
          ∑ j : Fin m, ruzsaDistPMF (p ((hcol j).choose i)) (p ((hcol j).choose i)) := by
    intro i
    let f_idx : Fin m → Fin m := fun j ↦ (hcol j).choose i
    have hf_law : ∀ j : Fin m, P.map (X i j) = p (f_idx j) := fun j ↦ (hcol j).choose_spec i
    let X_copy : Fin m → Ω × (Fin m → G) → G := fun j u ↦ u.2 j
    let Y_row : Fin m → Ω × (Fin m → G) → G := fun j u ↦ X i j u.1
    have hcool := entropyRV_sum_le_add_sum_add hPQ X_copy Y_row
      (s := Finset.univ) (t := Finset.univ) f_idx (fun _ _ ↦ Finset.mem_univ _)
      (areJointlyIndepRV_prod_sum_elim_univ
        (areJointlyIndepRV_prodFinsetPMF hp) (areJointlyIndepRV_row hInd i))
    have hV_pq : entropyRV PQ (fun u ↦ ∑ j ∈ Finset.univ, Y_row j u) = entropyRV P (V i) := by
      rw [entropyRV_def, show (fun u : Ω × (Fin m → G) ↦ ∑ j ∈ Finset.univ, Y_row j u) =
        V i ∘ Prod.fst from rfl, ← PMF.map_comp, map_fst_prod_pmf, ← entropyRV_def]
    have hS_pq : entropyRV PQ (fun u ↦ ∑ j ∈ Finset.univ, X_copy j u) =
        entropyPMF (Q.map fun x : Fin m → G ↦ ∑ j, x j) := by
      rw [entropyRV_def, show (fun u : Ω × (Fin m → G) ↦ ∑ j ∈ Finset.univ, X_copy j u) =
        (fun x : Fin m → G ↦ ∑ j, x j) ∘ Prod.snd from rfl, ← PMF.map_comp, map_snd_prod_pmf]
    have hadd_j : ∀ j : Fin m,
        entropyRV PQ (fun u ↦ Y_row j u + X_copy (f_idx j) u) - entropyRV PQ (X_copy (f_idx j)) =
          ruzsaDistPMF (p (f_idx j)) (p (f_idx j)) := fun j ↦ by
      have hind_pair : AreIndepRV PQ (Y_row j) (X_copy (f_idx j)) := by
        have h0 : AreIndepRV PQ Prod.fst Prod.snd := by
          rw [areIndepRV_def, map_fst_prod_pmf, map_snd_prod_pmf]
          exact PMF.map_id PQ
        exact h0.comp (X i j) (fun f : Fin m → G ↦ f (f_idx j))
      have hd := ruzsaDistRV_eq_of_indep hind_pair
      have hmap1 : PQ.map (Y_row j) = p (f_idx j) := by
        rw [show Y_row j = X i j ∘ Prod.fst from rfl, ← PMF.map_comp, map_fst_prod_pmf, hf_law j]
      have hmap2 : PQ.map (X_copy (f_idx j)) = p (f_idx j) := by
        rw [show X_copy (f_idx j) = (fun f : Fin m → G ↦ f (f_idx j)) ∘ Prod.snd from rfl,
          ← PMF.map_comp, map_snd_prod_pmf, prodFinsetPMF_map_eval hp (f_idx j)]
      rw [ruzsaDistRV_def, entropyRV_def PQ (Y_row j), entropyRV_def PQ (X_copy (f_idx j)),
        hmap1, hmap2] at hd
      have hent2 : entropyRV PQ (X_copy (f_idx j)) = entropyPMF (p (f_idx j)) := by
        rw [entropyRV_def, hmap2]
      linarith only [hd, hent2]
    rw [hV_pq, hS_pq] at hcool
    simp_rw [hadd_j] at hcool
    exact hcool
  have hsum_Vi : ∑ i : Fin m, entropyRV P (V i) - ∑ i : Fin m, entropyRV P (X i jlast) ≤
      (m : ℝ) * k + (m : ℝ) * ∑ i : Fin m, ruzsaDistPMF (p i) (p i) := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hVi_le i
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h1
    rw [Finset.sum_comm] at h1
    have hperm_j : ∀ j : Fin m,
        ∑ i : Fin m, ruzsaDistPMF (p ((hcol j).choose i)) (p ((hcol j).choose i)) =
          ∑ r : Fin m, ruzsaDistPMF (p r) (p r) := fun j ↦
      Equiv.sum_comp (((hcol j).choose : Fin m ≃ Fin m)) (fun r ↦ ruzsaDistPMF (p r) (p r))
    simp_rw [hperm_j, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h1
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hS_def : (m : ℝ) * entropyPMF (Q.map fun x : Fin m → G ↦ ∑ j, x j) -
        ∑ i : Fin m, entropyPMF (p i) = (m : ℝ) * k := by
      rw [hk, multidistPMF_eq hp, Fintype.card_fin]; dsimp only [Q]; field_simp [hm_ne]
    rw [hcol_ent]; linarith only [h1, hS_def]
  have hfirst : condMutualInfoRV P (fun ω j ↦ ∑ i, X i j ω) (fun ω i ↦ ∑ j, X i j ω)
      (fun ω ↦ ∑ i, ∑ j, X i j ω) ≤
      2 * η * (m : ℝ) * (k + ∑ i, ruzsaDistPMF (p i) (p i)) := by
    have hB' : multidistRV P (fun i ↦ X i jlast) - multidistRV P V ≤
        η * (k + (∑ i : Fin m, ruzsaDistRV P (X i jlast) P (X i jlast)) +
          (1 / 2 : ℝ) *
            (∑ i : Fin m, entropyRV P (V i) - ∑ i : Fin m, entropyRV P (X i jlast))) := by
      refine hB.trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, add_assoc]
    have hAj' :
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 + 1 < m),
          (multidistRV P (fun i ↦ X i j) -
            condMultidistRV P (fun i ↦ X i j) (fun i ↦ tailSumNat i j.1)) ≤
        η * (((m : ℝ) - 1) * k +
          (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 + 1 < m),
            ∑ i : Fin m, ruzsaDistRV P (X i j) P (X i j)) +
          (1 / 2 : ℝ) *
            (∑ i : Fin m, entropyRV P (V i) - ∑ i : Fin m, entropyRV P (X i jlast))) := by
      refine hsum_Aj.trans_eq ?_
      rw [Finset.sum_sub_distrib]
    have hmul_all := congrArg (η * ·) hsum_all_j
    have hmul_vi := mul_le_mul_of_nonneg_left hsum_Vi hη.le
    nlinarith only [hcor, hAj', hB', hmul_all, hmul_vi]
  have hself_le : ∑ i : Fin m, ruzsaDistPMF (p i) (p i) ≤ 2 * (m : ℝ) * k := by
    have h1 := sum_ruzsaDist_self_le_two_mul_multidist (by simpa using hm) hQ
      (fun i (f : Fin m → G) ↦ f i)
    have hterm : ∀ i : Fin m,
        ruzsaDistRV Q (fun f : Fin m → G ↦ f i) Q (fun f : Fin m → G ↦ f i) =
          ruzsaDistPMF (p i) (p i) := fun i ↦ by
      rw [ruzsaDistRV_def, prodFinsetPMF_map_eval hp i]
    have hmulti_q : multidistRV Q (fun i (f : Fin m → G) ↦ f i) = k := by
      rw [multidistRV_apply, hk]
      congr 1; funext i; exact prodFinsetPMF_map_eval hp i
    simp_rw [hterm, hmulti_q] at h1
    simpa using h1
  refine ⟨hfirst, ?_⟩
  have hm_nonneg : (0 : ℝ) ≤ 2 * η * (m : ℝ) := by
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith only [hη, this]
  nlinarith only [hfirst, hself_le, hm_nonneg]

end KeyMutualInfoBound

end Papers.arxiv_2404_02244

end
