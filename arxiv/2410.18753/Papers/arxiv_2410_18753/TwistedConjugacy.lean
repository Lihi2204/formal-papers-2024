module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Evetts, Maarten Lathouwers, "Twisted
   conjugacy growth series of virtually abelian groups", arXiv:2410.18753,
   https://arxiv.org/abs/2410.18753, DOI: https://doi.org/10.1112/blms.70165. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18753.MinimalReps
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Order.PiLex

/-!
# Twisted Conjugacy Growth Series of Virtually Abelian Groups (Theorem A)

This module completes the formalization of Section 4 of Evetts and Lathouwers, *Twisted conjugacy
growth series of virtually abelian groups* (`arXiv:2410.18753`), entirely under standard Lean
axioms:

- **Right `G/N`-action on permissible tuples (`rightTransAct`, `actPatternTuple`, `actWordTuple`,
  `act_isPermissible`, `act_mem_tupleCSet`, `exists_act_eq_of_isTwistedConj`)**: The finite quotient
  `G/N` acts on the permissible tuples `(πs, vs)` with `vs ∈ C(πs)`, and two permissible tuples
  represent the same `φ`-twisted conjugacy class if and only if they lie in the same `G/N`-orbit.
- **Lexicographic canonicalization (`IsCanonicalPermissible`, `canonicalPermissibleTuples`,
  `canonicalTupleCDesc`, `canonicalTupleCSet`, `existsUnique_canonicalTupleCSet`,
  `canonicalTupleCSet_pairwise_disjoint`)**: Choosing the lexicographically minimal pattern tuple
  in each `G/N`-orbit and the lexicographically minimal coordinate vector in each stabilizer orbit
  yields computable polyhedral slices that parametrize `MonoidHom.TwistedConjClasses φ` bijectively.
- **Theorem A (`twistedConjGrowthNRational`, `eval_twistedConjGrowthNRational`,
  `toPolyPair_twistedConjGrowthNRational`, `twistedConjGrowthSeries_isNRational`)**: Explicit
  `ℕ`-rational expression, rational polynomial pair, and abstract `ℕ`-rationality of the weighted
  `φ`-twisted conjugacy growth series of every finitely generated virtually abelian group.
- **Counterexample to uncanonicalized uniqueness (`counterexample_thm_mainthm_R0_uniqueness`)**:
  On the infinite dihedral group `DihedralGroup 0` with `φ = id`, two distinct tuples in
  `C(ε, ε, ε, ε)` represent the same conjugacy class `[r 2]_id`, demonstrating the necessity of the
  stabilizer-orbit canonicalization above.
-/

public section

namespace Papers.arxiv_2410_18753

/-! ### Part 1: Right `G/N`-Action on Pattern Tuples and `tupleCSet` Orbits -/

namespace VirtuallyAbelianPresentation

variable (P : VirtuallyAbelianPresentation)

/-- Right action of the transversal index `k` on `j` induced by `t_j * t_k ∈ ℤ^n · t_{j · k}`. -/
def rightTransAct (k j : Fin P.index) : Fin P.index :=
  (P.transMul j k).transIdx

/-- Unfolding identity for `rightTransAct`. -/
@[simp, grind =]
theorem rightTransAct_apply (k j : Fin P.index) :
    P.rightTransAct k j = (P.transMul j k).transIdx := by rfl

/-- Right `G/N`-action on `D`-tuples of patterns: `(k · πs)_j = πs_{j · k}`. -/
@[expose] def actPatternTuple (k : Fin P.index)
    (πs : Fin P.index → List (Fin P.yGenList.length)) :
    Fin P.index → List (Fin P.yGenList.length) :=
  fun j ↦ πs (P.rightTransAct k j)

/-- Evaluation of `actPatternTuple`. -/
@[simp, grind =]
theorem actPatternTuple_apply (k : Fin P.index)
    (πs : Fin P.index → List (Fin P.yGenList.length)) (j : Fin P.index) :
    P.actPatternTuple k πs j = πs (P.rightTransAct k j) := by rfl

/-- Right `G/N`-action on tuples of patterned-word exponent vectors. -/
def actWordTuple (k : Fin P.index) (πs : Fin P.index → List (Fin P.yGenList.length))
    (vs : (j : Fin P.index) → Fin (P.patternDim (πs j)) → ℕ) :
    (j : Fin P.index) → Fin (P.patternDim (P.actPatternTuple k πs j)) → ℕ :=
  fun j ↦ vs (P.rightTransAct k j)

/-- Evaluation of `actWordTuple`. -/
@[simp, grind =]
theorem actWordTuple_apply (k : Fin P.index) (πs : Fin P.index → List (Fin P.yGenList.length))
    (vs : (j : Fin P.index) → Fin (P.patternDim (πs j)) → ℕ) (j : Fin P.index) :
    P.actWordTuple k πs vs j = vs (P.rightTransAct k j) := by rfl

end VirtuallyAbelianPresentation

namespace Realizes

variable {P : VirtuallyAbelianPresentation} {G : Type*} [Group G]
  {φ : G →* G} {S : Finset G} {ω : S → ℕ+}

/-- Under a realization, `P.rightTransAct k j` equals `transIdx (t_j * t_k)`. -/
theorem rightTransAct_eq_transIdx (R : Realizes P G φ S ω) (k j : Fin P.index) :
    P.rightTransAct k j = R.decomp.transIdx (R.decomp.trans j * R.decomp.trans k) := by
  rw [P.rightTransAct_apply, ← R.evalNF_transMul, SubgroupTransversal.transIdx_apply,
    R.decomp.normalForm_evalNF]

/-- Under a realization, `t_{j · k} = transRep (t_j * t_k)`. -/
theorem trans_rightTransAct (R : Realizes P G φ S ω) (k j : Fin P.index) :
    R.decomp.trans (P.rightTransAct k j) =
      R.decomp.transRep (R.decomp.trans j * R.decomp.trans k) := by
  rw [R.rightTransAct_eq_transIdx, SubgroupTransversal.transRep_apply]

/-- Identity law on the left: `rightTransAct 0 j = j`. -/
theorem rightTransAct_zeroTrans_left (R : Realizes P G φ S ω) (j : Fin P.index) :
    P.rightTransAct P.zeroTrans j = j := by
  rw [R.rightTransAct_eq_transIdx, R.trans_zeroTrans, mul_one, R.decomp.transIdx_trans]

/-- Identity law on the right: `rightTransAct k 0 = k`. -/
theorem rightTransAct_zeroTrans_right (R : Realizes P G φ S ω) (k : Fin P.index) :
    P.rightTransAct k P.zeroTrans = k := by
  rw [R.rightTransAct_eq_transIdx, R.trans_zeroTrans, one_mul, R.decomp.transIdx_trans]

/-- Associativity of `rightTransAct`: `(j · k₂) · k₁ = j · (k₂ · k₁)`. -/
theorem rightTransAct_rightTransAct (R : Realizes P G φ S ω) (k₁ k₂ j : Fin P.index) :
    P.rightTransAct k₁ (P.rightTransAct k₂ j) =
      P.rightTransAct (P.rightTransAct k₁ k₂) j := by
  rw [R.rightTransAct_eq_transIdx, R.rightTransAct_eq_transIdx (P.rightTransAct k₁ k₂),
    R.decomp.transIdx_eq_iff]
  have h1 : R.decomp.trans (P.rightTransAct k₂ j) =
      (R.decomp.evalCoords (P.transMul j k₂).coords)⁻¹ *
        (R.decomp.trans j * R.decomp.trans k₂) := by
    have hev := R.evalNF_transMul j k₂
    rw [SubgroupTransversal.evalNF_apply] at hev
    rw [P.rightTransAct_apply, ← hev]; group
  have h2 : R.decomp.trans (P.rightTransAct k₁ k₂) =
      (R.decomp.evalCoords (P.transMul k₂ k₁).coords)⁻¹ *
        (R.decomp.trans k₂ * R.decomp.trans k₁) := by
    have hev := R.evalNF_transMul k₂ k₁
    rw [SubgroupTransversal.evalNF_apply] at hev
    rw [P.rightTransAct_apply, ← hev]; group
  rw [h1, h2]
  have hcalc :
      ((R.decomp.evalCoords (P.transMul j k₂).coords)⁻¹ *
        (R.decomp.trans j * R.decomp.trans k₂) * R.decomp.trans k₁) *
      (R.decomp.trans j *
        ((R.decomp.evalCoords (P.transMul k₂ k₁).coords)⁻¹ *
          (R.decomp.trans k₂ * R.decomp.trans k₁)))⁻¹ =
      (R.decomp.evalCoords (P.transMul j k₂).coords)⁻¹ *
        (R.decomp.trans j * R.decomp.evalCoords (P.transMul k₂ k₁).coords *
          (R.decomp.trans j)⁻¹) := by group
  rw [hcalc]
  exact R.decomp.subgroup.mul_mem
    (R.decomp.subgroup.inv_mem (R.decomp.evalCoords_mem _))
    (R.decomp.normal.conj_mem _ (R.decomp.evalCoords_mem _) (R.decomp.trans j))

/-- Right inverse law: `rightTransAct (invTransIdx k) k = 0`. -/
theorem rightTransAct_invTransIdx_left (R : Realizes P G φ S ω) (k : Fin P.index) :
    P.rightTransAct (P.invTransIdx k) k = P.zeroTrans := by
  rw [P.rightTransAct_apply, R.transIdx_transMul_invTransIdx, R.idTrans_eq_zeroTrans]

/-- Left inverse law: `rightTransAct k (invTransIdx k) = 0`. -/
theorem rightTransAct_invTransIdx_right (R : Realizes P G φ S ω) (k : Fin P.index) :
    P.rightTransAct k (P.invTransIdx k) = P.zeroTrans := by
  rw [R.rightTransAct_eq_transIdx]
  have hmul : R.decomp.trans k * R.decomp.trans (P.invTransIdx k) ∈ R.decomp.subgroup := by
    rw [← R.evalNF_transMul, SubgroupTransversal.evalNF_apply,
      R.transIdx_transMul_invTransIdx, R.idTrans_eq_zeroTrans, R.trans_zeroTrans, mul_one]
    exact R.decomp.evalCoords_mem _
  have hcomm : R.decomp.trans (P.invTransIdx k) * R.decomp.trans k ∈ R.decomp.subgroup := by
    have hconj := R.decomp.normal.conj_mem' _ hmul (R.decomp.trans k)
    simpa [mul_assoc] using hconj
  have h1 := (R.decomp.transIdx_eq_iff (R.decomp.trans (P.invTransIdx k) * R.decomp.trans k) 1).mpr
    (by simpa using hcomm)
  rwa [R.decomp.transIdx_one, R.decomp_idTrans_eq_zeroTrans] at h1

/-- Cancellation law: `rightTransAct (invTransIdx k) (rightTransAct k j) = j`. -/
theorem rightTransAct_invTransIdx_cancel_left (R : Realizes P G φ S ω) (k j : Fin P.index) :
    P.rightTransAct (P.invTransIdx k) (P.rightTransAct k j) = j := by
  rw [R.rightTransAct_rightTransAct, R.rightTransAct_invTransIdx_left,
    R.rightTransAct_zeroTrans_left]

/-- Cancellation law: `rightTransAct k (rightTransAct (invTransIdx k) j) = j`. -/
theorem rightTransAct_invTransIdx_cancel_right (R : Realizes P G φ S ω) (k j : Fin P.index) :
    P.rightTransAct k (P.rightTransAct (P.invTransIdx k) j) = j := by
  rw [R.rightTransAct_rightTransAct, R.rightTransAct_invTransIdx_right,
    R.rightTransAct_zeroTrans_left]

/-- Shifting a twisted-conjugacy coset family across `t_k`: if `h ∈ {}^{N t_k, φ} {g}`, then
`${}^{N t_j, \varphi} \{h\} = {}^{N t_{j \cdot k}, \varphi} \{g\}` for every `j`. -/
theorem twistedConjSet_trans_eq_rightTransAct (R : Realizes P G φ S ω)
    (k j : Fin P.index) {g h : G}
    (hh : h ∈ twistedConjSet φ
      {y : G | ∃ x ∈ R.decomp.subgroup, y = x * R.decomp.trans k} {g}) :
    twistedConjSet φ {y : G | ∃ x ∈ R.decomp.subgroup, y = x * R.decomp.trans j} {h} =
      twistedConjSet φ
        {y : G | ∃ x ∈ R.decomp.subgroup, y = x * R.decomp.trans (P.rightTransAct k j)} {g} := by
  obtain ⟨_, ⟨x₀, hx₀, rfl⟩, rfl⟩ := (mem_twistedConjSet_singleton_iff φ _ g h).mp hh
  let c : G := R.decomp.evalCoords (P.transMul j k).coords
  have hcN : c ∈ R.decomp.subgroup := R.decomp.evalCoords_mem _
  have htjtk : R.decomp.trans j * R.decomp.trans k =
      c * R.decomp.trans (P.rightTransAct k j) := by
    have hev := R.evalNF_transMul j k
    rw [SubgroupTransversal.evalNF_apply] at hev
    exact hev.symm
  have hconjx₀ : R.decomp.trans j * x₀ * (R.decomp.trans j)⁻¹ ∈ R.decomp.subgroup :=
    R.decomp.normal.conj_mem x₀ hx₀ (R.decomp.trans j)
  ext y
  simp only [mem_twistedConjSet_singleton_iff]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    let u : G := x * (R.decomp.trans j * x₀ * (R.decomp.trans j)⁻¹) * c
    have huN : u ∈ R.decomp.subgroup :=
      R.decomp.subgroup.mul_mem (R.decomp.subgroup.mul_mem hx hconjx₀) hcN
    have hprod : x * R.decomp.trans j * (x₀ * R.decomp.trans k) =
        u * R.decomp.trans (P.rightTransAct k j) := by
      dsimp only [u]
      calc x * R.decomp.trans j * (x₀ * R.decomp.trans k)
          = x * (R.decomp.trans j * x₀ * (R.decomp.trans j)⁻¹) *
              (R.decomp.trans j * R.decomp.trans k) := by group
        _ = x * (R.decomp.trans j * x₀ * (R.decomp.trans j)⁻¹) *
              (c * R.decomp.trans (P.rightTransAct k j)) := by rw [htjtk]
        _ = _ := by group
    refine ⟨u * R.decomp.trans (P.rightTransAct k j), ⟨u, huN, rfl⟩, ?_⟩
    rw [← hprod, map_mul, mul_inv_rev]; group
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    let x : G := z * c⁻¹ * (R.decomp.trans j * x₀ * (R.decomp.trans j)⁻¹)⁻¹
    have hxN : x ∈ R.decomp.subgroup :=
      R.decomp.subgroup.mul_mem
        (R.decomp.subgroup.mul_mem hz (R.decomp.subgroup.inv_mem hcN))
        (R.decomp.subgroup.inv_mem hconjx₀)
    have hprod : x * R.decomp.trans j * (x₀ * R.decomp.trans k) =
        z * R.decomp.trans (P.rightTransAct k j) := by
      dsimp only [x]
      calc z * c⁻¹ * (R.decomp.trans j * x₀ * (R.decomp.trans j)⁻¹)⁻¹ * R.decomp.trans j *
              (x₀ * R.decomp.trans k)
          = z * c⁻¹ * (R.decomp.trans j * R.decomp.trans k) := by group
        _ = z * c⁻¹ * (c * R.decomp.trans (P.rightTransAct k j)) := by rw [htjtk]
        _ = z * R.decomp.trans (P.rightTransAct k j) := by group
    refine ⟨x * R.decomp.trans j, ⟨x, hxN, rfl⟩, ?_⟩
    have hφ : φ (x * R.decomp.trans j) * φ (x₀ * R.decomp.trans k) =
        φ (z * R.decomp.trans (P.rightTransAct k j)) := by rw [← map_mul, hprod]
    calc x * R.decomp.trans j * (x₀ * R.decomp.trans k * g * (φ (x₀ * R.decomp.trans k))⁻¹) *
            (φ (x * R.decomp.trans j))⁻¹
        = (x * R.decomp.trans j * (x₀ * R.decomp.trans k)) * g *
            (φ (x * R.decomp.trans j) * φ (x₀ * R.decomp.trans k))⁻¹ := by
          rw [mul_inv_rev]; group
      _ = z * R.decomp.trans (P.rightTransAct k j) * g *
            (φ (z * R.decomp.trans (P.rightTransAct k j)))⁻¹ := by rw [hprod, hφ]

/-- Action on pattern tuples preserves permissibility whenever `C(πs)` is nonempty. -/
theorem act_isPermissible (R : Realizes P G φ S ω)
    {πs : Fin P.index → List (Fin P.yGenList.length)} (hperm : P.IsPermissible πs)
    {vs : (j : Fin P.index) → Fin (P.patternDim (πs j)) → ℕ} (hvs : vs ∈ P.tupleCSet πs)
    (k : Fin P.index) :
    P.IsPermissible (P.actPatternTuple k πs) := by
  have htw := ((R.mem_tupleCSet_iff_twistedConj hperm vs).mp hvs).2
  rw [P.isPermissible_iff]
  refine ⟨fun j ↦ ((P.isPermissible_iff πs).mp hperm).1 (P.rightTransAct k j), fun j ↦ ?_⟩
  have hmem :
      R.decomp.evalNF
          (P.evalPatternedWord (πs (P.rightTransAct k j)) (vs (P.rightTransAct k j))) ∈
        twistedConjSet φ {y : G | ∃ x ∈ R.decomp.subgroup, y = x * R.decomp.trans j}
          {R.decomp.evalNF (P.evalPatternedWord (πs k) (vs k))} := by
    rw [R.twistedConjSet_trans_eq_rightTransAct k j (htw k)]
    exact htw (P.rightTransAct k j)
  have hti := ((mem_twistedConjSet_coset_iff R.decomp φ j _ _).mp hmem).1
  rw [P.actPatternTuple_apply, R.rightTransAct_zeroTrans_right, P.actPatternTuple_apply]
  have htr_k : R.decomp.transRep (R.decomp.evalNF (P.evalPatternedWord (πs k) (vs k))) =
      R.decomp.trans (P.patternTrans (πs k)) := by
    rw [SubgroupTransversal.transRep_apply, SubgroupTransversal.transIdx_apply,
      R.decomp.normalForm_evalNF, R.evalPatternedWord_eq]
  have hti_lhs :
      R.decomp.transIdx (R.decomp.evalNF
          (P.evalPatternedWord (πs (P.rightTransAct k j)) (vs (P.rightTransAct k j)))) =
        P.patternTrans (πs (P.rightTransAct k j)) := by
    rw [SubgroupTransversal.transIdx_apply, R.decomp.normalForm_evalNF, R.evalPatternedWord_eq]
  rw [hti_lhs, htr_k, ← R.evalNF_twistedConjTransNF, SubgroupTransversal.transIdx_apply,
    R.decomp.normalForm_evalNF] at hti
  exact hti.symm

/-- The `0`-th component of `(k · πs, k · vs)` evaluates to the `k`-th component of `(πs, vs)`. -/
theorem evalNF_actWordTuple_zeroTrans (R : Realizes P G φ S ω)
    (k : Fin P.index) (πs : Fin P.index → List (Fin P.yGenList.length))
    (vs : (j : Fin P.index) → Fin (P.patternDim (πs j)) → ℕ) :
    R.decomp.evalNF
        (P.evalPatternedWord (P.actPatternTuple k πs P.zeroTrans)
          (P.actWordTuple k πs vs P.zeroTrans)) =
      R.decomp.evalNF (P.evalPatternedWord (πs k) (vs k)) := by
  have hgen : ∀ a b : Fin P.index, a = b →
      R.decomp.evalNF (P.evalPatternedWord (πs a) (vs a)) =
        R.decomp.evalNF (P.evalPatternedWord (πs b) (vs b)) := by
    rintro a _ rfl; rfl
  exact hgen _ _ (R.rightTransAct_zeroTrans_right k)

/-- Orbit closure of `tupleCSet`: the `G/N`-action maps `C(πs)` into `C(k · πs)`. -/
theorem act_mem_tupleCSet (R : Realizes P G φ S ω)
    {πs : Fin P.index → List (Fin P.yGenList.length)} (hperm : P.IsPermissible πs)
    {vs : (j : Fin P.index) → Fin (P.patternDim (πs j)) → ℕ} (hvs : vs ∈ P.tupleCSet πs)
    (k : Fin P.index) :
    P.actWordTuple k πs vs ∈ P.tupleCSet (P.actPatternTuple k πs) := by
  have htw := (R.mem_tupleCSet_iff_twistedConj hperm vs).mp hvs
  rw [R.mem_tupleCSet_iff_twistedConj (R.act_isPermissible hperm hvs k)]
  refine ⟨fun j ↦ htw.1 (P.rightTransAct k j), fun j ↦ ?_⟩
  rw [R.evalNF_actWordTuple_zeroTrans, R.twistedConjSet_trans_eq_rightTransAct k j (htw.2 k)]
  exact htw.2 (P.rightTransAct k j)

/-- Orbit transitivity on a twisted conjugacy class: any two permissible tuples in `C(πs₁)` and
`C(πs₂)` representing the same `φ`-twisted conjugacy class lie in the same `G/N`-orbit. -/
theorem exists_act_eq_of_isTwistedConj (R : Realizes P G φ S ω)
    (hgen : Submonoid.closure (S : Set G) = ⊤)
    {πs₁ πs₂ : Fin P.index → List (Fin P.yGenList.length)}
    (hperm₁ : P.IsPermissible πs₁) (hperm₂ : P.IsPermissible πs₂)
    {vs₁ : (j : Fin P.index) → Fin (P.patternDim (πs₁ j)) → ℕ}
    {vs₂ : (j : Fin P.index) → Fin (P.patternDim (πs₂ j)) → ℕ}
    (hvs₁ : vs₁ ∈ P.tupleCSet πs₁) (hvs₂ : vs₂ ∈ P.tupleCSet πs₂)
    (htc : MonoidHom.IsTwistedConj φ
      (R.decomp.evalNF (P.evalPatternedWord (πs₁ P.zeroTrans) (vs₁ P.zeroTrans)))
      (R.decomp.evalNF (P.evalPatternedWord (πs₂ P.zeroTrans) (vs₂ P.zeroTrans)))) :
    ∃ k : Fin P.index,
      (⟨πs₂, vs₂⟩ : Σ πs : Fin P.index → List (Fin P.yGenList.length),
        (j : Fin P.index) → Fin (P.patternDim (πs j)) → ℕ) =
      ⟨P.actPatternTuple k πs₁, P.actWordTuple k πs₁ vs₁⟩ := by
  have hmemU :
      R.decomp.evalNF (P.evalPatternedWord (πs₂ P.zeroTrans) (vs₂ P.zeroTrans)) ∈
        ⋃ k : Fin P.index,
          twistedConjSet φ {y : G | ∃ x ∈ R.decomp.subgroup, y = x * R.decomp.trans k}
            {R.decomp.evalNF (P.evalPatternedWord (πs₁ P.zeroTrans) (vs₁ P.zeroTrans))} := by
    rw [← twistedConj_eq_iUnion_twistedConjSet R.decomp φ]; exact htc
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmemU
  refine ⟨k, R.tupleCSet_unique_of_same_coset_family hgen hperm₂
    (R.act_isPermissible hperm₁ hvs₁ k) hvs₂ (R.act_mem_tupleCSet hperm₁ hvs₁ k) fun j ↦ ?_⟩
  rw [R.evalNF_actWordTuple_zeroTrans,
    R.twistedConjSet_trans_eq_rightTransAct k j hk,
    R.twistedConjSet_trans_eq_rightTransAct k j
      (((R.mem_tupleCSet_iff_twistedConj hperm₁ vs₁).mp hvs₁).2 k)]

end Realizes

/-! ### Part 2: Lexicographic Canonicalization `R_can` and `C_can(πs)` -/

private theorem toLex_le_iff {m : ℕ} {α : Type*} [LinearOrder α] (a b : Fin m → α) :
    toLex a ≤ toLex b ↔
      a = b ∨ ∃ i : Fin m, (∀ j < i, a j = b j) ∧ a i < b i := by
  rw [le_iff_eq_or_lt, toLex.injective.eq_iff]
  rfl

private theorem toLex_natCast_le_iff {m : ℕ} (a b : Fin m → ℕ) :
    toLex (fun i : Fin m ↦ (a i : ℤ)) ≤ toLex (fun i : Fin m ↦ (b i : ℤ)) ↔
      toLex a ≤ toLex b := by
  rw [toLex_le_iff, toLex_le_iff]
  constructor
  · rintro (heq | ⟨i, hprev, hlt⟩)
    · exact Or.inl (funext fun j ↦ Int.ofNat.inj (congrFun heq j))
    · exact Or.inr ⟨i, fun j hj ↦ Int.ofNat.inj (hprev j hj), Int.ofNat_lt.mp hlt⟩
  · rintro (rfl | ⟨i, hprev, hlt⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨i, fun j hj ↦ congrArg Nat.cast (hprev j hj), Int.ofNat_lt.mpr hlt⟩

namespace VirtuallyAbelianPresentation

variable (P : VirtuallyAbelianPresentation)

/-- Key vector `(idxOf (πs 0), …, idxOf (πs (D - 1)))` indexing a `D`-tuple of patterns. -/
def patternTupleKey (πs : Fin P.index → List (Fin P.yGenList.length)) : Fin P.index → ℕ :=
  fun j ↦ P.allPatterns.idxOf (πs j)

/-- Evaluation of `patternTupleKey`. -/
@[simp, grind =]
theorem patternTupleKey_apply (πs : Fin P.index → List (Fin P.yGenList.length))
    (j : Fin P.index) :
    P.patternTupleKey πs j = P.allPatterns.idxOf (πs j) := by rfl

/-- Computable lexicographic total preorder on `D`-tuples of patterns. -/
def patternTupleLe (πs₁ πs₂ : Fin P.index → List (Fin P.yGenList.length)) : Prop :=
  toLex (P.patternTupleKey πs₁) ≤ toLex (P.patternTupleKey πs₂)

/-- Unfolding characterization of `patternTupleLe`. -/
theorem patternTupleLe_iff (πs₁ πs₂ : Fin P.index → List (Fin P.yGenList.length)) :
    P.patternTupleLe πs₁ πs₂ ↔
      toLex (P.patternTupleKey πs₁) ≤ toLex (P.patternTupleKey πs₂) := Iff.rfl

/-- Computable decidability of `patternTupleLe`. -/
instance instDecidableRelPatternTupleLe : DecidableRel P.patternTupleLe := fun πs₁ πs₂ ↦
  decidable_of_iff
    (P.patternTupleKey πs₁ = P.patternTupleKey πs₂ ∨
      ∃ j : Fin P.index,
        (∀ i < j, P.patternTupleKey πs₁ i = P.patternTupleKey πs₂ i) ∧
        P.patternTupleKey πs₁ j < P.patternTupleKey πs₂ j)
    (by
      change (_ ∨ _) ↔ toLex (P.patternTupleKey πs₁) ≤ toLex (P.patternTupleKey πs₂)
      rw [le_iff_eq_or_lt, toLex.injective.eq_iff]
      rfl)

/-- Reflexivity of `patternTupleLe`. -/
theorem patternTupleLe_refl (πs : Fin P.index → List (Fin P.yGenList.length)) :
    P.patternTupleLe πs πs := le_rfl

/-- Transitivity of `patternTupleLe`. -/
theorem patternTupleLe_trans
    {πs₁ πs₂ πs₃ : Fin P.index → List (Fin P.yGenList.length)}
    (h₁₂ : P.patternTupleLe πs₁ πs₂) (h₂₃ : P.patternTupleLe πs₂ πs₃) :
    P.patternTupleLe πs₁ πs₃ := le_trans h₁₂ h₂₃

/-- Totality of `patternTupleLe`. -/
theorem patternTupleLe_total (πs₁ πs₂ : Fin P.index → List (Fin P.yGenList.length)) :
    P.patternTupleLe πs₁ πs₂ ∨ P.patternTupleLe πs₂ πs₁ := le_total _ _

/-- Antisymmetry of `patternTupleLe` on tuples whose entries lie in `P.allPatterns`. -/
theorem patternTupleLe_antisymm
    {πs₁ πs₂ : Fin P.index → List (Fin P.yGenList.length)}
    (h₁ : ∀ j : Fin P.index, πs₁ j ∈ P.allPatterns)
    (h₁₂ : P.patternTupleLe πs₁ πs₂) (h₂₁ : P.patternTupleLe πs₂ πs₁) :
    πs₁ = πs₂ := by
  have hkey : P.patternTupleKey πs₁ = P.patternTupleKey πs₂ :=
    toLex.injective (le_antisymm h₁₂ h₂₁)
  funext j
  exact (List.idxOf_inj (h₁ j)).mp (congrFun hkey j)

/-- A `D`-tuple of patterns is *canonical permissible* if it is permissible and lexicographically
minimal in its `G/N`-orbit. -/
def IsCanonicalPermissible (πs : Fin P.index → List (Fin P.yGenList.length)) : Prop :=
  P.IsPermissible πs ∧ ∀ k : Fin P.index, P.patternTupleLe πs (P.actPatternTuple k πs)

/-- Unfolding characterization of `IsCanonicalPermissible`. -/
theorem isCanonicalPermissible_iff (πs : Fin P.index → List (Fin P.yGenList.length)) :
    P.IsCanonicalPermissible πs ↔
      P.IsPermissible πs ∧
      ∀ k : Fin P.index, P.patternTupleLe πs (P.actPatternTuple k πs) := Iff.rfl

/-- Computable decidability of `IsCanonicalPermissible`. -/
instance instDecidablePredIsCanonicalPermissible : DecidablePred P.IsCanonicalPermissible :=
  fun πs ↦ decidable_of_iff' _ (P.isCanonicalPermissible_iff πs)

/-- Computable duplicate-free list `R_can` of all canonical permissible pattern tuples. -/
def canonicalPermissibleTuples : List (Fin P.index → List (Fin P.yGenList.length)) :=
  P.permissibleTuples.filter fun πs ↦ decide (P.IsCanonicalPermissible πs)

/-- `P.canonicalPermissibleTuples` has no duplicate entries. -/
theorem nodup_canonicalPermissibleTuples : P.canonicalPermissibleTuples.Nodup :=
  P.nodup_permissibleTuples.filter _

/-- Membership characterization for `P.canonicalPermissibleTuples`. -/
@[simp, grind =]
theorem mem_canonicalPermissibleTuples_iff
    (πs : Fin P.index → List (Fin P.yGenList.length)) :
    πs ∈ P.canonicalPermissibleTuples ↔ P.IsCanonicalPermissible πs := by
  simp only [canonicalPermissibleTuples, List.mem_filter, P.mem_permissibleTuples_iff,
    decide_eq_true_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Casted stabilizer action of `k` (with `k · πs = πs`) on word-exponent tuples for `πs`. -/
def castActWordTuple (πs : Fin P.index → List (Fin P.yGenList.length))
    (k : Fin P.index) (hk : P.actPatternTuple k πs = πs)
    (vs : (j : Fin P.index) → Fin (P.patternDim (πs j)) → ℕ) :
    (j : Fin P.index) → Fin (P.patternDim (πs j)) → ℕ :=
  fun j r ↦
    vs (P.rightTransAct k j) (Fin.cast (congrArg P.patternDim (congrFun hk j).symm) r)

/-- Evaluation of `castActWordTuple`. -/
@[simp, grind =]
theorem castActWordTuple_apply (πs : Fin P.index → List (Fin P.yGenList.length))
    (k : Fin P.index) (hk : P.actPatternTuple k πs = πs)
    (vs : (j : Fin P.index) → Fin (P.patternDim (πs j)) → ℕ)
    (j : Fin P.index) (r : Fin (P.patternDim (πs j))) :
    P.castActWordTuple πs k hk vs j r =
      vs (P.rightTransAct k j) (Fin.cast (congrArg P.patternDim (congrFun hk j).symm) r) := by
  rfl

/-- As a dependent Sigma pair, `(πs, castActWordTuple πs k hk vs)` equals
`(actPatternTuple k πs, actWordTuple k πs vs)`. -/
theorem sigma_castActWordTuple (πs : Fin P.index → List (Fin P.yGenList.length))
    (k : Fin P.index) (hk : P.actPatternTuple k πs = πs)
    (vs : (j : Fin P.index) → Fin (P.patternDim (πs j)) → ℕ) :
    (⟨πs, P.castActWordTuple πs k hk vs⟩ :
      Σ πs' : Fin P.index → List (Fin P.yGenList.length),
        (j : Fin P.index) → Fin (P.patternDim (πs' j)) → ℕ) =
      ⟨P.actPatternTuple k πs, P.actWordTuple k πs vs⟩ := by
  have hgen : ∀ (πs₁ πs₂ : Fin P.index → List (Fin P.yGenList.length)) (h : πs₁ = πs₂)
      (w : (j : Fin P.index) → Fin (P.patternDim (πs₁ j)) → ℕ),
      (⟨πs₂, fun j r ↦ w j (Fin.cast (congrArg P.patternDim (congrFun h j).symm) r)⟩ :
        Σ πs' : Fin P.index → List (Fin P.yGenList.length),
          (j : Fin P.index) → Fin (P.patternDim (πs' j)) → ℕ) = ⟨πs₁, w⟩ := by
    rintro πs₁ _ rfl w; rfl
  exact hgen (P.actPatternTuple k πs) πs hk (P.actWordTuple k πs vs)

/-- Explicit coordinate-permutation matrix realizing `castActWordTuple πs k hk` on
`ℤ^{m_{\bm{π}}}`. -/
def stabPermMatrix (πs : Fin P.index → List (Fin P.yGenList.length))
    (k : Fin P.index) (hk : P.actPatternTuple k πs = πs) :
    Matrix (Fin (P.productPatternDim πs)) (Fin (P.productPatternDim πs)) ℤ :=
  Matrix.of fun m n ↦
    let p := (finSigmaFinEquiv (n := fun i ↦ P.patternDim (πs i))).symm m
    if n = finSigmaFinEquiv (n := fun i ↦ P.patternDim (πs i))
        ⟨P.rightTransAct k p.1, Fin.cast (congrArg P.patternDim (congrFun hk p.1).symm) p.2⟩
    then 1 else 0

/-- Applying `stabPermMatrix πs k hk` to the product embedding of `vs` computes the product
embedding of `castActWordTuple πs k hk vs`. -/
theorem stabPermMatrix_mulVec_productPhi (πs : Fin P.index → List (Fin P.yGenList.length))
    (k : Fin P.index) (hk : P.actPatternTuple k πs = πs)
    (vs : (j : Fin P.index) → Fin (P.patternDim (πs j)) → ℕ) :
    (P.stabPermMatrix πs k hk).mulVec (fun m ↦ (P.productPhi πs vs m : ℤ)) =
      fun m ↦ (P.productPhi πs (P.castActWordTuple πs k hk vs) m : ℤ) := by
  funext m
  let e := finSigmaFinEquiv (n := fun i ↦ P.patternDim (πs i))
  let p := e.symm m
  have hm : m = e p := (e.apply_symm_apply m).symm
  simp only [stabPermMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [P.productPhi_apply_finSigmaFinEquiv]
  conv_rhs => rw [hm, P.productPhi_apply_finSigmaFinEquiv]
  rfl

/-- Computable polyhedral description of the stabilizer-canonicalized set
`φ_{\bm{π}}(C_can(\bm{π}))`. -/
def canonicalTupleCDesc (πs : Fin P.index → List (Fin P.yGenList.length)) :
    PolyhedralSet.Desc (P.productPatternDim πs) :=
  (P.tupleCDesc πs).inter
    (PolyhedralSet.Desc.listInter ((List.finRange P.index).map fun k ↦
      if hk : P.actPatternTuple k πs = πs then
        PolyhedralSet.Desc.lexLe 1 (P.stabPermMatrix πs k hk) 0 0
      else PolyhedralSet.Desc.univ))

/-- Stabilizer-canonicalized subset `C_can(πs) ⊆ C(πs)` selecting the lexicographically minimal
tuple in each stabilizer orbit. -/
def canonicalTupleCSet (πs : Fin P.index → List (Fin P.yGenList.length)) :
    Set ((j : Fin P.index) → Fin (P.patternDim (πs j)) → ℕ) :=
  {vs ∈ P.tupleCSet πs | ∀ (k : Fin P.index) (hk : P.actPatternTuple k πs = πs),
    toLex (P.productPhi πs vs) ≤ toLex (P.productPhi πs (P.castActWordTuple πs k hk vs))}

/-- Unfolding characterization of `canonicalTupleCSet`. -/
theorem mem_canonicalTupleCSet_iff (πs : Fin P.index → List (Fin P.yGenList.length))
    (vs : (j : Fin P.index) → Fin (P.patternDim (πs j)) → ℕ) :
    vs ∈ P.canonicalTupleCSet πs ↔
      vs ∈ P.tupleCSet πs ∧
      ∀ (k : Fin P.index) (hk : P.actPatternTuple k πs = πs),
        toLex (P.productPhi πs vs) ≤
          toLex (P.productPhi πs (P.castActWordTuple πs k hk vs)) := Iff.rfl

/-- `(P.canonicalTupleCDesc πs).toSet` equals the integer product embedding of
`P.canonicalTupleCSet πs`. -/
theorem toSet_canonicalTupleCDesc (πs : Fin P.index → List (Fin P.yGenList.length)) :
    (P.canonicalTupleCDesc πs).toSet =
      (fun vs m ↦ (P.productPhi πs vs m : ℤ)) '' P.canonicalTupleCSet πs := by
  ext u
  simp only [canonicalTupleCDesc, PolyhedralSet.Desc.toSet_inter,
    PolyhedralSet.Desc.toSet_listInter, P.toSet_tupleCDesc, Set.mem_inter_iff, Set.mem_image,
    Set.mem_iInter, List.mem_map, List.mem_finRange, true_and, P.mem_canonicalTupleCSet_iff]
  constructor
  · rintro ⟨⟨vs, hvs, rfl⟩, hstab⟩
    refine ⟨vs, ⟨hvs, fun k hk ↦ ?_⟩, rfl⟩
    have hk_mem := hstab _ ⟨k, rfl⟩
    simp only [hk, ↓reduceDIte, PolyhedralSet.Desc.toSet_lexLe, Set.mem_ofPred_eq,
      Matrix.one_mulVec, add_zero, P.stabPermMatrix_mulVec_productPhi] at hk_mem
    exact (toLex_natCast_le_iff _ _).mp hk_mem
  · rintro ⟨vs, ⟨hvs, hmin⟩, rfl⟩
    refine ⟨⟨vs, hvs, rfl⟩, ?_⟩
    rintro _ ⟨k, rfl⟩
    split_ifs with hk
    · rw [PolyhedralSet.Desc.toSet_lexLe]
      simp only [Set.mem_ofPred_eq, Matrix.one_mulVec, add_zero,
        P.stabPermMatrix_mulVec_productPhi]
      exact (toLex_natCast_le_iff _ _).mpr (hmin k hk)
    · rw [PolyhedralSet.Desc.toSet_univ]; trivial

/-- The integer product embedding `φ_{\bm{π}}(C_can(\bm{π}))` is polyhedral. -/
theorem isPolyhedral_canonicalTupleCSet (πs : Fin P.index → List (Fin P.yGenList.length)) :
    PolyhedralSet.IsPolyhedral
      ((fun vs m ↦ (P.productPhi πs vs m : ℤ)) '' P.canonicalTupleCSet πs) := by
  rw [← P.toSet_canonicalTupleCDesc πs]
  exact (P.canonicalTupleCDesc πs).isPolyhedral_toSet

end VirtuallyAbelianPresentation

namespace Realizes

variable {P : VirtuallyAbelianPresentation} {G : Type*} [Group G]
  {φ : G →* G} {S : Finset G} {ω : S → ℕ+}

/-- Identity law for `actPatternTuple`. -/
theorem actPatternTuple_zeroTrans (R : Realizes P G φ S ω)
    (πs : Fin P.index → List (Fin P.yGenList.length)) :
    P.actPatternTuple P.zeroTrans πs = πs := by
  funext j; rw [P.actPatternTuple_apply, R.rightTransAct_zeroTrans_left]

/-- Composition law for `actPatternTuple`: `k₁ · (k₂ · πs) = (k₁ · k₂) · πs` where the group
product is `rightTransAct k₂ k₁`. -/
theorem actPatternTuple_actPatternTuple (R : Realizes P G φ S ω)
    (k₁ k₂ : Fin P.index) (πs : Fin P.index → List (Fin P.yGenList.length)) :
    P.actPatternTuple k₁ (P.actPatternTuple k₂ πs) =
      P.actPatternTuple (P.rightTransAct k₂ k₁) πs := by
  funext j
  rw [P.actPatternTuple_apply, P.actPatternTuple_apply, P.actPatternTuple_apply,
    R.rightTransAct_rightTransAct]

/-- Composition law for `actWordTuple` as a dependent Sigma pair. -/
theorem sigma_actWordTuple_actWordTuple (R : Realizes P G φ S ω)
    (k₁ k₂ : Fin P.index) (πs : Fin P.index → List (Fin P.yGenList.length))
    (vs : (j : Fin P.index) → Fin (P.patternDim (πs j)) → ℕ) :
    (⟨P.actPatternTuple k₁ (P.actPatternTuple k₂ πs),
        P.actWordTuple k₁ (P.actPatternTuple k₂ πs) (P.actWordTuple k₂ πs vs)⟩ :
      Σ πs' : Fin P.index → List (Fin P.yGenList.length),
        (j : Fin P.index) → Fin (P.patternDim (πs' j)) → ℕ) =
      ⟨P.actPatternTuple (P.rightTransAct k₂ k₁) πs,
        P.actWordTuple (P.rightTransAct k₂ k₁) πs vs⟩ := by
  have hgen : ∀ (f g : Fin P.index → Fin P.index), f = g →
      (⟨fun j ↦ πs (f j), fun j ↦ vs (f j)⟩ :
        Σ πs' : Fin P.index → List (Fin P.yGenList.length),
          (j : Fin P.index) → Fin (P.patternDim (πs' j)) → ℕ) =
        ⟨fun j ↦ πs (g j), fun j ↦ vs (g j)⟩ := by
    rintro f _ rfl; rfl
  exact hgen _ _ (funext fun j ↦ R.rightTransAct_rightTransAct k₂ k₁ j)

/-- Composition law for `castActWordTuple`. -/
theorem castActWordTuple_castActWordTuple (R : Realizes P G φ S ω)
    {πs : Fin P.index → List (Fin P.yGenList.length)}
    {k₁ k₂ : Fin P.index} (hk₁ : P.actPatternTuple k₁ πs = πs)
    (hk₂ : P.actPatternTuple k₂ πs = πs)
    (vs : (j : Fin P.index) → Fin (P.patternDim (πs j)) → ℕ) :
    P.castActWordTuple πs k₁ hk₁ (P.castActWordTuple πs k₂ hk₂ vs) =
      P.castActWordTuple πs (P.rightTransAct k₂ k₁)
        (by rw [← R.actPatternTuple_actPatternTuple, hk₂, hk₁]) vs := by
  funext j r
  simp only [VirtuallyAbelianPresentation.castActWordTuple_apply]
  have hj : P.rightTransAct k₂ (P.rightTransAct k₁ j) =
      P.rightTransAct (P.rightTransAct k₂ k₁) j := R.rightTransAct_rightTransAct k₂ k₁ j
  have hcast : ∀ (a b : Fin P.index) (hab : a = b) (n m : ℕ)
      (h1 : n = m) (h2 : m = P.patternDim (πs a)) (h3 : n = P.patternDim (πs b)) (x : Fin n),
      vs a (Fin.cast h2 (Fin.cast h1 x)) = vs b (Fin.cast h3 x) := by
    rintro a _ rfl n m rfl h2 h3 x; rfl
  exact hcast _ _ hj _ _ _ _ _ r

/-- Inverse law for `castActWordTuple`. -/
theorem castActWordTuple_invTransIdx (R : Realizes P G φ S ω)
    {πs : Fin P.index → List (Fin P.yGenList.length)}
    {k : Fin P.index} (hk : P.actPatternTuple k πs = πs)
    (vs : (j : Fin P.index) → Fin (P.patternDim (πs j)) → ℕ) :
    P.castActWordTuple πs (P.invTransIdx k)
        (by
          have h := congrArg (P.actPatternTuple (P.invTransIdx k)) hk.symm
          rw [R.actPatternTuple_actPatternTuple, R.rightTransAct_invTransIdx_right,
            R.actPatternTuple_zeroTrans] at h
          exact h)
        (P.castActWordTuple πs k hk vs) = vs := by
  rw [R.castActWordTuple_castActWordTuple]
  funext j r
  simp only [VirtuallyAbelianPresentation.castActWordTuple_apply]
  have hj : P.rightTransAct (P.rightTransAct k (P.invTransIdx k)) j = j := by
    rw [R.rightTransAct_invTransIdx_right, R.rightTransAct_zeroTrans_left]
  have hcast : ∀ (a b : Fin P.index) (hab : a = b)
      (h1 : P.patternDim (πs b) = P.patternDim (πs a)) (x : Fin (P.patternDim (πs b))),
      vs a (Fin.cast h1 x) = vs b x := by
    rintro a _ rfl h1 x; rfl
  exact hcast _ _ hj _ r

/-- Every `φ`-twisted conjugacy class is represented by a unique canonical permissible pair
`(πs, vs)` with `πs ∈ P.canonicalPermissibleTuples` and `vs ∈ P.canonicalTupleCSet πs`. -/
theorem existsUnique_canonicalTupleCSet (R : Realizes P G φ S ω)
    (hgen : Submonoid.closure (S : Set G) = ⊤) (c : MonoidHom.TwistedConjClasses φ) :
    ∃! p : Σ πs : Fin P.index → List (Fin P.yGenList.length),
      (j : Fin P.index) → Fin (P.patternDim (πs j)) → ℕ,
      p.1 ∈ P.canonicalPermissibleTuples ∧ p.2 ∈ P.canonicalTupleCSet p.1 ∧
      MonoidHom.TwistedConjClasses.mk φ
        (R.decomp.evalNF (P.evalPatternedWord (p.1 P.zeroTrans) (p.2 P.zeroTrans))) = c := by
  classical
  obtain ⟨g, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective φ c
  obtain ⟨πs₀, vs₀, hperm₀, hvs₀, _, htc₀⟩ := R.exists_tupleCSet_of_elem hgen g
  have hneU : (Finset.univ : Finset (Fin P.index)).Nonempty :=
    ⟨P.zeroTrans, Finset.mem_univ _⟩
  obtain ⟨k₀, _, hk₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin P.index))
    (fun k ↦ toLex (P.patternTupleKey (P.actPatternTuple k πs₀))) hneU
  let πs := P.actPatternTuple k₀ πs₀
  let vs₁ := P.actWordTuple k₀ πs₀ vs₀
  have hperm₁ : P.IsPermissible πs := R.act_isPermissible hperm₀ hvs₀ k₀
  have hvs₁ : vs₁ ∈ P.tupleCSet πs := R.act_mem_tupleCSet hperm₀ hvs₀ k₀
  have hcan_πs : πs ∈ P.canonicalPermissibleTuples := by
    rw [P.mem_canonicalPermissibleTuples_iff]
    refine ⟨hperm₁, fun k ↦ ?_⟩
    rw [P.patternTupleLe_iff]
    have hact : P.actPatternTuple k πs = P.actPatternTuple (P.rightTransAct k₀ k) πs₀ :=
      R.actPatternTuple_actPatternTuple k k₀ πs₀
    rw [hact]
    exact hk₀_min (P.rightTransAct k₀ k) (Finset.mem_univ _)
  have hmk₁ : MonoidHom.TwistedConjClasses.mk φ
      (R.decomp.evalNF (P.evalPatternedWord (πs P.zeroTrans) (vs₁ P.zeroTrans))) =
      MonoidHom.TwistedConjClasses.mk φ g := by
    rw [R.evalNF_actWordTuple_zeroTrans]
    exact MonoidHom.TwistedConjClasses.mk_eq_mk_iff.mpr
      (htc₀.trans (R.tupleCSet_same_twistedConjClass hperm₀ hvs₀ k₀)).symm
  let stabSet : Finset (Fin P.index) := Finset.univ.filter fun k ↦ P.actPatternTuple k πs = πs
  have hstab_ne : stabSet.Nonempty :=
    ⟨P.zeroTrans, Finset.mem_filter.mpr ⟨Finset.mem_univ _, R.actPatternTuple_zeroTrans πs⟩⟩
  let stabVal : Fin P.index → Lex (Fin (P.productPatternDim πs) → ℕ) := fun k ↦
    if hk : P.actPatternTuple k πs = πs then
      toLex (P.productPhi πs (P.castActWordTuple πs k hk vs₁))
    else toLex (P.productPhi πs vs₁)
  obtain ⟨k₁, hk₁_mem, hk₁_min⟩ := Finset.exists_min_image stabSet stabVal hstab_ne
  have hk₁ : P.actPatternTuple k₁ πs = πs := (Finset.mem_filter.mp hk₁_mem).2
  let vs := P.castActWordTuple πs k₁ hk₁ vs₁
  have hvs_C : vs ∈ P.tupleCSet πs := by
    have hsig := P.sigma_castActWordTuple πs k₁ hk₁ vs₁
    have hact_mem := R.act_mem_tupleCSet hperm₁ hvs₁ k₁
    have hmem : ∀ (a b : Fin P.index → List (Fin P.yGenList.length))
        (va : (j : Fin P.index) → Fin (P.patternDim (a j)) → ℕ)
        (vb : (j : Fin P.index) → Fin (P.patternDim (b j)) → ℕ),
        (⟨a, va⟩ : Σ πs', (j : Fin P.index) → Fin (P.patternDim (πs' j)) → ℕ) = ⟨b, vb⟩ →
        vb ∈ P.tupleCSet b → va ∈ P.tupleCSet a := by
      intro a b va vb hEq hb; cases hEq; exact hb
    exact hmem _ _ _ _ hsig hact_mem
  have hvs_can : vs ∈ P.canonicalTupleCSet πs := by
    rw [P.mem_canonicalTupleCSet_iff]
    refine ⟨hvs_C, fun k hk ↦ ?_⟩
    have hkk₁ : P.actPatternTuple (P.rightTransAct k₁ k) πs = πs := by
      rw [← R.actPatternTuple_actPatternTuple, hk₁, hk]
    have hmem_kk₁ : P.rightTransAct k₁ k ∈ stabSet :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkk₁⟩
    have hle := hk₁_min (P.rightTransAct k₁ k) hmem_kk₁
    simp only [stabVal, hk₁, hkk₁, ↓reduceDIte] at hle
    rwa [R.castActWordTuple_castActWordTuple hk hk₁ vs₁]
  have hmk : MonoidHom.TwistedConjClasses.mk φ
      (R.decomp.evalNF (P.evalPatternedWord (πs P.zeroTrans) (vs P.zeroTrans))) =
      MonoidHom.TwistedConjClasses.mk φ g := by
    have hev : R.decomp.evalNF (P.evalPatternedWord (πs P.zeroTrans) (vs P.zeroTrans)) =
        R.decomp.evalNF (P.evalPatternedWord (πs k₁) (vs₁ k₁)) := by
      have hsig := P.sigma_castActWordTuple πs k₁ hk₁ vs₁
      have hev_sig : ∀ (a b : Fin P.index → List (Fin P.yGenList.length))
          (va : (j : Fin P.index) → Fin (P.patternDim (a j)) → ℕ)
          (vb : (j : Fin P.index) → Fin (P.patternDim (b j)) → ℕ),
          (⟨a, va⟩ : Σ πs', (j : Fin P.index) → Fin (P.patternDim (πs' j)) → ℕ) = ⟨b, vb⟩ →
          R.decomp.evalNF (P.evalPatternedWord (a P.zeroTrans) (va P.zeroTrans)) =
            R.decomp.evalNF (P.evalPatternedWord (b P.zeroTrans) (vb P.zeroTrans)) := by
        intro a b va vb hEq; cases hEq; rfl
      exact (hev_sig _ _ _ _ hsig).trans (R.evalNF_actWordTuple_zeroTrans k₁ πs vs₁)
    rw [hev, ← hmk₁]
    exact MonoidHom.TwistedConjClasses.mk_eq_mk_iff.mpr
      (R.tupleCSet_same_twistedConjClass hperm₁ hvs₁ k₁).symm
  refine ⟨⟨πs, vs⟩, ⟨hcan_πs, hvs_can, hmk⟩, ?_⟩
  rintro ⟨πs', vs'⟩ ⟨hcan', hvs_can', hmk'⟩
  have hperm' : P.IsPermissible πs' :=
    ((P.mem_canonicalPermissibleTuples_iff πs').mp hcan').1
  have htc' : MonoidHom.IsTwistedConj φ
      (R.decomp.evalNF (P.evalPatternedWord (πs P.zeroTrans) (vs P.zeroTrans)))
      (R.decomp.evalNF (P.evalPatternedWord (πs' P.zeroTrans) (vs' P.zeroTrans))) :=
    MonoidHom.TwistedConjClasses.mk_eq_mk_iff.mp (hmk.trans hmk'.symm)
  obtain ⟨k, hsig⟩ := R.exists_act_eq_of_isTwistedConj hgen hperm₁ hperm' hvs_C hvs_can'.1 htc'
  have hπ_eq_act : πs' = P.actPatternTuple k πs := congrArg Sigma.fst hsig
  have hπ_inv : πs = P.actPatternTuple (P.invTransIdx k) πs' := by
    rw [hπ_eq_act, R.actPatternTuple_actPatternTuple, R.rightTransAct_invTransIdx_right,
      R.actPatternTuple_zeroTrans]
  have hle1 : P.patternTupleLe πs πs' := by
    rw [hπ_eq_act]; exact ((P.mem_canonicalPermissibleTuples_iff πs).mp hcan_πs).2 k
  have hle2 : P.patternTupleLe πs' πs := by
    rw [hπ_inv]; exact ((P.mem_canonicalPermissibleTuples_iff πs').mp hcan').2 (P.invTransIdx k)
  have hπ_eq : πs' = πs :=
    (P.patternTupleLe_antisymm ((P.isPermissible_iff _).mp hperm₁).1 hle1 hle2).symm
  subst hπ_eq
  have hk : P.actPatternTuple k πs = πs := hπ_eq_act.symm
  have hvs'_eq : vs' = P.castActWordTuple πs k hk vs := by
    have hsig2 := hsig.trans (P.sigma_castActWordTuple πs k hk vs).symm
    exact eq_of_heq (Sigma.mk.inj hsig2).2
  have hk_inv : P.actPatternTuple (P.invTransIdx k) πs = πs := hπ_inv.symm
  have hvs_eq : vs = P.castActWordTuple πs (P.invTransIdx k) hk_inv vs' := by
    rw [hvs'_eq, R.castActWordTuple_invTransIdx hk vs]
  have hlex1 : toLex (P.productPhi πs vs) ≤ toLex (P.productPhi πs vs') := by
    rw [hvs'_eq]; exact hvs_can.2 k hk
  have hlex2 : toLex (P.productPhi πs vs') ≤ toLex (P.productPhi πs vs) := by
    rw [hvs_eq]; exact hvs_can'.2 (P.invTransIdx k) hk_inv
  have hvs_eq_final : vs' = vs :=
    (P.productPhi πs).injective (toLex.injective (le_antisymm hlex2 hlex1))
  subst hvs_eq_final; rfl

/-- Distinct tuples in `C_can(πs)` have pairwise disjoint patterned-word components. -/
theorem canonicalTupleCSet_pairwise_disjoint (R : Realizes P G φ S ω)
    (hgen : Submonoid.closure (S : Set G) = ⊤)
    {πs : Fin P.index → List (Fin P.yGenList.length)}
    (hπs : πs ∈ P.canonicalPermissibleTuples)
    {vs₁ vs₂ : (j : Fin P.index) → Fin (P.patternDim (πs j)) → ℕ}
    (hvs₁ : vs₁ ∈ P.canonicalTupleCSet πs) (hvs₂ : vs₂ ∈ P.canonicalTupleCSet πs)
    (hne : vs₁ ≠ vs₂) (i j : Fin P.index) :
    P.patternedWordList (πs i) (vs₁ i) ≠ P.patternedWordList (πs j) (vs₂ j) := by
  intro hEq
  have hperm : P.IsPermissible πs := ((P.mem_canonicalPermissibleTuples_iff πs).mp hπs).1
  have heval : R.decomp.evalNF (P.evalPatternedWord (πs i) (vs₁ i)) =
      R.decomp.evalNF (P.evalPatternedWord (πs j) (vs₂ j)) := by
    rw [P.evalPatternedWord_apply, P.evalPatternedWord_apply, hEq]
  have htc₁ := R.tupleCSet_same_twistedConjClass hperm hvs₁.1 i
  have htc₂ := R.tupleCSet_same_twistedConjClass hperm hvs₂.1 j
  have hmk : MonoidHom.TwistedConjClasses.mk φ
      (R.decomp.evalNF (P.evalPatternedWord (πs P.zeroTrans) (vs₁ P.zeroTrans))) =
      MonoidHom.TwistedConjClasses.mk φ
        (R.decomp.evalNF (P.evalPatternedWord (πs P.zeroTrans) (vs₂ P.zeroTrans))) := by
    exact MonoidHom.TwistedConjClasses.mk_eq_mk_iff.mpr
      (htc₁.trans (heval ▸ htc₂.symm))
  have huniq := (R.existsUnique_canonicalTupleCSet hgen
    (MonoidHom.TwistedConjClasses.mk φ
      (R.decomp.evalNF (P.evalPatternedWord (πs P.zeroTrans) (vs₂ P.zeroTrans))))).unique
    (y₁ := ⟨πs, vs₁⟩) (y₂ := ⟨πs, vs₂⟩) ⟨hπs, hvs₁, hmk⟩ ⟨hπs, hvs₂, rfl⟩
  exact hne (eq_of_heq (Sigma.mk.inj huniq).2)

end Realizes

/-! ### Part 3: Theorem A (`thm:mainthm`) -/

namespace VirtuallyAbelianPresentation

variable (P : VirtuallyAbelianPresentation)

/-- Explicit computable `ℕ`-rational expression for the weighted `φ`-twisted conjugacy growth
series of the presentation `P`. -/
def twistedConjGrowthNRational : PowerSeries.NRationalExpr :=
  PowerSeries.NRationalExpr.listSum
    (P.canonicalPermissibleTuples.map fun πs ↦
      P.constructingLanguageNRational πs (P.canonicalTupleCDesc πs))

/-- `P.twistedConjGrowthNRational` is always well-formed. -/
theorem wellFormed_twistedConjGrowthNRational :
    P.twistedConjGrowthNRational.WellFormed := by
  refine PowerSeries.NRationalExpr.wellFormed_listSum ?_
  intro e he
  obtain ⟨πs, _, rfl⟩ := List.mem_map.mp he
  exact P.wellFormed_constructingLanguageNRational πs (P.canonicalTupleCDesc πs)

end VirtuallyAbelianPresentation

namespace Realizes

variable {P : VirtuallyAbelianPresentation} {G : Type*} [Group G]
  {φ : G →* G} {S : Finset G} {ω : S → ℕ+}

/-- Constructive twisted conjugacy growth evaluation: `P.twistedConjGrowthNRational.eval` equals
the weighted `φ`-twisted conjugacy growth series `C^φ_{G, ω_S}(z)`. -/
theorem eval_twistedConjGrowthNRational (R : Realizes P G φ S ω)
    (hgen : Submonoid.closure (S : Set G) = ⊤) :
    P.twistedConjGrowthNRational.eval = twistedConjGrowthSeries S ω φ := by
  classical
  ext r
  rw [VirtuallyAbelianPresentation.twistedConjGrowthNRational,
    PowerSeries.NRationalExpr.eval_listSum, List.map_map, coeff_twistedConjGrowthSeries,
    twistedConjGrowth_apply]
  have hpiece : ∀ πs ∈ P.canonicalPermissibleTuples,
      PowerSeries.coeff r
        (P.constructingLanguageNRational πs (P.canonicalTupleCDesc πs)).eval =
      (Set.ncard {c : MonoidHom.TwistedConjClasses φ |
        classWeight S ω φ c ≤ r ∧
        ∃ vs ∈ P.canonicalTupleCSet πs,
          MonoidHom.TwistedConjClasses.mk φ
            (R.decomp.evalNF (P.evalPatternedWord (πs P.zeroTrans) (vs P.zeroTrans))) = c} :
        ℤ) := by
    intro πs hπs
    have hdisj : ∀ vs₁, (fun m ↦ (P.productPhi πs vs₁ m : ℤ)) ∈ (P.canonicalTupleCDesc πs).toSet →
        ∀ vs₂, (fun m ↦ (P.productPhi πs vs₂ m : ℤ)) ∈ (P.canonicalTupleCDesc πs).toSet →
        vs₁ ≠ vs₂ → ∀ i j : Fin P.index,
          P.patternedWordList (πs i) (vs₁ i) ≠ P.patternedWordList (πs j) (vs₂ j) := by
      intro vs₁ h₁ vs₂ h₂ hne i j
      rw [P.toSet_canonicalTupleCDesc] at h₁ h₂
      obtain ⟨u₁, hu₁, hEq₁⟩ := h₁
      obtain ⟨u₂, hu₂, hEq₂⟩ := h₂
      have he1 : u₁ = vs₁ :=
        (P.productPhi πs).injective (funext fun m ↦ Int.ofNat.inj (congrFun hEq₁ m))
      have he2 : u₂ = vs₂ :=
        (P.productPhi πs).injective (funext fun m ↦ Int.ofNat.inj (congrFun hEq₂ m))
      subst he1; subst he2
      exact R.canonicalTupleCSet_pairwise_disjoint hgen hπs hu₁ hu₂ hne i j
    rw [P.eval_constructingLanguageNRational_eq_tupleBallSeries P.indexPos πs
      (P.canonicalTupleCDesc πs) hdisj, PowerSeries.coeff_mk]
    congr 1
    have hperm : P.IsPermissible πs := ((P.mem_canonicalPermissibleTuples_iff πs).mp hπs).1
    have hwt_eq : ∀ vs ∈ P.canonicalTupleCSet πs,
        P.tupleMinWeight P.indexPos πs vs =
          classWeight S ω φ
            (MonoidHom.TwistedConjClasses.mk φ
              (R.decomp.evalNF (P.evalPatternedWord (πs P.zeroTrans) (vs P.zeroTrans)))) := by
      intro vs hvs
      rw [R.classWeight_of_mem_tupleCSet hgen hperm hvs.1, P.tupleMinWeight_apply]
    have hmem_iff : ∀ vs, (fun m ↦ (P.productPhi πs vs m : ℤ)) ∈ (P.canonicalTupleCDesc πs).toSet ↔
        vs ∈ P.canonicalTupleCSet πs := fun vs ↦ by
      rw [P.toSet_canonicalTupleCDesc, Set.mem_image]
      exact ⟨fun ⟨u, hu, hEq⟩ ↦
          ((P.productPhi πs).injective (funext fun m ↦ Int.ofNat.inj (congrFun hEq m))) ▸ hu,
        fun h ↦ ⟨vs, h, rfl⟩⟩
    refine Set.ncard_congr
      (fun vs _ ↦ MonoidHom.TwistedConjClasses.mk φ
        (R.decomp.evalNF (P.evalPatternedWord (πs P.zeroTrans) (vs P.zeroTrans)))) ?_ ?_ ?_
    · intro vs hvs
      have hcan : vs ∈ P.canonicalTupleCSet πs := (hmem_iff vs).mp hvs.1
      exact ⟨(hwt_eq vs hcan) ▸ hvs.2, vs, hcan, rfl⟩
    · intro vs₁ vs₂ h₁ h₂ hEq
      have hcan₁ := (hmem_iff vs₁).mp h₁.1
      have hcan₂ := (hmem_iff vs₂).mp h₂.1
      have huniq := (R.existsUnique_canonicalTupleCSet hgen
        (MonoidHom.TwistedConjClasses.mk φ
          (R.decomp.evalNF (P.evalPatternedWord (πs P.zeroTrans) (vs₂ P.zeroTrans))))).unique
        (y₁ := ⟨πs, vs₁⟩) (y₂ := ⟨πs, vs₂⟩) ⟨hπs, hcan₁, hEq⟩ ⟨hπs, hcan₂, rfl⟩
      exact eq_of_heq (Sigma.mk.inj huniq).2
    · rintro c ⟨hcr, vs, hcan, rfl⟩
      exact ⟨vs, ⟨(hmem_iff vs).mpr hcan, (hwt_eq vs hcan).symm ▸ hcr⟩, rfl⟩
  let pieceSet : (Fin P.index → List (Fin P.yGenList.length)) →
      Set (MonoidHom.TwistedConjClasses φ) := fun πs ↦
    {c | classWeight S ω φ c ≤ r ∧
      ∃ vs ∈ P.canonicalTupleCSet πs,
        MonoidHom.TwistedConjClasses.mk φ
          (R.decomp.evalNF (P.evalPatternedWord (πs P.zeroTrans) (vs P.zeroTrans))) = c}
  have hlist_sum : ∀ l : List (Fin P.index → List (Fin P.yGenList.length)),
      (∀ πs ∈ l, πs ∈ P.canonicalPermissibleTuples) →
      PowerSeries.coeff r
        ((l.map (PowerSeries.NRationalExpr.eval ∘ fun πs ↦
          P.constructingLanguageNRational πs (P.canonicalTupleCDesc πs))).sum) =
      (l.map fun πs ↦ (Set.ncard (pieceSet πs) : ℤ)).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons πs l ih =>
      rw [List.map_cons, List.sum_cons, map_add, Function.comp_apply,
        hpiece πs (hl πs (List.mem_cons_self ..)),
        ih (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)), List.map_cons, List.sum_cons]
  rw [hlist_sum P.canonicalPermissibleTuples (fun _ h ↦ h)]
  have hfin_sum :
      (P.canonicalPermissibleTuples.map fun πs ↦ (Set.ncard (pieceSet πs) : ℤ)).sum =
        ∑ πs ∈ P.canonicalPermissibleTuples.toFinset, (Set.ncard (pieceSet πs) : ℤ) := by
    rw [← List.sum_toFinset _ P.nodup_canonicalPermissibleTuples]
  rw [hfin_sum, ← Nat.cast_sum]
  congr 1
  have hball_fin : {c : MonoidHom.TwistedConjClasses φ | classWeight S ω φ c ≤ r}.Finite :=
    finite_twistedConjBall ω hgen φ r
  have hpiece_fin : ∀ πs, (pieceSet πs).Finite := fun πs ↦
    hball_fin.subset fun _ hc ↦ hc.1
  have hpair : (P.canonicalPermissibleTuples.toFinset : Set _).PairwiseDisjoint pieceSet := by
    intro πs₁ h₁ πs₂ h₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro c ⟨_, vs₁, hvs₁, hmk₁⟩ ⟨_, vs₂, hvs₂, hmk₂⟩
    have huniq := (R.existsUnique_canonicalTupleCSet hgen c).unique
      (y₁ := ⟨πs₁, vs₁⟩) (y₂ := ⟨πs₂, vs₂⟩)
      ⟨List.mem_toFinset.mp h₁, hvs₁, hmk₁⟩ ⟨List.mem_toFinset.mp h₂, hvs₂, hmk₂⟩
    exact hne (congrArg Sigma.fst huniq)
  have hunion :
      (⋃ πs ∈ P.canonicalPermissibleTuples.toFinset, pieceSet πs) =
        {c : MonoidHom.TwistedConjClasses φ | classWeight S ω φ c ≤ r} := by
    ext c
    simp only [Set.mem_iUnion, List.mem_toFinset, pieceSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, _, hc, _⟩; exact hc
    · intro hc
      obtain ⟨⟨πs, vs⟩, ⟨hπs, hvs, hmk⟩, _⟩ := R.existsUnique_canonicalTupleCSet hgen c
      exact ⟨πs, hπs, hc, vs, hvs, hmk⟩
  have hbiUnion : ∀ s : Finset (Fin P.index → List (Fin P.yGenList.length)),
      (s : Set _).PairwiseDisjoint pieceSet →
      Set.ncard (⋃ πs ∈ s, pieceSet πs) = ∑ πs ∈ s, Set.ncard (pieceSet πs) := by
    intro s
    refine Finset.induction_on s (by simp) fun a s ha ih hpd ↦ ?_
    have hdisj_as : Disjoint (pieceSet a) (⋃ πs ∈ s, pieceSet πs) := by
      rw [Set.disjoint_iUnion_right]; intro b
      rw [Set.disjoint_iUnion_right]; intro hb
      exact hpd (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h ↦ ha (h ▸ hb))
    have hfin_s : (⋃ πs ∈ s, pieceSet πs).Finite := s.finite_toSet.biUnion fun b _ ↦ hpiece_fin b
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha,
      Set.ncard_union_eq hdisj_as (hpiece_fin a) hfin_s,
      ih (hpd.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))]
  rw [← hunion, hbiUnion P.canonicalPermissibleTuples.toFinset hpair]

/-- Explicit computable rational polynomial pair `(p, q) ∈ ℤ[z] × ℤ[z]` representing the weighted
`φ`-twisted conjugacy growth series: `q(0) = 1`, `q ≠ 0`, and `q(z) · C^φ_{G, ω_S}(z) = p(z)`. -/
theorem toPolyPair_twistedConjGrowthNRational (R : Realizes P G φ S ω)
    (hgen : Submonoid.closure (S : Set G) = ⊤) :
    P.twistedConjGrowthNRational.toPolyPair.2.coeff 0 = 1 ∧
    P.twistedConjGrowthNRational.toPolyPair.2 ≠ 0 ∧
    ((P.twistedConjGrowthNRational.toPolyPair.2 : Polynomial ℤ) : PowerSeries ℤ) *
      twistedConjGrowthSeries S ω φ =
      ((P.twistedConjGrowthNRational.toPolyPair.1 : Polynomial ℤ) : PowerSeries ℤ) := by
  have hwf := P.wellFormed_twistedConjGrowthNRational
  refine ⟨hwf.coeff_zero_den, hwf.den_ne_zero, ?_⟩
  rw [← R.eval_twistedConjGrowthNRational hgen]
  exact hwf.toPolyPair_spec

end Realizes

/-- For every finitely generated virtually abelian group `G`, finite
monoid generating set `S` with positive weight function `ω : S → ℕ+`, and endomorphism
`φ : G →* G`, the weighted `φ`-twisted conjugacy growth series `C^φ_{G, ω_S}(z)` is `ℕ`-rational
(and in particular rational). -/
theorem twistedConjGrowthSeries_isNRational
    {G : Type*} [Group G] [Group.FG G] (hva : Group.IsVirtuallyAbelian G)
    (S : Finset G) (hgen : Submonoid.closure (S : Set G) = ⊤) (ω : S → ℕ+)
    (φ : G →* G) :
    PowerSeries.IsNRational (twistedConjGrowthSeries S ω φ) := by
  obtain ⟨P, hdesc, _, _⟩ := exists_presentation hva φ S ω
  obtain ⟨R⟩ := (describes_iff ..).mp hdesc
  rw [← R.eval_twistedConjGrowthNRational hgen]
  exact P.wellFormed_twistedConjGrowthNRational.isNRational_eval

/-! ### Part 4: Counterexample to Uncanonicalized Uniqueness in `C(πs)` on `D_∞` -/

section CounterexampleDInf

/-- The fully characteristic index-4 subgroup `N = ⟨r 2⟩ ≅ ℤ` of `D_∞ = DihedralGroup 0`. -/
private def dinfSubgroup : Subgroup (DihedralGroup 0) where
  carrier := {g | ∃ k : ℤ, g = DihedralGroup.r ((2 * k : ℤ) : ZMod 0)}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨a + b, ?_⟩
    rw [DihedralGroup.r_mul_r]; congr 1; push_cast; ring
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    refine ⟨-a, ?_⟩
    rw [DihedralGroup.inv_r]; congr 1; push_cast; ring

private theorem dinfSubgroup_normal : dinfSubgroup.Normal :=
  ⟨by
    rintro _ ⟨k, rfl⟩ (m | m)
    · exact ⟨k, by simp [DihedralGroup.r_mul_r]⟩
    · refine ⟨-k, ?_⟩
      simp only [DihedralGroup.sr_mul_r, DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr]
      congr 1; push_cast; ring⟩

private theorem dinfSubgroup_fullyCharacteristic : IsFullyCharacteristic dinfSubgroup := by
  rw [isFullyCharacteristic_iff]
  rintro ψ _ ⟨_, ⟨k, rfl⟩, rfl⟩
  let kz : ZMod 0 := Int.cast k
  have hsq : DihedralGroup.r (n := 0) (Int.cast (2 * k)) =
      DihedralGroup.r (n := 0) kz * DihedralGroup.r (n := 0) kz := by
    rw [DihedralGroup.r_mul_r]; congr 1
    simp [kz, two_mul]
  rw [hsq, map_mul]
  cases h : ψ (DihedralGroup.r (n := 0) kz) with
  | r m =>
    let m' : ℤ := m
    refine ⟨m', ?_⟩
    rw [DihedralGroup.r_mul_r]; congr 1
    change m' + m' = 2 * m'
    omega
  | sr m => exact ⟨0, by simp⟩

private def dinfBasisEquiv : dinfSubgroup ≃* Multiplicative (Fin 1 → ℤ) where
  toFun x := Multiplicative.ofAdd fun _ ↦
    match x.1 with
    | .r z => let z' : ℤ := z; z' / 2
    | .sr _ => 0
  invFun v := ⟨DihedralGroup.r ((2 * Multiplicative.toAdd v 0 : ℤ) : ZMod 0),
    Multiplicative.toAdd v 0, rfl⟩
  left_inv x := by
    rcases x with ⟨g, k, rfl⟩
    apply Subtype.ext
    change DihedralGroup.r ((2 * ((2 * k) / 2) : ℤ) : ZMod 0) =
      DihedralGroup.r ((2 * k : ℤ) : ZMod 0)
    congr 1
    rw [Int.mul_ediv_cancel_left k (by decide : (2 : ℤ) ≠ 0)]
  right_inv v := by
    apply Multiplicative.toAdd.injective
    funext i; fin_cases i
    change (2 * Multiplicative.toAdd v 0) / 2 = Multiplicative.toAdd v 0
    exact Int.mul_ediv_cancel_left (Multiplicative.toAdd v 0) (by decide : (2 : ℤ) ≠ 0)
  map_mul' x y := by
    rcases x with ⟨_, a, rfl⟩
    rcases y with ⟨_, b, rfl⟩
    apply Multiplicative.toAdd.injective
    funext i; fin_cases i
    change (2 * a + 2 * b) / 2 = (2 * a) / 2 + (2 * b) / 2
    rw [← mul_add, Int.mul_ediv_cancel_left (a + b) (by decide : (2 : ℤ) ≠ 0),
      Int.mul_ediv_cancel_left a (by decide : (2 : ℤ) ≠ 0),
      Int.mul_ediv_cancel_left b (by decide : (2 : ℤ) ≠ 0)]

private def dinfTrans : Fin 4 → DihedralGroup 0
  | ⟨0, _⟩ => DihedralGroup.r 0
  | ⟨1, _⟩ => DihedralGroup.r 1
  | ⟨2, _⟩ => DihedralGroup.sr 0
  | ⟨3, _⟩ => DihedralGroup.sr 1

private def dinfNF : DihedralGroup 0 → NormalFormWord 1 4
  | .r z =>
      let z' : ℤ := z
      if z' % 2 = 0 then ⟨fun _ ↦ z' / 2, ⟨0, by decide⟩⟩
      else ⟨fun _ ↦ z' / 2, ⟨1, by decide⟩⟩
  | .sr z =>
      let z' : ℤ := z
      if z' % 2 = 0 then ⟨fun _ ↦ -(z' / 2), ⟨2, by decide⟩⟩
      else ⟨fun _ ↦ -(z' / 2), ⟨3, by decide⟩⟩

private theorem dinf_mul_dinfTrans_r (z : ℤ) :
    DihedralGroup.r ((2 * (dinfNF (DihedralGroup.r z)).coords 0 : ℤ) : ZMod 0) *
      dinfTrans (dinfNF (DihedralGroup.r z)).transIdx = DihedralGroup.r (z : ZMod 0) := by
  dsimp only [dinfNF]
  split_ifs with h
  · change DihedralGroup.r ((2 * (z / 2) : ℤ) : ZMod 0) * DihedralGroup.r 0 = DihedralGroup.r z
    rw [DihedralGroup.r_mul_r]; congr 1; change 2 * (z / 2) + 0 = z; omega
  · change DihedralGroup.r ((2 * (z / 2) : ℤ) : ZMod 0) * DihedralGroup.r 1 = DihedralGroup.r z
    rw [DihedralGroup.r_mul_r]; congr 1; change 2 * (z / 2) + 1 = z; omega

private theorem dinf_mul_dinfTrans_sr (z : ℤ) :
    DihedralGroup.r ((2 * (dinfNF (DihedralGroup.sr z)).coords 0 : ℤ) : ZMod 0) *
      dinfTrans (dinfNF (DihedralGroup.sr z)).transIdx = DihedralGroup.sr (z : ZMod 0) := by
  dsimp only [dinfNF]
  split_ifs with h
  · change DihedralGroup.r ((2 * -(z / 2) : ℤ) : ZMod 0) * DihedralGroup.sr 0 = DihedralGroup.sr z
    rw [DihedralGroup.r_mul_sr]; congr 1; change 0 - 2 * -(z / 2) = z; omega
  · change DihedralGroup.r ((2 * -(z / 2) : ℤ) : ZMod 0) * DihedralGroup.sr 1 = DihedralGroup.sr z
    rw [DihedralGroup.r_mul_sr]; congr 1; change 1 - 2 * -(z / 2) = z; omega

private theorem dinf_mul_dinfTrans_eq_self (g : DihedralGroup 0) :
    DihedralGroup.r ((2 * (dinfNF g).coords 0 : ℤ) : ZMod 0) *
      dinfTrans (dinfNF g).transIdx = g := by
  cases g with
  | r z => exact dinf_mul_dinfTrans_r z
  | sr z => exact dinf_mul_dinfTrans_sr z

private def dinfSubgroupTransversal : SubgroupTransversal (DihedralGroup 0) 1 4 where
  indexPos := by decide
  subgroup := dinfSubgroup
  normal := dinfSubgroup_normal
  fullyCharacteristic := dinfSubgroup_fullyCharacteristic
  basisEquiv := dinfBasisEquiv
  trans := dinfTrans
  trans_zero := rfl
  unique_decomp g := by
    refine ⟨((dinfNF g).coords, (dinfNF g).transIdx), (dinf_mul_dinfTrans_eq_self g).symm, ?_⟩
    rintro ⟨v, j⟩ hg
    have hEq : DihedralGroup.r ((2 * v 0 : ℤ) : ZMod 0) * dinfTrans j =
        DihedralGroup.r ((2 * (dinfNF g).coords 0 : ℤ) : ZMod 0) *
          dinfTrans (dinfNF g).transIdx :=
      hg.symm.trans (dinf_mul_dinfTrans_eq_self g).symm
    generalize ha : v 0 = a at hEq
    generalize hb : (dinfNF g).coords 0 = b at hEq
    generalize hk : (dinfNF g).transIdx = k at hEq ⊢
    have hpair : a = b ∧ j = k := by
      fin_cases j <;> fin_cases k <;>
        simp only [dinfTrans, DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
          DihedralGroup.r.injEq, DihedralGroup.sr.injEq, reduceCtorEq] at hEq
      · exact ⟨by have h : (2 * a : ℤ) + 0 = 2 * b + 0 := hEq; omega, rfl⟩
      · exact ⟨by have h : (2 * a : ℤ) + 0 = 2 * b + 1 := hEq; omega, by
          have h : (2 * a : ℤ) + 0 = 2 * b + 1 := hEq; omega⟩
      · exact ⟨by have h : (2 * a : ℤ) + 1 = 2 * b + 0 := hEq; omega, by
          have h : (2 * a : ℤ) + 1 = 2 * b + 0 := hEq; omega⟩
      · exact ⟨by have h : (2 * a : ℤ) + 1 = 2 * b + 1 := hEq; omega, rfl⟩
      · exact ⟨by have h : (0 : ℤ) - 2 * a = 0 - 2 * b := hEq; omega, rfl⟩
      · exact ⟨by have h : (0 : ℤ) - 2 * a = 1 - 2 * b := hEq; omega, by
          have h : (0 : ℤ) - 2 * a = 1 - 2 * b := hEq; omega⟩
      · exact ⟨by have h : (1 : ℤ) - 2 * a = 0 - 2 * b := hEq; omega, by
          have h : (1 : ℤ) - 2 * a = 0 - 2 * b := hEq; omega⟩
      · exact ⟨by have h : (1 : ℤ) - 2 * a = 1 - 2 * b := hEq; omega, rfl⟩
    refine Prod.ext ?_ hpair.2
    funext i; fin_cases i; exact ha.trans (hpair.1.trans hb.symm)

private theorem dinfSubgroupTransversal_evalNF (w : NormalFormWord 1 4) :
    dinfSubgroupTransversal.evalNF w =
      DihedralGroup.r ((2 * w.coords 0 : ℤ) : ZMod 0) * dinfTrans w.transIdx := by
  rw [SubgroupTransversal.evalNF_apply, SubgroupTransversal.evalCoords_apply]
  rfl

private theorem dinfSubgroupTransversal_evalNF_dinfNF (g : DihedralGroup 0) :
    dinfSubgroupTransversal.evalNF (dinfNF g) = g := by
  rw [dinfSubgroupTransversal_evalNF]
  exact dinf_mul_dinfTrans_eq_self g

private def dinfEvalSym : GenTransSymbol 1 4 → DihedralGroup 0
  | .basisPos _ => DihedralGroup.r 2
  | .basisNeg _ => DihedralGroup.r (-2)
  | .trans j => dinfTrans j

private theorem dinfSubgroupTransversal_evalSymbol (s : GenTransSymbol 1 4) :
    dinfSubgroupTransversal.evalSymbol s = dinfEvalSym s := by
  cases s with
  | basisPos i =>
    fin_cases i
    rw [SubgroupTransversal.evalSymbol_basisPos, SubgroupTransversal.evalCoords_apply]
    change DihedralGroup.r ((2 * (Pi.single (0 : Fin 1) (1 : ℤ) : Fin 1 → ℤ) 0 : ℤ) : ZMod 0) =
      DihedralGroup.r 2
    simp
  | basisNeg i =>
    fin_cases i
    rw [SubgroupTransversal.evalSymbol_basisNeg, SubgroupTransversal.evalCoords_apply]
    change DihedralGroup.r ((2 * (Pi.single (0 : Fin 1) (-1 : ℤ) : Fin 1 → ℤ) 0 : ℤ) : ZMod 0) =
      DihedralGroup.r (-2)
    simp
  | trans j =>
    rw [SubgroupTransversal.evalSymbol_trans]; rfl

private def dinfGenFinset : Finset (DihedralGroup 0) :=
  {DihedralGroup.r 1, DihedralGroup.r (-1), DihedralGroup.sr 0,
   DihedralGroup.r 2, DihedralGroup.r (-2)}

private theorem dinfGenFinset_closure :
    Submonoid.closure (dinfGenFinset : Set (DihedralGroup 0)) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hr1 : DihedralGroup.r 1 ∈ Submonoid.closure (dinfGenFinset : Set (DihedralGroup 0)) :=
    Submonoid.subset_closure (by simp [dinfGenFinset])
  have hrm1 : DihedralGroup.r (-1) ∈ Submonoid.closure (dinfGenFinset : Set (DihedralGroup 0)) :=
    Submonoid.subset_closure (by simp [dinfGenFinset])
  have hsr0 : DihedralGroup.sr 0 ∈ Submonoid.closure (dinfGenFinset : Set (DihedralGroup 0)) :=
    Submonoid.subset_closure (by simp [dinfGenFinset])
  have hr_mem : ∀ z : ℤ,
      DihedralGroup.r (z : ZMod 0) ∈ Submonoid.closure (dinfGenFinset : Set (DihedralGroup 0)) := by
    intro z
    cases z with
    | ofNat n =>
      have hpow : (DihedralGroup.r (1 : ZMod 0)) ^ n = DihedralGroup.r (n : ZMod 0) := by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ, ih, DihedralGroup.r_mul_r, Nat.cast_succ]
      rw [Int.ofNat_eq_natCast, Int.cast_natCast, ← hpow]
      exact Submonoid.pow_mem _ hr1 n
    | negSucc n =>
      have hpow : (DihedralGroup.r (-1 : ZMod 0)) ^ (n + 1) =
          DihedralGroup.r ((Int.negSucc n : ℤ) : ZMod 0) := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, ih, DihedralGroup.r_mul_r]; congr 1
      rw [← hpow]; exact Submonoid.pow_mem _ hrm1 (n + 1)
  cases g with
  | r z =>
    let z' : ℤ := z
    exact hr_mem z'
  | sr z =>
    let z' : ℤ := z
    have hsr : DihedralGroup.sr z = DihedralGroup.sr 0 * DihedralGroup.r (z' : ZMod 0) := by
      rw [DihedralGroup.sr_mul_r, zero_add]; rfl
    rw [hsr]; exact Submonoid.mul_mem _ hsr0 (hr_mem z')

private def dinfPresentation : VirtuallyAbelianPresentation where
  rank := 1
  index := 4
  indexPos := by decide
  mulTable a b := dinfNF (dinfEvalSym a * dinfEvalSym b)
  endoTable a := dinfNF (dinfEvalSym a)
  numGens := 5
  genWords i :=
    match i with
    | ⟨0, _⟩ => [.trans ⟨1, by decide⟩]
    | ⟨1, _⟩ => [.basisNeg 0, .trans ⟨1, by decide⟩]
    | ⟨2, _⟩ => [.trans ⟨2, by decide⟩]
    | ⟨3, _⟩ => [.basisPos 0]
    | ⟨4, _⟩ => [.basisNeg 0]
  genWeights _ := 1

private def dinfRealizes :
    Realizes dinfPresentation (DihedralGroup 0) (MonoidHom.id _) dinfGenFinset (fun _ ↦ 1) where
  decomp := dinfSubgroupTransversal
  mulTable_eq a b := by
    dsimp only [dinfPresentation] at a b ⊢
    rw [dinfSubgroupTransversal_evalNF_dinfNF, dinfSubgroupTransversal_evalSymbol,
      dinfSubgroupTransversal_evalSymbol]
  endoTable_eq a := by
    dsimp only [dinfPresentation] at a ⊢
    rw [dinfSubgroupTransversal_evalNF_dinfNF, dinfSubgroupTransversal_evalSymbol]
    rfl
  genWords_mem i := by
    fin_cases i
    · change dinfSubgroupTransversal.evalSymbolList [.trans ⟨1, by decide⟩] ∈ dinfGenFinset
      rw [SubgroupTransversal.evalSymbolList_cons, SubgroupTransversal.evalSymbolList_nil,
        mul_one, dinfSubgroupTransversal_evalSymbol]
      simp [dinfEvalSym, dinfTrans, dinfGenFinset]
    · change dinfSubgroupTransversal.evalSymbolList [.basisNeg 0, .trans ⟨1, by decide⟩] ∈
        dinfGenFinset
      rw [SubgroupTransversal.evalSymbolList_cons, SubgroupTransversal.evalSymbolList_cons,
        SubgroupTransversal.evalSymbolList_nil, mul_one, dinfSubgroupTransversal_evalSymbol,
        dinfSubgroupTransversal_evalSymbol]
      simp only [dinfEvalSym, dinfTrans, DihedralGroup.r_mul_r]
      have h : ((-2 : ZMod 0) + 1 : ZMod 0) = -1 := by decide
      rw [h]; simp [dinfGenFinset]
    · change dinfSubgroupTransversal.evalSymbolList [.trans ⟨2, by decide⟩] ∈ dinfGenFinset
      rw [SubgroupTransversal.evalSymbolList_cons, SubgroupTransversal.evalSymbolList_nil,
        mul_one, dinfSubgroupTransversal_evalSymbol]
      simp [dinfEvalSym, dinfTrans, dinfGenFinset]
    · change dinfSubgroupTransversal.evalSymbolList [.basisPos 0] ∈ dinfGenFinset
      rw [SubgroupTransversal.evalSymbolList_cons, SubgroupTransversal.evalSymbolList_nil,
        mul_one, dinfSubgroupTransversal_evalSymbol]
      simp [dinfEvalSym, dinfGenFinset]
    · change dinfSubgroupTransversal.evalSymbolList [.basisNeg 0] ∈ dinfGenFinset
      rw [SubgroupTransversal.evalSymbolList_cons, SubgroupTransversal.evalSymbolList_nil,
        mul_one, dinfSubgroupTransversal_evalSymbol]
      simp [dinfEvalSym, dinfGenFinset]
  genWords_surj s := by
    have hs : s.1 = DihedralGroup.r 1 ∨ s.1 = DihedralGroup.r (-1) ∨
        s.1 = DihedralGroup.sr 0 ∨ s.1 = DihedralGroup.r 2 ∨ s.1 = DihedralGroup.r (-2) := by
      simpa [dinfGenFinset] using s.2
    rcases hs with h | h | h | h | h
    · refine ⟨⟨0, by decide⟩, ?_⟩
      change dinfSubgroupTransversal.evalSymbolList [.trans ⟨1, by decide⟩] = s.1
      rw [SubgroupTransversal.evalSymbolList_cons, SubgroupTransversal.evalSymbolList_nil,
        mul_one, dinfSubgroupTransversal_evalSymbol]
      simp [dinfEvalSym, dinfTrans, h]
    · refine ⟨⟨1, by decide⟩, ?_⟩
      change dinfSubgroupTransversal.evalSymbolList [.basisNeg 0, .trans ⟨1, by decide⟩] = s.1
      rw [SubgroupTransversal.evalSymbolList_cons, SubgroupTransversal.evalSymbolList_cons,
        SubgroupTransversal.evalSymbolList_nil, mul_one, dinfSubgroupTransversal_evalSymbol,
        dinfSubgroupTransversal_evalSymbol]
      simp only [dinfEvalSym, dinfTrans, DihedralGroup.r_mul_r]
      rw [h]; congr 1
    · refine ⟨⟨2, by decide⟩, ?_⟩
      change dinfSubgroupTransversal.evalSymbolList [.trans ⟨2, by decide⟩] = s.1
      rw [SubgroupTransversal.evalSymbolList_cons, SubgroupTransversal.evalSymbolList_nil,
        mul_one, dinfSubgroupTransversal_evalSymbol]
      simp [dinfEvalSym, dinfTrans, h]
    · refine ⟨⟨3, by decide⟩, ?_⟩
      change dinfSubgroupTransversal.evalSymbolList [.basisPos 0] = s.1
      rw [SubgroupTransversal.evalSymbolList_cons, SubgroupTransversal.evalSymbolList_nil,
        mul_one, dinfSubgroupTransversal_evalSymbol]
      simp [dinfEvalSym, h]
    · refine ⟨⟨4, by decide⟩, ?_⟩
      change dinfSubgroupTransversal.evalSymbolList [.basisNeg 0] = s.1
      rw [SubgroupTransversal.evalSymbolList_cons, SubgroupTransversal.evalSymbolList_nil,
        mul_one, dinfSubgroupTransversal_evalSymbol]
      simp [dinfEvalSym, h]
  genWeights_eq _ := rfl

/-- On `DihedralGroup 0` with `φ = id`, the twisted subgroup `H(0)` is trivial. -/
private theorem dinf_twistedSubgroup_zero :
    dinfRealizes.subgroupOfGens (dinfPresentation.twistedSubgroupGens dinfPresentation.zeroTrans) =
      ⊥ := by
  rw [dinfRealizes.subgroupOfGens_twistedSubgroupGens, dinfRealizes.trans_zeroTrans]
  ext g
  simp only [mem_twistedSubgroup_iff, Subgroup.mem_bot, MonoidHom.id_apply, one_mul, inv_one,
    mul_one, mul_inv_cancel]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨1, dinfSubgroup.one_mem, h.symm⟩⟩

/-- Every patterned word has weight at least the length of its pattern. -/
private theorem dinf_length_le_weightPatternedWord
    (π : List (Fin dinfPresentation.yGenList.length))
    (v : Fin (dinfPresentation.patternDim π) → ℕ) :
    π.length ≤ dinfPresentation.weightPatternedWord π v := by
  induction π with
  | nil => simp
  | cons y π ih =>
    rw [dinfPresentation.weightPatternedWord_apply, dinfPresentation.patternedWordList_cons,
      dinfPresentation.weightNFList_append, dinfPresentation.weightNFList_cons]
    have hpos : 1 ≤ (dinfPresentation.extGenWeight (dinfPresentation.yGen y) : ℕ) :=
      (dinfPresentation.extGenWeight (dinfPresentation.yGen y)).pos
    have htail : π.length ≤ dinfPresentation.weightPatternedWord π (dinfPresentation.tailBlock v) :=
      ih (dinfPresentation.tailBlock v)
    rw [dinfPresentation.weightPatternedWord_apply] at htail
    simp only [List.length_cons]
    omega

/-- Any generator `g ∈ dinfGenFinset` lying in `N` (i.e. with `transIdx g = 0`) has weight at most
`1`, forcing its unique geodesic coset representative to have the empty pattern `[]`. -/
private theorem dinf_pattern_eq_nil_of_mem_gen
    {g : DihedralGroup 0} (hg : g ∈ dinfGenFinset)
    (htr : dinfRealizes.decomp.transIdx g = dinfPresentation.zeroTrans)
    {π : List (Fin dinfPresentation.yGenList.length)}
    (hπ : π ∈ dinfPresentation.allPatterns)
    {v : Fin (dinfPresentation.patternDim π) → ℕ}
    (hv : v ∈ dinfPresentation.uniqueCosetSet
      (dinfPresentation.twistedSubgroupGens (dinfPresentation.patternTrans π)) π)
    (heval : dinfRealizes.decomp.evalNF (dinfPresentation.evalPatternedWord π v) = g) :
    π = [] := by
  have hπ_tr : dinfPresentation.patternTrans π = dinfPresentation.zeroTrans := by
    rw [← htr, ← heval, SubgroupTransversal.transIdx_apply,
      dinfRealizes.decomp.normalForm_evalNF, dinfRealizes.evalPatternedWord_eq]
  rw [hπ_tr] at hv
  have hv_wt : dinfPresentation.weightPatternedWord π v =
      elemWeight dinfGenFinset (fun _ ↦ 1) g := by
    have hsw := dinfRealizes.weightPatternedWord_eq_subsetWeight_of_mem_uniqueCosetSet
      dinfGenFinset_closure _ hπ hv
    rw [dinf_twistedSubgroup_zero] at hsw
    have hset : {x : DihedralGroup 0 |
        ∃ h ∈ (⊥ : Subgroup (DihedralGroup 0)),
          x = h * dinfRealizes.decomp.evalNF (dinfPresentation.evalPatternedWord π v)} = {g} := by
      ext x; simp [heval]
    rw [hset, subsetWeight_eq_sInf, Set.image_singleton, csInf_singleton] at hsw
    exact hsw
  have hg_le : elemWeight dinfGenFinset (fun _ ↦ 1) g ≤ 1 := by
    have hw := elemWeight_le_wordWeight (S := dinfGenFinset) (fun _ ↦ 1)
      (w := [(⟨g, hg⟩ : dinfGenFinset)]) (g := g) (by simp [wordEval_cons])
    simpa [wordWeight_singleton] using hw
  have hlen : π.length ≤ 1 :=
    (dinf_length_le_weightPatternedWord π v).trans (hv_wt ▸ hg_le)
  cases π with
  | nil => rfl
  | cons y π' =>
    cases π' with
    | nil =>
      have hev_y : dinfRealizes.decomp.evalNF (dinfPresentation.evalPattern [y]) =
          dinfRealizes.decomp.evalNF (dinfPresentation.yGen y) := by
        rw [dinfPresentation.evalPattern_apply, List.map_singleton,
          dinfRealizes.evalNF_evalNFList, List.map_singleton, List.prod_singleton]
      have htr_y : dinfPresentation.patternTrans [y] = (dinfPresentation.yGen y).transIdx := by
        rw [dinfPresentation.patternTrans_apply, dinfRealizes.decomp.evalNF_injective hev_y]
      exact absurd (htr_y.symm.trans hπ_tr) (dinfPresentation.yGen_transIdx_ne y)
    | cons _ _ => simp at hlen

/-- Counterexample to permutation-only deduplication without stabilizer canonicalization: on the
infinite dihedral group `G = DihedralGroup 0` with `φ = id`, finite symmetric generating set
`S = {r 1, r (-1), sr 0, r 2, r (-2)}`, unit weights `ω ≡ 1`, and the fully characteristic index-4
subgroup `N = ⟨r 2⟩ ≅ ℤ`, the all-empty permissible tuple `πs = (ε, ε, ε, ε)` admits two distinct
elements `vs₁ ≠ vs₂` in `C(πs)` whose `0`-th entries represent the same conjugacy class
`[r 2]_id`. -/
theorem counterexample_thm_mainthm_R0_uniqueness :
    let S : Finset (DihedralGroup 0) :=
      {DihedralGroup.r 1, DihedralGroup.r (-1), DihedralGroup.sr 0,
       DihedralGroup.r 2, DihedralGroup.r (-2)}
    ∃ (P : VirtuallyAbelianPresentation)
      (R : Realizes P (DihedralGroup 0) (MonoidHom.id _) S (fun _ ↦ 1))
      (πs : Fin P.index → List (Fin P.yGenList.length))
      (vs₁ vs₂ : (j : Fin P.index) → Fin (P.patternDim (πs j)) → ℕ),
      Submonoid.closure (S : Set (DihedralGroup 0)) = ⊤ ∧
      Describes P (DihedralGroup 0) (MonoidHom.id _) S (fun _ ↦ 1) ∧
      P.IsPermissible πs ∧
      vs₁ ∈ P.tupleCSet πs ∧ vs₂ ∈ P.tupleCSet πs ∧ vs₁ ≠ vs₂ ∧
      MonoidHom.IsTwistedConj (MonoidHom.id _)
        (R.decomp.evalNF (P.evalPatternedWord (πs P.zeroTrans) (vs₁ P.zeroTrans)))
        (R.decomp.evalNF (P.evalPatternedWord (πs P.zeroTrans) (vs₂ P.zeroTrans))) := by
  have hr2_mem : DihedralGroup.r (2 : ZMod 0) ∈ dinfGenFinset := by simp [dinfGenFinset]
  have hrm2_mem : DihedralGroup.r (-2 : ZMod 0) ∈ dinfGenFinset := by simp [dinfGenFinset]
  have hr2_tr : dinfRealizes.decomp.transIdx (DihedralGroup.r 2) = dinfPresentation.zeroTrans := by
    have hev : dinfRealizes.decomp.evalNF ⟨fun _ ↦ 1, dinfPresentation.zeroTrans⟩ =
        DihedralGroup.r 2 := by
      rw [dinfPresentation.zeroTrans_eq]
      change dinfSubgroupTransversal.evalNF ⟨fun _ ↦ 1, ⟨0, by decide⟩⟩ = DihedralGroup.r 2
      rw [dinfSubgroupTransversal_evalNF]; simp [dinfTrans]
    rw [← hev, SubgroupTransversal.transIdx_apply, dinfRealizes.decomp.normalForm_evalNF]
  have hrm2_tr :
      dinfRealizes.decomp.transIdx (DihedralGroup.r (-2)) = dinfPresentation.zeroTrans := by
    have hev : dinfRealizes.decomp.evalNF ⟨fun _ ↦ -1, dinfPresentation.zeroTrans⟩ =
        DihedralGroup.r (-2) := by
      rw [dinfPresentation.zeroTrans_eq]
      change dinfSubgroupTransversal.evalNF ⟨fun _ ↦ -1, ⟨0, by decide⟩⟩ = DihedralGroup.r (-2)
      rw [dinfSubgroupTransversal_evalNF]; simp [dinfTrans]
    rw [← hev, SubgroupTransversal.transIdx_apply, dinfRealizes.decomp.normalForm_evalNF]
  have hcoset_r2 : ∀ (s : ZMod 0) (j : Fin 4) (y : DihedralGroup 0),
      y ∈ twistedConjSet (MonoidHom.id _)
        {x : DihedralGroup 0 | ∃ n ∈ dinfSubgroup, x = n * dinfTrans j}
        {DihedralGroup.r s} ↔
      y = if j.1 < 2 then DihedralGroup.r s else DihedralGroup.r (-s) := by
    intro s j y
    simp only [mem_twistedConjSet_singleton_iff, MonoidHom.id_apply]
    constructor
    · rintro ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, rfl⟩
      fin_cases j <;> simp [dinfTrans]
      ring
    · intro hy
      refine ⟨dinfTrans j, ⟨1, dinfSubgroup.one_mem, (one_mul _).symm⟩, ?_⟩
      rw [hy]
      fin_cases j <;> simp [dinfTrans]
  obtain ⟨πs₁, vs₁, hperm₁, hvs₁, hmem₁, _⟩ :=
    dinfRealizes.exists_tupleCSet_of_elem dinfGenFinset_closure (DihedralGroup.r 2)
  obtain ⟨πs₂, vs₂, hperm₂, hvs₂, hmem₂, _⟩ :=
    dinfRealizes.exists_tupleCSet_of_elem dinfGenFinset_closure (DihedralGroup.r (-2))
  have hπ₁ : πs₁ = fun _ ↦ [] := by
    funext j
    have hj := (hcoset_r2 2 j _).mp (hmem₁ j)
    have hp₁ := ((dinfPresentation.isPermissible_iff _).mp hperm₁).1 j
    have hv₁ := ((dinfPresentation.mem_tupleCSet_iff ..).mp hvs₁).1 j
    split_ifs at hj with hlt
    · exact dinf_pattern_eq_nil_of_mem_gen hr2_mem hr2_tr hp₁ hv₁ hj
    · exact dinf_pattern_eq_nil_of_mem_gen hrm2_mem hrm2_tr hp₁ hv₁ hj
  have hπ₂ : πs₂ = fun _ ↦ [] := by
    funext j
    have hj := (hcoset_r2 (-2) j _).mp (hmem₂ j)
    have hp₂ := ((dinfPresentation.isPermissible_iff _).mp hperm₂).1 j
    have hv₂ := ((dinfPresentation.mem_tupleCSet_iff ..).mp hvs₂).1 j
    split_ifs at hj with hlt
    · exact dinf_pattern_eq_nil_of_mem_gen hrm2_mem hrm2_tr hp₂ hv₂ hj
    · rw [neg_neg] at hj
      exact dinf_pattern_eq_nil_of_mem_gen hr2_mem hr2_tr hp₂ hv₂ hj
  have h0₁ : dinfRealizes.decomp.evalNF
      (dinfPresentation.evalPatternedWord (πs₁ dinfPresentation.zeroTrans)
        (vs₁ dinfPresentation.zeroTrans)) = DihedralGroup.r 2 := by
    have h := (hcoset_r2 2 dinfPresentation.zeroTrans _).mp (hmem₁ dinfPresentation.zeroTrans)
    have hlt : dinfPresentation.zeroTrans.1 < 2 := by rw [dinfPresentation.zeroTrans_eq]; decide
    simpa [hlt] using h
  have h0₂ : dinfRealizes.decomp.evalNF
      (dinfPresentation.evalPatternedWord (πs₂ dinfPresentation.zeroTrans)
        (vs₂ dinfPresentation.zeroTrans)) = DihedralGroup.r (-2) := by
    have h := (hcoset_r2 (-2) dinfPresentation.zeroTrans _).mp (hmem₂ dinfPresentation.zeroTrans)
    have hlt : dinfPresentation.zeroTrans.1 < 2 := by rw [dinfPresentation.zeroTrans_eq]; decide
    simpa [hlt] using h
  subst hπ₁
  have hπ₂' : πs₂ = fun _ ↦ [] := hπ₂
  subst hπ₂'
  refine ⟨dinfPresentation, dinfRealizes, fun _ ↦ [], vs₁, vs₂,
    dinfGenFinset_closure, (describes_iff ..).mpr ⟨dinfRealizes⟩, hperm₁, hvs₁, hvs₂, ?_, ?_⟩
  · intro hEq
    subst hEq
    have hcontra : DihedralGroup.r (2 : ZMod 0) = DihedralGroup.r (-2 : ZMod 0) :=
      h0₁.symm.trans h0₂
    exact absurd hcontra (by decide)
  · rw [h0₁, h0₂, MonoidHom.isTwistedConj_iff]
    refine ⟨DihedralGroup.sr 0, ?_⟩
    simp [MonoidHom.twistedConj_def]

end CounterexampleDInf

end Papers.arxiv_2410_18753
