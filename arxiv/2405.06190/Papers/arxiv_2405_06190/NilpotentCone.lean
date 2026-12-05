module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Needham, Clayton Shonkwiler, "Geometric
   approaches to matrix normalization and graph balancing", arXiv:2405.06190,
   https://arxiv.org/abs/2405.06190, DOI: https://doi.org/10.1017/fms.2025.10105. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_06190/README.md.
-/

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.LocallyClosed
public import Papers.arxiv_2405_06190.Defs
public import TauCeti.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.LinearAlgebra.End.JordanChain.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.Rank.Closed

/-!
# Nilpotent Jordan Orbits and Submanifold Decomposition of the Nilpotent Cone

This module formalizes the Jordan orbit decomposition and smooth embedded submanifold structure of
the real nilpotent cone $\mathcal{P}_d^{\mathbb{R}} \subset \mathbb{R}^{d \times d}$ and the
complex nilpotent cone $\mathcal{P}_d \subset \mathbb{C}^{d \times d}$ from §3.2–3.3 of Needham
and Shonkwiler, *Geometric Approaches to Matrix Normalization and Graph Balancing*
(`arXiv:2405.06190`), under standard Lean axioms.

## Main declarations

* `jordanMatrix`, `jordanMatrix_apply`, `jordanMatrix_pow_dim`, `exists_jordanMatrix_conj`,
  `mem_orbit_jordanMatrix_iff`: standard nilpotent Jordan normal forms over any field, existence,
  and rank-of-powers conjugacy characterization.
* `isLocallyClosed_orbit_jordanMatrix`, `adMap`, `adMap_apply`, `finrank_ker_adMap_ge`,
  `isEmbeddedSubmanifold_jordanOrbit`: each $\mathrm{GL}_d(K)$-orbit ($K = \mathbb{R}, \mathbb{C}$)
  of a nilpotent Jordan matrix is locally closed and a smooth ($C^\infty$) embedded submanifold
  with centralizer of dimension at least $d$ over $K$.
* `real_nilpotentCone_union_submanifolds`, `complex_nilpotentCone_union_submanifolds`: finite
  decomposition of $\mathcal{P}_d^{\mathbb{R}}$ (resp. $\mathcal{P}_d$) into $C^\infty$ embedded
  submanifolds of real codimension at least $d$ (resp. $2d$).

## Source correspondence

* §3.3 (`lem:nilpotent_cone_structure_real`, `main.tex:648-668`) and §3.2 complex submanifold
  decomposition (`main.tex:611-617`): `jordanMatrix`, `exists_jordanMatrix_conj`,
  `mem_orbit_jordanMatrix_iff`, `isLocallyClosed_orbit_jordanMatrix`, `finrank_ker_adMap_ge`,
  `isEmbeddedSubmanifold_jordanOrbit`, `real_nilpotentCone_union_submanifolds`,
  `complex_nilpotentCone_union_submanifolds`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06190

open Matrix
open scoped Topology

/-! ### Nilpotent Jordan Normal Form and Rank-of-Powers Conjugacy -/

section NilpotentJordanNormalForm

/-- Standard nilpotent Jordan matrix parameterized by its superdiagonal `0`/`1` pattern
`p : Fin (d - 1) → Bool`, having `1` at `(i, i + 1)` when `p i = true` and `0` elsewhere. -/
def jordanMatrix (K : Type*) [Zero K] [One K] {d : ℕ} (p : Fin (d - 1) → Bool) :
    Matrix (Fin d) (Fin d) K :=
  Matrix.of fun i j ↦
    if h : (i : ℕ) + 1 = (j : ℕ) then
      if p ⟨i, by omega⟩ then 1 else 0
    else 0

/-- Entry evaluation of `jordanMatrix`. -/
@[simp]
theorem jordanMatrix_apply (K : Type*) [Zero K] [One K] {d : ℕ}
    (p : Fin (d - 1) → Bool) (i j : Fin d) :
    jordanMatrix K p i j =
      if h : (i : ℕ) + 1 = (j : ℕ) then
        if p ⟨i, by omega⟩ then 1 else 0
      else 0 := by rfl

private def linked {d : ℕ} (p : Fin (d - 1) → Bool) (i : ℕ) : Bool :=
  if h : i < d - 1 then p ⟨i, h⟩ else false

private def blockStart {d : ℕ} (p : Fin (d - 1) → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if linked p n then blockStart p n else n + 1

private lemma blockStart_le {d : ℕ} (p : Fin (d - 1) → Bool) (n : ℕ) : blockStart p n ≤ n := by
  induction n with
  | zero => simp [blockStart]
  | succ n ih => simp only [blockStart]; split_ifs <;> omega

private lemma blockStart_idem {d : ℕ} (p : Fin (d - 1) → Bool) (n : ℕ) :
    blockStart p (blockStart p n) = blockStart p n := by
  induction n with
  | zero => simp [blockStart]
  | succ n ih =>
    simp only [blockStart]; split_ifs with h
    · exact ih
    · simp [blockStart, h]

private lemma linked_of_blockStart_lt {d : ℕ} (p : Fin (d - 1) → Bool) {n t : ℕ}
    (h₁ : blockStart p n ≤ t) (h₂ : t < n) : linked p t = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [blockStart] at h₁
    split_ifs at h₁ with h
    · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp h₂) with rfl | htn
      · exact h
      · exact ih h₁ htn
    · omega

private lemma pow_jordanMatrix_apply (K : Type*) [Semiring K] {d : ℕ}
    (p : Fin (d - 1) → Bool) (k : ℕ) (r c : Fin d) :
    ((jordanMatrix K p) ^ k) r c =
      if (r : ℕ) + k = (c : ℕ) ∧ ∀ t < k, linked p ((r : ℕ) + t) = true then 1 else 0 := by
  induction k generalizing r c with
  | zero =>
    simp only [pow_zero, Nat.add_zero, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true,
      and_true]
    by_cases h : r = c
    · subst h; simp
    · rw [Matrix.one_apply_ne h, ite_eq_right_iff.2 fun h' ↦ absurd (Fin.ext h') h]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases hc : ∃ m : Fin d, (m : ℕ) + 1 = (c : ℕ) ∧ linked p (m : ℕ) = true
    · obtain ⟨m, hm1, hm2⟩ := hc
      rw [Finset.sum_eq_single m]
      · rw [ih r m, jordanMatrix_apply]
        have hdm : (m : ℕ) < d - 1 := by omega
        have hpm : p ⟨m, hdm⟩ = true := by simpa [linked, hdm] using hm2
        simp only [hm1, ↓reduceDIte, hpm, ↓reduceIte, mul_one]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; apply h2; refine ⟨by omega, fun t ht ↦ ?_⟩
          rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp ht) with rfl | htk
          · rwa [h1.1]
          · exact h1.2 t htk
        · exfalso; apply h1; refine ⟨by omega, fun t ht ↦ h2.2 t (by omega)⟩
        · rfl
      · intro m' _ hm'; rw [jordanMatrix_apply]
        by_cases h1 : (m' : ℕ) + 1 = (c : ℕ)
        · exfalso; exact hm' (Fin.ext (by omega))
        · simp [h1]
      · intro hm_mem; exact (hm_mem (Finset.mem_univ m)).elim
    · push Not at hc
      have hsum0 : ∑ m : Fin d, ((jordanMatrix K p) ^ k) r m * jordanMatrix K p m c = 0 := by
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [jordanMatrix_apply]
        split_ifs with hm1 hm2
        · have hdm : (m : ℕ) < d - 1 := by omega
          exact False.elim ((hc m hm1) (by simpa [linked, hdm] using hm2))
        all_goals simp
      rw [hsum0, eq_comm, ite_eq_right_iff]
      rintro ⟨hrc, hlink⟩; exfalso
      exact (hc ⟨(r : ℕ) + k, by omega⟩ (by dsimp; omega)) (hlink k (Nat.lt_succ_self k))

/-- Every `jordanMatrix K p` is nilpotent (`(jordanMatrix K p) ^ d = 0`). -/
theorem jordanMatrix_pow_dim (K : Type*) [Semiring K] {d : ℕ} (p : Fin (d - 1) → Bool) :
    (jordanMatrix K p) ^ d = 0 := by
  ext r c; rw [pow_jordanMatrix_apply, Matrix.zero_apply, ite_eq_right_iff]
  rintro ⟨h, _⟩; omega

/-- Every nilpotent matrix over a field `K` is conjugate by `GL (Fin d) K` to a standard
`jordanMatrix K p`. -/
theorem exists_jordanMatrix_conj {K : Type*} [Field K] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) K} (hA : IsNilpotent A) :
    ∃ (p : Fin (d - 1) → Bool) (g : GL (Fin d) K),
      (g : Matrix (Fin d) (Fin d) K) * jordanMatrix K p *
        ((g⁻¹ : GL (Fin d) K) : Matrix (Fin d) (Fin d) K) = A := by
  let f : Module.End K (Fin d → K) := Matrix.toLin' A
  have hf : IsNilpotent f := by
    obtain ⟨m, hm⟩ := hA; exact ⟨m, by rw [← Matrix.toLin'_pow, hm, map_zero]⟩
  obtain ⟨ι, _, ⟨c⟩⟩ := Module.End.exists_jordanChainBasis hf
  let m := Fintype.card ι
  let σ : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let len' : Fin m → ℕ := fun k ↦ c.len (σ k)
  have hlen_pos (k : Fin m) : 0 < len' k := c.len_pos (σ k)
  have hd : ∑ k : Fin m, len' k = d := by
    have h1 := c.finrank_eq_sum_len
    rw [Module.finrank_fin_fun] at h1
    rw [h1, ← Fintype.sum_equiv σ.symm (fun i ↦ c.len i) len' (fun i ↦ by simp [len', σ])]
  let e : (Σ k : Fin m, Fin (len' k)) ≃ Fin d := finSigmaFinEquiv.trans (finCongr hd)
  let p : Fin (d - 1) → Bool := fun i ↦
    decide ((e.symm ⟨i.1, by omega⟩).1 = (e.symm ⟨i.1 + 1, by omega⟩).1)
  let J := jordanMatrix K p
  let gEnd : Module.End K (Fin d → K) := Matrix.toLin' J
  let lastIdx (k : Fin m) : Fin (len' k) := ⟨len' k - 1, Nat.sub_lt (hlen_pos k) zero_lt_one⟩
  have he_val (k : Fin m) (a : Fin (len' k)) :
      (e ⟨k, a⟩ : ℕ) = (∑ i : Fin k.1, len' (Fin.castLE k.2.le i)) + a.1 := by simp [e]
  have he_succ (k : Fin m) (a : ℕ) (ha1 : a + 1 < len' k) :
      (e ⟨k, ⟨a + 1, ha1⟩⟩ : ℕ) = (e ⟨k, ⟨a, by omega⟩⟩ : ℕ) + 1 := by simp only [he_val]; omega
  have he_linked (k : Fin m) (a : ℕ) (ha1 : a + 1 < len' k) :
      linked p (e ⟨k, ⟨a, by omega⟩⟩ : ℕ) = true := by
    have hlt : (e ⟨k, ⟨a, by omega⟩⟩ : ℕ) < d - 1 := by
      have := (e ⟨k, ⟨a + 1, ha1⟩⟩).isLt; rw [he_succ k a ha1] at this; omega
    simp only [linked, hlt, ↓reduceDIte, p, decide_eq_true_eq]
    have h0 : (⟨(e ⟨k, ⟨a, by omega⟩⟩ : ℕ), by omega⟩ : Fin d) = e ⟨k, ⟨a, by omega⟩⟩ :=
      Fin.ext rfl
    have h1 : (⟨(e ⟨k, ⟨a, by omega⟩⟩ : ℕ) + 1, by omega⟩ : Fin d) = e ⟨k, ⟨a + 1, ha1⟩⟩ :=
      Fin.ext (he_succ k a ha1).symm
    rw [h0, h1, e.symm_apply_apply, e.symm_apply_apply]
  have hhead_pow (k : Fin m) (t : ℕ) (ht : t < len' k) :
      (gEnd ^ t) (Pi.single (e ⟨k, lastIdx k⟩) 1) =
        Pi.single (e ⟨k, ⟨len' k - 1 - t, by omega⟩⟩) 1 := by
    ext r
    have hpow : gEnd ^ t = Matrix.toLin' (J ^ t) := by rw [← Matrix.toLin'_pow]
    rw [hpow, Matrix.toLin'_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
      Matrix.col_apply, pow_jordanMatrix_apply]
    have hidx : (e ⟨k, lastIdx k⟩ : ℕ) = (e ⟨k, ⟨len' k - 1 - t, by omega⟩⟩ : ℕ) + t := by
      simp only [he_val, lastIdx]; have := hlen_pos k; omega
    by_cases hr : r = e ⟨k, ⟨len' k - 1 - t, by omega⟩⟩
    · subst hr
      have hlink : ∀ s < t, linked p ((e ⟨k, ⟨len' k - 1 - t, by omega⟩⟩ : ℕ) + s) = true := by
        intro s hs
        have hstep : (e ⟨k, ⟨len' k - 1 - t, by omega⟩⟩ : ℕ) + s =
            (e ⟨k, ⟨len' k - 1 - t + s, by omega⟩⟩ : ℕ) := by simp only [he_val]; omega
        rw [hstep]; exact he_linked k (len' k - 1 - t + s) (by omega)
      simp only [hidx, true_and, Pi.single_eq_same]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hlink h
    · have hne : ¬ (r : ℕ) + t = (e ⟨k, lastIdx k⟩ : ℕ) := fun heq ↦ hr (Fin.ext (by omega))
      simp [hne, hr]
  let revSigma : (Σ k : Fin m, Fin (len' k)) ≃ Fin d :=
    (Equiv.sigmaCongrRight fun k ↦ Fin.revPerm).trans e
  have hrev_fun : (fun q : Σ k : Fin m, Fin (len' k) ↦
      (gEnd ^ (q.2 : ℕ)) (Pi.single (e ⟨q.1, lastIdx q.1⟩) 1)) =
      (fun r : Fin d ↦ Pi.single r (1 : K)) ∘ revSigma := by
    ext ⟨k, a⟩ r
    simp only [Function.comp_apply, revSigma, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
      Fin.revPerm_apply]
    rw [hhead_pow k a.1 a.2]
    refine congrArg (fun x ↦ Pi.single x (1 : K) r) ?_
    refine congrArg e (Sigma.ext rfl (heq_of_eq (Fin.ext ?_)))
    simp only [Fin.val_rev]; omega
  let d_jc : Module.End.JordanChainBasis gEnd (Fin m) :=
    { len := len'
      head := fun k ↦ Pi.single (e ⟨k, lastIdx k⟩) 1
      len_pos := hlen_pos
      pow_len_apply_head := fun k ↦ by
        rw [show len' k = (len' k - 1) + 1 by have := hlen_pos k; omega, pow_succ',
          mul_apply_eq_comp, hhead_pow k (len' k - 1) (Nat.sub_lt (hlen_pos k) zero_lt_one)]
        ext r
        rw [Matrix.toLin'_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
          Matrix.col_apply]
        dsimp only [J]
        rw [jordanMatrix_apply]
        simp only [Nat.sub_self, Pi.zero_apply, dite_eq_right_iff, ite_eq_right_iff, one_ne_zero]
        intro h1 hp
        have h0 : (⟨(r : ℕ), by omega⟩ : Fin d) = r := Fin.ext rfl
        have h1' : (⟨(r : ℕ) + 1, by omega⟩ : Fin d) = e ⟨k, ⟨0, hlen_pos k⟩⟩ := Fin.ext h1
        rcases hsr : e.symm r with ⟨k', a'⟩
        have hk' : k' = k := by
          have := decide_eq_true_eq.mp hp
          rwa [h0, h1', hsr, e.symm_apply_apply] at this
        subst hk'
        have heq_r : e ⟨k', a'⟩ = r := by rw [← hsr, e.apply_symm_apply]
        have hle : (e ⟨k', ⟨0, hlen_pos k'⟩⟩ : ℕ) ≤ (r : ℕ) := by
          rw [← heq_r, he_val, he_val]; simp
        omega
      linearIndependent := by
        rw [hrev_fun, linearIndependent_equiv revSigma]
        convert (Pi.basisFun K (Fin d)).linearIndependent using 1
        ext r; simp [Pi.basisFun_apply]
      span_eq_top := by
        rw [hrev_fun, EquivLike.range_comp,
          show Set.range (fun r : Fin d ↦ Pi.single r (1 : K)) = Set.range (Pi.basisFun K (Fin d))
            by ext x; simp [Pi.basisFun_apply]]
        exact (Pi.basisFun K (Fin d)).span_eq }
  have hconj : (d_jc.equiv c σ (fun _ ↦ rfl)).conj gEnd = f :=
    d_jc.conj_equiv c σ (fun _ ↦ rfl)
  obtain ⟨u, hu⟩ := MulAction.mem_orbit_iff.1
    ((Matrix.mem_orbit_conjAct_iff_exists_linearEquiv_conj).2 ⟨_, hconj⟩)
  refine ⟨p, ConjAct.ofConjAct u, ?_⟩
  simpa [ConjAct.units_smul_def] using hu

private lemma rank_pow_toLin'_add_finrank_ker {K : Type*} [Field K] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) K) (k : ℕ) :
    (A ^ k).rank + Module.finrank K (LinearMap.ker ((Matrix.toLin' A) ^ k)) = d := by
  have h1 := LinearMap.finrank_range_add_finrank_ker ((Matrix.toLin' A) ^ k)
  rw [Module.finrank_fin_fun] at h1
  have h2 : (A ^ k).rank = Module.finrank K (LinearMap.range ((Matrix.toLin' A) ^ k)) := by
    rw [← Matrix.toLin'_pow, Matrix.rank_eq_finrank_range_toLin (A ^ k) (Pi.basisFun K (Fin d))
      (Pi.basisFun K (Fin d))]
    rfl
  omega

/-- A matrix `A` lies in the `GL (Fin d) K`-conjugacy orbit of `jordanMatrix K p` iff `A` is
nilpotent and all powers `A ^ k` (`k ≤ d`) have the same rank as `(jordanMatrix K p) ^ k`. -/
theorem mem_orbit_jordanMatrix_iff {K : Type*} [Field K] {d : ℕ}
    (p : Fin (d - 1) → Bool) (A : Matrix (Fin d) (Fin d) K) :
    A ∈ MulAction.orbit (ConjAct (GL (Fin d) K)) (jordanMatrix K p) ↔
      IsNilpotent A ∧ ∀ k ≤ d, (A ^ k).rank = ((jordanMatrix K p) ^ k).rank := by
  let J := jordanMatrix K p
  constructor
  · intro horb
    obtain ⟨u, rfl⟩ := MulAction.mem_orbit_iff.1 horb
    refine ⟨⟨d, ?_⟩, fun k _ ↦ ?_⟩
    · rw [← smul_pow', jordanMatrix_pow_dim, smul_zero]
    · rw [← smul_pow', Matrix.rank_conjAct_smul]
  · rintro ⟨hA, hrk⟩
    rw [Matrix.mem_orbit_conjAct_iff_exists_linearEquiv_conj]
    have hfJ : IsNilpotent (Matrix.toLin' J) :=
      ⟨d, by rw [← Matrix.toLin'_pow, jordanMatrix_pow_dim, map_zero]⟩
    have hfA : IsNilpotent (Matrix.toLin' A) := by
      obtain ⟨m, hm⟩ := hA; exact ⟨m, by rw [← Matrix.toLin'_pow, hm, map_zero]⟩
    rw [Module.End.exists_linearEquiv_conj_eq_iff hfJ hfA]
    intro k
    have hAd : A ^ d = 0 := (isNilpotent_iff_pow_eq_zero A).1 hA
    have hJd : J ^ d = 0 := jordanMatrix_pow_dim K p
    have hrk_all : (A ^ k).rank = (J ^ k).rank := by
      by_cases hk : k ≤ d
      · exact hrk k hk
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hk)
        rw [pow_add, hAd, zero_mul, pow_add, hJd, zero_mul]
    have h1 := rank_pow_toLin'_add_finrank_ker A k
    have h2 := rank_pow_toLin'_add_finrank_ker J k
    omega

end NilpotentJordanNormalForm

/-! ### Local Closedness and Centralizer Dimension Bound -/

section OrbitLocalClosedAndCentralizer

/-- Every `GL (Fin d) K`-conjugacy orbit of a nilpotent Jordan matrix over `K = ℝ` or `ℂ` is
locally closed in `Matrix (Fin d) (Fin d) K`. -/
theorem isLocallyClosed_orbit_jordanMatrix {K : Type*} [RCLike K] {d : ℕ}
    (p : Fin (d - 1) → Bool) :
    IsLocallyClosed (MulAction.orbit (ConjAct (GL (Fin d) K)) (jordanMatrix K p)) := by
  let J := jordanMatrix K p
  let C : Set (Matrix (Fin d) (Fin d) K) :=
    {A | A ^ d = 0} ∩ ⋂ k ∈ Finset.range (d + 1), {A | (A ^ k).rank ≤ (J ^ k).rank}
  let U : Set (Matrix (Fin d) (Fin d) K) :=
    ⋂ k ∈ Finset.range (d + 1), {A | (J ^ k).rank ≤ (A ^ k).rank}
  have hC : IsClosed C :=
    (isClosed_singleton.preimage (continuous_pow d)).inter
      (isClosed_biInter fun k _ ↦ Matrix.isClosed_setOfPred_rank_pow_le k ((J ^ k).rank))
  have hU : IsOpen U := by
    refine isOpen_biInter_finset fun k _ ↦ ?_
    rcases Nat.eq_zero_or_pos ((J ^ k).rank) with hr | hr
    · convert isOpen_univ using 1; ext A; simp [hr]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
      convert (Matrix.isClosed_setOfPred_rank_pow_le (n := Fin d) (K := K) k m).isOpen_compl
        using 1
      ext A; simp [hm]
  have heq : MulAction.orbit (ConjAct (GL (Fin d) K)) J = C ∩ U := by
    ext A
    rw [mem_orbit_jordanMatrix_iff, isNilpotent_iff_pow_eq_zero]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range,
      Nat.lt_succ_iff, C, U]
    exact ⟨fun ⟨hAd, hrk⟩ ↦ ⟨⟨hAd, fun k hk ↦ (hrk k hk).le⟩, fun k hk ↦ (hrk k hk).ge⟩,
      fun ⟨⟨hAd, hle⟩, hge⟩ ↦ ⟨hAd, fun k hk ↦ le_antisymm (hle k hk) (hge k hk)⟩⟩
  rw [heq]; exact hC.isLocallyClosed.inter hU.isLocallyClosed

/-- Adjoint action `X ↦ X * J - J * X` on `Matrix (Fin d) (Fin d) K`. -/
def adMap (K : Type*) [CommRing K] {d : ℕ} (J : Matrix (Fin d) (Fin d) K) :
    Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K where
  toFun X := X * J - J * X
  map_add' X Y := by rw [add_mul, mul_add]; abel
  map_smul' c X := by simp [smul_sub]

/-- Evaluation of `adMap`. -/
@[simp]
theorem adMap_apply (K : Type*) [CommRing K] {d : ℕ} (J X : Matrix (Fin d) (Fin d) K) :
    adMap K J X = X * J - J * X := by rfl

private def blockProj (K : Type*) [CommRing K] {d : ℕ} (p : Fin (d - 1) → Bool) (s : ℕ) :
    Matrix (Fin d) (Fin d) K :=
  Matrix.diagonal fun i ↦ if blockStart p i.1 = s then 1 else 0

private lemma blockProj_mul_jordanMatrix_comm (K : Type*) [CommRing K] {d : ℕ}
    (p : Fin (d - 1) → Bool) (s : ℕ) :
    blockProj K p s * jordanMatrix K p = jordanMatrix K p * blockProj K p s := by
  ext i j
  simp only [blockProj, Matrix.diagonal_mul, Matrix.mul_diagonal, jordanMatrix_apply]
  by_cases hij : (i : ℕ) + 1 = (j : ℕ)
  · have hi_lt : (i : ℕ) < d - 1 := by omega
    by_cases hp : p ⟨i, hi_lt⟩ = true
    · have hlink : linked p (i : ℕ) = true := by simpa [linked, hi_lt] using hp
      have hb_eq : blockStart p (j : ℕ) = blockStart p (i : ℕ) := by
        rw [← hij, blockStart, hlink]; simp
      simp [hij, hp, hb_eq]
    · simp [hij, hp]
  · simp [hij]

private def centralizerBasisElem (K : Type*) [CommRing K] {d : ℕ}
    (p : Fin (d - 1) → Bool) (i₀ : Fin d) : Matrix (Fin d) (Fin d) K :=
  blockProj K p (blockStart p i₀.1) * (jordanMatrix K p) ^ (i₀.1 - blockStart p i₀.1)

private lemma centralizerBasisElem_mem_ker (K : Type*) [CommRing K] {d : ℕ}
    (p : Fin (d - 1) → Bool) (i₀ : Fin d) :
    centralizerBasisElem K p i₀ ∈ LinearMap.ker (adMap K (jordanMatrix K p)) := by
  rw [LinearMap.mem_ker, adMap_apply, sub_eq_zero]
  have hcomm_proj := blockProj_mul_jordanMatrix_comm K p (blockStart p i₀.1)
  have hcomm_pow : (jordanMatrix K p) ^ (i₀.1 - blockStart p i₀.1) * jordanMatrix K p =
      jordanMatrix K p * (jordanMatrix K p) ^ (i₀.1 - blockStart p i₀.1) := by
    rw [← pow_succ, ← pow_succ']
  rw [centralizerBasisElem, Matrix.mul_assoc, hcomm_pow, ← Matrix.mul_assoc, hcomm_proj,
    Matrix.mul_assoc]

private lemma centralizerBasisElem_eval (K : Type*) [CommRing K] {d : ℕ}
    (p : Fin (d - 1) → Bool) (i₀ j₀ : Fin d) :
    centralizerBasisElem K p j₀ ⟨blockStart p i₀.1, lt_of_le_of_lt (blockStart_le p i₀.1) i₀.2⟩
      i₀ = if j₀ = i₀ then 1 else 0 := by
  let s : Fin d := ⟨blockStart p i₀.1, lt_of_le_of_lt (blockStart_le p i₀.1) i₀.2⟩
  rw [centralizerBasisElem, blockProj, Matrix.diagonal_mul, pow_jordanMatrix_apply]
  have hsr : blockStart p s.1 = blockStart p i₀.1 := blockStart_idem p i₀.1
  have hs_val : (s : ℕ) = blockStart p i₀.1 := rfl
  have h1 : blockStart p i₀.1 ≤ i₀.1 := blockStart_le p i₀.1
  have h2 : blockStart p j₀.1 ≤ j₀.1 := blockStart_le p j₀.1
  rw [hsr, hs_val]
  by_cases hji : j₀ = i₀
  · subst hji
    have hsum : blockStart p j₀.1 + (j₀.1 - blockStart p j₀.1) = j₀.1 := by omega
    have hlinks : ∀ t < j₀.1 - blockStart p j₀.1, linked p (blockStart p j₀.1 + t) = true :=
      fun t ht ↦ linked_of_blockStart_lt p (n := j₀.1) (by omega) (by omega)
    rw [ite_eq_left rfl, ite_eq_left ⟨hsum, hlinks⟩, one_mul, ite_eq_left rfl]
  · have hne : blockStart p i₀.1 ≠ blockStart p j₀.1 ∨
        ¬ (blockStart p i₀.1 + (j₀.1 - blockStart p j₀.1) = i₀.1) := by
      by_contra! h; exact hji (Fin.ext (by omega))
    rcases hne with hne | hne <;> simp [hne, hji]

/-- The centralizer $\ker(\mathrm{ad}_J)$ of any nilpotent Jordan matrix `J` has $K$-dimension at
least $d$. -/
theorem finrank_ker_adMap_ge {K : Type*} [Field K] {d : ℕ} (p : Fin (d - 1) → Bool) :
    d ≤ Module.finrank K (LinearMap.ker (adMap K (jordanMatrix K p))) := by
  let v : Fin d → LinearMap.ker (adMap K (jordanMatrix K p)) :=
    fun i₀ ↦ ⟨centralizerBasisElem K p i₀, centralizerBasisElem_mem_ker K p i₀⟩
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i₀
    have hval : (∑ j : Fin d, c j • v j).1 = ∑ j : Fin d, c j • centralizerBasisElem K p j := by
      simp [v]
    have h0 := congrArg (fun M : Matrix (Fin d) (Fin d) K ↦
      M ⟨blockStart p i₀.1, lt_of_le_of_lt (blockStart_le p i₀.1) i₀.2⟩ i₀)
      (hval.symm.trans (congrArg Subtype.val hc))
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero,
      Matrix.zero_apply, centralizerBasisElem_eval] at h0
    simpa using h0
  simpa using hli.fintype_card_le_finrank

end OrbitLocalClosedAndCentralizer

/-! ### Embedded Submanifold Structure of Nilpotent Orbits -/

section OrbitSubmanifolds

open scoped ContDiff Manifold Matrix.Norms.Operator
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace

private lemma baireSpace_jordanOrbit {K : Type*} [RCLike K] {d : ℕ} (p : Fin (d - 1) → Bool) :
    BaireSpace (MulAction.orbit (ConjAct (GL (Fin d) K)) (jordanMatrix K p)) := by
  let O := MulAction.orbit (ConjAct (GL (Fin d) K)) (jordanMatrix K p)
  have hlc : IsLocallyClosed O :=
    (Matrix.linftyOpTopologicalSpace_eq (Fin d) (Fin d) K).symm ▸
      isLocallyClosed_orbit_jordanMatrix (K := K) p
  obtain ⟨C, U, hC, hU, hCU⟩ := hlc
  have : FiniteDimensional ℝ (Matrix (Fin d) (Fin d) K) :=
    FiniteDimensional.trans ℝ K (Matrix (Fin d) (Fin d) K)
  have : ProperSpace (Matrix (Fin d) (Fin d) K) := FiniteDimensional.proper_real _
  have hGδ : IsGδ O := by rw [hCU]; exact hC.isGδ.inter hU.isGδ
  exact hGδ.baireSpace_of_t2Space_locallyCompactSpace

/-- Each `GL (Fin d) K`-orbit (`K = ℝ` or `ℂ`) of a nilpotent Jordan matrix is a $C^\infty$
embedded submanifold of `Matrix (Fin d) (Fin d) K` (viewed as a real manifold) of dimension equal
to the real rank of $\mathrm{ad}_J$. -/
theorem isEmbeddedSubmanifold_jordanOrbit {K : Type*} [RCLike K] {d : ℕ}
    (p : Fin (d - 1) → Bool) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Matrix (Fin d) (Fin d) K) ((⊤ : ℕ∞) : ℕ∞ω)
      (Module.finrank ℝ (LinearMap.range
        ((adMap K (jordanMatrix K p)).restrictScalars ℝ)))
      (MulAction.orbit (ConjAct (GL (Fin d) K)) (jordanMatrix K p)) := by
  let E := Matrix (Fin d) (Fin d) K
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ K E
  have : CompleteSpace E := Matrix.linftyOpCompleteSpace
  have : ProperSpace E := FiniteDimensional.proper_real E
  let J : E := jordanMatrix K p
  let O : Set E := MulAction.orbit (ConjAct (GL (Fin d) K)) J
  let adR : E →ₗ[ℝ] E := (adMap K J).restrictScalars ℝ
  let conjGL (a : GL (Fin d) K) (M : E) : E := (a : E) * M * ((a⁻¹ : GL (Fin d) K) : E)
  have hconjGL_mul (a b : GL (Fin d) K) (M : E) : conjGL (a * b) M = conjGL a (conjGL b M) := by
    simp only [conjGL, _root_.mul_inv_rev, Units.val_mul, mul_assoc]
  have hconjGL_inv_left (a : GL (Fin d) K) (M : E) : conjGL a⁻¹ (conjGL a M) = M := by
    rw [← hconjGL_mul, inv_mul_cancel]; simp [conjGL]
  have hconjGL_inv_right (a : GL (Fin d) K) (M : E) : conjGL a (conjGL a⁻¹ M) = M := by
    rw [← hconjGL_mul, mul_inv_cancel]; simp [conjGL]
  have hsmul_eq (u : ConjAct (GL (Fin d) K)) (M : E) :
      u • M = conjGL (ConjAct.ofConjAct u) M := ConjAct.units_smul_def u M
  have hexp_inv (M : E) : NormedSpace.exp M * NormedSpace.exp (-M) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl M).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  obtain ⟨W, hW_compl⟩ := (LinearMap.ker adR).exists_isCompl
  obtain ⟨V, hV_compl⟩ := (LinearMap.range adR).exists_isCompl
  have hW_dim : Module.finrank ℝ W = Module.finrank ℝ (LinearMap.range adR) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker adR
    have h2 := Submodule.finrank_add_eq_of_isCompl hW_compl; omega
  have hdim_sum : Module.finrank ℝ W + Module.finrank ℝ V = Module.finrank ℝ E := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hV_compl; omega
  let adW : W ≃ₗ[ℝ] LinearMap.range adR :=
    LinearEquiv.ofBijective
      ((adR.domRestrict W).codRestrict (LinearMap.range adR) fun x ↦ ⟨x.1, rfl⟩)
      ⟨fun x y hxy ↦ Subtype.ext <| sub_eq_zero.mp <| Submodule.disjoint_def.1 hW_compl.disjoint _
          (by rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact congrArg Subtype.val hxy)
          (W.sub_mem x.2 y.2),
       fun y ↦ by
         obtain ⟨x, hx⟩ := y.2
         obtain ⟨x₁, hx₁, x₂, hx₂, hsum⟩ := Submodule.mem_sup.1
           (hW_compl.sup_eq_top ▸ Submodule.mem_top : x ∈ LinearMap.ker adR ⊔ W)
         exact ⟨⟨x₂, hx₂⟩, Subtype.ext (by
           change adR x₂ = y.1
           rw [← hx, ← hsum, map_add, LinearMap.mem_ker.mp hx₁, zero_add])⟩⟩
  let L_cle : (W × V) ≃L[ℝ] E :=
    ((LinearEquiv.prodCongr adW (LinearEquiv.refl ℝ V)).trans
      (Submodule.prodEquivOfIsCompl (LinearMap.range adR) V hV_compl)).toContinuousLinearEquiv
  let M_cle : (W × LinearMap.ker adR) ≃L[ℝ] E :=
    (Submodule.prodEquivOfIsCompl W (LinearMap.ker adR) hW_compl.symm).toContinuousLinearEquiv
  let Ψ : (W × V) → E := fun q ↦
    NormedSpace.exp (q.1 : E) * (J + (q.2 : E)) * NormedSpace.exp (-(q.1 : E))
  let iW : (W × V) →L[ℝ] E := W.subtypeL.comp (ContinuousLinearMap.fst ℝ W V)
  let iV : (W × V) →L[ℝ] E := V.subtypeL.comp (ContinuousLinearMap.snd ℝ W V)
  have hΨ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) Ψ :=
    (((NormedSpace.contDiff_exp ℝ).comp iW.contDiff).mul (contDiff_const.add iV.contDiff)).mul
      ((NormedSpace.contDiff_exp ℝ).comp iW.contDiff.neg)
  have hΨ_deriv : HasStrictFDerivAt Ψ (L_cle : (W × V) →L[ℝ] E) (0, 0) := by
    let h1 := (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := E)).comp (0, 0)
      (iW.hasStrictFDerivAt (x := (0, 0)))
    let h2 := (iV.hasStrictFDerivAt (x := (0, 0))).const_add J
    let h3 := ((map_zero (-iW)).symm ▸ hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := E)).comp
      (0, 0) ((-iW).hasStrictFDerivAt (x := (0, 0)))
    have hiW0 : iW (0, 0) = 0 := by simp [iW]
    have hiV0 : iV (0, 0) = 0 := by simp [iV]
    have heq :
        ((((fun q : W × V ↦ NormedSpace.exp (iW q)) * fun q ↦ J + iV q) (0, 0) •
            ((ContinuousLinearMap.id ℝ E).comp (-iW)) +
          MulOpposite.op (NormedSpace.exp (-iW (0, 0))) •
            (NormedSpace.exp (iW (0, 0)) • iV +
              MulOpposite.op (J + iV (0, 0)) • ((ContinuousLinearMap.id ℝ E).comp iW))) :
            (W × V) →L[ℝ] E) = (L_cle : (W × V) →L[ℝ] E) := by
      refine ContinuousLinearMap.ext fun ⟨dX, dY⟩ ↦ ?_
      change ((fun q : W × V ↦ NormedSpace.exp (iW q)) * fun q ↦ J + iV q) (0, 0) •
          (-(dX : E)) +
        MulOpposite.op (NormedSpace.exp (-iW (0, 0))) •
          (NormedSpace.exp (iW (0, 0)) • (dY : E) +
            MulOpposite.op (J + iV (0, 0)) • (dX : E)) = adR (dX : E) + (dY : E)
      rw [Pi.mul_apply, hiW0, hiV0, neg_zero, NormedSpace.exp_zero, one_mul, add_zero,
        one_smul, MulOpposite.op_one, one_smul, smul_neg, smul_eq_mul, op_smul_eq_mul]
      dsimp only [adR]; rw [LinearMap.restrictScalars_apply, adMap_apply]; abel
    exact heq ▸ (h1.mul' h2).mul' h3
  obtain ⟨Θ, hΘ_coe, hΘ_src, _, hΘ_symm⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph (𝕂 := ℝ) (n := ((⊤ : ℕ∞) : ℕ∞ω))
      hΨ_smooth.contDiffOn isOpen_univ (Set.mem_univ (0, 0)) (WithTop.coe_le_coe.2 le_top)
      (e := L_cle) hΨ_deriv.hasFDerivAt.fderiv.symm
  have hΘ_zero : Θ (0, 0) = J := by simp [hΘ_coe, Ψ]
  have hΘ_target : J ∈ Θ.target := hΘ_zero ▸ Θ.map_source hΘ_src
  obtain ⟨B_W, B_V, hBW_open, hBV_open, h0BW, h0BV, hBWV_sub⟩ :=
    isOpen_prod_iff.1 Θ.open_source 0 0 hΘ_src
  let μ : (W × LinearMap.ker adR) → E := fun q ↦
    NormedSpace.exp (q.1 : E) * NormedSpace.exp (q.2 : E)
  let jW : (W × LinearMap.ker adR) →L[ℝ] E :=
    W.subtypeL.comp (ContinuousLinearMap.fst ℝ W (LinearMap.ker adR))
  let jK : (W × LinearMap.ker adR) →L[ℝ] E :=
    (LinearMap.ker adR).subtypeL.comp (ContinuousLinearMap.snd ℝ W (LinearMap.ker adR))
  have hμ_deriv : HasStrictFDerivAt μ (M_cle : (W × LinearMap.ker adR) →L[ℝ] E) (0, 0) := by
    let h1 := (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := E)).comp (0, 0)
      (jW.hasStrictFDerivAt (x := (0, 0)))
    let h2 := (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := E)).comp (0, 0)
      (jK.hasStrictFDerivAt (x := (0, 0)))
    have hjW0 : jW (0, 0) = 0 := by simp [jW]
    have hjK0 : jK (0, 0) = 0 := by simp [jK]
    have heq : (NormedSpace.exp (jW (0, 0)) • ((ContinuousLinearMap.id ℝ E).comp jK) +
        MulOpposite.op (NormedSpace.exp (jK (0, 0))) •
          ((ContinuousLinearMap.id ℝ E).comp jW) : (W × LinearMap.ker adR) →L[ℝ] E) =
        (M_cle : (W × LinearMap.ker adR) →L[ℝ] E) := by
      refine ContinuousLinearMap.ext fun ⟨dX, dZ⟩ ↦ ?_
      change NormedSpace.exp (jW (0, 0)) • (dZ : E) +
        MulOpposite.op (NormedSpace.exp (jK (0, 0))) • (dX : E) = (dX : E) + (dZ : E)
      rw [hjW0, hjK0, NormedSpace.exp_zero, one_smul, MulOpposite.op_one, one_smul, add_comm]
    exact heq ▸ h1.mul' h2
  have hN₁ : μ '' (B_W ×ˢ (Set.univ : Set (LinearMap.ker adR))) ∈ 𝓝 (1 : E) := by
    have hnhds : B_W ×ˢ (Set.univ : Set (LinearMap.ker adR)) ∈
        𝓝 ((0, 0) : W × LinearMap.ker adR) := (hBW_open.prod isOpen_univ).mem_nhds ⟨h0BW, trivial⟩
    have hmap := hμ_deriv.map_nhds_eq_of_equiv
    rw [show μ (0, 0) = (1 : E) by simp [μ]] at hmap
    exact hmap ▸ Filter.image_mem_map hnhds
  let U₁ : Set (GL (Fin d) K) := ((↑) : GL (Fin d) K → E) ⁻¹' (interior (μ '' (B_W ×ˢ Set.univ)))
  have hW₀ : ∃ W₀ : Set (GL (Fin d) K), IsOpen W₀ ∧ (1 : GL (Fin d) K) ∈ W₀ ∧
      ∀ a ∈ W₀, ∀ b ∈ W₀, a⁻¹ * b ∈ U₁ := by
    have hcont : ContinuousAt (fun p : GL (Fin d) K × GL (Fin d) K ↦ p.1⁻¹ * p.2) (1, 1) :=
      ((continuous_inv.comp continuous_fst).mul continuous_snd).continuousAt
    have h1U₁ : ((1 : GL (Fin d) K)⁻¹ * 1 : GL (Fin d) K) ∈ U₁ := by
      simpa [U₁] using mem_interior_iff_mem_nhds.2 hN₁
    have hmem := hcont ((isOpen_interior.preimage Units.continuous_val).mem_nhds h1U₁)
    rw [nhds_prod_eq] at hmem
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.1 hmem
    obtain ⟨W₀, hW₀_sub, hW₀_open, h1W₀⟩ := mem_nhds_iff.1 (Filter.inter_mem hA hB)
    exact ⟨W₀, hW₀_open, h1W₀, fun a ha b hb ↦ @hAB (a, b) ⟨(hW₀_sub ha).1, (hW₀_sub hb).2⟩⟩
  obtain ⟨W₀, hW₀_open, h1W₀, hW₀_mul⟩ := hW₀
  obtain ⟨K₀, hK₀_comp, h1K₀_int, hK₀_sub⟩ := exists_compact_subset hW₀_open h1W₀
  have hsec : SecondCountableTopology (GL (Fin d) K) :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  obtain ⟨T, hT_count, hT_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun h : GL (Fin d) K ↦ (h⁻¹ * ·) ⁻¹' interior K₀)
    fun h ↦ isOpen_interior.preimage (continuous_const.mul continuous_id)
  have hT_univ : (⋃ h ∈ T, (h⁻¹ * ·) ⁻¹' interior K₀) = Set.univ := by
    rw [hT_cov]; ext g; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    exact ⟨g, by simpa using h1K₀_int⟩
  let act : GL (Fin d) K → O := fun g ↦
    ⟨conjGL g J, MulAction.mem_orbit_iff.2 ⟨ConjAct.toConjAct g, by
      rw [hsmul_eq, ConjAct.ofConjAct_toConjAct]⟩⟩
  have hact_cont : Continuous act := Continuous.subtype_mk
    ((Units.continuous_val.mul continuous_const).mul Units.continuous_coe_inv) _
  have : Nonempty O := ⟨⟨J, MulAction.mem_orbit_self J⟩⟩
  have : BaireSpace O := baireSpace_jordanOrbit p
  have : Countable T := hT_count.to_subtype
  let F : T → Set O := fun h ↦ act '' ((h.1 * ·) '' K₀)
  have hF_closed (h : T) : IsClosed (F h) :=
    ((hK₀_comp.image (continuous_const.mul continuous_id)).image hact_cont).isClosed
  have hF_cov : ⋃ h : T, F h = Set.univ := by
    ext ⟨y, hy⟩; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨u, rfl⟩ := MulAction.mem_orbit_iff.1 hy
    let g := ConjAct.ofConjAct u
    have hg_mem : g ∈ ⋃ h ∈ T, (h⁻¹ * ·) ⁻¹' interior K₀ := hT_univ ▸ Set.mem_univ g
    simp only [Set.mem_iUnion, Set.mem_preimage, exists_prop] at hg_mem
    obtain ⟨h, hhT, hgh⟩ := hg_mem
    exact ⟨⟨h, hhT⟩, g, ⟨h⁻¹ * g, interior_subset hgh, mul_inv_cancel_left h g⟩,
      Subtype.ext (hsmul_eq u J).symm⟩
  obtain ⟨h₀, g_int, hg_int⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_cov
  obtain ⟨x₀, ⟨k₀, hk₀, rfl⟩, hx₀_eq⟩ := interior_subset hg_int
  let c : GL (Fin d) K := (h₀.1 * k₀)⁻¹
  let conjO (a : GL (Fin d) K) (z : O) : O :=
    ⟨conjGL a z.1, by
      obtain ⟨u, hu⟩ := MulAction.mem_orbit_iff.1 z.2
      refine MulAction.mem_orbit_iff.2 ⟨ConjAct.toConjAct a * u, ?_⟩
      rw [mul_smul, hu, hsmul_eq, ConjAct.ofConjAct_toConjAct]⟩
  let τ : O ≃ₜ O :=
    { toFun := conjO c, invFun := conjO c⁻¹
      left_inv := fun z ↦ Subtype.ext (hconjGL_inv_left c z.1)
      right_inv := fun z ↦ Subtype.ext (hconjGL_inv_right c z.1)
      continuous_toFun := Continuous.subtype_mk
        ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
      continuous_invFun := Continuous.subtype_mk
        ((continuous_const.mul continuous_subtype_val).mul continuous_const) _ }
  have hτ_J : τ g_int = ⟨J, MulAction.mem_orbit_self J⟩ :=
    Subtype.ext <| by rw [← hx₀_eq]; exact hconjGL_inv_left (h₀.1 * k₀) J
  have hJ_int : (⟨J, MulAction.mem_orbit_self J⟩ : O) ∈ interior (τ '' F h₀) := by
    rw [← hτ_J, ← τ.image_interior]; exact Set.mem_image_of_mem τ hg_int
  obtain ⟨V_J, hVJ_open, hVJ_eq⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1
    (isOpen_interior (s := τ '' F h₀))
  have hJVJ : J ∈ V_J := by
    change (⟨J, MulAction.mem_orbit_self J⟩ : O) ∈ Subtype.val ⁻¹' V_J; rwa [hVJ_eq]
  let V₀ : Set E := (Θ.target ∩ Θ.symm ⁻¹' (B_W ×ˢ B_V)) ∩ V_J
  have hV₀_open : IsOpen V₀ :=
    (ContinuousOn.isOpen_inter_preimage Θ.continuousOn_symm Θ.open_target
      (hBW_open.prod hBV_open)).inter hVJ_open
  have hΘ_symm_J : Θ.symm J = (0, 0) := by rw [← hΘ_zero, Θ.left_inv hΘ_src]
  have hJV₀ : J ∈ V₀ := ⟨⟨hΘ_target, by
    rw [Set.mem_preimage, hΘ_symm_J]; exact ⟨h0BW, h0BV⟩⟩, hJVJ⟩
  let e_J : OpenPartialHomeomorph E (W × V) := Θ.symm.restrOpen V₀ hV₀_open
  have heJ_src : J ∈ e_J.source := ⟨hΘ_target, hJV₀⟩
  have heJ_slice : TauCeti.IsSliceChart e_J (Set.univ ×ˢ ({0} : Set V)) O := by
    rw [TauCeti.isSliceChart_iff]
    intro z hz
    obtain ⟨hz_tgt, ⟨_, _⟩, hz_VJ⟩ := hz
    simp only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and, e_J,
      OpenPartialHomeomorph.coe_restrOpen]
    constructor
    · intro hzO
      have hz_int : (⟨z, hzO⟩ : O) ∈ interior (τ '' F h₀) := by rwa [← hVJ_eq]
      obtain ⟨y, hyF, hy_eq⟩ := interior_subset hz_int
      obtain ⟨g, ⟨k, hk, rfl⟩, rfl⟩ := hyF
      obtain ⟨⟨X, Z⟩, ⟨hX_BW, _⟩, hXZ_eq⟩ :=
        interior_subset (hW₀_mul k₀ (hK₀_sub hk₀) k (hK₀_sub hk))
      have hcomm : Commute J (Z : E) := by
        have hker := LinearMap.mem_ker.1 Z.2
        dsimp only [adR] at hker
        rw [LinearMap.restrictScalars_apply, adMap_apply, sub_eq_zero] at hker
        exact hker.symm
      have hexpZ : NormedSpace.exp (Z : E) * J * NormedSpace.exp (-(Z : E)) = J := by
        simpa using hcomm.neg_right.exp_neg_mul_mul_exp_eq_self
      have hk_inv : ((k₀⁻¹ * k : GL (Fin d) K)⁻¹ : GL (Fin d) K).1 =
          NormedSpace.exp (-(Z : E)) * NormedSpace.exp (-(X : E)) := by
        have h1 : (k₀⁻¹ * k : GL (Fin d) K).1 *
            (NormedSpace.exp (-(Z : E)) * NormedSpace.exp (-(X : E))) = 1 := by
          rw [← hXZ_eq, mul_assoc, ← mul_assoc (NormedSpace.exp (Z : E)), hexp_inv (Z : E),
            one_mul, hexp_inv (X : E)]
        have h2 := congrArg (((k₀⁻¹ * k : GL (Fin d) K)⁻¹ : GL (Fin d) K).1 * ·) h1
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_one] at h2
        exact h2.symm
      have hcc : conjGL (k₀⁻¹ * k) J = z := by
        have hc_prod : c * (h₀.1 * k) = k₀⁻¹ * k := by simp only [c, _root_.mul_inv_rev]; group
        rw [← hc_prod, hconjGL_mul]
        exact congrArg Subtype.val hy_eq
      have hz_val : z = Θ (X, 0) := by
        rw [← hcc]; dsimp only [conjGL]
        rw [← hXZ_eq, hk_inv, hΘ_coe]
        calc (NormedSpace.exp (X : E) * NormedSpace.exp (Z : E)) * J *
              (NormedSpace.exp (-(Z : E)) * NormedSpace.exp (-(X : E)))
            = NormedSpace.exp (X : E) * (NormedSpace.exp (Z : E) * J *
                NormedSpace.exp (-(Z : E))) * NormedSpace.exp (-(X : E)) := by
              simp only [mul_assoc]
          _ = Ψ (X, 0) := by simp [Ψ, hexpZ]
      rw [hz_val, Θ.left_inv (hBWV_sub ⟨hX_BW, h0BV⟩)]
    · intro hsnd
      have hz_eq : z = Θ ((Θ.symm z).1, 0) := by
        conv_lhs => rw [← Θ.right_inv hz_tgt]
        exact congrArg Θ (Prod.ext rfl hsnd)
      rw [hz_eq, hΘ_coe]
      let X' : E := ((Θ.symm z).1 : E)
      let gX : GL (Fin d) K :=
        ⟨NormedSpace.exp X', NormedSpace.exp (-X'), hexp_inv X', by simpa using hexp_inv (-X')⟩
      refine MulAction.mem_orbit_iff.2 ⟨ConjAct.toConjAct gX, ?_⟩
      rw [hsmul_eq, ConjAct.ofConjAct_toConjAct]
      dsimp only [conjGL, gX, X', Ψ]
      rw [Submodule.coe_zero, add_zero]; rfl
  have heJ_smooth : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, W × V) ((⊤ : ℕ∞) : ℕ∞ω) e_J e_J.source := by
    rw [contMDiffOn_iff_contDiffOn]; exact hΘ_symm.mono Set.inter_subset_left
  have heJ_symm_smooth :
      ContMDiffOn 𝓘(ℝ, W × V) 𝓘(ℝ, E) ((⊤ : ℕ∞) : ℕ∞ω) e_J.symm e_J.target := by
    rw [contMDiffOn_iff_contDiffOn]
    intro w _; simpa [e_J, hΘ_coe] using hΨ_smooth.contDiffAt.contDiffWithinAt
  rw [← hW_dim]
  refine Manifold.isEmbeddedSubmanifold_of_sliceCharts rfl hdim_sum fun y hy ↦ ?_
  obtain ⟨u, rfl⟩ := MulAction.mem_orbit_iff.1 hy
  let g := ConjAct.ofConjAct u
  let C_g : E ≃L[ℝ] E :=
    (LinearEquiv.mk
      { toFun := conjGL g⁻¹
        map_add' := fun z₁ z₂ ↦ by simp only [conjGL, mul_add, add_mul]
        map_smul' := fun c z ↦ by simp [conjGL] }
      (conjGL g) (hconjGL_inv_right g) (hconjGL_inv_left g)).toContinuousLinearEquiv
  have hCg_smul (z : E) : C_g z = ConjAct.toConjAct g⁻¹ • z := by
    rw [hsmul_eq, ConjAct.ofConjAct_toConjAct]; rfl
  let e_y : OpenPartialHomeomorph E (W × V) := C_g.toHomeomorph.transOpenPartialHomeomorph e_J
  refine ⟨e_y, ?_, ?_, ?_, ?_⟩
  · change C_g (u • J) ∈ e_J.source
    rw [hCg_smul, ← mul_smul, show ConjAct.toConjAct g⁻¹ * u = 1 by
      simp [g, map_inv, inv_mul_cancel], one_smul]
    exact heJ_src
  · rw [TauCeti.isSliceChart_iff]
    intro z hz
    have hO_iff : C_g z ∈ O ↔ z ∈ O := by
      rw [hCg_smul, MulAction.mem_orbit_iff, MulAction.mem_orbit_iff]
      constructor <;> rintro ⟨v, hv⟩
      · exact ⟨(ConjAct.toConjAct g⁻¹)⁻¹ * v, by rw [mul_smul, hv, inv_smul_smul]⟩
      · exact ⟨ConjAct.toConjAct g⁻¹ * v, by rw [mul_smul, hv]⟩
    simpa [e_y, hO_iff] using (TauCeti.isSliceChart_iff.1 heJ_slice) (C_g z) hz
  · rw [contMDiffOn_iff_contDiffOn]
    exact (contMDiffOn_iff_contDiffOn.1 heJ_smooth).comp C_g.contDiff.contDiffOn fun _ hz ↦ hz
  · rw [contMDiffOn_iff_contDiffOn]
    have htgt : e_y.target = e_J.target :=
      C_g.toHomeomorph.transOpenPartialHomeomorph_target e_J
    exact (C_g.symm.contDiff.contDiffOn.comp
      ((contMDiffOn_iff_contDiffOn.1 heJ_symm_smooth).mono htgt.le)
      (fun _ _ ↦ Set.mem_univ _)).congr
      (fun w _ ↦ congrFun (C_g.toHomeomorph.transOpenPartialHomeomorph_symm_apply e_J) w)

private lemma isNilpotent_set_eq_iUnion_jordanOrbits {K : Type*} [Field K] (d : ℕ) :
    let l := Fintype.card (Fin (d - 1) → Bool)
    let e : Fin l ≃ (Fin (d - 1) → Bool) := (Fintype.equivFin (Fin (d - 1) → Bool)).symm
    {A : Matrix (Fin d) (Fin d) K | IsNilpotent A} =
      ⋃ j : Fin l, MulAction.orbit (ConjAct (GL (Fin d) K)) (jordanMatrix K (e j)) := by
  intro l e; ext A; rw [Set.mem_iUnion]
  refine ⟨fun hA ↦ ?_, fun ⟨j, hj⟩ ↦ ((mem_orbit_jordanMatrix_iff (e j) A).1 hj).1⟩
  obtain ⟨p, g, hg⟩ := exists_jordanMatrix_conj hA
  refine ⟨e.symm p, MulAction.mem_orbit_iff.2 ⟨ConjAct.toConjAct g, ?_⟩⟩
  simpa [ConjAct.units_smul_def, e] using hg

/-- The real nilpotent cone $\mathcal{P}_d^{\mathbb{R}}$ is a finite union of $C^\infty$ embedded
submanifolds of $\mathbb{R}^{d \times d}$, each of codimension at least $d$. -/
theorem real_nilpotentCone_union_submanifolds (d : ℕ) :
    ∃ (l : ℕ) (Y : Fin l → Set (Matrix (Fin d) (Fin d) ℝ)) (dimY : Fin l → ℕ),
      (realNilpotentMatrices d = ⋃ j, Y j) ∧
      (∀ j, Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)
        ((⊤ : ℕ∞) : ℕ∞ω) (dimY j) (Y j)) ∧
      (∀ j, dimY j + d ≤ Module.finrank ℝ (Matrix (Fin d) (Fin d) ℝ)) := by
  let l := Fintype.card (Fin (d - 1) → Bool)
  let e : Fin l ≃ (Fin (d - 1) → Bool) := (Fintype.equivFin (Fin (d - 1) → Bool)).symm
  refine ⟨l, fun j ↦ MulAction.orbit (ConjAct (GL (Fin d) ℝ)) (jordanMatrix ℝ (e j)),
    fun j ↦ Module.finrank ℝ
      (LinearMap.range ((adMap ℝ (jordanMatrix ℝ (e j))).restrictScalars ℝ)),
    ?_, fun j ↦ isEmbeddedSubmanifold_jordanOrbit (K := ℝ) (e j), fun j ↦ ?_⟩
  · ext A; rw [mem_realNilpotentMatrices_iff]
    exact Set.ext_iff.1 (isNilpotent_set_eq_iUnion_jordanOrbits (K := ℝ) d) A
  · have hrank := LinearMap.finrank_range_add_finrank_ker
      ((adMap ℝ (jordanMatrix ℝ (e j))).restrictScalars ℝ)
    have hker : d ≤ Module.finrank ℝ (LinearMap.ker (adMap ℝ (jordanMatrix ℝ (e j)))) :=
      finrank_ker_adMap_ge (e j)
    exact hrank ▸ Nat.add_le_add_left hker _

/-- The complex nilpotent cone $\mathcal{P}_d$ is a finite union of $C^\infty$ embedded
submanifolds of $\mathbb{C}^{d \times d}$ (viewed as a real manifold), each of real codimension at
least $2d$. -/
theorem complex_nilpotentCone_union_submanifolds (d : ℕ) :
    ∃ (l : ℕ) (Y : Fin l → Set (Matrix (Fin d) (Fin d) ℂ)) (dimY : Fin l → ℕ),
      (nilpotentMatrices d = ⋃ j, Y j) ∧
      (∀ j, Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ)
        ((⊤ : ℕ∞) : ℕ∞ω) (dimY j) (Y j)) ∧
      (∀ j, dimY j + 2 * d ≤ Module.finrank ℝ (Matrix (Fin d) (Fin d) ℂ)) := by
  let l := Fintype.card (Fin (d - 1) → Bool)
  let e : Fin l ≃ (Fin (d - 1) → Bool) := (Fintype.equivFin (Fin (d - 1) → Bool)).symm
  refine ⟨l, fun j ↦ MulAction.orbit (ConjAct (GL (Fin d) ℂ)) (jordanMatrix ℂ (e j)),
    fun j ↦ Module.finrank ℝ
      (LinearMap.range ((adMap ℂ (jordanMatrix ℂ (e j))).restrictScalars ℝ)),
    ?_, fun j ↦ isEmbeddedSubmanifold_jordanOrbit (K := ℂ) (e j), fun j ↦ ?_⟩
  · ext A; rw [mem_nilpotentMatrices_iff]
    exact Set.ext_iff.1 (isNilpotent_set_eq_iUnion_jordanOrbits (K := ℂ) d) A
  · have hrank := LinearMap.finrank_range_add_finrank_ker
      ((adMap ℂ (jordanMatrix ℂ (e j))).restrictScalars ℝ)
    have hmul := Module.finrank_mul_finrank ℝ ℂ
      (LinearMap.ker (adMap ℂ (jordanMatrix ℂ (e j))))
    rw [Complex.finrank_real_complex] at hmul
    have h2d : 2 * d ≤ Module.finrank ℝ
        (LinearMap.ker ((adMap ℂ (jordanMatrix ℂ (e j))).restrictScalars ℝ)) := by
      change 2 * d ≤ Module.finrank ℝ (LinearMap.ker (adMap ℂ (jordanMatrix ℂ (e j))))
      rw [← hmul]; exact Nat.mul_le_mul_left 2 (finrank_ker_adMap_ge (e j))
    exact hrank ▸ Nat.add_le_add_left h2d _

end OrbitSubmanifolds

end Papers.arxiv_2405_06190
