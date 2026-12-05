module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Schmüdgen, "On the Moment
   Functionals with Signed Representing Measures", arXiv:2405.08899,
   https://arxiv.org/abs/2405.08899. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08899.MainTheorem

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Algebra.MvPolynomial.Equiv

/-!
# Applications to Polynomial Algebras (Section 3)

This module formalizes Section 3 of Konrad Schmüdgen, *"On Moment Functionals with Signed
Representing Measures"* (`arXiv:2405.08899`):

- **Theorem 2 (`\label{main2}`)**: `mainTheorem2` characterizing closed subsets `K ⊆ ℝ^d` on
  which every linear functional on `ℝ[x₁, …, x_d]` is a general moment functional supported by `K`.
- **Pólya's Corollary**: `polya_corollary` and `polya_corollary_polynomial` settling `d = 1`
  (closed `K ⊆ ℝ` supports all functionals iff `K` is unbounded).
- **Condition `(*)` and Corollary (`\label{appl}`)**: `starCondition_isZariskiDense` (showing
  condition `(*)` for `d ≥ 2` already implies Zariski density) and `corollary_starCondition`
  (every linear functional on `ℝ[x₁, …, x_d]` is a general moment functional supported by `K`
  whenever `d ≥ 2` and `StarCondition K` holds, without even needing `K` closed).
- **Sherman's Theorems & Compact Complements**: `sherman_univ` (`ℝ^d`), `sherman_nonneg`
  (`[0, +∞)^d`), and `compl_compact_generalMomentFunctional` (`ℝ^d \ M` for compact `M`, `d ≥ 1`).
- **2D Examples**: `example_affine_cone_two` (`K` containing any 2D affine cone) and
  `example_infinite_grid_two` (`K = {(x_k, y_n)}` for unbounded sequences `(x_k), (y_n)`).
- **Bounded Polynomial Obstruction (`\label{boundedpol}`)**: `corollary_bounded_nonconst_poly`
  and `strip_not_all_generalMomentFunctional` (`K ⊆ [a, b] × ℝ`).

## Source correspondence

- `main.tex` (`arXiv:2405.08899`, Section 3):
  - `\label{main2}` (Theorem 2): `mainTheorem2`.
  - Pólya's Corollary: `polya_corollary`, `polya_corollary_polynomial`.
  - Condition `(*)` and `\label{appl}`: `starCondition_isZariskiDense`, `corollary_starCondition`.
  - Sherman's theorems and `ℝ^d \ M`: `sherman_univ`, `sherman_nonneg`,
    `compl_compact_generalMomentFunctional`.
  - 2D Cone & Infinite Grid Examples: `example_affine_cone_two`, `example_infinite_grid_two`.
  - `\label{boundedpol}` and strip $[a, b] \times \mathbb{R}$: `corollary_bounded_nonconst_poly`,
    `strip_not_all_generalMomentFunctional`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Pointwise TauCeti.PointTopology

namespace Papers.arxiv_2405_08899

section Helpers

private lemma polyGrowthSubspace_eq_growthSubspace (d : ℕ) (K : Set (Fin d → ℝ)) (n : ℕ) :
    polyGrowthSubspace d K n =
      growthSubspace (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℝ)
        ((TauCeti.PointTopology.mvPolynomialHomeomorph ℝ ℝ (Fin d)) ⁻¹' K) n := by
  let e := TauCeti.PointTopology.mvPolynomialHomeomorph ℝ ℝ (Fin d)
  ext p
  rw [mem_polyGrowthSubspace_iff, mem_growthSubspace_iff]
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ ⟨fun h χ hχ ↦ ?_, fun h x hx ↦ ?_⟩
  · have h1 := h (e χ) hχ
    have hev : MvPolynomial.eval (e χ) p = χ p := by
      have hsym := congrArg (fun (f : MvPolynomial (Fin d) ℝ →ₐ[ℝ] ℝ) ↦ f p) (e.symm_apply_apply χ)
      rw [TauCeti.PointTopology.mvPolynomialHomeomorph_symm_apply] at hsym
      exact hsym
    have hevX : ∀ i : Fin d, e χ i = χ (MvPolynomial.X i) := fun i ↦
      TauCeti.PointTopology.mvPolynomialHomeomorph_apply χ i
    simpa [eval_radialWeight, hev, hevX] using h1
  · have h1 := h (e.symm x) (by rw [mem_preimage, e.apply_symm_apply]; exact hx)
    dsimp only [e] at h1
    rw [eval_radialWeight] at h1
    simp only [TauCeti.PointTopology.mvPolynomialHomeomorph_symm_apply, MvPolynomial.aeval_X] at h1
    exact h1

private lemma support_map_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (e : X ≃ₜ Y) (μ : Measure X) :
    (μ.map e).support = e '' μ.support := by
  ext y
  rw [Measure.support_eq_forall_isOpen, Set.mem_image]
  constructor
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [Measure.support_eq_forall_isOpen]
    intro u hxu hu
    have heu : IsOpen (e '' u) := e.isOpenMap u hu
    have hyu : y ∈ e '' u := ⟨e.symm y, hxu, e.apply_symm_apply y⟩
    have hpos := hy (e '' u) hyu heu
    rwa [Measure.map_apply e.continuous.measurable heu.measurableSet,
      e.preimage_image] at hpos
  · rintro ⟨x, hx, rfl⟩ v hxv hv
    rw [Measure.support_eq_forall_isOpen] at hx
    rw [Measure.map_apply e.continuous.measurable hv.measurableSet]
    exact hx (e ⁻¹' v) hxv (hv.preimage e.continuous)

private lemma exists_abs_eval_gt_const_mul_pow (u : Polynomial ℝ) (m : ℕ)
    (hm : 2 * m < u.natDegree) (D : ℝ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ t : ℝ, R ≤ |t| → D * |t| ^ (2 * m) < |u.eval t| := by
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hm
    omega
  set k := u.natDegree
  set a := |u.leadingCoeff|
  have ha : 0 < a := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hu0)
  set S : ℝ := ∑ i ∈ Finset.range k, |u.coeff i|
  set R : ℝ := max 1 ((S + max D 0 + 1) / a)
  refine ⟨R, le_max_left _ _, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ |t| := (le_max_left _ _).trans ht
  have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht1
  have ht_lower : S + max D 0 + 1 ≤ a * |t| := by
    have h1 : (S + max D 0 + 1) / a ≤ |t| := (le_max_right _ _).trans ht
    linarith [(div_le_iff₀ ha).mp h1]
  have heval : u.eval t = u.leadingCoeff * t ^ k + ∑ i ∈ Finset.range k, u.coeff i * t ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
    rfl
  have htail : |∑ i ∈ Finset.range k, u.coeff i * t ^ i| ≤ S * |t| ^ (k - 1) := by
    calc |∑ i ∈ Finset.range k, u.coeff i * t ^ i|
        ≤ ∑ i ∈ Finset.range k, |u.coeff i * t ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.range k, |u.coeff i| * |t| ^ i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_pow]
      _ ≤ ∑ i ∈ Finset.range k, |u.coeff i| * |t| ^ (k - 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hik : i ≤ k - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hi)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 hik) (abs_nonneg _)
      _ = S * |t| ^ (k - 1) := by rw [← Finset.sum_mul]
  have hhead : |u.leadingCoeff * t ^ k| = a * |t| * |t| ^ (k - 1) := by
    have hk1 : 1 ≤ k := by omega
    rw [abs_mul, abs_pow, mul_assoc]
    congr 1
    rw [← pow_succ', Nat.sub_add_cancel hk1]
  have hdiff : (max D 0 + 1) * |t| ^ (k - 1) ≤ |u.eval t| := by
    have htri := abs_sub_abs_le_abs_sub (u.leadingCoeff * t ^ k)
      (-∑ i ∈ Finset.range k, u.coeff i * t ^ i)
    rw [sub_neg_eq_add, ← heval, abs_neg] at htri
    calc (max D 0 + 1) * |t| ^ (k - 1)
        = ((S + max D 0 + 1) - S) * |t| ^ (k - 1) := by ring
      _ ≤ (a * |t| - S) * |t| ^ (k - 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ht_pos.le _)
      _ = a * |t| * |t| ^ (k - 1) - S * |t| ^ (k - 1) := by ring
      _ ≤ |u.leadingCoeff * t ^ k| - |∑ i ∈ Finset.range k, u.coeff i * t ^ i| := by
          rw [hhead]
          exact sub_le_sub_left htail _
      _ ≤ |u.eval t| := htri
  have hpow_deg : |t| ^ (2 * m) ≤ |t| ^ (k - 1) :=
    pow_le_pow_right₀ ht1 (by omega)
  have hpow_pos : 0 < |t| ^ (k - 1) := pow_pos ht_pos _
  calc D * |t| ^ (2 * m)
      ≤ max D 0 * |t| ^ (2 * m) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht_pos.le _)
    _ ≤ max D 0 * |t| ^ (k - 1) :=
        mul_le_mul_of_nonneg_left hpow_deg (le_max_right _ _)
    _ < (max D 0 + 1) * |t| ^ (k - 1) := by
        nlinarith [hpow_pos]
    _ ≤ |u.eval t| := hdiff

private lemma insertCoord_eq_insertNth {m : ℕ} (j : Fin (m + 1)) (t : ℝ) (y : Fin m → ℝ) :
    insertCoord j t y = Fin.insertNth j t y := by
  ext i
  obtain rfl | ⟨l, rfl⟩ := Fin.eq_self_or_eq_succAbove j i
  · rw [insertCoord_self, Fin.insertNth_apply_same]
  · have h := insertCoord_succAbove (d := m + 1) j t y l
    have h' : insertCoord j t y (j.succAbove l) = y l := by simpa using h
    rw [h', Fin.insertNth_apply_succAbove]

private lemma isZariskiDenseSet_of_subset_closure {ι : Type*} {S T : Set (ι → ℝ)}
    (hsub : S ⊆ closure T) (hS : Dynamics.IsZariskiDenseSet S) :
    Dynamics.IsZariskiDenseSet T := by
  rw [Dynamics.isZariskiDenseSet_iff] at hS ⊢
  intro p hp
  refine hS p fun x hx ↦ ?_
  have hcl : IsClosed {y : ι → ℝ | MvPolynomial.eval y p = 0} :=
    isClosed_eq p.continuous_eval continuous_const
  exact closure_minimal (fun y hy ↦ hp y hy) hcl (hsub hx)

private lemma nonempty_of_isZariskiDenseSet {ι : Type*} {S : Set (ι → ℝ)}
    (hS : Dynamics.IsZariskiDenseSet S) : S.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  subst h
  have h1 : (1 : MvPolynomial ι ℝ) = 0 :=
    (Dynamics.isZariskiDenseSet_iff.mp hS) 1 (fun _ hx ↦ False.elim hx)
  exact one_ne_zero h1

private lemma isZariskiDenseSet_fin_one_of_infinite {K : Set (Fin 1 → ℝ)} (hK : K.Infinite) :
    Dynamics.IsZariskiDenseSet K := by
  rw [Dynamics.isZariskiDenseSet_iff]
  intro p hp
  let e : MvPolynomial (Fin 1) ℝ ≃ₐ[ℝ] Polynomial ℝ :=
    AlgEquiv.ofAlgHom
      (MvPolynomial.aeval fun _ : Fin 1 ↦ Polynomial.X)
      (Polynomial.aeval (MvPolynomial.X (0 : Fin 1)))
      (by apply Polynomial.algHom_ext; simp)
      (by apply MvPolynomial.algHom_ext; intro i; rw [Fin.eq_zero i]; simp)
  have heval : ∀ (x : Fin 1 → ℝ) (q : MvPolynomial (Fin 1) ℝ),
      (e q).eval (x 0) = MvPolynomial.eval x q := fun x q ↦ by
    induction q using MvPolynomial.induction_on with
    | C r => simp [e]
    | add f g hf hg => rw [map_add, Polynomial.eval_add, MvPolynomial.eval_add, hf, hg]
    | mul_X f i hf =>
      rw [Fin.eq_zero i, map_mul, Polynomial.eval_mul, MvPolynomial.eval_mul, hf]
      simp [e]
  have hK0 : ((fun x : Fin 1 → ℝ ↦ x 0) '' K).Infinite := by
    refine hK.image fun x _ y _ hxy ↦ ?_
    ext i
    rw [Fin.eq_zero i]
    exact hxy
  have hq0 : e p = 0 := by
    by_contra hne
    have hsub : ((fun x : Fin 1 → ℝ ↦ x 0) '' K) ⊆ ((e p).roots.toFinset : Set ℝ) := by
      rintro _ ⟨x, hx, rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
      rw [heval x p]
      exact hp x hx
    exact hK0 ((e p).roots.toFinset.finite_toSet.subset hsub)
  exact e.injective (by simpa using hq0)

end Helpers

section Theorem2AndPolya

/-- **Theorem 2 (`\label{main2}`)**: for a closed subset `K ⊆ ℝ^d`, every linear functional on
`ℝ[x₁, …, x_d]` is a general moment functional supported by `K` if and only if `K` is Zariski
dense and every growth subspace `polyGrowthSubspace d K n` is finite-dimensional. -/
theorem mainTheorem2 {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsClosed K) :
    (∀ L : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ, IsPolyGeneralMomentFunctional L K) ↔
      Dynamics.IsZariskiDenseSet K ∧ ∀ n : ℕ, Module.Finite ℝ (polyGrowthSubspace d K n) := by
  let e := TauCeti.PointTopology.mvPolynomialHomeomorph ℝ ℝ (Fin d)
  have hK' : IsClosed (e ⁻¹' K) := hK.preimage e.continuous
  have ha : Algebra.adjoin ℝ (Set.range (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℝ)) = ⊤ :=
    MvPolynomial.adjoin_range_X
  rw [isZariskiDenseSet_iff_separatesPoints K]
  simp_rw [isPolyGeneralMomentFunctional_iff_isGeneralMomentFunctional]
  have hfin_eq : (∀ n : ℕ, Module.Finite ℝ (polyGrowthSubspace d K n)) ↔
      ∀ n : ℕ, Module.Finite ℝ
        (growthSubspace (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℝ) (e ⁻¹' K) n) :=
    forall_congr' fun n ↦
      Module.Finite.equiv_iff (LinearEquiv.ofEq _ _ (polyGrowthSubspace_eq_growthSubspace d K n))
  rw [hfin_eq]
  exact mainTheorem1 ha hK'

private noncomputable def finOneAlgEquivPoly : MvPolynomial (Fin 1) ℝ ≃ₐ[ℝ] Polynomial ℝ :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun _ : Fin 1 ↦ Polynomial.X)
    (Polynomial.aeval (MvPolynomial.X (0 : Fin 1)))
    (by apply Polynomial.algHom_ext; simp)
    (by apply MvPolynomial.algHom_ext; intro i; rw [Fin.eq_zero i]; simp)

private lemma finOneAlgEquivPoly_eval (x : Fin 1 → ℝ) (p : MvPolynomial (Fin 1) ℝ) :
    (finOneAlgEquivPoly p).eval (x 0) = MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [finOneAlgEquivPoly]
  | add f g hf hg => rw [map_add, Polynomial.eval_add, MvPolynomial.eval_add, hf, hg]
  | mul_X f i hf =>
    rw [Fin.eq_zero i, map_mul, Polynomial.eval_mul, MvPolynomial.eval_mul, hf]
    simp [finOneAlgEquivPoly]

private def homeomorphFinOne : (Fin 1 → ℝ) ≃ₜ ℝ where
  toFun x := x 0
  invFun t _ := t
  left_inv x := funext fun i ↦ by rw [Fin.eq_zero i]
  right_inv _ := rfl
  continuous_toFun := continuous_apply 0
  continuous_invFun := continuous_pi fun _ ↦ continuous_id

private lemma not_moduleFinite_mvPolynomial_fin_one :
    ¬ Module.Finite ℝ (MvPolynomial (Fin 1) ℝ) := by
  intro hfin
  set N := Module.finrank ℝ (MvPolynomial (Fin 1) ℝ)
  let f : Polynomial.degreeLT ℝ (N + 1) →ₗ[ℝ] MvPolynomial (Fin 1) ℝ :=
    finOneAlgEquivPoly.symm.toLinearMap.comp (Polynomial.degreeLT ℝ (N + 1)).subtype
  have hinj : Function.Injective f :=
    finOneAlgEquivPoly.symm.injective.comp Subtype.coe_injective
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have hcard : Module.finrank ℝ (Polynomial.degreeLT ℝ (N + 1)) = N + 1 := by
    rw [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis ℝ (N + 1)), Fintype.card_fin]
  omega

/-- **Pólya's Corollary (multivariate form in $d = 1$)**: a closed subset `K ⊆ Fin 1 → ℝ`
supports all linear functionals on `MvPolynomial (Fin 1) ℝ` iff `K` is unbounded. -/
theorem polya_corollary {K : Set (Fin 1 → ℝ)} (hK : IsClosed K) :
    (∀ L : MvPolynomial (Fin 1) ℝ →ₗ[ℝ] ℝ, IsPolyGeneralMomentFunctional L K) ↔
      ¬ Bornology.IsBounded K := by
  rw [mainTheorem2 hK]
  constructor
  · rintro ⟨_, hfin⟩ hbdd
    obtain ⟨R, hKR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin 1 → ℝ)).mp hbdd
    have htop : polyGrowthSubspace 1 K 0 = ⊤ := by
      rw [eq_top_iff]
      intro p _
      rw [mem_polyGrowthSubspace_iff]
      let q := finOneAlgEquivPoly p
      let M := max R 0
      let C : ℝ := (∑ i ∈ Finset.range (q.natDegree + 1), |q.coeff i| * M ^ i) + 1
      refine ⟨C, by positivity, fun x hx ↦ ?_⟩
      have hx_norm : |x 0| ≤ M := by
        have h1 : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hKR hx
        have h2 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0
        exact h2.trans (h1.trans (le_max_left _ _))
      have heval : |MvPolynomial.eval x p| ≤ C := by
        rw [← finOneAlgEquivPoly_eval x p]
        change |q.eval (x 0)| ≤ C
        rw [Polynomial.eval_eq_sum_range]
        calc |∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * (x 0) ^ i|
            ≤ ∑ i ∈ Finset.range (q.natDegree + 1), |q.coeff i * (x 0) ^ i| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i ∈ Finset.range (q.natDegree + 1), |q.coeff i| * |x 0| ^ i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [abs_mul, abs_pow]
          _ ≤ ∑ i ∈ Finset.range (q.natDegree + 1), |q.coeff i| * M ^ i := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (abs_nonneg _) hx_norm i) (abs_nonneg _)
          _ ≤ C := by linarith
      simpa [pow_zero, mul_one] using heval
    have hfin_top : Module.Finite ℝ (⊤ : Submodule ℝ (MvPolynomial (Fin 1) ℝ)) := htop ▸ hfin 0
    have hfin_whole : Module.Finite ℝ (MvPolynomial (Fin 1) ℝ) :=
      Module.Finite.of_surjective (Submodule.topEquiv.toLinearMap) Submodule.topEquiv.surjective
    exact not_moduleFinite_mvPolynomial_fin_one hfin_whole
  · intro hunbdd
    have hK_inf : K.Infinite := fun hfin ↦ hunbdd hfin.isBounded
    refine ⟨isZariskiDenseSet_fin_one_of_infinite hK_inf, fun n ↦ ?_⟩
    have hsub : ∀ p ∈ polyGrowthSubspace 1 K n,
        finOneAlgEquivPoly p ∈ Polynomial.degreeLT ℝ (2 * n + 1) := by
      intro p hp
      rw [mem_polyGrowthSubspace_iff] at hp
      rcases hp with ⟨C, _, hbd⟩
      rw [Polynomial.mem_degreeLT]
      set q := finOneAlgEquivPoly p
      by_cases hq0 : q = 0
      · rw [hq0, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe _
      · have hnat : q.natDegree < 2 * n + 1 := by
          by_contra hge
          have hlt : 2 * n < q.natDegree := by omega
          obtain ⟨R, hR1, hgt⟩ := exists_abs_eval_gt_const_mul_pow q n hlt (C * (2 : ℝ) ^ n)
          have hex : ∃ x ∈ K, R ≤ |x 0| := by
            by_contra hno
            push Not at hno
            apply hunbdd
            rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 1 → ℝ)]
            refine ⟨R, fun x hx ↦ ?_⟩
            rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by linarith)]
            intro i
            rw [Fin.eq_zero i, Real.norm_eq_abs]
            exact (hno x hx).le
          obtain ⟨x, hxK, hxR⟩ := hex
          have hx1 : 1 ≤ |x 0| := hR1.trans hxR
          have h1x : 1 + x 0 ^ 2 ≤ 2 * |x 0| ^ 2 := by
            rw [sq_abs]
            nlinarith [sq_abs (x 0)]
          have hpow : (1 + x 0 ^ 2) ^ n ≤ (2 : ℝ) ^ n * |x 0| ^ (2 * n) := by
            calc (1 + x 0 ^ 2) ^ n
                ≤ (2 * |x 0| ^ 2) ^ n := pow_le_pow_left₀ (by positivity) h1x n
              _ = (2 : ℝ) ^ n * |x 0| ^ (2 * n) := by
                  rw [mul_pow, ← pow_mul, mul_comm 2 n]
          have hbound := hbd x hxK
          rw [Fin.sum_univ_one, ← finOneAlgEquivPoly_eval x p] at hbound
          have hbig := hgt (x 0) hxR
          have hCpos : 0 ≤ C := by
            have := (abs_nonneg _).trans hbound
            exact nonneg_of_mul_nonneg_left this (pow_pos (by positivity) n)
          have hle2 : C * (1 + x 0 ^ 2) ^ n ≤ C * (2 : ℝ) ^ n * |x 0| ^ (2 * n) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hpow hCpos
          linarith
        rw [Polynomial.degree_eq_natDegree hq0]
        exact_mod_cast hnat
    let φ : polyGrowthSubspace 1 K n →ₗ[ℝ] Polynomial.degreeLT ℝ (2 * n + 1) :=
      { toFun := fun p ↦ ⟨finOneAlgEquivPoly p.1, hsub p.1 p.2⟩
        map_add' := fun _ _ ↦ by apply Subtype.ext; simp
        map_smul' := fun _ _ ↦ by apply Subtype.ext; simp }
    have hinj : Function.Injective φ := fun p₁ p₂ h ↦
      Subtype.ext (finOneAlgEquivPoly.injective (congrArg Subtype.val h))
    exact Module.Finite.of_injective φ hinj

/-- **Pólya's Corollary (univariate polynomial form)**: for a closed subset `K ⊆ ℝ`, every
linear functional on `ℝ[x]` is a general moment functional with signed representing measure
supported by `K` iff `K` is unbounded. -/
theorem polya_corollary_polynomial {K : Set ℝ} (hK : IsClosed K) :
    (∀ L : Polynomial ℝ →ₗ[ℝ] ℝ, ∃ μ₁ μ₂ : Measure ℝ,
      μ₁.Regular ∧ μ₁.InnerRegular ∧ IsFiniteMeasure μ₁ ∧ μ₁.support ⊆ K ∧
      μ₂.Regular ∧ μ₂.InnerRegular ∧ IsFiniteMeasure μ₂ ∧ μ₂.support ⊆ K ∧
      ∀ p : Polynomial ℝ, Integrable (fun t : ℝ ↦ p.eval t) μ₁ ∧
        Integrable (fun t : ℝ ↦ p.eval t) μ₂ ∧
        L p = (∫ t : ℝ, p.eval t ∂μ₁) - ∫ t : ℝ, p.eval t ∂μ₂) ↔
      ¬ Bornology.IsBounded K := by
  let K₁ : Set (Fin 1 → ℝ) := homeomorphFinOne ⁻¹' K
  have hK₁ : IsClosed K₁ := hK.preimage homeomorphFinOne.continuous
  have hbdd_iff : Bornology.IsBounded K₁ ↔ Bornology.IsBounded K := by
    simp only [Metric.isBounded_iff_subset_closedBall (0 : Fin 1 → ℝ),
      Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
    constructor
    · rintro ⟨R, hR⟩
      refine ⟨max R 0, fun t ht ↦ ?_⟩
      have h1 : (fun _ : Fin 1 ↦ t) ∈ K₁ := ht
      have h2 := hR h1
      rw [Metric.mem_closedBall, dist_zero_right] at h2 ⊢
      have h3 : ‖t‖ ≤ ‖(fun _ : Fin 1 ↦ t)‖ := norm_le_pi_norm (fun _ : Fin 1 ↦ t) 0
      exact h3.trans (h2.trans (le_max_left _ _))
    · rintro ⟨R, hR⟩
      refine ⟨max R 0, fun x hx ↦ ?_⟩
      have h1 : x 0 ∈ K := hx
      have h2 := hR h1
      rw [Metric.mem_closedBall, dist_zero_right] at h2 ⊢
      rw [pi_norm_le_iff_of_nonneg (le_max_right _ _)]
      intro i
      rw [Fin.eq_zero i]
      exact h2.trans (le_max_left _ _)
  rw [← hbdd_iff, ← polya_corollary hK₁]
  have hme_to : MeasurableEmbedding homeomorphFinOne :=
    homeomorphFinOne.toMeasurableEquiv.measurableEmbedding
  have hme_symm : MeasurableEmbedding homeomorphFinOne.symm :=
    homeomorphFinOne.symm.toMeasurableEquiv.measurableEmbedding
  constructor
  · intro hL L₁
    rw [isPolyGeneralMomentFunctional_iff]
    let L : Polynomial ℝ →ₗ[ℝ] ℝ := L₁.comp finOneAlgEquivPoly.symm.toLinearMap
    obtain ⟨μ₁, μ₂, r1, i1, f1, s1, r2, i2, f2, s2, hint⟩ := hL L
    have : μ₁.Regular := r1
    have : μ₂.Regular := r2
    have hsupp₁ : (μ₁.map homeomorphFinOne.symm).support ⊆ K₁ := by
      rw [support_map_homeomorph homeomorphFinOne.symm μ₁]
      rintro _ ⟨t, ht, rfl⟩
      exact s1 ht
    have hsupp₂ : (μ₂.map homeomorphFinOne.symm).support ⊆ K₁ := by
      rw [support_map_homeomorph homeomorphFinOne.symm μ₂]
      rintro _ ⟨t, ht, rfl⟩
      exact s2 ht
    refine ⟨μ₁.map homeomorphFinOne.symm, μ₂.map homeomorphFinOne.symm, ?_⟩
    rw [isPolySignedRepresentingMeasure_iff]
    refine ⟨Measure.Regular.map homeomorphFinOne.symm,
      Measure.InnerRegular.map_of_continuous homeomorphFinOne.symm.continuous,
      Measure.isFiniteMeasure_map μ₁ homeomorphFinOne.symm, hsupp₁,
      Measure.Regular.map homeomorphFinOne.symm,
      Measure.InnerRegular.map_of_continuous homeomorphFinOne.symm.continuous,
      Measure.isFiniteMeasure_map μ₂ homeomorphFinOne.symm, hsupp₂, fun q ↦ ?_⟩
    let p := finOneAlgEquivPoly q
    have hcomp : (fun x : Fin 1 → ℝ ↦ MvPolynomial.eval x q) ∘ homeomorphFinOne.symm =
        fun t : ℝ ↦ p.eval t := by
      ext t
      have h1 := finOneAlgEquivPoly_eval (homeomorphFinOne.symm t) q
      simpa [p, homeomorphFinOne] using h1.symm
    have hint1 : Integrable (fun x : Fin 1 → ℝ ↦ MvPolynomial.eval x q)
        (μ₁.map homeomorphFinOne.symm) := by
      rw [hme_symm.integrable_map_iff, hcomp]; exact (hint p).1
    have hint2 : Integrable (fun x : Fin 1 → ℝ ↦ MvPolynomial.eval x q)
        (μ₂.map homeomorphFinOne.symm) := by
      rw [hme_symm.integrable_map_iff, hcomp]; exact (hint p).2.1
    refine ⟨hint1, hint2, ?_⟩
    rw [integral_map homeomorphFinOne.symm.continuous.aemeasurable
        q.continuous_eval.aestronglyMeasurable,
      integral_map homeomorphFinOne.symm.continuous.aemeasurable
        q.continuous_eval.aestronglyMeasurable]
    have hfn : (fun t : ℝ ↦ MvPolynomial.eval (homeomorphFinOne.symm t) q) =
        fun t ↦ p.eval t := hcomp
    rw [hfn, ← (hint p).2.2]
    simp [L, p]
  · intro hL L
    let L₁ : MvPolynomial (Fin 1) ℝ →ₗ[ℝ] ℝ := L.comp finOneAlgEquivPoly.toLinearMap
    obtain ⟨μ₁, μ₂, hrep⟩ := (isPolyGeneralMomentFunctional_iff L₁ K₁).mp (hL L₁)
    rw [isPolySignedRepresentingMeasure_iff] at hrep
    rcases hrep with ⟨r1, i1, f1, s1, r2, i2, f2, s2, hint⟩
    have : μ₁.Regular := r1
    have : μ₂.Regular := r2
    have hsupp₁ : (μ₁.map homeomorphFinOne).support ⊆ K := by
      rw [support_map_homeomorph homeomorphFinOne μ₁]
      rintro _ ⟨x, hx, rfl⟩
      exact s1 hx
    have hsupp₂ : (μ₂.map homeomorphFinOne).support ⊆ K := by
      rw [support_map_homeomorph homeomorphFinOne μ₂]
      rintro _ ⟨x, hx, rfl⟩
      exact s2 hx
    refine ⟨μ₁.map homeomorphFinOne, μ₂.map homeomorphFinOne,
      Measure.Regular.map homeomorphFinOne,
      Measure.InnerRegular.map_of_continuous homeomorphFinOne.continuous,
      Measure.isFiniteMeasure_map μ₁ homeomorphFinOne, hsupp₁,
      Measure.Regular.map homeomorphFinOne,
      Measure.InnerRegular.map_of_continuous homeomorphFinOne.continuous,
      Measure.isFiniteMeasure_map μ₂ homeomorphFinOne, hsupp₂, fun p ↦ ?_⟩
    let q := finOneAlgEquivPoly.symm p
    have hcomp : (fun t : ℝ ↦ p.eval t) ∘ homeomorphFinOne =
        fun x : Fin 1 → ℝ ↦ MvPolynomial.eval x q := by
      ext x
      have h1 := finOneAlgEquivPoly_eval x q
      simpa [q, homeomorphFinOne] using h1
    have hint1 : Integrable (fun t : ℝ ↦ p.eval t) (μ₁.map homeomorphFinOne) := by
      rw [hme_to.integrable_map_iff, hcomp]; exact (hint q).1
    have hint2 : Integrable (fun t : ℝ ↦ p.eval t) (μ₂.map homeomorphFinOne) := by
      rw [hme_to.integrable_map_iff, hcomp]; exact (hint q).2.1
    refine ⟨hint1, hint2, ?_⟩
    rw [integral_map homeomorphFinOne.continuous.aemeasurable p.continuous.aestronglyMeasurable,
      integral_map homeomorphFinOne.continuous.aemeasurable p.continuous.aestronglyMeasurable]
    have hfn : (fun x : Fin 1 → ℝ ↦ p.eval (homeomorphFinOne x)) =
        fun x ↦ MvPolynomial.eval x q := hcomp
    rw [hfn, ← (hint q).2.2]
    simp [L₁, q]

end Theorem2AndPolya

section StarConditionAndApps

private lemma starCondition_succ_isZariskiDense {m : ℕ} {K : Set (Fin (m + 1) → ℝ)}
    (hstar : StarCondition K) : Dynamics.IsZariskiDenseSet K := by
  rw [starCondition_iff] at hstar
  rw [Dynamics.isZariskiDenseSet_iff]
  intro p hp
  obtain ⟨M, hM_zd, hM_fib⟩ := hstar 0
  let q := MvPolynomial.finSuccEquiv' ℝ (0 : Fin (m + 1)) p
  have hq0 : q = 0 := by
    by_contra hne
    have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
    have hex_y : ∃ y ∈ M, MvPolynomial.eval y q.leadingCoeff ≠ 0 := by
      by_contra hno
      push Not at hno
      exact hlc ((Dynamics.isZariskiDenseSet_iff.mp hM_zd) q.leadingCoeff hno)
    obtain ⟨y, hyM, hy_ne⟩ := hex_y
    obtain ⟨x, hx_tend, hxK⟩ := hM_fib y hyM
    let u : Polynomial ℝ := q.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) y)
    have hu_coeff : ∀ k : ℕ, u.coeff k = MvPolynomial.eval y (q.coeff k) := fun k ↦ by
      rw [Polynomial.coeff_map, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_id]
    have hu_ne : u ≠ 0 := by
      intro h0
      have := congrArg (fun f : Polynomial ℝ ↦ f.coeff q.natDegree) h0
      rw [Polynomial.coeff_zero, hu_coeff, Polynomial.coeff_natDegree] at this
      exact hy_ne this
    have hu_eval : ∀ t : ℝ, u.eval t = MvPolynomial.eval (Fin.insertNth 0 t y) p := fun t ↦ by
      have h1 := MvPolynomial.polynomial_eval_map_finSuccEquiv' (RingHom.id ℝ) (0 : Fin (m + 1))
        y t p
      simpa [u, q, MvPolynomial.eval₂_id] using h1
    have hu_zero : ∀ n : ℕ, u.eval (x n) = 0 := fun n ↦ by
      rw [hu_eval (x n), ← insertCoord_eq_insertNth]
      exact hp _ (hxK n)
    have hsub : Set.range x ⊆ (u.roots.toFinset : Set ℝ) := by
      rintro _ ⟨n, rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hu_ne, Polynomial.IsRoot]
      exact hu_zero n
    have hbdd_range : Bornology.IsBounded (Set.range x) :=
      (u.roots.toFinset.finite_toSet.subset hsub).isBounded
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hbdd_range
    obtain ⟨n, hn⟩ := (hx_tend.eventually (Filter.eventually_gt_atTop R)).exists
    have hxn := hR ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hxn
    linarith
  exact (MvPolynomial.finSuccEquiv' ℝ (0 : Fin (m + 1))).injective (by simpa [q] using hq0)

/-- When `d ≥ 2` (in fact for any `d ≥ 1`), `StarCondition K` implies Zariski density of `K`. -/
theorem starCondition_isZariskiDense {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hstar : StarCondition K) : Dynamics.IsZariskiDenseSet K := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact starCondition_succ_isZariskiDense hstar

private lemma degreeOf_le_natDegree_finSuccEquiv' {m : ℕ} (j : Fin (m + 1))
    (p : MvPolynomial (Fin (m + 1)) ℝ) :
    p.degreeOf j ≤ (MvPolynomial.finSuccEquiv' ℝ j p).natDegree := by
  let q := MvPolynomial.finSuccEquiv' ℝ j p
  have hsum :
      q = ∑ i ∈ Finset.range (q.natDegree + 1), Polynomial.C (q.coeff i) * Polynomial.X ^ i :=
    Polynomial.as_sum_range_C_mul_X_pow q
  have hp_eq : p = ∑ i ∈ Finset.range (q.natDegree + 1),
      MvPolynomial.rename j.succAbove (q.coeff i) * MvPolynomial.X j ^ i := by
    have h1 := congrArg (MvPolynomial.finSuccEquiv' ℝ j).symm hsum
    rw [AlgEquiv.symm_apply_apply] at h1
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_pow, MvPolynomial.finSuccEquiv'_symm_C, MvPolynomial.finSuccEquiv'_symm_X]
  conv_lhs => rw [hp_eq]
  refine (MvPolynomial.degreeOf_sum_le j _ _).trans (Finset.sup_le fun i hi ↦ ?_)
  refine (MvPolynomial.degreeOf_mul_le j _ _).trans ?_
  have hren0 : (MvPolynomial.rename j.succAbove (q.coeff i)).degreeOf j = 0 := by
    rw [MvPolynomial.degreeOf_def, Multiset.count_eq_zero]
    intro hj
    have hmem := MvPolynomial.degrees_rename j.succAbove (q.coeff i) hj
    rcases Multiset.mem_map.mp hmem with ⟨l, _, hl⟩
    exact Fin.succAbove_ne j l hl
  have hX : (MvPolynomial.X j ^ i : MvPolynomial (Fin (m + 1)) ℝ).degreeOf j ≤ i := by
    simp [MvPolynomial.degreeOf_X_self_pow]
  rw [hren0, zero_add]
  exact hX.trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

private lemma polyGrowthSubspace_le_restrictDegree_of_starCondition {m : ℕ}
    {K : Set (Fin (m + 1) → ℝ)} (hstar : StarCondition K) (n : ℕ) :
    polyGrowthSubspace (m + 1) K n ≤ MvPolynomial.restrictDegree (Fin (m + 1)) ℝ (2 * n) := by
  rw [starCondition_iff] at hstar
  intro p hp
  rw [mem_polyGrowthSubspace_iff] at hp
  rcases hp with ⟨C, hC, hbd⟩
  rw [MvPolynomial.mem_restrictDegree]
  intro s hs j
  refine (MvPolynomial.le_degreeOf_of_mem_support j hs).trans ?_
  refine (degreeOf_le_natDegree_finSuccEquiv' j p).trans ?_
  set q := MvPolynomial.finSuccEquiv' ℝ j p
  by_contra hgt
  have hlt : 2 * n < q.natDegree := Nat.lt_of_not_ge hgt
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hlt
    omega
  obtain ⟨M, hM_zd, hM_fib⟩ := hstar j
  have hex_y : ∃ y ∈ M, MvPolynomial.eval y q.leadingCoeff ≠ 0 := by
    by_contra hno
    push Not at hno
    exact (Polynomial.leadingCoeff_ne_zero.mpr hq_ne)
      ((Dynamics.isZariskiDenseSet_iff.mp hM_zd) q.leadingCoeff hno)
  obtain ⟨y, hyM, hy_ne⟩ := hex_y
  obtain ⟨x, hx_tend, hxK⟩ := hM_fib y hyM
  let u : Polynomial ℝ := q.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) y)
  have hu_coeff : ∀ k : ℕ, u.coeff k = MvPolynomial.eval y (q.coeff k) := fun k ↦ by
    rw [Polynomial.coeff_map, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_id]
  have hu_deg : u.natDegree = q.natDegree := by
    refine le_antisymm ?_ ?_
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hu_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hu_coeff, Polynomial.coeff_natDegree]
      exact hy_ne
  let B : ℝ := 1 + ∑ l : Fin m, y l ^ 2
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2n_lt : 2 * n < u.natDegree := hu_deg ▸ hlt
  obtain ⟨R, hR1, hgt_eval⟩ := exists_abs_eval_gt_const_mul_pow u n h2n_lt (C * (B + 1) ^ n)
  obtain ⟨k, hxk_R⟩ := (hx_tend.eventually (Filter.eventually_ge_atTop R)).exists
  have hx_ge1 : 1 ≤ |x k| := hR1.trans hxk_R
  have hweight_eq : 1 + ∑ i : Fin (m + 1), (Fin.insertNth j (x k) y i) ^ 2 =
      B + (x k) ^ 2 := by
    have hcomp : (fun i : Fin (m + 1) ↦ (Fin.insertNth j (x k) y i) ^ 2) =
        Fin.insertNth j ((x k) ^ 2) (fun l : Fin m ↦ y l ^ 2) := by
      ext i
      obtain rfl | ⟨l, rfl⟩ := Fin.eq_self_or_eq_succAbove j i <;> simp
    rw [hcomp, Fin.sum_insertNth]
    dsimp [B]
    ring
  have hweight_bd : B + (x k) ^ 2 ≤ (B + 1) * |x k| ^ 2 := by
    rw [sq_abs]
    have hsq1 : 1 ≤ (x k) ^ 2 := by nlinarith [sq_abs (x k)]
    nlinarith
  have heval_pt : u.eval (x k) = MvPolynomial.eval (Fin.insertNth j (x k) y) p := by
    have h1 := MvPolynomial.polynomial_eval_map_finSuccEquiv' (RingHom.id ℝ) j y (x k) p
    simpa [u, q, MvPolynomial.eval₂_id] using h1
  have hbound := hbd (insertCoord j (x k) y) (hxK k)
  rw [insertCoord_eq_insertNth, ← heval_pt, hweight_eq] at hbound
  have hpow : (B + (x k) ^ 2) ^ n ≤ (B + 1) ^ n * |x k| ^ (2 * n) := by
    calc (B + (x k) ^ 2) ^ n
        ≤ ((B + 1) * |x k| ^ 2) ^ n := pow_le_pow_left₀ (by positivity) hweight_bd n
      _ = (B + 1) ^ n * |x k| ^ (2 * n) := by
          rw [mul_pow, ← pow_mul, mul_comm 2 n]
  have hbig := hgt_eval (x k) hxk_R
  have hle_tot : |u.eval (x k)| ≤ C * (B + 1) ^ n * |x k| ^ (2 * n) := by
    rw [mul_assoc]
    exact hbound.trans (mul_le_mul_of_nonneg_left hpow hC.le)
  linarith

/-- **Corollary (`\label{appl}`)**: suppose `d ≥ 2` and `K ⊆ ℝ^d` satisfies `StarCondition K`.
Then every linear functional on `ℝ[x₁, …, x_d]` is a general moment functional with signed
representing measure supported by `K`. (Note: `IsClosed K` is not required, and Zariski density
follows automatically from `StarCondition K` via `starCondition_isZariskiDense`.) -/
theorem corollary_starCondition {d : ℕ} (hd : 2 ≤ d) {K : Set (Fin d → ℝ)}
    (hstar : StarCondition K) (L : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ) :
    IsPolyGeneralMomentFunctional L K := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd1
  clear hd1
  rw [starCondition_iff] at hstar
  have hex_seq : ∀ j : Fin (m + 1), ∃ y : ℕ → Fin m → ℝ,
      Dynamics.IsZariskiDenseSet (Set.range y) ∧
        ∀ i : ℕ, ∃ t : ℕ → ℝ, (∀ k : ℕ, (j.1 + i + k + 1 : ℝ) ≤ |t k|) ∧
          ∀ k : ℕ, insertCoord j (t k) (y i) ∈ K := by
    intro j
    obtain ⟨M, hM_zd, hM_fib⟩ := hstar j
    obtain ⟨D, hD_cnt, hD_sub, hD_dense⟩ := TopologicalSpace.exists_countable_dense_subset M
    have hD_zd : Dynamics.IsZariskiDenseSet D := isZariskiDenseSet_of_subset_closure hD_dense hM_zd
    have hD_ne : D.Nonempty := nonempty_of_isZariskiDenseSet hD_zd
    have : Countable D := hD_cnt.to_subtype
    have : Nonempty D := hD_ne.to_subtype
    obtain ⟨e, he⟩ := exists_surjective_nat D
    refine ⟨fun i ↦ (e i).1, ?_, fun i ↦ ?_⟩
    · have hrange : Set.range (fun i ↦ (e i).1) = D := by
        ext v
        refine ⟨by rintro ⟨i, rfl⟩; exact (e i).2, fun hv ↦ ?_⟩
        obtain ⟨i, hi⟩ := he ⟨v, hv⟩
        exact ⟨i, congrArg Subtype.val hi⟩
      rwa [hrange]
    · obtain ⟨x_seq, hx_tend, hxK⟩ := hM_fib (e i).1 (hD_sub (e i).2)
      have hchoice : ∀ k : ℕ, ∃ n : ℕ, (j.1 + i + k + 1 : ℝ) ≤ |x_seq n| := fun k ↦
        (hx_tend.eventually (Filter.eventually_ge_atTop (j.1 + i + k + 1 : ℝ))).exists
      choose idx hidx using hchoice
      exact ⟨fun k ↦ x_seq (idx k), hidx, fun k ↦ hxK (idx k)⟩
  choose y hy_zd t ht_ge ht_K using hex_seq
  let K' : Set (Fin (m + 1) → ℝ) :=
    Set.range fun a : Fin (m + 1) × ℕ × ℕ ↦ insertCoord a.1 (t a.1 a.2.1 a.2.2) (y a.1 a.2.1)
  have hK'_sub : K' ⊆ K := by
    rintro _ ⟨⟨j, i, k⟩, rfl⟩
    exact ht_K j i k
  have hK'_closed : IsClosed K' := by
    have hfin_ball : ∀ R : ℝ, (K' ∩ Metric.closedBall 0 R).Finite := by
      intro R
      let N : ℕ := Nat.floor (max R 0) + 1
      let f : Fin (m + 1) × Fin N × Fin N → Fin (m + 1) → ℝ :=
        fun a ↦ insertCoord a.1 (t a.1 a.2.1.1 a.2.2.1) (y a.1 a.2.1.1)
      refine (Set.finite_range f).subset ?_
      rintro v ⟨⟨⟨j, i, k⟩, rfl⟩, hv_ball⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hv_ball
      have hjik : (j.1 + i + k + 1 : ℝ) ≤ R := by
        have h1 := ht_ge j i k
        have h2 : |t j i k| = ‖insertCoord j (t j i k) (y j i) j‖ := by
          rw [insertCoord_self, Real.norm_eq_abs]
        have h3 := norm_le_pi_norm (insertCoord j (t j i k) (y j i)) j
        linarith
      have hltN : j.1 + i + k + 1 ≤ Nat.floor (max R 0) := by
        have hnat : ((j.1 + i + k + 1 : ℕ) : ℝ) ≤ max R 0 := by
          push_cast
          exact hjik.trans (le_max_left _ _)
        exact Nat.le_floor hnat
      have hiN : i < N := by omega
      have hkN : k < N := by omega
      exact ⟨⟨j, ⟨i, hiN⟩, ⟨k, hkN⟩⟩, rfl⟩
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro v hv
    let F := K' ∩ Metric.closedBall 0 (‖v‖ + 1)
    have hF_closed : IsClosed F := (hfin_ball (‖v‖ + 1)).isClosed
    have hvF : v ∉ F := fun h ↦ hv h.1
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hF_closed.isOpen_compl v hvF
    refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun w hw hwk' ↦ ?_⟩
    rw [Metric.mem_ball] at hw
    have hw_delta : w ∈ Metric.ball v δ := lt_of_lt_of_le hw (min_le_left _ _)
    have hw_1 : dist w v < 1 := lt_of_lt_of_le hw (min_le_right _ _)
    have hw_ball : w ∈ Metric.closedBall 0 (‖v‖ + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hdist : ‖w - v‖ < 1 := by simpa [dist_eq_norm] using hw_1
      have hnorm_tri : ‖w‖ ≤ ‖v‖ + ‖w - v‖ := by
        simpa [add_sub_cancel] using norm_add_le v (w - v)
      linarith
    exact hδ_sub hw_delta ⟨hwk', hw_ball⟩
  have hK'_star : StarCondition K' := by
    rw [starCondition_iff]
    intro j
    refine ⟨Set.range (y j), hy_zd j, ?_⟩
    rintro _ ⟨i, rfl⟩
    refine ⟨t j i, tendsto_atTop_atTop.mpr fun B ↦ ?_, fun k ↦ ⟨⟨j, i, k⟩, rfl⟩⟩
    obtain ⟨N, hN⟩ := exists_nat_gt B
    refine ⟨N, fun k hk ↦ ?_⟩
    have hk_real : (N : ℝ) ≤ (j.1 + i + k + 1 : ℝ) := by
      have : N ≤ j.1 + i + k + 1 := by omega
      exact_mod_cast this
    linarith [ht_ge j i k]
  have hK'_zd : Dynamics.IsZariskiDenseSet K' := starCondition_succ_isZariskiDense hK'_star
  have hK'_fin : ∀ n : ℕ, Module.Finite ℝ (polyGrowthSubspace (m + 1) K' n) := fun n ↦
    Module.Finite.of_injective
      (Submodule.inclusion (polyGrowthSubspace_le_restrictDegree_of_starCondition hK'_star n))
      (Submodule.inclusion_injective _)
  exact ((mainTheorem2 hK'_closed).mpr ⟨hK'_zd, hK'_fin⟩ L).mono hK'_sub

end StarConditionAndApps

section ShermanAndExamples

private lemma generalMomentFunctional_fin_zero (L : MvPolynomial (Fin 0) ℝ →ₗ[ℝ] ℝ) :
    IsPolyGeneralMomentFunctional L Set.univ := by
  rw [isPolyGeneralMomentFunctional_iff_isGeneralMomentFunctional]
  let χ₀ : MvPolynomial (Fin 0) ℝ →ₐ[ℝ] ℝ := MvPolynomial.aeval Fin.elim0
  have heq : ∀ p : MvPolynomial (Fin 0) ℝ, p = MvPolynomial.C (χ₀ p) := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C r => simp [χ₀]
    | add f g hf hg =>
      rw [map_add, map_add]
      conv_lhs => rw [hf, hg]
    | mul_X f i _ => exact Fin.elim0 i
  have hchar : ∀ χ : MvPolynomial (Fin 0) ℝ →ₐ[ℝ] ℝ, χ = χ₀ := fun χ ↦ by
    apply MvPolynomial.algHom_ext
    intro i
    exact Fin.elim0 i
  let L₁ : MvPolynomial (Fin 0) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ max (L 1) 0 * χ₀ p
      map_add' := fun f g ↦ by simp only [map_add]; ring
      map_smul' := fun r f ↦ by simp only [map_smul, smul_eq_mul, RingHom.id_apply]; ring }
  let L₂ : MvPolynomial (Fin 0) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ max (-L 1) 0 * χ₀ p
      map_add' := fun f g ↦ by simp only [map_add]; ring
      map_smul' := fun r f ↦ by simp only [map_smul, smul_eq_mul, RingHom.id_apply]; ring }
  have hL_eq : L = L₁ - L₂ := by
    apply LinearMap.ext
    intro p
    have hp : p = χ₀ p • (1 : MvPolynomial (Fin 0) ℝ) := by
      conv_lhs => rw [heq p]
      rw [Algebra.smul_def, mul_one]
      rfl
    have hLp : L p = L 1 * χ₀ p := by
      conv_lhs => rw [hp, map_smul, smul_eq_mul, mul_comm]
    rw [LinearMap.sub_apply, hLp]
    change L 1 * χ₀ p = max (L 1) 0 * χ₀ p - max (-L 1) 0 * χ₀ p
    have hmax : L 1 = max (L 1) 0 - max (-L 1) 0 := by
      rcases le_total 0 (L 1) with hc0 | hc0 <;> simp [hc0]
    conv_lhs => rw [hmax]
    ring
  have ha : Algebra.adjoin ℝ (Set.range (MvPolynomial.X : Fin 0 → MvPolynomial (Fin 0) ℝ)) = ⊤ :=
    MvPolynomial.adjoin_range_X
  have : Algebra.FiniteType ℝ (MvPolynomial (Fin 0) ℝ) := finiteType_of_adjoin_range_eq_top ha
  have hpos₁ : ∀ p ∈ AlgHom.posCone (Set.univ : Set (MvPolynomial (Fin 0) ℝ →ₐ[ℝ] ℝ)), 0 ≤ L₁ p :=
    fun p hp ↦ mul_nonneg (le_max_right _ _) (hp χ₀ trivial)
  have hpos₂ : ∀ p ∈ AlgHom.posCone (Set.univ : Set (MvPolynomial (Fin 0) ℝ →ₐ[ℝ] ℝ)), 0 ≤ L₂ p :=
    fun p hp ↦ mul_nonneg (le_max_right _ _) (hp χ₀ trivial)
  obtain ⟨μ₁, hμ₁⟩ :=
    (ProbabilityTheory.exists_isCharRepresentingRadonMeasure_iff isClosed_univ L₁).mpr hpos₁
  obtain ⟨μ₂, hμ₂⟩ :=
    (ProbabilityTheory.exists_isCharRepresentingRadonMeasure_iff isClosed_univ L₂).mpr hpos₂
  exact isGeneralMomentFunctional_of_sub_isCharRepresentingRadonMeasure hL_eq isClosed_univ hμ₁ hμ₂

/-- **Sherman's Theorem (`K = ℝ^d`)**: for every `d : ℕ`, every linear functional on
`ℝ[x₁, …, x_d]` is a general moment functional supported by `Set.univ`. -/
theorem sherman_univ (d : ℕ) (L : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ) :
    IsPolyGeneralMomentFunctional L Set.univ := by
  rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd2
  · have hd_eq : d = 0 := by omega
    subst hd_eq
    exact generalMomentFunctional_fin_zero L
  · refine (polya_corollary isClosed_univ).mpr (fun hbdd ↦ ?_) L
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin 1 → ℝ)).mp hbdd
    have hmem : (fun _ : Fin 1 ↦ |R| + 1) ∈ Metric.closedBall (0 : Fin 1 → ℝ) R := hR trivial
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hle : ‖|R| + 1‖ ≤ ‖(fun _ : Fin 1 ↦ |R| + 1)‖ :=
      norm_le_pi_norm (fun _ : Fin 1 ↦ |R| + 1) 0
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hle
    linarith [le_abs_self R]
  · refine corollary_starCondition hd2 ?_ L
    rw [starCondition_iff]
    intro j
    refine ⟨Set.univ, Dynamics.isZariskiDenseSet_iff_zariskiClosure_eq_univ.mpr ?_, fun y _ ↦ ?_⟩
    · have huniv : (Set.univ : Set (Fin (d - 1) → ℝ)) = Set.univ.pi fun _ ↦ Set.univ := by
        ext; simp
      conv_lhs => rw [huniv]
      exact MvPolynomial.zariskiClosure_pi_eq_univ (k := ℝ)
        fun _ ↦ (Set.infinite_univ : (Set.univ : Set ℝ).Infinite)
    · refine ⟨fun n ↦ (n : ℝ), ?_, fun _ ↦ trivial⟩
      refine tendsto_atTop_atTop.mpr fun B ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_ge B
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [abs_of_nonneg (Nat.cast_nonneg n)]
      exact hN.trans (Nat.cast_le.mpr hn)

/-- **Sherman's Theorem (`K = [0, +∞)^d`)**: for every `d : ℕ`, every linear functional on
`ℝ[x₁, …, x_d]` is a general moment functional supported by `{x | ∀ i, 0 ≤ x i}`. -/
theorem sherman_nonneg (d : ℕ) (L : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ) :
    IsPolyGeneralMomentFunctional L {x : Fin d → ℝ | ∀ i : Fin d, 0 ≤ x i} := by
  rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd2
  · have hd_eq : d = 0 := by omega
    subst hd_eq
    have huniv : {x : Fin 0 → ℝ | ∀ i : Fin 0, 0 ≤ x i} = Set.univ := by
      ext x
      simp
    rw [huniv]
    exact generalMomentFunctional_fin_zero L
  · have hclosed : IsClosed {x : Fin 1 → ℝ | ∀ i : Fin 1, 0 ≤ x i} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    refine (polya_corollary hclosed).mpr (fun hbdd ↦ ?_) L
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin 1 → ℝ)).mp hbdd
    have hmem : (fun _ : Fin 1 ↦ |R| + 1) ∈ Metric.closedBall (0 : Fin 1 → ℝ) R :=
      hR (fun _ ↦ by positivity)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hle : ‖|R| + 1‖ ≤ ‖(fun _ : Fin 1 ↦ |R| + 1)‖ :=
      norm_le_pi_norm (fun _ : Fin 1 ↦ |R| + 1) 0
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hle
    linarith [le_abs_self R]
  · refine corollary_starCondition hd2 ?_ L
    rw [starCondition_iff]
    intro j
    refine ⟨{y : Fin (d - 1) → ℝ | ∀ l : Fin (d - 1), 0 ≤ y l}, ?_, fun y hy ↦ ?_⟩
    · rw [Dynamics.isZariskiDenseSet_iff_zariskiClosure_eq_univ]
      have hpi : {y : Fin (d - 1) → ℝ | ∀ l : Fin (d - 1), 0 ≤ y l} =
          Set.univ.pi fun _ ↦ Set.Ici (0 : ℝ) := by
        ext y
        simp [Pi.le_def]
      rw [hpi]
      exact MvPolynomial.zariskiClosure_pi_eq_univ (k := ℝ) fun _ ↦ Set.Ici_infinite (0 : ℝ)
    · refine ⟨fun n ↦ (n : ℝ), ?_, fun n i ↦ ?_⟩
      · refine tendsto_atTop_atTop.mpr fun B ↦ ?_
        obtain ⟨N, hN⟩ := exists_nat_ge B
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [abs_of_nonneg (Nat.cast_nonneg n)]
        exact hN.trans (Nat.cast_le.mpr hn)
      · have hpos : 0 < d := by omega
        let j' : Fin ((d - 1) + 1) := j.cast (Nat.sub_add_cancel hpos).symm
        let i' : Fin ((d - 1) + 1) := i.cast (Nat.sub_add_cancel hpos).symm
        obtain h_eq | ⟨l, hl⟩ := Fin.eq_self_or_eq_succAbove j' i'
        · have hij : i = j := Fin.ext (by simpa [i', j'] using congrArg Fin.val h_eq)
          subst hij
          rw [insertCoord_self]
          exact Nat.cast_nonneg n
        · have hi_eq : i = (j'.succAbove l).cast (Nat.sub_add_cancel hpos) :=
            Fin.ext (by simpa [i'] using congrArg Fin.val hl)
          rw [hi_eq, insertCoord_succAbove]
          exact hy l

/-- **Complement of a compact set (`main.tex:295`)**: for `d ≥ 1` and any compact `M ⊆ ℝ^d`,
every linear functional on `ℝ[x₁, …, x_d]` is a general moment functional supported by `Mᶜ`.
(Note: `d ≥ 1` is required since for `d = 0`, `Fin 0 → ℝ` is compact so `(Set.univ)ᶜ = ∅`.) -/
theorem compl_compact_generalMomentFunctional {d : ℕ} (hd : 1 ≤ d) {M : Set (Fin d → ℝ)}
    (hM : IsCompact M) (L : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ) :
    IsPolyGeneralMomentFunctional L Mᶜ := by
  obtain ⟨R₀, hMR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ)).mp hM.isBounded
  let R : ℝ := max R₀ 0 + 1
  have hM_sub : M ⊆ Metric.ball (0 : Fin d → ℝ) R := by
    intro x hx
    have h1 := hMR₀ hx
    rw [Metric.mem_closedBall] at h1
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt h1 (by linarith [le_max_left R₀ 0])
  rcases Nat.lt_or_ge d 2 with hd1 | hd2
  · have hd_eq : d = 1 := by omega
    subst hd_eq
    let K₁ : Set (Fin 1 → ℝ) := {x : Fin 1 → ℝ | R ≤ |x 0|}
    have hK₁_closed : IsClosed K₁ :=
      isClosed_le continuous_const (continuous_apply 0).abs
    have hK₁_sub : K₁ ⊆ Mᶜ := fun x hxK hxM ↦ by
      have hb := hM_sub hxM
      rw [Metric.mem_ball, dist_zero_right] at hb
      have hle : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0
      dsimp [K₁] at hxK
      linarith
    refine ((polya_corollary hK₁_closed).mpr (fun hbdd ↦ ?_) L).mono hK₁_sub
    obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin 1 → ℝ)).mp hbdd
    have hpt : (fun _ : Fin 1 ↦ max R (|B| + 1)) ∈ K₁ := by
      dsimp [K₁]
      rw [abs_of_nonneg (by positivity)]
      exact le_max_left _ _
    have hmem := hB hpt
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hle : max R (|B| + 1) ≤ ‖(fun _ : Fin 1 ↦ max R (|B| + 1))‖ := by
      have h1 := norm_le_pi_norm (fun _ : Fin 1 ↦ max R (|B| + 1)) 0
      simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ max R (|B| + 1))] at h1
      exact h1
    linarith [le_max_right R (|B| + 1), le_abs_self B]
  · refine corollary_starCondition hd2 ?_ L
    rw [starCondition_iff]
    intro j
    refine ⟨Set.univ, Dynamics.isZariskiDenseSet_iff_zariskiClosure_eq_univ.mpr ?_, fun y _ ↦ ?_⟩
    · have huniv : (Set.univ : Set (Fin (d - 1) → ℝ)) = Set.univ.pi fun _ ↦ Set.univ := by
        ext; simp
      conv_lhs => rw [huniv]
      exact MvPolynomial.zariskiClosure_pi_eq_univ (k := ℝ)
        fun _ ↦ (Set.infinite_univ : (Set.univ : Set ℝ).Infinite)
    · refine ⟨fun n ↦ R + n, ?_, fun n hxM ↦ ?_⟩
      · refine tendsto_atTop_atTop.mpr fun B ↦ ?_
        obtain ⟨N, hN⟩ := exists_nat_ge (B - R)
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [abs_of_nonneg (by positivity)]
        linarith [(Nat.cast_le (α := ℝ)).mpr hn]
      · have hb := hM_sub hxM
        rw [Metric.mem_ball, dist_zero_right] at hb
        have hle := norm_le_pi_norm (insertCoord j (R + n) y) j
        rw [insertCoord_self, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hle
        linarith [Nat.cast_nonneg (α := ℝ) n]

/-- **Section 3 Example (2D affine cone)**: if `v₁, v₂ ∈ ℝ²` are linearly independent and
`K ⊆ ℝ²` contains the affine cone `{x₀ + t₁ v₁ + t₂ v₂ | t₁, t₂ ≥ 0}`, then every linear
functional on `ℝ[x₁, x₂]` is a general moment functional supported by `K`. -/
theorem example_affine_cone_two {x₀ v₁ v₂ : Fin 2 → ℝ}
    (hlin : LinearIndependent ℝ ![v₁, v₂])
    {K : Set (Fin 2 → ℝ)}
    (hcone : {x : Fin 2 → ℝ | ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ x = x₀ + t₁ • v₁ + t₂ • v₂} ⊆ K)
    (L : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) :
    IsPolyGeneralMomentFunctional L K := by
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun t ↦ t 0 • v₁ + t 1 • v₂
      map_add' := fun a b ↦ by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun r a ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add,
        smul_smul] }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    have hsum : ∑ i : Fin 2, t i • ![v₁, v₂] i = 0 := by
      rw [Fin.sum_univ_two]
      exact ht
    have ht0 := Fintype.linearIndependent_iff.mp hlin t hsum
    ext i
    exact ht0 i
  have hT_surj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hT_inj
  let Te : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := LinearEquiv.ofBijective T ⟨hT_inj, hT_surj⟩
  let A : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ) :=
    Te.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addLeft x₀)
  have hA_apply : ∀ t : Fin 2 → ℝ, A t = x₀ + (t 0 • v₁ + t 1 • v₂) := fun _ ↦ rfl
  let w₀ : Fin 2 → ℝ := Te.symm ![1, 0]
  let w₁ : Fin 2 → ℝ := Te.symm ![0, 1]
  have hTe_w₀ : T w₀ = ![1, 0] := Te.apply_symm_apply ![1, 0]
  have hTe_w₁ : T w₁ = ![0, 1] := Te.apply_symm_apply ![0, 1]
  have h_w₀_rel : ∀ i : Fin 2, w₀ 0 * v₁ i + w₀ 1 * v₂ i = ![1, 0] i := fun i ↦ by
    have h := congrFun hTe_w₀ i
    simpa [T] using h
  have h_w₁_rel : ∀ i : Fin 2, w₁ 0 * v₁ i + w₁ 1 * v₂ i = ![0, 1] i := fun i ↦ by
    have h := congrFun hTe_w₁ i
    simpa [T] using h
  let Φ_to : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.aeval fun i : Fin 2 ↦
      MvPolynomial.C (x₀ i) + MvPolynomial.C (v₁ i) * MvPolynomial.X 0 +
        MvPolynomial.C (v₂ i) * MvPolynomial.X 1
  let Φ_inv : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.aeval fun j : Fin 2 ↦
      MvPolynomial.C (w₀ j) * (MvPolynomial.X 0 - MvPolynomial.C (x₀ 0)) +
        MvPolynomial.C (w₁ j) * (MvPolynomial.X 1 - MvPolynomial.C (x₀ 1))
  have hΦ_left : ∀ p : MvPolynomial (Fin 2) ℝ, Φ_inv (Φ_to p) = p := by
    intro p
    have hcomp : Φ_inv.comp Φ_to = AlgHom.id ℝ (MvPolynomial (Fin 2) ℝ) := by
      apply MvPolynomial.algHom_ext
      intro i
      let Y0 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 - MvPolynomial.C (x₀ 0)
      let Y1 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1 - MvPolynomial.C (x₀ 1)
      fin_cases i
      · change Φ_inv (Φ_to (MvPolynomial.X 0)) = MvPolynomial.X 0
        have h0 : w₀ 0 * v₁ 0 + w₀ 1 * v₂ 0 = 1 := by simpa using h_w₀_rel 0
        have h1 : w₁ 0 * v₁ 0 + w₁ 1 * v₂ 0 = 0 := by simpa using h_w₁_rel 0
        simp only [Φ_to, MvPolynomial.aeval_X, map_add, map_mul, Φ_inv, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq]
        calc MvPolynomial.C (x₀ 0) +
              MvPolynomial.C (v₁ 0) * (MvPolynomial.C (w₀ 0) * Y0 + MvPolynomial.C (w₁ 0) * Y1) +
              MvPolynomial.C (v₂ 0) * (MvPolynomial.C (w₀ 1) * Y0 + MvPolynomial.C (w₁ 1) * Y1)
            = MvPolynomial.C (x₀ 0) +
                MvPolynomial.C (w₀ 0 * v₁ 0 + w₀ 1 * v₂ 0) * Y0 +
                MvPolynomial.C (w₁ 0 * v₁ 0 + w₁ 1 * v₂ 0) * Y1 := by
                  simp only [map_add, map_mul]; ring
          _ = MvPolynomial.C (x₀ 0) + MvPolynomial.C 1 * Y0 + MvPolynomial.C 0 * Y1 := by
                rw [h0, h1]
          _ = MvPolynomial.X 0 := by simp [Y0]
      · change Φ_inv (Φ_to (MvPolynomial.X 1)) = MvPolynomial.X 1
        have h0 : w₀ 0 * v₁ 1 + w₀ 1 * v₂ 1 = 0 := by simpa using h_w₀_rel 1
        have h1 : w₁ 0 * v₁ 1 + w₁ 1 * v₂ 1 = 1 := by simpa using h_w₁_rel 1
        simp only [Φ_to, MvPolynomial.aeval_X, map_add, map_mul, Φ_inv, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq]
        calc MvPolynomial.C (x₀ 1) +
              MvPolynomial.C (v₁ 1) * (MvPolynomial.C (w₀ 0) * Y0 + MvPolynomial.C (w₁ 0) * Y1) +
              MvPolynomial.C (v₂ 1) * (MvPolynomial.C (w₀ 1) * Y0 + MvPolynomial.C (w₁ 1) * Y1)
            = MvPolynomial.C (x₀ 1) +
                MvPolynomial.C (w₀ 0 * v₁ 1 + w₀ 1 * v₂ 1) * Y0 +
                MvPolynomial.C (w₁ 0 * v₁ 1 + w₁ 1 * v₂ 1) * Y1 := by
                  simp only [map_add, map_mul]; ring
          _ = MvPolynomial.C (x₀ 1) + MvPolynomial.C 0 * Y0 + MvPolynomial.C 1 * Y1 := by
                rw [h0, h1]
          _ = MvPolynomial.X 1 := by simp [Y1]
    exact AlgHom.congr_fun hcomp p
  have heval_Φ : ∀ (t : Fin 2 → ℝ) (p : MvPolynomial (Fin 2) ℝ),
      MvPolynomial.eval t (Φ_to p) = MvPolynomial.eval (A t) p := fun t p ↦ by
    induction p using MvPolynomial.induction_on with
    | C r => simp [Φ_to]
    | add f g hf hg => simp [map_add, hf, hg]
    | mul_X f i hf =>
      rw [map_mul, MvPolynomial.eval_mul, hf, map_mul, MvPolynomial.eval_X]
      congr 1
      simp only [Φ_to, MvPolynomial.aeval_X, MvPolynomial.eval_add, MvPolynomial.eval_C,
        MvPolynomial.eval_mul, MvPolynomial.eval_X, hA_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
  let L' : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ := L.comp Φ_inv.toLinearMap
  obtain ⟨μ₁, μ₂, hrep⟩ :=
    (isPolyGeneralMomentFunctional_iff L' {t : Fin 2 → ℝ | ∀ i : Fin 2, 0 ≤ t i}).mp
      (sherman_nonneg 2 L')
  rw [isPolySignedRepresentingMeasure_iff] at hrep
  rcases hrep with ⟨r1, i1, f1, s1, r2, i2, f2, s2, hint⟩
  have : μ₁.Regular := r1
  have : μ₂.Regular := r2
  have hsub_A : A '' {t : Fin 2 → ℝ | ∀ i : Fin 2, 0 ≤ t i} ⊆ K := by
    rintro _ ⟨t, ht, rfl⟩
    refine hcone ⟨t 0, t 1, ht 0, ht 1, ?_⟩
    rw [hA_apply, add_assoc]
  have hsupp₁ : (μ₁.map A).support ⊆ K := by
    rw [support_map_homeomorph A μ₁]
    exact (Set.image_mono s1).trans hsub_A
  have hsupp₂ : (μ₂.map A).support ⊆ K := by
    rw [support_map_homeomorph A μ₂]
    exact (Set.image_mono s2).trans hsub_A
  have hme_A : MeasurableEmbedding A := A.toMeasurableEquiv.measurableEmbedding
  rw [isPolyGeneralMomentFunctional_iff]
  refine ⟨μ₁.map A, μ₂.map A, ?_⟩
  rw [isPolySignedRepresentingMeasure_iff]
  refine ⟨Measure.Regular.map A, Measure.InnerRegular.map_of_continuous A.continuous,
    Measure.isFiniteMeasure_map μ₁ A, hsupp₁, Measure.Regular.map A,
    Measure.InnerRegular.map_of_continuous A.continuous, Measure.isFiniteMeasure_map μ₂ A, hsupp₂,
    fun p ↦ ?_⟩
  have hcomp : (fun x : Fin 2 → ℝ ↦ MvPolynomial.eval x p) ∘ A =
      fun t : Fin 2 → ℝ ↦ MvPolynomial.eval t (Φ_to p) := funext fun t ↦ (heval_Φ t p).symm
  have hint1 : Integrable (fun x : Fin 2 → ℝ ↦ MvPolynomial.eval x p) (μ₁.map A) := by
    rw [hme_A.integrable_map_iff, hcomp]; exact (hint (Φ_to p)).1
  have hint2 : Integrable (fun x : Fin 2 → ℝ ↦ MvPolynomial.eval x p) (μ₂.map A) := by
    rw [hme_A.integrable_map_iff, hcomp]; exact (hint (Φ_to p)).2.1
  refine ⟨hint1, hint2, ?_⟩
  rw [integral_map A.continuous.aemeasurable p.continuous_eval.aestronglyMeasurable,
    integral_map A.continuous.aemeasurable p.continuous_eval.aestronglyMeasurable]
  have hfn : (fun t : Fin 2 → ℝ ↦ MvPolynomial.eval (A t) p) =
      fun t ↦ MvPolynomial.eval t (Φ_to p) := hcomp
  rw [hfn, ← (hint (Φ_to p)).2.2]
  simp [L', hΦ_left]

/-- **Section 3 Example (2D infinite grid)**: if `(x_k)` and `(y_n)` are unbounded real
sequences, then every linear functional on `ℝ[x₁, x₂]` is a general moment functional supported
by the grid `{(x_k, y_n) : k, n ∈ ℕ}`. -/
theorem example_infinite_grid_two {x y : ℕ → ℝ}
    (hx : ¬ Bornology.IsBounded (Set.range x))
    (hy : ¬ Bornology.IsBounded (Set.range y))
    (L : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) :
    IsPolyGeneralMomentFunctional L {z : Fin 2 → ℝ | ∃ k n : ℕ, z = ![x k, y n]} := by
  refine corollary_starCondition le_rfl ?_ L
  rw [starCondition_iff]
  have hex_unbdd : ∀ (u : ℕ → ℝ) (hu : ¬ Bornology.IsBounded (Set.range u)),
      ∃ s : ℕ → ℕ, Tendsto (fun m ↦ |u (s m)|) atTop atTop := fun u hu ↦ by
    have hchoice : ∀ m : ℕ, ∃ k : ℕ, (m : ℝ) ≤ |u k| := fun m ↦ by
      by_contra hno
      push Not at hno
      apply hu
      rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
      refine ⟨m, ?_⟩
      rintro _ ⟨k, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact (hno k).le
    choose s hs using hchoice
    refine ⟨s, tendsto_atTop_atTop.mpr fun B ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_ge B
    refine ⟨N, fun m hm ↦ hN.trans ((Nat.cast_le.mpr hm).trans (hs m))⟩
  intro j
  fin_cases j
  · refine ⟨{w : Fin 1 → ℝ | ∃ n : ℕ, w 0 = y n}, ?_, ?_⟩
    · refine isZariskiDenseSet_fin_one_of_infinite ?_
      have hy_inf : (Set.range y).Infinite := fun hfin ↦ hy hfin.isBounded
      have himg : ((fun t : ℝ ↦ (fun _ : Fin 1 ↦ t)) '' Set.range y).Infinite :=
        hy_inf.image fun a _ b _ h ↦ congrFun h 0
      exact himg.mono (by rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, rfl⟩)
    · rintro w ⟨n, hn⟩
      obtain ⟨s, hs⟩ := hex_unbdd x hx
      refine ⟨fun m ↦ x (s m), hs, fun m ↦ ⟨s m, n, ?_⟩⟩
      ext i
      fin_cases i
      · simp [insertCoord_self]
      · have h1 := insertCoord_succAbove (d := 2) (0 : Fin 2) (x (s m)) w 0
        simpa [hn] using h1
  · refine ⟨{w : Fin 1 → ℝ | ∃ k : ℕ, w 0 = x k}, ?_, ?_⟩
    · refine isZariskiDenseSet_fin_one_of_infinite ?_
      have hx_inf : (Set.range x).Infinite := fun hfin ↦ hx hfin.isBounded
      have himg : ((fun t : ℝ ↦ (fun _ : Fin 1 ↦ t)) '' Set.range x).Infinite :=
        hx_inf.image fun a _ b _ h ↦ congrFun h 0
      exact himg.mono (by rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩)
    · rintro w ⟨k, hk⟩
      obtain ⟨s, hs⟩ := hex_unbdd y hy
      refine ⟨fun m ↦ y (s m), hs, fun m ↦ ⟨k, s m, ?_⟩⟩
      ext i
      fin_cases i
      · have h1 := insertCoord_succAbove (d := 2) (1 : Fin 2) (y (s m)) w 0
        simpa [hk] using h1
      · simp [insertCoord_self]

end ShermanAndExamples

section BoundedPolynomial

/-- **Corollary (`\label{boundedpol}`)**: if there exists a non-constant polynomial `p` that is
bounded on `K ⊆ ℝ^d`, then there exists a linear functional on `ℝ[x₁, …, x_d]` which is not a
general moment functional supported by `K`. -/
theorem corollary_bounded_nonconst_poly {d : ℕ} {K : Set (Fin d → ℝ)}
    {p : MvPolynomial (Fin d) ℝ} (hnc : ∀ c : ℝ, p ≠ MvPolynomial.C c)
    (hbdd : ∃ C : ℝ, ∀ x ∈ K, |MvPolynomial.eval x p| ≤ C) :
    ∃ L : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ, ¬ IsPolyGeneralMomentFunctional L K := by
  rcases hbdd with ⟨C, hC⟩
  have hcl : ∀ x ∈ closure K, |MvPolynomial.eval x p| ≤ C := by
    have hclosed : IsClosed {x : Fin d → ℝ | |MvPolynomial.eval x p| ≤ C} :=
      isClosed_le p.continuous_eval.abs continuous_const
    exact closure_minimal (fun x hx ↦ hC x hx) hclosed
  have hdeg_pos : 0 < p.totalDegree := by
    by_contra h0
    have hz : p.totalDegree = 0 := Nat.eq_zero_of_not_pos h0
    exact hnc (p.coeff 0) (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hz)
  have hex_j : ∃ j : Fin d, 0 < p.degreeOf j := by
    by_contra hno
    push Not at hno
    have hz : p.degrees = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro j hj
      have hc := hno j
      rw [MvPolynomial.degreeOf_def] at hc
      have hpos := Multiset.count_pos.mpr hj
      omega
    have htot0 : p.totalDegree = 0 :=
      Nat.eq_zero_of_le_zero (p.totalDegree_le_degrees_card.trans (by simp [hz]))
    omega
  obtain ⟨j, hj⟩ := hex_j
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt j.pos)
  let q := MvPolynomial.finSuccEquiv' ℝ j p
  have hq_pos : 0 < q.natDegree := by
    by_contra h0
    have hq0 : q.natDegree = 0 := Nat.eq_zero_of_not_pos h0
    have hqc : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq0
    have hp_ren : p = MvPolynomial.rename j.succAbove (q.coeff 0) := by
      have h1 := congrArg (MvPolynomial.finSuccEquiv' ℝ j).symm hqc
      rwa [AlgEquiv.symm_apply_apply, MvPolynomial.finSuccEquiv'_symm_C] at h1
    have hdeg0 : p.degreeOf j = 0 := by
      rw [hp_ren, MvPolynomial.degreeOf_def, Multiset.count_eq_zero]
      intro hj'
      have hmem := MvPolynomial.degrees_rename j.succAbove (q.coeff 0) hj'
      rcases Multiset.mem_map.mp hmem with ⟨l, _, hl⟩
      exact Fin.succAbove_ne j l hl
    omega
  have hq_ne : q ≠ 0 := fun h ↦ by simp [h] at hq_pos
  have hpow_mem : ∀ k : ℕ, p ^ k ∈ polyGrowthSubspace (m + 1) (closure K) 0 := fun k ↦ by
    rw [mem_polyGrowthSubspace_iff]
    refine ⟨(max C 1) ^ k, pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) k, fun x hx ↦ ?_⟩
    simp only [pow_zero, mul_one, map_pow, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hcl x hx).trans (le_max_left _ _)) k
  let f : ℕ → polyGrowthSubspace (m + 1) (closure K) 0 := fun k ↦ ⟨p ^ k, hpow_mem k⟩
  have hlin : LinearIndependent ℝ f := by
    rw [linearIndependent_iff']
    intro s c hc
    by_contra hne
    push Not at hne
    obtain ⟨k₀, hk₀⟩ := hne
    let t := s.filter fun k ↦ c k ≠ 0
    have ht_ne : t.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨hk₀.1, hk₀.2⟩⟩
    let k_max := t.max' ht_ne
    have hk_max_mem : k_max ∈ t := Finset.max'_mem t ht_ne
    have hc_max : c k_max ≠ 0 := (Finset.mem_filter.mp hk_max_mem).2
    have hCmax : (MvPolynomial.C (c k_max) : MvPolynomial (Fin m) ℝ) ≠ 0 :=
      fun h ↦ hc_max (MvPolynomial.C_injective (Fin m) ℝ (by simpa using h))
    have hsum0 : (∑ k ∈ t, c k • p ^ k) = 0 := by
      have h1 := congrArg Subtype.val hc
      simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, f] at h1
      rw [← Finset.sum_filter_ne_zero (s := s) (f := fun k ↦ c k • p ^ k)] at h1
      have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hj
      have hfilt : s.filter (fun k ↦ c k • p ^ k ≠ 0) = t := by
        ext k
        simp only [t, Finset.mem_filter, and_congr_right_iff]
        intro _
        exact ⟨fun hk0 h0 ↦ hk0 (by simp [h0]), fun h0 hk0 ↦
          h0 ((smul_eq_zero.mp hk0).resolve_right (pow_ne_zero k hp0))⟩
      rwa [hfilt] at h1
    have hq_sum0 : (∑ k ∈ t, Polynomial.C (MvPolynomial.C (c k)) * q ^ k) = 0 := by
      have h1 := congrArg (MvPolynomial.finSuccEquiv' ℝ j) hsum0
      rw [map_sum, map_zero] at h1
      simpa [q, Algebra.smul_def, MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using h1
    have hlead : Polynomial.C (MvPolynomial.C (c k_max)) * q ^ k_max +
        ∑ k ∈ t.erase k_max, Polynomial.C (MvPolynomial.C (c k)) * q ^ k = 0 := by
      rw [Finset.add_sum_erase t (fun k ↦ Polynomial.C (MvPolynomial.C (c k)) * q ^ k) hk_max_mem]
      exact hq_sum0
    have hterm_ne : ∀ r : ℝ, r ≠ 0 →
        Polynomial.C (MvPolynomial.C r) * q ^ k_max ≠ 0 := fun r hr ↦ by
      have hCr : (MvPolynomial.C r : MvPolynomial (Fin m) ℝ) ≠ 0 :=
        fun h ↦ hr (MvPolynomial.C_injective (Fin m) ℝ (by simpa using h))
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr hCr) (pow_ne_zero _ hq_ne)
    have hdeg_lt : ∀ k ∈ t.erase k_max,
        (Polynomial.C (MvPolynomial.C (c k)) * q ^ k).degree <
          (Polynomial.C (MvPolynomial.C (c k_max)) * q ^ k_max).degree := by
      intro k hk
      have hne_k : k ≠ k_max := (Finset.mem_erase.mp hk).1
      have hle_k : k ≤ k_max := Finset.le_max' t k (Finset.mem_erase.mp hk).2
      have hlt_k : k < k_max := lt_of_le_of_ne hle_k hne_k
      have hck : c k ≠ 0 := (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2
      have hCk : (MvPolynomial.C (c k) : MvPolynomial (Fin m) ℝ) ≠ 0 :=
        fun h ↦ hck (MvPolynomial.C_injective (Fin m) ℝ (by simpa using h))
      have hne1 : Polynomial.C (MvPolynomial.C (c k)) * q ^ k ≠ 0 :=
        mul_ne_zero (Polynomial.C_ne_zero.mpr hCk) (pow_ne_zero _ hq_ne)
      have hne2 : Polynomial.C (MvPolynomial.C (c k_max)) * q ^ k_max ≠ 0 :=
        hterm_ne (c k_max) hc_max
      rw [Polynomial.degree_eq_natDegree hne1, Polynomial.degree_eq_natDegree hne2,
        Nat.cast_lt]
      rw [Polynomial.natDegree_C_mul hCk, Polynomial.natDegree_C_mul hCmax,
        Polynomial.natDegree_pow, Polynomial.natDegree_pow]
      nlinarith
    have hsum_deg : (∑ k ∈ t.erase k_max, Polynomial.C (MvPolynomial.C (c k)) * q ^ k).degree <
        (Polynomial.C (MvPolynomial.C (c k_max)) * q ^ k_max).degree := by
      have hne2 : Polynomial.C (MvPolynomial.C (c k_max)) * q ^ k_max ≠ 0 :=
        hterm_ne (c k_max) hc_max
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hne2))]
      exact hdeg_lt
    have hdeg_tot : (Polynomial.C (MvPolynomial.C (c k_max)) * q ^ k_max +
        ∑ k ∈ t.erase k_max, Polynomial.C (MvPolynomial.C (c k)) * q ^ k).degree =
        (Polynomial.C (MvPolynomial.C (c k_max)) * q ^ k_max).degree :=
      Polynomial.degree_add_eq_left_of_degree_lt hsum_deg
    rw [hlead, Polynomial.degree_zero] at hdeg_tot
    exact Polynomial.degree_ne_bot.mpr (hterm_ne (c k_max) hc_max) hdeg_tot.symm
  have hnotfin : ¬ Module.Finite ℝ (polyGrowthSubspace (m + 1) (closure K) 0) := by
    intro hfin
    set N := Module.finrank ℝ (polyGrowthSubspace (m + 1) (closure K) 0)
    have hlinN : LinearIndependent ℝ (f ∘ Fin.val : Fin (N + 1) →
        polyGrowthSubspace (m + 1) (closure K) 0) := hlin.comp Fin.val Fin.val_injective
    have hcard := hlinN.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    omega
  have hnotall : ¬ ∀ L : MvPolynomial (m + 1 |> Fin) ℝ →ₗ[ℝ] ℝ,
      IsPolyGeneralMomentFunctional L (closure K) := by
    rw [mainTheorem2 isClosed_closure]
    exact fun ⟨_, hfin⟩ ↦ hnotfin (hfin 0)
  push Not at hnotall
  obtain ⟨L, hL⟩ := hnotall
  exact ⟨L, fun hLK ↦ hL (hLK.mono subset_closure)⟩

/-- **Strip obstruction (`main.tex:306`)**: if `K ⊆ [a, b] × ℝ` in `ℝ²`, there exists a linear
functional on `ℝ[x₁, x₂]` that is not a general moment functional supported by `K`. -/
theorem strip_not_all_generalMomentFunctional {a b : ℝ} {K : Set (Fin 2 → ℝ)}
    (hstrip : K ⊆ {x : Fin 2 → ℝ | x 0 ∈ Set.Icc a b}) :
    ∃ L : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ, ¬ IsPolyGeneralMomentFunctional L K := by
  refine corollary_bounded_nonconst_poly (p := MvPolynomial.X (0 : Fin 2)) ?_ ?_
  · intro c h
    have h1 := congrArg MvPolynomial.totalDegree h
    simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C] at h1
  · refine ⟨max |a| |b|, fun x hx ↦ ?_⟩
    obtain ⟨hxa, hxb⟩ := hstrip hx
    rw [MvPolynomial.eval_X, abs_le]
    refine ⟨?_, ?_⟩
    · linarith [neg_le_neg (le_trans (neg_le_abs a) (le_max_left |a| |b|)),
        le_max_left |a| |b|, neg_abs_le a]
    · exact hxb.trans ((le_abs_self b).trans (le_max_right |a| |b|))

end BoundedPolynomial

end Papers.arxiv_2405_08899
