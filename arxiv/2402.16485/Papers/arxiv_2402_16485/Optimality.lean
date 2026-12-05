module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ana-Maria Acu, Heiner Gonska,
"Overiteration of d-variate tensor product Bernstein operators: a quantitative result",
arXiv:2402.16485 (v1), https://arxiv.org/abs/2402.16485. Original paper copyright (c) 2024
Ana-Maria Acu, Heiner Gonska, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2402_16485.ContractionLimit
public import Papers.arxiv_2402_16485.MultivariateZhuk

/-!
# Multiaffine Functions and Optimality of Partial Second-Order Moduli

Formalization of Section 5 ("Optimality") of Ana-Maria Acu and Heiner Gonska,
*Overiteration of $d$-variate tensor product Bernstein operators: a quantitative result*
(`arXiv:2402.16485v1`), characterizing multiaffine ($d$-linear) continuous functions on $[0, 1]^d$
and the exact vanishing locus of the sum of $d$ partial second-order moduli appearing in the
pointwise overiteration bound:

1. **Multiaffine ($d$-linear) functions (`IsMultiaffine`)**: coordinate-slice definition,
   characterization via coordinatewise fixed points of `parametricLift δ (bernsteinCLM 1)` and
   global fixed points of `mvLimitOp d`, idempotence `IsMultiaffine (mvLimitOp d f)`, equivalence
   with multivariate polynomials of coordinatewise degree at most `1`, and reproduction under all
   iterated tensor-product Bernstein operators `mvBernsteinIterOp l n`.
2. **Univariate and coordinatewise $\omega_2$ rigidity**: elementary compactness proof that
   `g.secondModulusOfContinuity h = 0` ($h > 0$) holds if and only if `bernsteinCLM 1 g = g`
   (equivalently, `g` is affine on `[0, 1]`), and lifting to partial moduli
   `mvSecondModulus f (Pi.single δ h) = 0 ↔ parametricLift δ (bernsteinCLM 1) f = f`.
3. **Vanishing and rigidity of the sum of $d$ partial $\omega_2$-terms**: vanishing for multiaffine
   functions, equivalence of sum vanishing with termwise vanishing, vanishing at hypercube vertices
   `cubeVertices d` and when `∀ δ, l δ = 1` with `∀ δ, 1 ≤ n δ`, complete coordinatewise
   characterization on `[0, 1]^d`, and interior rigidity `sum = 0 ↔ IsMultiaffine f` when
   `∀ δ, 2 ≤ l δ` and `x ∈ (0, 1)^d` (for general multi-iterates `n : Fin d → ℕ` and equal iterates
   `n : ℕ`).
4. **Non-vacuity and sharpness witnesses**: explicit `d = 3` non-multiaffine interior strict
   positivity witness and `d = 2` counterexamples showing sharpness of the interior-point and
   `∀ δ, 2 ≤ l δ` hypotheses.

## Main declarations

- Multiaffine functions: `ContinuousMap.IsMultiaffine`, `ContinuousMap.isMultiaffine_def`,
  `ContinuousMap.isMultiaffine_iff_forall_parametricLift_one`,
  `ContinuousMap.isMultiaffine_iff_mvLimitOp_eq`, `ContinuousMap.isMultiaffine_mvLimitOp`,
  `ContinuousMap.isMultiaffine_iff_exists_mvPolynomial_degreeOf_le_one`,
  `ContinuousMap.mvBernsteinIterOp_eq_self_of_isMultiaffine`.
- Univariate & partial $\omega_2$ rigidity:
  `ContinuousMap.secondModulusOfContinuity_eq_zero_iff_eq_bernsteinCLM_one`,
  `ContinuousMap.secondModulusOfContinuity_eq_zero_iff_exists_affine`,
  `ContinuousMap.mvSecondModulus_single_eq_zero_iff`.
- Sum of $d$ partial $\omega_2$-terms:
  `ContinuousMap.sum_mvSecondModulus_bernstein_eq_zero_of_isMultiaffine`,
  `ContinuousMap.sum_mvSecondModulus_bernstein_eq_zero_iff_forall`,
  `ContinuousMap.sum_mvSecondModulus_bernstein_eq_zero_of_mem_cubeVertices`,
  `ContinuousMap.sum_mvSecondModulus_bernstein_eq_zero_of_forall_eq_one`,
  `ContinuousMap.sum_mvSecondModulus_bernstein_eq_zero_iff`,
  `ContinuousMap.sum_mvSecondModulus_bernstein_eq_zero_iff_isMultiaffine`,
  `ContinuousMap.sum_mvSecondModulus_bernstein_const_eq_zero_iff_isMultiaffine`.
- Non-vacuity & hypothesis-sharpness witnesses:
  `ContinuousMap.exists_nonMultiaffine_interior_pos_sum`,
  `ContinuousMap.exists_nonMultiaffine_boundary_nonVertex_sum_eq_zero`,
  `ContinuousMap.exists_nonMultiaffine_mixed_degree_sum_eq_zero`.

## Source correspondence

From `Acu_Gonska.tex` (`arXiv:2402.16485v1`), Section 5
(lines 290–306):
- Multiaffine ($d$-linear) functions and vanishing of the sum of $d$ partial $\omega_2$-terms
  (line 296): `IsMultiaffine`, `isMultiaffine_iff_exists_mvPolynomial_degreeOf_le_one`,
  `sum_mvSecondModulus_bernstein_eq_zero_of_isMultiaffine`.
- Equivalence of vanishing of the sum with vanishing of all $d$ summands (line 297):
  `sum_mvSecondModulus_bernstein_eq_zero_iff_forall`.
- Degenerate vanishing cases (i) hypercube corners (line 299) and (ii) unit degrees $l_\delta = 1$
  (line 301): `sum_mvSecondModulus_bernstein_eq_zero_of_mem_cubeVertices`,
  `sum_mvSecondModulus_bernstein_eq_zero_of_forall_eq_one`.
- Interior multiaffine rigidity for $l_\delta \ge 2$ (line 303) and general coordinatewise
  characterization: `sum_mvSecondModulus_bernstein_eq_zero_iff`,
  `sum_mvSecondModulus_bernstein_eq_zero_iff_isMultiaffine`,
  `sum_mvSecondModulus_bernstein_const_eq_zero_iff_isMultiaffine`.
-/

@[expose] public section

open Filter Set
open scoped Topology unitInterval Polynomial

namespace Papers.arxiv_2402_16485

open ContinuousMap

/-! ### Multiaffine ($d$-linear) functions on $[0, 1]^d$ -/

section Multiaffine

/-- A continuous function `f : C(Fin d → unitInterval, ℝ)` is multiaffine ($d$-linear) if every
one-dimensional coordinate slice `t ↦ coordSlice f δ x t` is affine on `[0, 1]`. -/
def IsMultiaffine {d : ℕ} (f : C(Fin d → unitInterval, ℝ)) : Prop :=
  ∀ (δ : Fin d) (x : Fin d → unitInterval),
    ∃ a b : ℝ, ∀ t : unitInterval, coordSlice f δ x t = a * (t : ℝ) + b

/-- Definitional characterization of `ContinuousMap.IsMultiaffine`. -/
lemma isMultiaffine_def {d : ℕ} (f : C(Fin d → unitInterval, ℝ)) :
    IsMultiaffine f ↔
      ∀ (δ : Fin d) (x : Fin d → unitInterval),
        ∃ a b : ℝ, ∀ t : unitInterval, coordSlice f δ x t = a * (t : ℝ) + b := Iff.rfl

private lemma coordSlice_update_same {d : ℕ} (f : C(Fin d → unitInterval, ℝ)) (δ : Fin d)
    (x : Fin d → unitInterval) (t : unitInterval) :
    coordSlice f δ (Function.update x δ t) = coordSlice f δ x := by
  ext s; simp

private lemma foldr_comp_eq_of_forall_fix {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] (L : List (E →L[ℝ] E)) (f : E) (hL : ∀ A ∈ L, A f = f) :
    (L.foldr ContinuousLinearMap.comp (ContinuousLinearMap.id ℝ E)) f = f := by
  induction L with
  | nil => rfl
  | cons A rest ih =>
    simp only [List.foldr_cons, ContinuousLinearMap.comp_apply]
    rw [ih (fun B hB ↦ hL B (List.mem_cons_of_mem A hB)), hL A List.mem_cons_self]

/-- `f` is multiaffine if and only if it is fixed by the parametric lift of `bernsteinCLM 1` along
every coordinate `δ : Fin d`. -/
theorem isMultiaffine_iff_forall_parametricLift_one {d : ℕ}
    (f : C(Fin d → unitInterval, ℝ)) :
    IsMultiaffine f ↔ ∀ δ : Fin d, parametricLift δ (bernsteinCLM 1) f = f := by
  rw [isMultiaffine_def]
  constructor
  · intro hf δ
    ext x
    obtain ⟨a, b, hab⟩ := hf δ x
    rw [parametricLift_apply, bernsteinCLM_one_apply, hab 0, hab 1]
    have hx : f x = a * (x δ : ℝ) + b := by
      simpa [coordSlice_apply] using hab (x δ)
    rw [hx]; simp; ring
  · intro h δ x
    refine ⟨coordSlice f δ x 1 - coordSlice f δ x 0, coordSlice f δ x 0, fun t ↦ ?_⟩
    have hy := DFunLike.congr_fun (h δ) (Function.update x δ t)
    rw [parametricLift_apply, coordSlice_update_same, Function.update_self,
      bernsteinCLM_one_apply] at hy
    rw [coordSlice_apply, ← hy]; ring

private lemma parametricLift_bernsteinCLM_one_mvLimitOp {d : ℕ} (δ : Fin d)
    (g : C(Fin d → unitInterval, ℝ)) :
    parametricLift δ (bernsteinCLM 1) (mvLimitOp d g) = mvLimitOp d g := by
  have hsplit := mvParametricComp_update_split
    (fun _ : Fin d ↦ ContinuousLinearMap.id ℝ C(unitInterval, ℝ)) δ (bernsteinCLM 1)
  rw [Function.update_eq_self, mvParametricComp_id, ContinuousLinearMap.id_comp] at hsplit
  rw [mvLimitOp_def, mvBernsteinOp_def, ← hsplit]
  change ((mvParametricComp (Function.update
      (fun _ : Fin d ↦ ContinuousLinearMap.id ℝ C(unitInterval, ℝ)) δ (bernsteinCLM 1))).comp
    (mvParametricComp (fun _ : Fin d ↦ bernsteinCLM 1))) g = _
  rw [mvParametricComp_comp]
  congr 1; congr 1; funext j
  by_cases hj : j = δ
  · subst hj
    rw [Function.update_self]
    ext u t
    have h2 := bernsteinCLM_one_iterate (k := 2) (by norm_num)
    exact DFunLike.congr_fun (congrFun h2 u) t
  · rw [Function.update_of_ne hj, ContinuousLinearMap.id_comp]

/-- The limiting tensor-product operator `mvLimitOp d` always produces a multiaffine function. -/
@[simp]
theorem isMultiaffine_mvLimitOp (d : ℕ) (f : C(Fin d → unitInterval, ℝ)) :
    IsMultiaffine (mvLimitOp d f) :=
  (isMultiaffine_iff_forall_parametricLift_one _).mpr fun δ ↦
    parametricLift_bernsteinCLM_one_mvLimitOp δ f

/-- `f` is multiaffine if and only if it is fixed by the limiting tensor-product operator
`mvLimitOp d`. -/
theorem isMultiaffine_iff_mvLimitOp_eq {d : ℕ} (f : C(Fin d → unitInterval, ℝ)) :
    IsMultiaffine f ↔ mvLimitOp d f = f := by
  constructor
  · intro hf
    have hfix := (isMultiaffine_iff_forall_parametricLift_one f).mp hf
    rw [mvLimitOp_def, mvBernsteinOp_def, mvParametricComp_def, List.ofFn_eq_map]
    exact foldr_comp_eq_of_forall_fix _ f fun A hA ↦ by
      rcases List.mem_map.mp hA with ⟨δ, _, rfl⟩
      exact hfix δ
  · intro h
    rw [← h]
    exact isMultiaffine_mvLimitOp d f

/-- `f : C([0, 1]^d, ℝ)` is multiaffine if and only if it agrees on `[0, 1]^d` with a multivariate
polynomial whose partial degree in each variable `δ` is at most `1`. -/
theorem isMultiaffine_iff_exists_mvPolynomial_degreeOf_le_one {d : ℕ}
    (f : C(Fin d → unitInterval, ℝ)) :
    IsMultiaffine f ↔
      ∃ P : MvPolynomial (Fin d) ℝ, (∀ δ : Fin d, P.degreeOf δ ≤ 1) ∧
        ∀ x : Fin d → unitInterval, MvPolynomial.eval (fun δ ↦ (x δ : ℝ)) P = f x := by
  constructor
  · intro hf
    have hlim := (isMultiaffine_iff_mvLimitOp_eq f).mp hf
    obtain ⟨P, _, hdeg, heval⟩ :=
      exists_mvPolynomial_totalDegree_le_mvBernsteinOp (fun _ : Fin d ↦ 1) f
    refine ⟨P, hdeg, fun x ↦ ?_⟩
    rw [heval x, ← mvLimitOp_def, hlim]
  · rintro ⟨P, hdeg, heval⟩
    rw [isMultiaffine_def]
    intro δ x
    let v : Fin d → ℝ := fun j ↦ (x j : ℝ)
    let c : (Fin d →₀ ℕ) → ℝ := fun m ↦
      P.coeff m * ∏ j ∈ Finset.univ.erase δ, v j ^ m j
    refine ⟨∑ m ∈ P.support, if m δ = 1 then c m else 0,
      ∑ m ∈ P.support, if m δ = 0 then c m else 0, fun t ↦ ?_⟩
    rw [coordSlice_apply, ← heval (Function.update x δ t)]
    have hupd : (fun j : Fin d ↦ ((Function.update x δ t j : unitInterval) : ℝ)) =
        Function.update v δ (t : ℝ) := by
      funext j; by_cases hj : j = δ <;> simp [v, hj]
    rw [hupd]
    conv_lhs => rw [P.as_sum]
    rw [map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m δ ≤ 1 := by
      have hsup : m δ ≤ P.degreeOf δ := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun s : Fin d →₀ ℕ ↦ s δ) hm
      exact hsup.trans (hdeg δ)
    rw [MvPolynomial.eval_monomial]
    have hprod : (m.prod fun j e ↦ Function.update v δ (t : ℝ) j ^ e) =
        (t : ℝ) ^ m δ * ∏ j ∈ Finset.univ.erase δ, v j ^ m j := by
      rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ δ), Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hprod, ← mul_assoc, mul_comm (P.coeff m) ((t : ℝ) ^ m δ), mul_assoc]
    change (t : ℝ) ^ m δ * c m = _
    have hm01 : m δ = 0 ∨ m δ = 1 := by omega
    rcases hm01 with h0 | h1
    · simp [h0]
    · simp [h1, mul_comm]

/-- Every iterated tensor-product Bernstein operator `mvBernsteinIterOp l n` with `∀ δ, 1 ≤ l δ`
reproduces every multiaffine function `f`. -/
theorem mvBernsteinIterOp_eq_self_of_isMultiaffine {d : ℕ} {l : Fin d → ℕ}
    (hl : ∀ δ, 1 ≤ l δ) (n : Fin d → ℕ) {f : C(Fin d → unitInterval, ℝ)}
    (hf : IsMultiaffine f) :
    mvBernsteinIterOp l n f = f := by
  rw [mvBernsteinIterOp_def, mvParametricComp_def, List.ofFn_eq_map]
  refine foldr_comp_eq_of_forall_fix _ f fun A hA ↦ ?_
  rcases List.mem_map.mp hA with ⟨δ, _, rfl⟩
  ext x
  obtain ⟨a, b, hab⟩ := (isMultiaffine_def f).mp hf δ x
  have hslice : coordSlice f δ x =
      a • ContinuousMap.subtypeVal unitInterval + ContinuousMap.const _ b := by
    ext t; simp [hab t]
  have hpow := congrFun (FunLike.coe_pow_eq_iterate (bernsteinCLM (l δ)) (n δ)) (coordSlice f δ x)
  rw [parametricLift_apply, hpow, hslice, bernsteinCLM_iterate_affine (hl δ) (n δ) a b, ← hslice,
    coordSlice_apply, Function.update_eq_self]

end Multiaffine

/-! ### Univariate and coordinatewise rigidity of the second-order modulus -/

section SecondModulusRigidity

private lemma secondModulusOfContinuity_sub_bernsteinCLM_one (g : C(unitInterval, ℝ)) (h : ℝ) :
    (g - bernsteinCLM 1 g).secondModulusOfContinuity h = g.secondModulusOfContinuity h := by
  have haff : bernsteinCLM 1 g =
      ⟨fun t : unitInterval ↦ g 0 + (g 1 - g 0) * (t : ℝ), by fun_prop⟩ := by
    ext t; rw [bernsteinCLM_one_apply]; simp; ring
  rw [haff, secondModulusOfContinuity_sub_affine]

private lemma secondModulusOfContinuity_neg_le (u : C(unitInterval, ℝ)) (h : ℝ) :
    (-u).secondModulusOfContinuity h ≤ u.secondModulusOfContinuity h := by
  rw [secondModulusOfContinuity_def]
  refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
  rintro r (rfl | ⟨δ, x, hx1, hx2, hδ0, hδ, rfl⟩)
  · exact u.secondModulusOfContinuity_nonneg h
  · have hb := u.abs_secondDiff_le_secondModulusOfContinuity hδ0.le hδ x.2 hx1 hx2
    have heq : |(-u) ⟨(x : ℝ) + 2 * δ, hx2⟩ - 2 * (-u) ⟨(x : ℝ) + δ, hx1⟩ + (-u) x| =
        |u ⟨(x : ℝ) + 2 * δ, hx2⟩ - 2 * u ⟨(x : ℝ) + δ, hx1⟩ + u x| := by
      simp only [ContinuousMap.neg_apply]
      rw [← abs_neg]
      congr 1; ring
    rwa [heq]

private lemma le_zero_of_endpoints_zero_of_secondModulus_eq_zero (u : C(unitInterval, ℝ))
    {h : ℝ} (hh : 0 < h) (hu0 : u 0 = 0) (hu1 : u 1 = 0)
    (hmod : u.secondModulusOfContinuity h = 0) (x : unitInterval) :
    u x ≤ 0 := by
  by_contra hx_pos
  push Not at hx_pos
  obtain ⟨t_max, -, ht_max⟩ := isCompact_univ.exists_isMaxOn ⟨0, Set.mem_univ 0⟩
    u.continuous.continuousOn
  let M : ℝ := u t_max
  have hM_pos : 0 < M := hx_pos.trans_le (ht_max (Set.mem_univ x))
  let K : Set unitInterval := {t : unitInterval | u t = M}
  let S : Set ℝ := Subtype.val '' K
  have hK_compact : IsCompact K :=
    IsCompact.of_isClosed_subset isCompact_univ (isClosed_eq u.continuous continuous_const)
      (Set.subset_univ _)
  have hS_closed : IsClosed S := (hK_compact.image continuous_subtype_val).isClosed
  have hS_ne : S.Nonempty := ⟨(t_max : ℝ), t_max, rfl, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ⟨t, _, ht⟩ ↦ ht ▸ t.2.1⟩
  have hr₀_mem : sInf S ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  rcases hr₀_mem with ⟨t₀, ht₀_M, hr₀_eq⟩
  have ht₀_eq : u t₀ = M := ht₀_M
  have ht₀_ne0 : t₀ ≠ 0 := fun h0 ↦ by rw [h0, hu0] at ht₀_eq; linarith
  have ht₀_ne1 : t₀ ≠ 1 := fun h1 ↦ by rw [h1, hu1] at ht₀_eq; linarith
  have hr₀_gt0 : 0 < (t₀ : ℝ) := lt_of_le_of_ne t₀.2.1 (fun h0 ↦ ht₀_ne0 (Subtype.ext h0.symm))
  have hr₀_lt1 : (t₀ : ℝ) < 1 := lt_of_le_of_ne t₀.2.2 (fun h1 ↦ ht₀_ne1 (Subtype.ext h1))
  let η : ℝ := min (h / 2) (min (t₀ : ℝ) (1 - (t₀ : ℝ)))
  have hη_pos : 0 < η := lt_min (half_pos hh) (lt_min hr₀_gt0 (sub_pos.mpr hr₀_lt1))
  have hη_le_h : η ≤ h := (min_le_left _ _).trans (by linarith)
  have hη_le_r0 : η ≤ (t₀ : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le_1mr0 : η ≤ 1 - (t₀ : ℝ) := (min_le_right _ _).trans (min_le_right _ _)
  have hsub_mem : (t₀ : ℝ) - η ∈ unitInterval := ⟨by linarith, by linarith [t₀.2.2]⟩
  have hadd_mem : (t₀ : ℝ) + η ∈ unitInterval := ⟨by linarith [t₀.2.1], by linarith⟩
  have hdiff := u.abs_centeredSecondDiff_le_secondModulusOfContinuity hη_pos.le hη_le_h
    hsub_mem t₀.2 hadd_mem
  rw [show (⟨(t₀ : ℝ), t₀.2⟩ : unitInterval) = t₀ from rfl, ht₀_eq, hmod] at hdiff
  have hzero : u ⟨(t₀ : ℝ) + η, hadd_mem⟩ - 2 * M + u ⟨(t₀ : ℝ) - η, hsub_mem⟩ = 0 :=
    abs_nonpos_iff.mp hdiff
  have hle_add : u ⟨(t₀ : ℝ) + η, hadd_mem⟩ ≤ M := ht_max (Set.mem_univ _)
  have hle_sub : u ⟨(t₀ : ℝ) - η, hsub_mem⟩ ≤ M := ht_max (Set.mem_univ _)
  have hsub_eq_M : u ⟨(t₀ : ℝ) - η, hsub_mem⟩ = M := by linarith
  have hsub_in_S : (t₀ : ℝ) - η ∈ S := ⟨⟨(t₀ : ℝ) - η, hsub_mem⟩, hsub_eq_M, rfl⟩
  have hle_sInf : sInf S ≤ (t₀ : ℝ) - η := csInf_le hS_bdd hsub_in_S
  linarith

/-- For `h > 0`, the univariate second-order modulus `g.secondModulusOfContinuity h` vanishes if
and only if `bernsteinCLM 1 g = g`. -/
theorem secondModulusOfContinuity_eq_zero_iff_eq_bernsteinCLM_one
    (g : C(unitInterval, ℝ)) {h : ℝ} (hh : 0 < h) :
    g.secondModulusOfContinuity h = 0 ↔ bernsteinCLM 1 g = g := by
  constructor
  · intro hmod
    let u : C(unitInterval, ℝ) := g - bernsteinCLM 1 g
    have hu_mod : u.secondModulusOfContinuity h = 0 := by
      simpa [u] using (secondModulusOfContinuity_sub_bernsteinCLM_one g h).trans hmod
    have hnu_mod : (-u).secondModulusOfContinuity h = 0 :=
      le_antisymm ((secondModulusOfContinuity_neg_le u h).trans_eq hu_mod)
        ((-u).secondModulusOfContinuity_nonneg h)
    have hu0 : u 0 = 0 := by
      change g 0 - bernsteinCLM 1 g 0 = 0; rw [bernsteinCLM_eval_zero, sub_self]
    have hu1 : u 1 = 0 := by
      change g 1 - bernsteinCLM 1 g 1 = 0; rw [bernsteinCLM_eval_one le_rfl, sub_self]
    have hnu0 : (-u) 0 = 0 := by simp [hu0]
    have hnu1 : (-u) 1 = 0 := by simp [hu1]
    ext x
    have h1 := le_zero_of_endpoints_zero_of_secondModulus_eq_zero u hh hu0 hu1 hu_mod x
    have h2 := le_zero_of_endpoints_zero_of_secondModulus_eq_zero (-u) hh hnu0 hnu1 hnu_mod x
    simp only [u, ContinuousMap.sub_apply, ContinuousMap.neg_apply] at h1 h2
    linarith
  · intro hfix
    rw [← secondModulusOfContinuity_sub_bernsteinCLM_one g h, hfix, sub_self]
    exact le_antisymm
      (((0 : C(unitInterval, ℝ)).secondModulusOfContinuity_le_four_mul_norm h).trans (by simp))
      ((0 : C(unitInterval, ℝ)).secondModulusOfContinuity_nonneg h)

/-- For `h > 0`, `g.secondModulusOfContinuity h = 0` if and only if `g` is affine on `[0, 1]`. -/
theorem secondModulusOfContinuity_eq_zero_iff_exists_affine
    (g : C(unitInterval, ℝ)) {h : ℝ} (hh : 0 < h) :
    g.secondModulusOfContinuity h = 0 ↔
      ∃ a b : ℝ, ∀ t : unitInterval, g t = a * (t : ℝ) + b := by
  rw [secondModulusOfContinuity_eq_zero_iff_eq_bernsteinCLM_one g hh]
  constructor
  · intro hfix
    refine ⟨g 1 - g 0, g 0, fun t ↦ ?_⟩
    conv_lhs => rw [← hfix]
    rw [bernsteinCLM_one_apply]; ring
  · rintro ⟨a, b, hab⟩
    have hg : g = a • ContinuousMap.subtypeVal unitInterval + ContinuousMap.const _ b := by
      ext t; simp [hab t]
    rw [hg, bernsteinCLM_affine le_rfl a b]

/-- For `h > 0`, the partial second-order modulus `mvSecondModulus f (Pi.single δ h)` vanishes if
and only if `f` is fixed by `parametricLift δ (bernsteinCLM 1)`. -/
theorem mvSecondModulus_single_eq_zero_iff {d : ℕ}
    (f : C(Fin d → unitInterval, ℝ)) (δ : Fin d) {h : ℝ} (hh : 0 < h) :
    mvSecondModulus f (Pi.single δ h) = 0 ↔
      parametricLift δ (bernsteinCLM 1) f = f := by
  constructor
  · intro hmv
    ext x
    have hslice_mod : (coordSlice f δ x).secondModulusOfContinuity h = 0 :=
      le_antisymm
        ((secondModulusOfContinuity_le_mvSecondModulus_single f δ x
          (fun t ↦ coordSlice_apply f δ x t) h).trans_eq hmv)
        ((coordSlice f δ x).secondModulusOfContinuity_nonneg h)
    have hfix :=
      (secondModulusOfContinuity_eq_zero_iff_eq_bernsteinCLM_one (coordSlice f δ x) hh).mp
        hslice_mod
    rw [parametricLift_apply, hfix, coordSlice_apply, Function.update_eq_self]
  · intro hfix
    rw [mvSecondModulus_single_eq_ciSup f δ hh.le]
    have hzero : ∀ x : Fin d → unitInterval,
        (⟨fun t ↦ f (Function.update x δ t),
          f.continuous.comp (continuous_pi fun j ↦ by
            by_cases hji : j = δ
            · subst hji; simp only [Function.update_self]; exact continuous_id
            · simp only [Function.update_of_ne hji]; exact continuous_const)⟩ :
          C(unitInterval, ℝ)).secondModulusOfContinuity h = 0 := fun x ↦ by
      have heq : (⟨fun t ↦ f (Function.update x δ t),
          f.continuous.comp (continuous_pi fun j ↦ by
            by_cases hji : j = δ
            · subst hji; simp only [Function.update_self]; exact continuous_id
            · simp only [Function.update_of_ne hji]; exact continuous_const)⟩ :
          C(unitInterval, ℝ)) = coordSlice f δ x := by ext t; rfl
      rw [heq, secondModulusOfContinuity_eq_zero_iff_eq_bernsteinCLM_one _ hh]
      ext t
      have hy := DFunLike.congr_fun hfix (Function.update x δ t)
      rwa [parametricLift_apply, coordSlice_update_same, Function.update_self] at hy
    simp_rw [hzero, ciSup_const]

end SecondModulusRigidity

/-! ### Optimality and vanishing locus of the sum of $d$ partial $\omega_2$-terms -/

section PartialModulusSum

/-- If `f` is multiaffine ($d$-linear), then the sum of the `d` partial second-order moduli in the
tensor-product Bernstein overiteration estimate vanishes for all `l, n` and `x`. -/
theorem sum_mvSecondModulus_bernstein_eq_zero_of_isMultiaffine {d : ℕ}
    {f : C(Fin d → unitInterval, ℝ)} (hf : IsMultiaffine f)
    (l n : Fin d → ℕ) (x : Fin d → unitInterval) :
    ∑ δ : Fin d, mvSecondModulus f
      (Pi.single δ (Real.sqrt ((x δ : ℝ) * (1 - x δ) * (1 - 1 / (l δ : ℝ)) ^ n δ))) = 0 := by
  refine Finset.sum_eq_zero fun δ _ ↦ ?_
  set s := Real.sqrt ((x δ : ℝ) * (1 - x δ) * (1 - 1 / (l δ : ℝ)) ^ n δ)
  rcases eq_or_lt_of_le (show 0 ≤ s from Real.sqrt_nonneg _) with hs0 | hs_pos
  · rw [← hs0, Pi.single_zero, mvSecondModulus_zero]
  · exact (mvSecondModulus_single_eq_zero_iff f δ hs_pos).mpr
      ((isMultiaffine_iff_forall_parametricLift_one f).mp hf δ)

/-- The sum of the `d` partial second-order moduli vanishes if and only if each of its `d`
coordinate summands vanishes. -/
theorem sum_mvSecondModulus_bernstein_eq_zero_iff_forall {d : ℕ}
    (l n : Fin d → ℕ) (f : C(Fin d → unitInterval, ℝ)) (x : Fin d → unitInterval) :
    (∑ δ : Fin d, mvSecondModulus f
      (Pi.single δ (Real.sqrt ((x δ : ℝ) * (1 - x δ) * (1 - 1 / (l δ : ℝ)) ^ n δ))) = 0) ↔
      ∀ δ : Fin d, mvSecondModulus f
        (Pi.single δ (Real.sqrt ((x δ : ℝ) * (1 - x δ) * (1 - 1 / (l δ : ℝ)) ^ n δ))) = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun δ _ ↦ mvSecondModulus_nonneg f _)]
  simp

/-- At any vertex `x ∈ cubeVertices d` of `[0, 1]^d`, the sum of the `d` partial second-order
moduli vanishes for every `l, n` and `f`. -/
theorem sum_mvSecondModulus_bernstein_eq_zero_of_mem_cubeVertices {d : ℕ}
    (l n : Fin d → ℕ) (f : C(Fin d → unitInterval, ℝ))
    {x : Fin d → unitInterval} (hx : x ∈ cubeVertices d) :
    ∑ δ : Fin d, mvSecondModulus f
      (Pi.single δ (Real.sqrt ((x δ : ℝ) * (1 - x δ) * (1 - 1 / (l δ : ℝ)) ^ n δ))) = 0 := by
  refine Finset.sum_eq_zero fun δ _ ↦ ?_
  rcases mem_cubeVertices_iff.mp hx δ with h0 | h1
  · simp [h0]
  · simp [h1]

/-- When `l δ = 1` and `1 ≤ n δ` for every coordinate `δ`, the sum of the `d` partial second-order
moduli vanishes for every `f` and `x`. -/
theorem sum_mvSecondModulus_bernstein_eq_zero_of_forall_eq_one {d : ℕ}
    {l n : Fin d → ℕ} (hl : ∀ δ, l δ = 1) (hn : ∀ δ, 1 ≤ n δ)
    (f : C(Fin d → unitInterval, ℝ)) (x : Fin d → unitInterval) :
    ∑ δ : Fin d, mvSecondModulus f
      (Pi.single δ (Real.sqrt ((x δ : ℝ) * (1 - x δ) * (1 - 1 / (l δ : ℝ)) ^ n δ))) = 0 := by
  refine Finset.sum_eq_zero fun δ _ ↦ ?_
  have hn0 : n δ ≠ 0 := by have := hn δ; omega
  simp [hl δ, zero_pow hn0]

private lemma bernstein_step_pos {t : unitInterval} (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    0 < Real.sqrt ((t : ℝ) * (1 - t) * (1 - 1 / (m : ℝ)) ^ k) := by
  have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun h ↦ ht0 (Subtype.ext h.symm))
  have h1t_pos : 0 < 1 - (t : ℝ) := sub_pos.mpr (lt_of_le_of_ne t.2.2 (fun h ↦ ht1 (Subtype.ext h)))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv_lt : 1 / (m : ℝ) < 1 := (div_lt_one hm_pos).mpr (by exact_mod_cast hm)
  have hbase_pos : 0 < 1 - 1 / (m : ℝ) := sub_pos.mpr hdiv_lt
  exact Real.sqrt_pos.mpr (mul_pos (mul_pos ht_pos h1t_pos) (pow_pos hbase_pos k))

/-- Complete coordinatewise characterization of vanishing of the sum of `d` partial second-order
moduli for `∀ δ, 1 ≤ l δ` and `∀ δ, 1 ≤ n δ`. -/
theorem sum_mvSecondModulus_bernstein_eq_zero_iff {d : ℕ} {l n : Fin d → ℕ}
    (hl : ∀ δ, 1 ≤ l δ) (hn : ∀ δ, 1 ≤ n δ)
    (f : C(Fin d → unitInterval, ℝ)) (x : Fin d → unitInterval) :
    (∑ δ : Fin d, mvSecondModulus f
      (Pi.single δ (Real.sqrt ((x δ : ℝ) * (1 - x δ) * (1 - 1 / (l δ : ℝ)) ^ n δ))) = 0) ↔
      ∀ δ : Fin d, x δ = 0 ∨ x δ = 1 ∨ l δ = 1 ∨
        parametricLift δ (bernsteinCLM 1) f = f := by
  rw [sum_mvSecondModulus_bernstein_eq_zero_iff_forall]
  refine forall_congr' fun δ ↦ ?_
  by_cases hx0 : x δ = 0
  · simp [hx0]
  · by_cases hx1 : x δ = 1
    · simp [hx1]
    · by_cases hl1 : l δ = 1
      · have hn0 : n δ ≠ 0 := by have := hn δ; omega
        simp [hl1, zero_pow hn0]
      · have hl2 : 2 ≤ l δ := by have := hl δ; omega
        have hpos := bernstein_step_pos hx0 hx1 hl2 (n δ)
        simp only [hx0, hx1, hl1, false_or]
        exact mvSecondModulus_single_eq_zero_iff f δ hpos

/-- At any interior point `x` of `[0, 1]^d` (`∀ δ, (x δ : ℝ) ∈ Set.Ioo 0 1`) with degrees
`∀ δ, 2 ≤ l δ`, the sum of the `d` partial second-order moduli vanishes if and only if `f` is
multiaffine ($d$-linear). -/
theorem sum_mvSecondModulus_bernstein_eq_zero_iff_isMultiaffine {d : ℕ}
    {l : Fin d → ℕ} (hl : ∀ δ, 2 ≤ l δ) (n : Fin d → ℕ)
    (f : C(Fin d → unitInterval, ℝ)) {x : Fin d → unitInterval}
    (hx : ∀ δ, (x δ : ℝ) ∈ Set.Ioo 0 1) :
    (∑ δ : Fin d, mvSecondModulus f
      (Pi.single δ (Real.sqrt ((x δ : ℝ) * (1 - x δ) * (1 - 1 / (l δ : ℝ)) ^ n δ))) = 0) ↔
      IsMultiaffine f := by
  rw [sum_mvSecondModulus_bernstein_eq_zero_iff_forall,
    isMultiaffine_iff_forall_parametricLift_one]
  refine forall_congr' fun δ ↦ ?_
  have hx0 : x δ ≠ 0 := fun h ↦ (hx δ).1.ne' (congrArg Subtype.val h)
  have hx1 : x δ ≠ 1 := fun h ↦ (hx δ).2.ne (congrArg Subtype.val h)
  exact mvSecondModulus_single_eq_zero_iff f δ (bernstein_step_pos hx0 hx1 (hl δ) (n δ))

/-- Specialization of `sum_mvSecondModulus_bernstein_eq_zero_iff_isMultiaffine` to equal iterate
counts `n : ℕ` across all `d` coordinates. -/
theorem sum_mvSecondModulus_bernstein_const_eq_zero_iff_isMultiaffine {d : ℕ}
    {l : Fin d → ℕ} (hl : ∀ δ, 2 ≤ l δ) (n : ℕ)
    (f : C(Fin d → unitInterval, ℝ)) {x : Fin d → unitInterval}
    (hx : ∀ δ, (x δ : ℝ) ∈ Set.Ioo 0 1) :
    (∑ δ : Fin d, mvSecondModulus f
      (Pi.single δ (Real.sqrt ((x δ : ℝ) * (1 - x δ) * (1 - 1 / (l δ : ℝ)) ^ n))) = 0) ↔
      IsMultiaffine f :=
  sum_mvSecondModulus_bernstein_eq_zero_iff_isMultiaffine hl (fun _ ↦ n) f hx

end PartialModulusSum

/-! ### Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

private def sqCoordZeroBiv : C(Fin 2 → unitInterval, ℝ) :=
  ⟨fun y ↦ (y 0 : ℝ) ^ 2, (continuous_subtype_val.comp (continuous_apply 0)).pow 2⟩

private lemma not_isMultiaffine_sqCoordZeroBiv : ¬ IsMultiaffine sqCoordZeroBiv := by
  intro hf
  obtain ⟨a, b, hab⟩ := (isMultiaffine_def sqCoordZeroBiv).mp hf 0 (fun _ ↦ 0)
  have h0 := hab 0
  have hhalf := hab ⟨1 / 2, by norm_num⟩
  have h1 := hab 1
  simp only [coordSlice_apply, sqCoordZeroBiv, ContinuousMap.coe_mk, Function.update_self,
    Icc.coe_zero, Icc.coe_one] at h0 hhalf h1
  linarith

private lemma parametricLift_one_sqCoordZeroBiv :
    parametricLift 1 (bernsteinCLM 1) sqCoordZeroBiv = sqCoordZeroBiv := by
  ext y
  have h10 : (0 : Fin 2) ≠ 1 := by decide
  rw [parametricLift_apply, bernsteinCLM_one_apply]
  simp only [coordSlice_apply, sqCoordZeroBiv, ContinuousMap.coe_mk, Function.update_of_ne h10]
  ring

/-- Concrete `d = 3` non-vacuity witness: explicit degrees `l = ![2, 3, 4]`, iterates
`n = ![2, 2, 2]`, interior point `x = ![1/2, 1/3, 1/4]`, and non-multiaffine polynomial
`f(y) = y_0^2 + y_1^2 y_2` on `[0, 1]^3` for which the sum of `3` partial second-order moduli is
strictly positive. -/
theorem exists_nonMultiaffine_interior_pos_sum :
    ∃ (l n : Fin 3 → ℕ) (f : C(Fin 3 → unitInterval, ℝ)) (x : Fin 3 → unitInterval),
      (∀ δ, 2 ≤ l δ) ∧ (∀ δ, 1 ≤ n δ) ∧ (∀ δ, (x δ : ℝ) ∈ Set.Ioo 0 1) ∧
        ¬ IsMultiaffine f ∧
        0 < ∑ δ : Fin 3, mvSecondModulus f
          (Pi.single δ (Real.sqrt ((x δ : ℝ) * (1 - x δ) * (1 - 1 / (l δ : ℝ)) ^ n δ))) := by
  let l : Fin 3 → ℕ := ![2, 3, 4]
  let n : Fin 3 → ℕ := ![2, 2, 2]
  let x : Fin 3 → unitInterval :=
    ![⟨1 / 2, by norm_num⟩, ⟨1 / 3, by norm_num⟩, ⟨1 / 4, by norm_num⟩]
  let f : C(Fin 3 → unitInterval, ℝ) :=
    ⟨fun y ↦ (y 0 : ℝ) ^ 2 + (y 1 : ℝ) ^ 2 * (y 2 : ℝ), by fun_prop⟩
  have hl : ∀ δ, 2 ≤ l δ := fun δ ↦ by fin_cases δ <;> simp [l]
  have hn : ∀ δ, 1 ≤ n δ := fun δ ↦ by fin_cases δ <;> simp [n]
  have hx : ∀ δ, (x δ : ℝ) ∈ Set.Ioo 0 1 := fun δ ↦ by
    fin_cases δ <;> simp [x] <;> norm_num
  have hnf : ¬ IsMultiaffine f := by
    intro hf
    obtain ⟨a, b, hab⟩ := (isMultiaffine_def f).mp hf 0 (fun _ ↦ 0)
    have h0 := hab 0
    have hhalf := hab ⟨1 / 2, by norm_num⟩
    have h1 := hab 1
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    simp only [coordSlice_apply, f, ContinuousMap.coe_mk, Function.update_self,
      Function.update_of_ne h10, Icc.coe_zero, Icc.coe_one]
      at h0 hhalf h1
    linarith
  refine ⟨l, n, f, x, hl, hn, hx, hnf, ?_⟩
  refine lt_of_le_of_ne (Finset.sum_nonneg fun δ _ ↦ mvSecondModulus_nonneg f _) fun hzero ↦ ?_
  exact hnf ((sum_mvSecondModulus_bernstein_eq_zero_iff_isMultiaffine hl n f hx).mp hzero.symm)

/-- Sharpness of the interior-point hypothesis: in `d = 2` with `∀ δ, 2 ≤ l δ` and `∀ δ, 1 ≤ n δ`,
there exist a non-vertex boundary point `x ∉ cubeVertices 2` and a non-multiaffine function `f`
whose sum of `2` partial second-order moduli vanishes. -/
theorem exists_nonMultiaffine_boundary_nonVertex_sum_eq_zero :
    ∃ (l n : Fin 2 → ℕ) (f : C(Fin 2 → unitInterval, ℝ)) (x : Fin 2 → unitInterval),
      (∀ δ, 2 ≤ l δ) ∧ (∀ δ, 1 ≤ n δ) ∧ x ∉ cubeVertices 2 ∧
        ¬ IsMultiaffine f ∧
        ∑ δ : Fin 2, mvSecondModulus f
          (Pi.single δ (Real.sqrt ((x δ : ℝ) * (1 - x δ) * (1 - 1 / (l δ : ℝ)) ^ n δ))) = 0 := by
  let l : Fin 2 → ℕ := ![2, 2]
  let n : Fin 2 → ℕ := ![1, 1]
  let x : Fin 2 → unitInterval := ![0, ⟨1 / 2, by norm_num⟩]
  have hl : ∀ δ, 2 ≤ l δ := fun δ ↦ by fin_cases δ <;> simp [l]
  have hn : ∀ δ, 1 ≤ n δ := fun δ ↦ by fin_cases δ <;> simp [n]
  have hx_nv : x ∉ cubeVertices 2 := by
    intro hx
    rcases mem_cubeVertices_iff.mp hx 1 with h0 | h1
    · have := congrArg Subtype.val h0; simp [x] at this
    · have := congrArg Subtype.val h1; simp [x] at this
  refine ⟨l, n, sqCoordZeroBiv, x, hl, hn, hx_nv, not_isMultiaffine_sqCoordZeroBiv, ?_⟩
  refine (sum_mvSecondModulus_bernstein_eq_zero_iff
    (fun δ ↦ by have := hl δ; omega) hn sqCoordZeroBiv x).mpr fun δ ↦ ?_
  fin_cases δ
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr parametricLift_one_sqCoordZeroBiv))

/-- Sharpness of the `∀ δ, 2 ≤ l δ` hypothesis: in `d = 2`, there exist mixed degrees `l = ![1, 2]`
(`∀ δ, 1 ≤ l δ` and `¬ ∀ δ, l δ = 1`), iterates `∀ δ, 1 ≤ n δ`, an interior point `x`, and a
non-multiaffine function `f` whose sum of `2` partial second-order moduli vanishes. -/
theorem exists_nonMultiaffine_mixed_degree_sum_eq_zero :
    ∃ (l n : Fin 2 → ℕ) (f : C(Fin 2 → unitInterval, ℝ)) (x : Fin 2 → unitInterval),
      (∀ δ, 1 ≤ l δ) ∧ (¬ ∀ δ, l δ = 1) ∧ (∀ δ, 1 ≤ n δ) ∧
        (∀ δ, (x δ : ℝ) ∈ Set.Ioo 0 1) ∧ ¬ IsMultiaffine f ∧
        ∑ δ : Fin 2, mvSecondModulus f
          (Pi.single δ (Real.sqrt ((x δ : ℝ) * (1 - x δ) * (1 - 1 / (l δ : ℝ)) ^ n δ))) = 0 := by
  let l : Fin 2 → ℕ := ![1, 2]
  let n : Fin 2 → ℕ := ![1, 1]
  let x : Fin 2 → unitInterval := ![⟨1 / 2, by norm_num⟩, ⟨1 / 2, by norm_num⟩]
  have hl : ∀ δ, 1 ≤ l δ := fun δ ↦ by fin_cases δ <;> simp [l]
  have hnl1 : ¬ ∀ δ, l δ = 1 := fun h ↦ by have := h 1; simp [l] at this
  have hn : ∀ δ, 1 ≤ n δ := fun δ ↦ by fin_cases δ <;> simp [n]
  have hx : ∀ δ, (x δ : ℝ) ∈ Set.Ioo 0 1 := fun δ ↦ by
    fin_cases δ <;> simp [x] <;> norm_num
  refine ⟨l, n, sqCoordZeroBiv, x, hl, hnl1, hn, hx, not_isMultiaffine_sqCoordZeroBiv, ?_⟩
  refine (sum_mvSecondModulus_bernstein_eq_zero_iff hl hn sqCoordZeroBiv x).mpr fun δ ↦ ?_
  fin_cases δ
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr parametricLift_one_sqCoordZeroBiv))

end Witnesses

end Papers.arxiv_2402_16485
