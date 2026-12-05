module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Schneider, "The copolarity of
   pseudo-cones", arXiv:2407.17320 (arXiv:2407.17320v1), https://arxiv.org/abs/2407.17320.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17320.TzitzeicaCone
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Three-Dimensional Affine-Sphere Center Discrepancy Witness (`c₀ ≠ 0`)

Proves on the three-dimensional translated Tzitzéica pseudo-cone
`tzitzeicaTranslatedPseudoConeFinThree` ($K_3 = \{x \in \mathbb{R}^3 \mid x_i > 1,\,
(x_0 - 1)(x_1 - 1)(x_2 - 1) \ge 1\}$ over $C_3 = \mathbb{R}_{\ge 0}^3$) that:

1. Every standing assumption of Section 4 holds on the open positive quadrant
   $W = \{(u, v) \in \mathbb{R}^2 \mid u > 0,\, v > 0\}$: $C^2$ spherical parametrization
   `U(u, v) = ‖X(u, v)‖⁻¹ • X(u, v)`, $C^2$ radial and copolar parametrizations
   `X = radialParam K_3 U` and `XStar = copolarParam K_3 U`, and strictly positive Gauss
   curvatures on both $\partial K_3$ and $\partial K_3^*$.
2. `X = radialParam K_3 U` is an equiaffine proper Blaschke affine hypersphere on $W$ centered at
   $c_0 = (1, 1, 1) \ne 0$ with principal curvature $\lambda = 3^{-3/4}$.
3. Unlike the origin-centered reciprocity of
   `copolar_isProperAffineSphereOn_and_blaschke_of_primal`, origin-based `equiaffineSupportFun` is
   not constant on $W$, and `XStar = copolarParam K_3 U` is neither a proper Blaschke affine
   hypersphere (for any center $c^* \in \mathbb{R}^3$ and $\lambda^* \ne 0$) nor an improper
   Blaschke affine hypersphere on $W$.

## Main declarations

- `tzitzeica_primal_properAffineSphere_and_copolar_not_affineSphere`.

## Source correspondence

Source preprint: `arXiv:2407.17320v1` (`main.tex`,
lines 281–283).

## Formalization Notes

Disproves the unqualified claim at lines 282–283 (*"If $\partial K$ is an affine hypersphere, then
also $\partial K^*$ is an affine hypersphere"*) when the center $c_0 \ne 0$; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2407_17320

open Convex Filter Function Metric Set Topology
open scoped Pointwise RealInnerProductSpace

/-! ### Section 4 center-`c₀ ≠ 0` counterexample on `tzitzeicaTranslatedPseudoConeFinThree` -/

section TzitzeicaSectionFourCounterexample

private noncomputable def vec3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![a, b, c]

@[simp] private lemma vec3_zero (a b c : ℝ) : vec3 a b c 0 = a := rfl
@[simp] private lemma vec3_one (a b c : ℝ) : vec3 a b c 1 = b := rfl
@[simp] private lemma vec3_two (a b c : ℝ) : vec3 a b c 2 = c := rfl

private noncomputable def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

@[simp] private lemma vec2_zero (a b : ℝ) : vec2 a b 0 = a := rfl
@[simp] private lemma vec2_one (a b : ℝ) : vec2 a b 1 = b := rfl

private lemma inner_fin_three (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

private lemma mem_interior_nonnegOrthant_fin3 {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ interior (ProperCone.nonnegOrthant (Fin 3) : Set (EuclideanSpace ℝ (Fin 3))) ↔
      0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 := by
  rw [ProperCone.mem_interior_nonnegOrthant_iff]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma salient_nonnegOrthant_fin3 :
    ((ProperCone.nonnegOrthant (Fin 3) : PointedCone ℝ (EuclideanSpace ℝ (Fin 3))) :
      ConvexCone ℝ (EuclideanSpace ℝ (Fin 3))).Salient :=
  ProperCone.isSalient_iff_salient_toConvexCone.mp (ProperCone.isRegular_nonnegOrthant (Fin 3)).1

private lemma interior_nonnegOrthant_fin3_nonempty :
    (interior (ProperCone.nonnegOrthant (Fin 3) : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty :=
  (ProperCone.isRegular_nonnegOrthant (Fin 3)).2

private lemma det_basisFun_fin3 (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det w =
      (Matrix.of fun i j : Fin 3 ↦ w j i).det := by
  classical
  have hbas : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis =
      (Pi.basisFun ℝ (Fin 3)).map (EuclideanSpace.equiv (Fin 3) ℝ).symm.toLinearEquiv := by
    ext i j; simp [Pi.basisFun_apply]
  rw [hbas, Module.Basis.det_map']
  change (Pi.basisFun ℝ (Fin 3)).det (fun j ↦ (EuclideanSpace.equiv (Fin 3) ℝ) (w j)) = _
  rw [Module.Basis.det_apply]
  congr 1

private lemma det_cons_fin3 (v₀ : EuclideanSpace ℝ (Fin 3))
    (w : Fin 2 → EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (Fin.cons v₀ w) =
      v₀ 0 * (w 0 1 * w 1 2 - w 1 1 * w 0 2) -
        w 0 0 * (v₀ 1 * w 1 2 - w 1 1 * v₀ 2) +
        w 1 0 * (v₀ 1 * w 0 2 - w 0 1 * v₀ 2) := by
  rw [det_basisFun_fin3, Matrix.det_fin_three]
  have h1 : (Fin.cons v₀ w : Fin 3 → EuclideanSpace ℝ (Fin 3)) 1 = w 0 := rfl
  have h2 : (Fin.cons v₀ w : Fin 3 → EuclideanSpace ℝ (Fin 3)) 2 = w 1 := rfl
  simp only [Matrix.of_apply, Fin.cons_zero, h1, h2]; ring

private lemma det_cons_smul_unit {m : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (bV : Module.Basis (Fin m) ℝ V) (bE : OrthonormalBasis (Fin (m + 1)) ℝ E)
    {M : V → E} {r : V → ℝ} {p : V} (hr_diff : DifferentiableAt ℝ r p)
    (hM_diff : DifferentiableAt ℝ M p) (hr_ne : r p ≠ 0) :
    bE.toBasis.det (Fin.cons (r p • M p)
        (fun α ↦ fderiv ℝ (fun y ↦ r y • M y) p (bV α))) =
      r p ^ (m + 1) * bE.toBasis.det (Fin.cons (M p) (fun α ↦ fderiv ℝ M p (bV α))) := by
  have hfd : ∀ v : V,
      fderiv ℝ (fun y ↦ r y • M y) p v =
        r p • fderiv ℝ M p v + (fderiv ℝ r p v) • M p := fun v ↦ by
    have hsm : HasFDerivAt (fun y ↦ r y • M y)
        (r p • fderiv ℝ M p + (fderiv ℝ r p).smulRight (M p)) p :=
      hr_diff.hasFDerivAt.smul hM_diff.hasFDerivAt
    rw [hsm.fderiv, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  have hvec : Fin.cons (r p • M p) (fun α ↦ fderiv ℝ (fun y ↦ r y • M y) p (bV α)) =
      fun i : Fin (m + 1) ↦ r p •
        (Fin.cons (M p) (fun α ↦ fderiv ℝ M p (bV α) +
          (fderiv ℝ r p (bV α) / r p) • M p) : Fin (m + 1) → E) i := by
    ext i; refine Fin.cases rfl (fun α ↦ ?_) i
    simp only [Fin.cons_succ, hfd, smul_add, smul_smul, mul_div_cancel₀ _ hr_ne]
  have hdet_add : ∀ (x₀ : E) (w : Fin m → E) (c : Fin m → ℝ),
      bE.toBasis.det (Fin.cons x₀ (fun α ↦ w α + c α • x₀)) =
        bE.toBasis.det (Fin.cons x₀ w) := fun x₀ w c ↦ by
    suffices h : ∀ k : ℕ, k ≤ m →
        bE.toBasis.det (Fin.cons x₀ (fun α : Fin m ↦ if α.1 < k then w α else w α + c α • x₀)) =
          bE.toBasis.det (Fin.cons x₀ (fun α : Fin m ↦ w α + c α • x₀)) by
      have hm := h m le_rfl
      have hite : (fun α : Fin m ↦ if α.1 < m then w α else w α + c α • x₀) = w :=
        funext fun α ↦ ite_eq_left_iff.mpr fun hlt ↦ absurd α.2 hlt
      rw [hite] at hm; exact hm.symm
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < m := Nat.lt_of_succ_le hk
      let α₀ : Fin m := ⟨k, hk_lt⟩
      let fk : Fin m → E := fun α ↦ if α.1 < k then w α else w α + c α • x₀
      let fk1 : Fin m → E := fun α ↦ if α.1 < k + 1 then w α else w α + c α • x₀
      have hupd1 : (Fin.cons x₀ fk1 : Fin (m + 1) → E) =
          Function.update (Fin.cons x₀ fk : Fin (m + 1) → E) (Fin.succ α₀) (w α₀) := by
        ext i; refine Fin.cases ?_ (fun α ↦ ?_) i
        · simp [Function.update_of_ne (Fin.succ_ne_zero α₀).symm]
        · simp only [Fin.cons_succ, Function.update_apply, Fin.succ_inj, fk, fk1, α₀]
          by_cases hα : α = ⟨k, hk_lt⟩
          · subst hα; simp
          · simp [hα, Nat.lt_succ_iff_lt_or_eq.trans (or_iff_left fun h ↦ hα (Fin.ext h))]
      have hupd0 : (Fin.cons x₀ fk : Fin (m + 1) → E) =
          Function.update (Fin.cons x₀ fk : Fin (m + 1) → E) (Fin.succ α₀)
            (w α₀ + c α₀ • x₀) := by
        ext i; refine Fin.cases ?_ (fun α ↦ ?_) i
        · simp [Function.update_of_ne (Fin.succ_ne_zero α₀).symm]
        · simp only [Fin.cons_succ, Function.update_apply, Fin.succ_inj, fk, α₀]
          by_cases hα : α = ⟨k, hk_lt⟩ <;> simp [hα]
      have hzero : bE.toBasis.det
          (Function.update (Fin.cons x₀ fk : Fin (m + 1) → E) (Fin.succ α₀) x₀) = 0 :=
        bE.toBasis.det.map_eq_zero_of_eq _ (i := 0) (j := Fin.succ α₀)
          (by simp [Function.update_of_ne (Fin.succ_ne_zero α₀).symm]) (Fin.succ_ne_zero α₀).symm
      rw [hupd1, ← ih (Nat.le_of_succ_le hk)]
      conv_rhs => rw [hupd0]
      rw [bE.toBasis.det.map_update_add, bE.toBasis.det.map_update_smul, hzero, smul_eq_mul,
        mul_zero, add_zero]
  rw [hvec, show bE.toBasis.det (fun i ↦ r p •
        (Fin.cons (M p) (fun α ↦ fderiv ℝ M p (bV α) +
          (fderiv ℝ r p (bV α) / r p) • M p) : Fin (m + 1) → E) i) =
      r p ^ (m + 1) * bE.toBasis.det (Fin.cons (M p) (fun α ↦ fderiv ℝ M p (bV α) +
          (fderiv ℝ r p (bV α) / r p) • M p)) by
    simpa using bE.toBasis.det.map_smul_univ (fun _ : Fin (m + 1) ↦ r p) _, hdet_add]

private lemma linearIndependent_of_det_ne_zero_fin3
    {w : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hw : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det w ≠ 0) :
    LinearIndependent ℝ w := by
  let bE := EuclideanSpace.basisFun (Fin 3) ℝ
  by_contra hli; rw [Fintype.not_linearIndependent_iff] at hli
  obtain ⟨c, hsum, i₀, hi₀⟩ := hli
  have hzero : bE.toBasis.det (Function.update w i₀ (∑ i : Fin 3, c i • w i)) = 0 := by
    rw [hsum]; exact bE.toBasis.det.map_update_zero w i₀
  have hrest : ∀ s : Finset (Fin 3), i₀ ∉ s →
      bE.toBasis.det (Function.update w i₀ (∑ i ∈ s, c i • w i)) = 0 := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => intro _; simp [bE.toBasis.det.map_update_zero]
    | @insert i s' hi ih =>
      intro hi₀_not
      have hi_ne : i ≠ i₀ := fun h ↦ hi₀_not (h ▸ Finset.mem_insert_self i s')
      rw [Finset.sum_insert hi, bE.toBasis.det.map_update_add, bE.toBasis.det.map_update_smul,
        smul_eq_mul, bE.toBasis.det.map_eq_zero_of_eq _ (i := i₀) (j := i)
          (by simp [Function.update_of_ne hi_ne]) hi_ne.symm,
        mul_zero, zero_add, ih fun h ↦ hi₀_not (Finset.mem_insert_of_mem h)]
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ c i • w i) (Finset.mem_univ i₀),
    bE.toBasis.det.map_update_add, bE.toBasis.det.map_update_smul, Function.update_eq_self,
    smul_eq_mul, hrest _ (Finset.notMem_erase i₀ Finset.univ), add_zero] at hzero
  exact (mul_ne_zero hi₀ hw) hzero

private lemma eq_smul_of_orthogonal_fin3 {m w₀ w₁ z : EuclideanSpace ℝ (Fin 3)}
    (hm_ne : m ≠ 0)
    (hdet : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (Fin.cons m ![w₀, w₁]) ≠ 0)
    (hm0 : ⟪m, w₀⟫ = 0) (hm1 : ⟪m, w₁⟫ = 0) (hz0 : ⟪z, w₀⟫ = 0) (hz1 : ⟪z, w₁⟫ = 0) :
    z = (⟪z, m⟫ / ‖m‖ ^ 2) • m := by
  let u : Fin 3 → EuclideanSpace ℝ (Fin 3) := Fin.cons m ![w₀, w₁]
  have hli : LinearIndependent ℝ u := linearIndependent_of_det_ne_zero_fin3 hdet
  let bu : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [finrank_euclideanSpace])
  let r : ℝ := ⟪z, m⟫ / ‖m‖ ^ 2
  let d : EuclideanSpace ℝ (Fin 3) := z - r • m
  have hdm : ⟪d, m⟫ = 0 := by
    dsimp [d, r]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hm_ne)), sub_self]
  have hd0 : ⟪d, w₀⟫ = 0 := by
    dsimp [d]; rw [inner_sub_left, real_inner_smul_left, hz0, hm0, mul_zero, sub_self]
  have hd1 : ⟪d, w₁⟫ = 0 := by
    dsimp [d]; rw [inner_sub_left, real_inner_smul_left, hz1, hm1, mul_zero, sub_self]
  have hdu : ∀ i : Fin 3, ⟪d, u i⟫ = 0 := fun i ↦ by fin_cases i <;> assumption
  have hd_norm : ⟪d, d⟫ = 0 := by
    have hs := bu.sum_repr d
    conv_lhs => rhs; rw [← hs]
    rw [inner_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [real_inner_smul_right]; simp [bu, coe_basisOfLinearIndependentOfCardEqFinrank, hdu i]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hd_norm)

private lemma no_cubic_abs_match_tzitzeica {k a b : ℝ}
    (ht : ∀ t : ℝ, 0 < t → |k * t ^ 2 + a * t ^ 3 + b| = t ^ 4 + 3 * t ^ 2 + 2 * t) :
    False := by
  have h1 : |k * 1 ^ 2 + a * 1 ^ 3 + b| = 6 := by rw [ht 1 one_pos]; norm_num
  have h2 : |k * 2 ^ 2 + a * 2 ^ 3 + b| = 32 := by rw [ht 2 two_pos]; norm_num
  have h3 : |k * 3 ^ 2 + a * 3 ^ 3 + b| = 114 := by rw [ht 3 (by norm_num)]; norm_num
  have h4 : |k * 4 ^ 2 + a * 4 ^ 3 + b| = 312 := by rw [ht 4 (by norm_num)]; norm_num
  have hrel : -26 * (k * 1 ^ 2 + a * 1 ^ 3 + b) + 57 * (k * 2 ^ 2 + a * 2 ^ 3 + b) -
      42 * (k * 3 ^ 2 + a * 3 ^ 3 + b) + 11 * (k * 4 ^ 2 + a * 4 ^ 3 + b) = 0 := by ring
  have hstep1 (s2 s3 s4 : ℝ)
      (hs2 : s2 = 32 ∨ s2 = -32) (hs3 : s3 = 114 ∨ s3 = -114) (hs4 : s4 = 312 ∨ s4 = -312) :
      ¬ (-26 * (6 : ℝ) + 57 * s2 - 42 * s3 + 11 * s4 = 0) ∧
        ¬ (-26 * (-6 : ℝ) + 57 * s2 - 42 * s3 + 11 * s4 = 0) := by
    rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl <;> rcases hs4 with rfl | rfl <;>
      norm_num
  obtain ⟨hn_pos, hn_neg⟩ := hstep1 _ _ _ (eq_or_eq_neg_of_abs_eq h2)
    (eq_or_eq_neg_of_abs_eq h3) (eq_or_eq_neg_of_abs_eq h4)
  rcases eq_or_eq_neg_of_abs_eq h1 with e1 | e1
  · rw [e1] at hrel; exact hn_pos hrel
  · rw [e1] at hrel; exact hn_neg hrel

private lemma tzitzeica_U_norm_eq_one (q : EuclideanSpace ℝ (Fin 2)) :
    ‖tzitzeicaSphericalParam q‖ = 1 := by
  have hne : tzitzeicaParam q ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h0
    have h01 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) h0
    have h02 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) h0
    simp only [tzitzeicaParam_apply, PiLp.zero_apply] at h00 h01 h02
    change 1 + q 0 = 0 at h00; change 1 + q 1 = 0 at h01; change 1 + (q 0 * q 1)⁻¹ = 0 at h02
    rw [show q 0 = -1 by linarith, show q 1 = -1 by linarith] at h02; norm_num at h02
  rw [tzitzeicaSphericalParam_apply, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

private noncomputable def tzitzeicaNormalDir (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  vec3 (-q 1) (-q 0) (-(q 0 ^ 2 * q 1 ^ 2))

private def tzitzeicaDualDenom (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  q 0 ^ 2 * q 1 ^ 2 + 3 * q 0 * q 1 + q 0 + q 1

private lemma tzitzeica_local_facts {p : EuclideanSpace ℝ (Fin 2)}
    (hp : 0 < p 0 ∧ 0 < p 1) :
    let C := ProperCone.nonnegOrthant (Fin 3)
    let K := tzitzeicaTranslatedPseudoConeFinThree
    let U := tzitzeicaSphericalParam
    let X := radialParam K U
    let N := radialOuterNormal K U
    let XStar := copolarParam K U
    ContDiffAt ℝ 2 U p ∧ Injective (fderiv ℝ U p) ∧
      U p ∈ interior (C : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ContDiffAt ℝ 2 (pseudoRadialFun K) (U p) ∧
      ContDiffAt ℝ 2 XStar p ∧
      X p = tzitzeicaParam p ∧
      N p = ‖tzitzeicaNormalDir p‖⁻¹ • tzitzeicaNormalDir p ∧
      XStar p = tzitzeicaDualParam p ∧
      Injective (fderiv ℝ X p) ∧ ContDiffAt ℝ 2 X p ∧
      (∀ᶠ y in 𝓝 p, ‖N y‖ = 1) ∧ DifferentiableAt ℝ N p ∧
      (∀ᶠ y in 𝓝 p, ∀ v, ⟪N y, fderiv ℝ X y v⟫ = 0) ∧
      gaussCurvature X N p = 3 * p 0 ^ 4 * p 1 ^ 4 / ‖tzitzeicaNormalDir p‖ ^ 4 ∧
      gaussCurvature XStar U p =
        tzitzeicaDualDenom p ^ 4 / (3 * p 0 ^ 4 * p 1 ^ 4 * ‖tzitzeicaParam p‖ ^ 4) := by
  intro C K U X N XStar
  obtain ⟨hp0, hp1⟩ := hp
  let W : Set (EuclideanSpace ℝ (Fin 2)) := {q | 0 < q 0 ∧ 0 < q 1}
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)
  let bV : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let bE : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    EuclideanSpace.basisFun (Fin 3) ℝ
  have hbV0 : bV 0 = vec2 1 0 := by ext i; fin_cases i <;> simp [bV, vec2]
  have hbV1 : bV 1 = vec2 0 1 := by ext i; fin_cases i <;> simp [bV, vec2]
  let M := tzitzeicaNormalDir
  let D := tzitzeicaDualDenom
  set T := tzitzeicaParam
  obtain ⟨hTC2, hT0_raw, hT1_raw⟩ := tzitzeicaParam_derivatives hp0 hp1
  obtain ⟨hMC2, hM0_raw, hM1_raw⟩ := tzitzeica_normalDir_derivatives (p := p)
  have hT0 : fderiv ℝ T p (vec2 1 0) = vec3 1 0 (-(p 0 ^ 2 * p 1)⁻¹) := hT0_raw
  have hT1 : fderiv ℝ T p (vec2 0 1) = vec3 0 1 (-(p 0 * p 1 ^ 2)⁻¹) := hT1_raw
  have hM0 : fderiv ℝ M p (vec2 1 0) = vec3 0 (-1) (-2 * p 0 * p 1 ^ 2) := hM0_raw
  have hM1 : fderiv ℝ M p (vec2 0 1) = vec3 (-1) 0 (-2 * p 0 ^ 2 * p 1) := hM1_raw
  have hDp_pos : 0 < D p := by dsimp [D, tzitzeicaDualDenom]; positivity
  have hTp_ne : T p ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h0
    simp only [T, tzitzeicaParam_apply, PiLp.zero_apply] at h00
    change 1 + p 0 = 0 at h00; linarith
  have hMp_ne : M p ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h0
    simp only [M, tzitzeicaNormalDir, vec3_zero, PiLp.zero_apply] at h00; linarith
  have hMp_norm_pos : 0 < ‖M p‖ := norm_pos_iff.mpr hMp_ne
  have hTp_norm_pos : 0 < ‖T p‖ := norm_pos_iff.mpr hTp_ne
  have hUC2 : ContDiffAt ℝ 2 U p :=
    ((hTC2.norm ℝ hTp_ne).inv hTp_norm_pos.ne').smul hTC2
  have hUp_int : U p ∈ interior (C : Set (EuclideanSpace ℝ (Fin 3))) := by
    have hT_int : T p ∈ interior (C : Set (EuclideanSpace ℝ (Fin 3))) := by
      refine mem_interior_nonnegOrthant_fin3.mpr ⟨?_, ?_, ?_⟩
      · change 0 < 1 + p 0; linarith
      · change 0 < 1 + p 1; linarith
      · change 0 < 1 + (p 0 * p 1)⁻¹; positivity
    exact smul_mem_interior_properCone (inv_pos.mpr hTp_norm_pos) hT_int
  have hρC2 : ContDiffAt ℝ 2 (pseudoRadialFun K) (U p) :=
    contDiffAt_pseudoRadialFun_tzitzeica hUp_int
  have hdet_TX : bE.toBasis.det (Fin.cons (T p) (fun α ↦ fderiv ℝ T p (bV α))) =
      D p / (p 0 ^ 2 * p 1 ^ 2) := by
    rw [det_cons_fin3, hbV0, hbV1, hT0, hT1]
    simp only [T, tzitzeicaParam_apply, vec3_zero, vec3_one, vec3_two]
    change (1 + p 0) * (0 * -(p 0 * p 1 ^ 2)⁻¹ - 1 * -(p 0 ^ 2 * p 1)⁻¹) -
        1 * ((1 + p 1) * -(p 0 * p 1 ^ 2)⁻¹ - 1 * (1 + (p 0 * p 1)⁻¹)) +
        0 * ((1 + p 1) * -(p 0 ^ 2 * p 1)⁻¹ - 0 * (1 + (p 0 * p 1)⁻¹)) = D p / (p 0 ^ 2 * p 1 ^ 2)
    dsimp [D, tzitzeicaDualDenom]; field_simp [hp0.ne', hp1.ne']; ring
  have hU_det : bE.toBasis.det (Fin.cons (U p) (fun α ↦ fderiv ℝ U p (bV α))) ≠ 0 := by
    have hr_diff : DifferentiableAt ℝ (fun y ↦ ‖T y‖⁻¹) p :=
      (((hTC2.norm ℝ hTp_ne).inv hTp_norm_pos.ne').differentiableAt (by norm_num))
    have hU_eq : U = fun y ↦ ‖T y‖⁻¹ • T y := rfl
    rw [hU_eq, det_cons_smul_unit bV bE hr_diff (hTC2.differentiableAt (by norm_num))
      (inv_ne_zero hTp_norm_pos.ne'), hdet_TX]
    exact mul_ne_zero (pow_ne_zero 3 (inv_ne_zero hTp_norm_pos.ne'))
      (div_ne_zero hDp_pos.ne' (mul_ne_zero (pow_ne_zero 2 hp0.ne') (pow_ne_zero 2 hp1.ne')))
  have hU_inj : Injective (fderiv ℝ U p) := by
    have hli := (linearIndependent_of_det_ne_zero_fin3 hU_det).comp Fin.succ
      (Fin.succ_injective 2)
    refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
    have hs : ∑ α : Fin 2, bV.repr v α • fderiv ℝ U p (bV α) = 0 := by
      have h := congrArg (fderiv ℝ U p) (bV.sum_repr v)
      rw [hv, map_sum] at h; simpa [map_smul] using h
    have hr := Fintype.linearIndependent_iff.mp hli (bV.repr v) hs
    rw [← bV.sum_repr v]; exact Finset.sum_eq_zero fun α _ ↦ by rw [hr α, zero_smul]
  obtain ⟨hXC2, hX_inj, hX_in_ev, hN_nor_ev, hNC1, hN_orth_ev, _, _, hcp_ev, _, hNStar_orth_ev⟩ :=
    localRadialSetup_properties salient_nonnegOrthant_fin3 interior_nonnegOrthant_fin3_nonempty
      isCPseudoCone_tzitzeicaTranslated hUC2 hU_inj
      (Eventually.of_forall tzitzeica_U_norm_eq_one) hUp_int hρC2
  have h45 := radial_correspondence_four_five salient_nonnegOrthant_fin3
    interior_nonnegOrthant_fin3_nonempty isCPseudoCone_tzitzeicaTranslated
    hUC2 hU_inj (Eventually.of_forall tzitzeica_U_norm_eq_one) hUp_int hρC2
  have hX_ev : X =ᶠ[𝓝 p] T := by
    filter_upwards [hW_open.mem_nhds ⟨hp0, hp1⟩] with q ⟨hq0, hq1⟩
    exact radialParam_tzitzeica_eq hq0 hq1
  have hN_ev_eq : N =ᶠ[𝓝 p] fun q ↦ ‖M q‖⁻¹ • M q := by
    filter_upwards [hW_open.mem_nhds ⟨hp0, hp1⟩, hN_nor_ev, hN_orth_ev, hX_in_ev, hcp_ev, h45]
      with q ⟨hq0, hq1⟩ hNq_nor hNq_orth hXq_in hcp_q h45_q
    obtain ⟨_, hTq0_raw, hTq1_raw⟩ := tzitzeicaParam_derivatives hq0 hq1
    have hTq0 : fderiv ℝ T q (vec2 1 0) = vec3 1 0 (-(q 0 ^ 2 * q 1)⁻¹) := hTq0_raw
    have hTq1 : fderiv ℝ T q (vec2 0 1) = vec3 0 1 (-(q 0 * q 1 ^ 2)⁻¹) := hTq1_raw
    have hXq_eq : X q = T q := radialParam_tzitzeica_eq hq0 hq1
    have hfX_eq : fderiv ℝ X q = fderiv ℝ T q :=
      EventuallyEq.fderiv_eq (by
        filter_upwards [hW_open.mem_nhds ⟨hq0, hq1⟩] with y ⟨hy0, hy1⟩
        exact radialParam_tzitzeica_eq hy0 hy1)
    have hMq_norm_sq : ‖M q‖ ^ 2 = q 0 ^ 4 * q 1 ^ 4 + q 0 ^ 2 + q 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_fin_three]
      simp only [M, tzitzeicaNormalDir, vec3_zero, vec3_one, vec3_two]; ring
    have hMq_pos : 0 < ‖M q‖ := norm_pos_iff.mpr fun h0 ↦ by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h0
      simp only [M, tzitzeicaNormalDir, vec3_zero, PiLp.zero_apply] at this; linarith
    have hdet_Mq : bE.toBasis.det (Fin.cons (M q)
        ![fderiv ℝ T q (vec2 1 0), fderiv ℝ T q (vec2 0 1)]) =
        -‖M q‖ ^ 2 / (q 0 ^ 2 * q 1 ^ 2) := by
      rw [det_cons_fin3, hMq_norm_sq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        hTq0, hTq1, M, tzitzeicaNormalDir, vec3_zero, vec3_one, vec3_two]
      field_simp [hq0.ne', hq1.ne']; ring
    have hdet_Mq_ne : bE.toBasis.det (Fin.cons (M q)
        ![fderiv ℝ T q (vec2 1 0), fderiv ℝ T q (vec2 0 1)]) ≠ 0 := by
      rw [hdet_Mq]
      exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hMq_pos.ne'))
        (mul_ne_zero (pow_ne_zero 2 hq0.ne') (pow_ne_zero 2 hq1.ne'))
    have hm0 : ⟪M q, fderiv ℝ T q (vec2 1 0)⟫ = 0 := by
      rw [hTq0, inner_fin_three]
      simp only [M, tzitzeicaNormalDir, vec3_zero, vec3_one, vec3_two]
      field_simp [hq0.ne', hq1.ne']; ring
    have hm1 : ⟪M q, fderiv ℝ T q (vec2 0 1)⟫ = 0 := by
      rw [hTq1, inner_fin_three]
      simp only [M, tzitzeicaNormalDir, vec3_zero, vec3_one, vec3_two]
      field_simp [hq0.ne', hq1.ne']; ring
    have hn0 : ⟪N q, fderiv ℝ T q (vec2 1 0)⟫ = 0 := by rw [← hfX_eq]; exact hNq_orth _
    have hn1 : ⟪N q, fderiv ℝ T q (vec2 0 1)⟫ = 0 := by rw [← hfX_eq]; exact hNq_orth _
    have hexp := eq_smul_of_orthogonal_fin3 (norm_pos_iff.mp hMq_pos) hdet_Mq_ne hm0 hm1 hn0 hn1
    set c := ⟪N q, M q⟫ / ‖M q‖ ^ 2
    have hc_norm : |c| * ‖M q‖ = 1 := by
      have h1 : ‖N q‖ = 1 := hNq_nor.1.norm_eq_one
      rw [hexp, norm_smul, Real.norm_eq_abs] at h1; exact h1
    have hXN_neg : ⟪X q, N q⟫ < 0 :=
      inner_radialParam_outerNormal_neg isCPseudoCone_tzitzeicaTranslated hXq_in hNq_nor.1
        hcp_q.1 h45_q.2.1
    have hXM_neg : ⟪X q, M q⟫ < 0 := by
      rw [hXq_eq, inner_fin_three]
      simp only [T, tzitzeicaParam_apply, M, tzitzeicaNormalDir, vec3_zero, vec3_one, vec3_two]
      change (1 + q 0) * (-q 1) + (1 + q 1) * (-q 0) +
        (1 + (q 0 * q 1)⁻¹) * -(q 0 ^ 2 * q 1 ^ 2) < 0
      have hcalc : (1 + q 0) * (-q 1) + (1 + q 1) * (-q 0) +
          (1 + (q 0 * q 1)⁻¹) * -(q 0 ^ 2 * q 1 ^ 2) = -D q := by
        dsimp [D, tzitzeicaDualDenom]; field_simp [hq0.ne', hq1.ne']; ring
      rw [hcalc]; linarith [show 0 < D q by dsimp [D, tzitzeicaDualDenom]; positivity]
    have hc_pos : 0 < c := by
      rw [hexp, real_inner_smul_right] at hXN_neg
      nlinarith
    have hc_eq : c = ‖M q‖⁻¹ := eq_inv_of_mul_eq_one_left ((abs_of_pos hc_pos) ▸ hc_norm)
    exact hexp.trans (by rw [hc_eq])
  have hXS_ev_eq : XStar =ᶠ[𝓝 p] tzitzeicaDualParam := by
    filter_upwards [hW_open.mem_nhds ⟨hp0, hp1⟩, h45, hN_ev_eq] with q ⟨hq0, hq1⟩ h45_q hNq_eq
    have hXq_eq : X q = T q := radialParam_tzitzeica_eq hq0 hq1
    have hXM_eq : ⟪T q, M q⟫ = -D q := by
      rw [inner_fin_three]
      simp only [T, tzitzeicaParam_apply, M, tzitzeicaNormalDir, vec3_zero, vec3_one, vec3_two]
      change (1 + q 0) * (-q 1) + (1 + q 1) * (-q 0) +
        (1 + (q 0 * q 1)⁻¹) * -(q 0 ^ 2 * q 1 ^ 2) = -D q
      dsimp [D, tzitzeicaDualDenom]; field_simp [hq0.ne', hq1.ne']; ring
    have hMq_pos : 0 < ‖M q‖ := norm_pos_iff.mpr fun h0 ↦ by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h0
      simp only [M, tzitzeicaNormalDir, vec3_zero, PiLp.zero_apply] at this; linarith
    have h45_xs : XStar q = (-⟪X q, N q⟫)⁻¹ • N q := h45_q.2.1
    rw [h45_xs, hXq_eq, hNq_eq, real_inner_smul_right, hXM_eq, smul_smul]
    have hsc : (-(‖M q‖⁻¹ * -D q))⁻¹ * ‖M q‖⁻¹ = (D q)⁻¹ := by
      have hDq_pos : 0 < D q := by dsimp [D, tzitzeicaDualDenom]; positivity
      field_simp [hMq_pos.ne', hDq_pos.ne']
    rw [hsc]; rfl
  have hXStarC2 : ContDiffAt ℝ 2 XStar p := by
    have hDC2 : ContDiffAt ℝ 2 D p := by
      let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
      let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
      change ContDiffAt ℝ 2 (fun q ↦ π₀ q ^ 2 * π₁ q ^ 2 + 3 * π₀ q * π₁ q + π₀ q + π₁ q) p
      fun_prop
    exact ((hDC2.inv hDp_pos.ne').smul hMC2).congr_of_eventuallyEq hXS_ev_eq
  have hMp_norm_sq : ‖M p‖ ^ 2 = p 0 ^ 4 * p 1 ^ 4 + p 0 ^ 2 + p 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_fin_three]
    simp only [M, tzitzeicaNormalDir, vec3_zero, vec3_one, vec3_two]; ring
  have hdet_MX : bE.toBasis.det (Fin.cons (M p) (fun α ↦ fderiv ℝ T p (bV α))) =
      -‖M p‖ ^ 2 / (p 0 ^ 2 * p 1 ^ 2) := by
    rw [det_cons_fin3, hbV0, hbV1, hT0, hT1, hMp_norm_sq]
    simp only [M, tzitzeicaNormalDir, vec3_zero, vec3_one, vec3_two]
    field_simp [hp0.ne', hp1.ne']; ring
  have hdet_MM : bE.toBasis.det (Fin.cons (M p) (fun α ↦ fderiv ℝ M p (bV α))) =
      -3 * p 0 ^ 2 * p 1 ^ 2 := by
    rw [det_cons_fin3, hbV0, hbV1, hM0, hM1]
    simp only [M, tzitzeicaNormalDir, vec3_zero, vec3_one, vec3_two]; ring
  have hfX_p : fderiv ℝ X p = fderiv ℝ T p := hX_ev.fderiv_eq
  have hfN_p : fderiv ℝ N p = fderiv ℝ (fun q ↦ ‖M q‖⁻¹ • M q) p := hN_ev_eq.fderiv_eq
  have hrM_diff : DifferentiableAt ℝ (fun y ↦ ‖M y‖⁻¹) p :=
    (((hMC2.norm ℝ hMp_ne).inv hMp_norm_pos.ne').differentiableAt (by norm_num))
  have hdet_NX : bE.toBasis.det (Fin.cons (N p) (fun α ↦ fderiv ℝ X p (bV α))) =
      -‖M p‖ / (p 0 ^ 2 * p 1 ^ 2) := by
    rw [hN_ev_eq.self_of_nhds, hfX_p]
    dsimp only
    let wM : Fin 3 → EuclideanSpace ℝ (Fin 3) := Fin.cons (M p) (fun α ↦ fderiv ℝ T p (bV α))
    have hsm : bE.toBasis.det (Fin.cons (‖M p‖⁻¹ • M p) (fun α ↦ fderiv ℝ T p (bV α))) =
        ‖M p‖⁻¹ * bE.toBasis.det wM := by
      have hup : (Fin.cons (‖M p‖⁻¹ • M p) (fun α ↦ fderiv ℝ T p (bV α)) :
          Fin 3 → EuclideanSpace ℝ (Fin 3)) = Function.update wM 0 (‖M p‖⁻¹ • M p) := by
        ext i; refine Fin.cases rfl (fun _ ↦ ?_) i; simp [wM]
      have hid : Function.update wM 0 (M p) = wM := Function.update_eq_self_iff.mpr rfl
      rw [hup, bE.toBasis.det.map_update_smul, smul_eq_mul, hid]
    rw [hsm, show bE.toBasis.det wM = _ from hdet_MX]
    field_simp [hMp_norm_pos.ne', hp0.ne', hp1.ne']
  have hdet_NN : bE.toBasis.det (Fin.cons (N p) (fun α ↦ fderiv ℝ N p (bV α))) =
      -3 * p 0 ^ 2 * p 1 ^ 2 / ‖M p‖ ^ 3 := by
    rw [hN_ev_eq.self_of_nhds, hfN_p]
    dsimp only
    rw [det_cons_smul_unit bV bE (M := M) hrM_diff
      (hMC2.differentiableAt (by norm_num)) (inv_ne_zero hMp_norm_pos.ne'), hdet_MM,
      show (2 : ℕ) + 1 = 3 from rfl]
    field_simp [hMp_norm_pos.ne']
  have hκ_val : gaussCurvature X N p = 3 * p 0 ^ 4 * p 1 ^ 4 / ‖M p‖ ^ 4 := by
    rw [gaussCurvature_eq_abs_det_cons_div bV bE hX_inj hXC2
      (hN_nor_ev.self_of_nhds.1).norm_eq_one (hNC1.differentiableAt one_ne_zero) hN_orth_ev,
      hdet_NN, hdet_NX]
    have hquot : (-3 * p 0 ^ 2 * p 1 ^ 2 / ‖M p‖ ^ 3) / (-‖M p‖ / (p 0 ^ 2 * p 1 ^ 2)) =
        3 * p 0 ^ 4 * p 1 ^ 4 / ‖M p‖ ^ 4 := by
      field_simp [hMp_norm_pos.ne', hp0.ne', hp1.ne']
    rw [hquot, abs_of_pos (by positivity)]
  have hκ_pos_p : 0 < gaussCurvature X N p := by rw [hκ_val]; positivity
  have hκ_ne : LinearMap.det (TauCeti.shapeOperator X p (N p)) ≠ 0 := by
    rw [gaussCurvature_def] at hκ_pos_p; exact abs_pos.mp hκ_pos_p
  have hXStar_inj : Injective (fderiv ℝ XStar p) := by
    have h45_p := h45.self_of_nhds
    have hXN_neg : ⟪X p, N p⟫ < 0 :=
      inner_radialParam_outerNormal_neg isCPseudoCone_tzitzeicaTranslated
        hX_in_ev.self_of_nhds hN_nor_ev.self_of_nhds.1 hcp_ev.self_of_nhds.1 h45_p.2.1
    have hXSN_neg : ⟪XStar p, U p⟫ < 0 := by
      have h1 := h45_p.2.2.2
      have hx_pos : 0 < ‖X p‖ := by rw [hX_ev.self_of_nhds]; exact hTp_norm_pos
      dsimp only [X, XStar] at h1 hx_pos ⊢; rw [h1] at hx_pos; linarith [inv_pos.mp hx_pos]
    have hden_ne : bE.toBasis.det (Fin.cons (U p) (fun α ↦ fderiv ℝ XStar p (bV α))) ≠ 0 := by
      rw [det_cons_dual_tangent_eq bV bE salient_nonnegOrthant_fin3
        interior_nonnegOrthant_fin3_nonempty isCPseudoCone_tzitzeicaTranslated
        hUC2 hU_inj (Eventually.of_forall tzitzeica_U_norm_eq_one) hUp_int hρC2 hκ_ne, hdet_NN]
      have hnn : -3 * p 0 ^ 2 * p 1 ^ 2 / ‖M p‖ ^ 3 ≠ 0 :=
        div_ne_zero (by nlinarith [mul_pos (sq_pos_of_pos hp0) (sq_pos_of_pos hp1)])
          (pow_ne_zero 3 hMp_norm_pos.ne')
      exact mul_ne_zero (div_ne_zero (pow_ne_zero _ (by norm_num))
        (mul_ne_zero hXSN_neg.ne (pow_ne_zero _ hXN_neg.ne))) hnn
    have hli := (linearIndependent_of_det_ne_zero_fin3 hden_ne).comp Fin.succ
      (Fin.succ_injective 2)
    refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
    have hs : ∑ α : Fin 2, bV.repr v α • fderiv ℝ XStar p (bV α) = 0 := by
      have h := congrArg (fderiv ℝ XStar p) (bV.sum_repr v)
      rw [hv, map_sum] at h; simpa [map_smul] using h
    have hr := Fintype.linearIndependent_iff.mp hli (bV.repr v) hs
    rw [← bV.sum_repr v]; exact Finset.sum_eq_zero fun α _ ↦ by rw [hr α, zero_smul]
  have hκStar_eq := dualGaussCurvature_eq_gaussCurvature_of_contDiffAt bV bE hXStar_inj
    hXStarC2 hU_inj (Eventually.of_forall tzitzeica_U_norm_eq_one)
    (hUC2.differentiableAt (by norm_num)) hNStar_orth_ev
  have hprod := gaussCurvature_mul_dualGaussCurvature bV bE salient_nonnegOrthant_fin3
    interior_nonnegOrthant_fin3_nonempty isCPseudoCone_tzitzeicaTranslated
    hUC2 hU_inj (Eventually.of_forall tzitzeica_U_norm_eq_one) hUp_int hρC2 hκ_ne
  have hXN_val : ⟪X p, N p⟫ = -D p / ‖M p‖ := by
    rw [hX_ev.self_of_nhds, hN_ev_eq.self_of_nhds, real_inner_smul_right, inner_fin_three]
    simp only [T, tzitzeicaParam_apply, M, tzitzeicaNormalDir, vec3_zero, vec3_one, vec3_two]
    change ‖M p‖⁻¹ * ((1 + p 0) * -p 1 + (1 + p 1) * -p 0 +
      (1 + (p 0 * p 1)⁻¹) * -(p 0 ^ 2 * p 1 ^ 2)) = -D p / ‖M p‖
    dsimp [D, tzitzeicaDualDenom]; field_simp [hMp_norm_pos.ne', hp0.ne', hp1.ne']; ring
  have hXSU_val : ⟪XStar p, U p⟫ = -‖T p‖⁻¹ := by
    have h1 := h45.self_of_nhds.2.2.2
    rw [show radialParam K U p = T p from hX_ev.self_of_nhds] at h1
    have h2 := congrArg Inv.inv h1; rw [inv_inv] at h2; linarith
  have hκStar_val : gaussCurvature XStar U p =
      D p ^ 4 / (3 * p 0 ^ 4 * p 1 ^ 4 * ‖T p‖ ^ 4) := by
    rw [← hκStar_eq]
    change gaussCurvature X N p * dualGaussCurvature bV XStar U p =
      ⟪X p, N p⟫ ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1) *
        ⟪XStar p, U p⟫ ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1) at hprod
    rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 by simp [finrank_euclideanSpace],
      hκ_val, hXN_val, hXSU_val] at hprod
    have hκ1_pos : 0 < 3 * p 0 ^ 4 * p 1 ^ 4 / ‖M p‖ ^ 4 := by positivity
    apply mul_left_cancel₀ hκ1_pos.ne'
    rw [hprod]
    have hpow_neg : (-D p / ‖M p‖) ^ 4 * (-‖T p‖⁻¹) ^ 4 =
        D p ^ 4 / (‖M p‖ ^ 4 * ‖T p‖ ^ 4) := by
      field_simp [hMp_norm_pos.ne', hTp_norm_pos.ne']
    rw [show 3 + 1 = 4 from rfl, hpow_neg]
    field_simp [hMp_norm_pos.ne', hTp_norm_pos.ne', hp0.ne', hp1.ne']
  exact ⟨hUC2, hU_inj, hUp_int, hρC2, hXStarC2, hX_ev.self_of_nhds, hN_ev_eq.self_of_nhds,
    hXS_ev_eq.self_of_nhds, hX_inj, hXC2, hN_nor_ev.mono fun _ h ↦ h.1.norm_eq_one,
    hNC1.differentiableAt one_ne_zero, hN_orth_ev, hκ_val, hκStar_val⟩

/-- **Three-dimensional affine-sphere center discrepancy witness (`c₀ ≠ 0`)**:
On the open positive quadrant $W = \{p \in \mathbb{R}^2 \mid p_0 > 0,\, p_1 > 0\}$, the translated
Tzitzéica pseudo-cone $K_3 = \mathrm{tzitzeicaTranslatedPseudoConeFinThree}$ over
$C_3 = \mathbb{R}_{\ge 0}^3$ with spherical map $U = \mathrm{tzitzeicaSphericalParam}$ satisfies:
1. All standing assumptions of Section 4 (`ContDiffAt ℝ 2 U`, `Injective (fderiv ℝ U)`,
   `‖U‖ = 1`, `U p ∈ interior C_3`, `ContDiffAt ℝ 2 (pseudoRadialFun K_3) (U p)`,
   `ContDiffAt ℝ 2 (copolarParam K_3 U) p`, and strictly positive Gauss curvatures on both
   `X = radialParam K_3 U` and `XStar = copolarParam K_3 U`).
2. `X` is an equiaffine proper Blaschke affine hypersphere on $W$ centered at $c_0 = (1, 1, 1)$
   with principal curvature $\lambda = 3^{-3/4}$.
3. Origin-based `equiaffineSupportFun X N` is not constant on $W$, and `XStar = copolarParam K_3 U`
   is neither a proper Blaschke affine hypersphere (for any center $c^* \in \mathbb{R}^3$ and
   $\lambda^* \ne 0$) nor an improper Blaschke affine hypersphere on $W$. -/
theorem tzitzeica_primal_properAffineSphere_and_copolar_not_affineSphere :
    let C := ProperCone.nonnegOrthant (Fin 3)
    let K := tzitzeicaTranslatedPseudoConeFinThree
    let U := tzitzeicaSphericalParam
    let X := radialParam K U
    let N := radialOuterNormal K U
    let XStar := copolarParam K U
    let W : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 < p 0 ∧ 0 < p 1}
    let c₀ : EuclideanSpace ℝ (Fin 3) :=
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 1, 1]
    let lam : ℝ := (3 : ℝ) ^ (-(3 : ℝ) / 4)
    let ξ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
      fun p ↦ -lam • (X p - c₀)
    let bV : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let bE : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
      EuclideanSpace.basisFun (Fin 3) ℝ
    IsOpen W ∧ W.Nonempty ∧ Convex ℝ W ∧
      IsCPseudoCone C K ∧
      (∀ p ∈ W, ContDiffAt ℝ 2 U p ∧ Injective (fderiv ℝ U p) ∧
        (∀ q, ‖U q‖ = 1) ∧ U p ∈ interior (C : Set (EuclideanSpace ℝ (Fin 3))) ∧
        ContDiffAt ℝ 2 (pseudoRadialFun K) (U p) ∧ ContDiffAt ℝ 2 XStar p ∧
        0 < gaussCurvature X N p ∧ 0 < gaussCurvature XStar U p) ∧
      (∀ p ∈ W, TauCeti.IsEquiaffineAt X ξ p) ∧
      TauCeti.IsProperAffineSphereOn X ξ W c₀ lam ∧
      (∀ p ∈ W,
        ‖bE.toBasis.det (Fin.cons (ξ p) (fun i ↦ fderiv ℝ X p (bV i)))‖ ^ 2 =
          |TauCeti.bilinFormDet bV (TauCeti.affineFundamentalForm X ξ p)|) ∧
      (¬ ∃ c : ℝ, ∀ p ∈ W, equiaffineSupportFun X N p = c) ∧
      (¬ ∃ (ξStar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
          (cStar : EuclideanSpace ℝ (Fin 3)) (lamStar : ℝ),
        TauCeti.IsProperAffineSphereOn XStar ξStar W cStar lamStar ∧
        ∀ p ∈ W,
          ‖bE.toBasis.det (Fin.cons (ξStar p) (fun i ↦ fderiv ℝ XStar p (bV i)))‖ ^ 2 =
            |TauCeti.bilinFormDet bV (TauCeti.affineFundamentalForm XStar ξStar p)|) ∧
      (¬ ∃ ξStar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3),
        (∀ p ∈ W, DifferentiableAt ℝ ξStar p) ∧
        TauCeti.IsImproperAffineSphereOn XStar ξStar W ∧
        ∀ p ∈ W,
          ‖bE.toBasis.det (Fin.cons (ξStar p) (fun i ↦ fderiv ℝ XStar p (bV i)))‖ ^ 2 =
            |TauCeti.bilinFormDet bV (TauCeti.affineFundamentalForm XStar ξStar p)|) := by
  intro C K U X N XStar W c₀ lam ξ bV bE
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)
  have hW_ne : W.Nonempty := ⟨vec2 1 1, by simp [W]⟩
  have hW_conv : Convex ℝ W := fun p hp q hq a b ha hb hab ↦ by
    obtain ⟨hp0, hp1⟩ := hp; obtain ⟨hq0, hq1⟩ := hq
    have hpos : ∀ x y : ℝ, 0 < x → 0 < y → 0 < a * x + b * y := fun x y hx hy ↦ by
      rcases ha.eq_or_lt with rfl | ha_pos
      · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hy
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb hy.le)
    exact ⟨by simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hpos _ _ hp0 hq0,
      by simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hpos _ _ hp1 hq1⟩
  have hMp_pos : ∀ {q : EuclideanSpace ℝ (Fin 2)}, 0 < q 0 → 0 < q 1 →
      0 < ‖tzitzeicaNormalDir q‖ :=
    fun {_} _ hq1 ↦ norm_pos_iff.mpr fun h0 ↦ by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h0
      simp only [tzitzeicaNormalDir, vec3_zero, PiLp.zero_apply] at this; linarith
  have hU_norm : ∀ q, ‖U q‖ = 1 := tzitzeica_U_norm_eq_one
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (by norm_num) _
  have hlam_pow4 : lam ^ 4 = (1 : ℝ) / 27 := by
    dsimp [lam]
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      show -(3 : ℝ) / 4 * ((4 : ℕ) : ℝ) = -3 by norm_num,
      show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  have hprimal_sphere := isProperAffineSphereOn_and_blaschke_of_inner_sub_center bV bE
    (X := X) (N := N) (W := W) (c₀ := c₀) (lam := lam) hlam_pos.ne' fun p hp ↦ by
    obtain ⟨_, _, _, _, _, hXp, hNp, _, hX_inj, hXC2, hN_norm, hN_diff, horth, hκ_val, _⟩ :=
      tzitzeica_local_facts hp
    obtain ⟨hp0, hp1⟩ := hp
    have hMp := hMp_pos hp0 hp1
    have hsub_inner : ⟪X p - c₀, N p⟫ = -3 * p 0 * p 1 / ‖tzitzeicaNormalDir p‖ := by
      dsimp only [X, N, K, U]
      rw [hXp, hNp, real_inner_smul_right, inner_fin_three]
      simp only [PiLp.sub_apply, tzitzeicaParam_apply, c₀, tzitzeicaNormalDir,
        vec3_zero, vec3_one, vec3_two]
      change ‖tzitzeicaNormalDir p‖⁻¹ * (((1 + p 0) - 1) * -p 1 + ((1 + p 1) - 1) * -p 0 +
        ((1 + (p 0 * p 1)⁻¹) - 1) * -(p 0 ^ 2 * p 1 ^ 2)) =
        -3 * p 0 * p 1 / ‖tzitzeicaNormalDir p‖
      field_simp [hMp.ne', hp0.ne', hp1.ne']; ring
    have hsub_ne : ⟪X p - c₀, N p⟫ ≠ 0 := by
      rw [hsub_inner]; exact div_ne_zero (by nlinarith) hMp.ne'
    have hpow : |⟪-lam • (X p - c₀), N p⟫| ^ 4 = gaussCurvature X N p := by
      rw [real_inner_smul_left, hsub_inner, abs_mul, abs_neg, abs_of_pos hlam_pos, abs_div,
        abs_of_neg (by nlinarith : -3 * p 0 * p 1 < 0), abs_of_pos hMp, mul_pow,
        hlam_pow4]
      dsimp only [X, N, K, U]; rw [hκ_val]
      field_simp [hMp.ne']; ring
    exact ⟨hX_inj, hXC2, hN_norm, hN_diff, horth, hsub_ne, hpow⟩
  have hnot_equi_const : ¬ ∃ c : ℝ, ∀ p ∈ W, equiaffineSupportFun X N p = c := by
    rintro ⟨c, hc⟩
    have eval_diag : ∀ t : ℝ, 0 < t →
        (-equiaffineSupportFun X N (vec2 t t)) ^ 4 * 3 =
          (t ^ 2 + 3 + 2 * t⁻¹) ^ 4 := fun t ht ↦ by
      obtain ⟨_, _, _, _, _, hXp, hNp, _, _, _, _, _, _, hκ_val, _⟩ :=
        tzitzeica_local_facts (p := vec2 t t) ⟨ht, ht⟩
      have hMp := hMp_pos (q := vec2 t t) ht ht
      have hXN_diag : -⟪X (vec2 t t), N (vec2 t t)⟫ =
          t ^ 2 * (t ^ 2 + 3 + 2 * t⁻¹) / ‖tzitzeicaNormalDir (vec2 t t)‖ := by
        dsimp only [X, N, K, U]
        rw [hXp, hNp, real_inner_smul_right, inner_fin_three]
        simp only [tzitzeicaParam_apply, tzitzeicaNormalDir,
          vec3_zero, vec3_one, vec3_two, vec2_zero, vec2_one]
        change -(‖tzitzeicaNormalDir (vec2 t t)‖⁻¹ * ((1 + t) * -t + (1 + t) * -t +
          (1 + (t * t)⁻¹) * -(t ^ 2 * t ^ 2))) =
          t ^ 2 * (t ^ 2 + 3 + 2 * t⁻¹) / ‖tzitzeicaNormalDir (vec2 t t)‖
        field_simp [hMp.ne', ht.ne']; ring
      have hκ_pos : 0 < gaussCurvature X N (vec2 t t) := by
        dsimp only [X, N, K, U]; rw [hκ_val]; simp only [vec2_zero, vec2_one]; positivity
      have hrpow4 : (gaussCurvature X N (vec2 t t) ^
          ((1 : ℝ) / ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) + 1))) ^ 4 =
          3 * t ^ 8 / ‖tzitzeicaNormalDir (vec2 t t)‖ ^ 4 := by
        rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 by simp [finrank_euclideanSpace],
          ← Real.rpow_natCast _ 4, ← Real.rpow_mul hκ_pos.le,
          show (1 : ℝ) / (((3 : ℕ) : ℝ) + 1) * ((4 : ℕ) : ℝ) = 1 by norm_num,
          Real.rpow_one]
        dsimp only [X, N, K, U]; rw [hκ_val]
        simp only [vec2_zero, vec2_one]; ring
      rw [equiaffineSupportFun_def, ← neg_div, div_pow, hrpow4, hXN_diag]
      field_simp [hMp.ne', ht.ne']
    have h1 := eval_diag 1 one_pos
    have h2 := eval_diag 2 two_pos
    rw [hc (vec2 1 1) ⟨one_pos, one_pos⟩] at h1
    rw [hc (vec2 2 2) ⟨two_pos, two_pos⟩] at h2
    have heq_num : (1 ^ 2 + 3 + 2 * (1 : ℝ)⁻¹) ^ 4 = (2 ^ 2 + 3 + 2 * (2 : ℝ)⁻¹) ^ 4 :=
      h1.symm.trans h2
    norm_num at heq_num
  have hdual_diag : ∀ (ξStar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
      (htrans : ∀ p ∈ W, TauCeti.IsTransversalAt XStar ξStar p)
      (hvol : ∀ p ∈ W,
        ‖bE.toBasis.det (Fin.cons (ξStar p) (fun i ↦ fderiv ℝ XStar p (bV i)))‖ ^ 2 =
          |TauCeti.bilinFormDet bV (TauCeti.affineFundamentalForm XStar ξStar p)|)
      (t : ℝ) (ht : 0 < t),
      |t ^ 2 * ⟪(3 : ℝ) ^ ((1 : ℝ) / 4) • ξStar (vec2 t t), tzitzeicaParam (vec2 t t)⟫| =
        t ^ 4 + 3 * t ^ 2 + 2 * t := by
    intro ξStar htrans hvol t ht
    have hpt : vec2 t t ∈ W := ⟨ht, ht⟩
    obtain ⟨hUC2, hU_inj, hUp_int, hρC2, hXStarC2, _, _, _, _, _, _, _, _, _, hκStar_val⟩ :=
      tzitzeica_local_facts hpt
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hNStar_orth_ev⟩ :=
      localRadialSetup_properties salient_nonnegOrthant_fin3 interior_nonnegOrthant_fin3_nonempty
        isCPseudoCone_tzitzeicaTranslated hUC2 hU_inj (Eventually.of_forall hU_norm) hUp_int hρC2
    obtain ⟨_, hpow⟩ := abs_inner_normal_pow_eq_gaussCurvature_of_blaschke bV bE
      (htrans (vec2 t t) hpt) hXStarC2 (Eventually.of_forall hU_norm)
      (hUC2.differentiableAt (by norm_num)) hNStar_orth_ev (hvol (vec2 t t) hpt)
    set Tt := tzitzeicaParam (vec2 t t)
    have hTt_pos : 0 < ‖Tt‖ := norm_pos_iff.mpr fun h0 ↦ by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h0
      simp only [Tt, tzitzeicaParam_apply, vec2_zero, PiLp.zero_apply] at this
      change 1 + t = 0 at this; linarith
    have hc3_pos : 0 < (3 : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by norm_num) _
    have hc3_pow4 : ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = 3 := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
        show (1 : ℝ) / 4 * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    have hD_diag : tzitzeicaDualDenom (vec2 t t) = t ^ 4 + 3 * t ^ 2 + 2 * t := by
      dsimp [tzitzeicaDualDenom]; ring
    have hlhs4 : |t ^ 2 * ⟪(3 : ℝ) ^ ((1 : ℝ) / 4) • ξStar (vec2 t t), Tt⟫| ^ 4 =
        (t ^ 4 + 3 * t ^ 2 + 2 * t) ^ 4 := by
      have hU_apply : U (vec2 t t) = ‖Tt‖⁻¹ • Tt := rfl
      have hκ_eq : gaussCurvature XStar U (vec2 t t) =
          tzitzeicaDualDenom (vec2 t t) ^ 4 /
            (3 * (vec2 t t) 0 ^ 4 * (vec2 t t) 1 ^ 4 * ‖Tt‖ ^ 4) := hκStar_val
      rw [show 2 + 2 = 4 from rfl, hU_apply, real_inner_smul_right, abs_mul, abs_inv, abs_norm,
        mul_pow, inv_pow, hκ_eq, hD_diag] at hpow
      simp only [vec2_zero, vec2_one] at hpow
      have hclear : 3 * t ^ 8 * |⟪ξStar (vec2 t t), Tt⟫| ^ 4 =
          (t ^ 4 + 3 * t ^ 2 + 2 * t) ^ 4 := by
        have hmul := congrArg (fun z : ℝ ↦ z * (3 * t ^ 8 * ‖Tt‖ ^ 4)) hpow
        field_simp [hTt_pos.ne', ht.ne'] at hmul
        linear_combination (norm := ring) t ^ 4 * hmul
      rw [real_inner_smul_left, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos ht),
        abs_of_pos hc3_pos, mul_pow, mul_pow, hc3_pow4]
      linear_combination hclear
    exact (pow_left_inj₀ (abs_nonneg _) (by positivity) (by norm_num : 4 ≠ 0)).mp hlhs4
  have hnot_proper_dual :
      ¬ ∃ (ξStar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
          (cStar : EuclideanSpace ℝ (Fin 3)) (lamStar : ℝ),
        TauCeti.IsProperAffineSphereOn XStar ξStar W cStar lamStar ∧
        ∀ p ∈ W,
          ‖bE.toBasis.det (Fin.cons (ξStar p) (fun i ↦ fderiv ℝ XStar p (bV i)))‖ ^ 2 =
            |TauCeti.bilinFormDet bV (TauCeti.affineFundamentalForm XStar ξStar p)| := by
    rintro ⟨ξStar, cStar, lamStar, hsphere, hvol⟩
    set s : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 4) * lamStar
    refine no_cubic_abs_match_tzitzeica (k := s * (1 + cStar 0 + cStar 1 + cStar 2))
      (a := s * (cStar 0 + cStar 1)) (b := s * cStar 2) fun t ht ↦ ?_
    have hd := hdual_diag ξStar (fun p hp ↦ hsphere.isTransversalAt hp) hvol t ht
    have hpt : vec2 t t ∈ W := ⟨ht, ht⟩
    obtain ⟨_, _, _, _, _, _, _, hXSp, _, _, _, _, _, _, _⟩ := tzitzeica_local_facts hpt
    have hpair : ⟪XStar (vec2 t t), tzitzeicaParam (vec2 t t)⟫ = -1 := by
      dsimp only [XStar, K, U]; rw [hXSp, inner_fin_three]
      simp only [tzitzeicaDualParam_apply, tzitzeicaParam_apply, PiLp.smul_apply, vec2_zero,
        vec2_one, smul_eq_mul]
      change (t ^ 2 * t ^ 2 + 3 * t * t + t + t)⁻¹ * (-t) * (1 + t) +
        (t ^ 2 * t ^ 2 + 3 * t * t + t + t)⁻¹ * (-t) * (1 + t) +
        (t ^ 2 * t ^ 2 + 3 * t * t + t + t)⁻¹ * -(t ^ 2 * t ^ 2) * (1 + (t * t)⁻¹) = -1
      have hden_pos : 0 < t ^ 2 * t ^ 2 + 3 * t * t + t + t := by positivity
      field_simp [hden_pos.ne', ht.ne']; ring
    have hexpr : t ^ 2 * ⟪(3 : ℝ) ^ ((1 : ℝ) / 4) • ξStar (vec2 t t), tzitzeicaParam (vec2 t t)⟫ =
        s * (1 + cStar 0 + cStar 1 + cStar 2) * t ^ 2 + s * (cStar 0 + cStar 1) * t ^ 3 +
          s * cStar 2 := by
      rw [hsphere.normal_eq hpt, real_inner_smul_left, neg_smul, inner_neg_left,
        real_inner_smul_left, inner_sub_left, hpair, inner_fin_three]
      simp only [tzitzeicaParam_apply, vec2_zero, vec2_one]
      change t ^ 2 * ((3 : ℝ) ^ ((1 : ℝ) / 4) *
        -(lamStar * (-1 - (cStar 0 * (1 + t) + cStar 1 * (1 + t) + cStar 2 * (1 + (t * t)⁻¹))))) = _
      dsimp [s]; field_simp [ht.ne']; ring
    rwa [hexpr] at hd
  have hnot_improper_dual :
      ¬ ∃ ξStar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3),
        (∀ p ∈ W, DifferentiableAt ℝ ξStar p) ∧
        TauCeti.IsImproperAffineSphereOn XStar ξStar W ∧
        ∀ p ∈ W,
          ‖bE.toBasis.det (Fin.cons (ξStar p) (fun i ↦ fderiv ℝ XStar p (bV i)))‖ ^ 2 =
            |TauCeti.bilinFormDet bV (TauCeti.affineFundamentalForm XStar ξStar p)| := by
    rintro ⟨ξStar, hξ_diff, himp, hvol⟩
    obtain ⟨n₀, hn₀⟩ := (TauCeti.isImproperAffineSphereOn_iff_exists_const hW_ne hW_open hW_conv
      (fun p hp ↦ himp.isTransversalAt hp) hξ_diff).mp himp
    let m₀ : EuclideanSpace ℝ (Fin 3) := (3 : ℝ) ^ ((1 : ℝ) / 4) • n₀
    refine no_cubic_abs_match_tzitzeica (k := m₀ 0 + m₀ 1 + m₀ 2)
      (a := m₀ 0 + m₀ 1) (b := m₀ 2) fun t ht ↦ ?_
    have hd := hdual_diag ξStar (fun p hp ↦ himp.isTransversalAt hp) hvol t ht
    have hexpr : t ^ 2 * ⟪(3 : ℝ) ^ ((1 : ℝ) / 4) • ξStar (vec2 t t), tzitzeicaParam (vec2 t t)⟫ =
        (m₀ 0 + m₀ 1 + m₀ 2) * t ^ 2 + (m₀ 0 + m₀ 1) * t ^ 3 + m₀ 2 := by
      rw [hn₀ (vec2 t t) ⟨ht, ht⟩]
      change t ^ 2 * ⟪m₀, tzitzeicaParam (vec2 t t)⟫ = _
      rw [inner_fin_three]; simp only [tzitzeicaParam_apply, vec2_zero, vec2_one]
      change t ^ 2 * (m₀ 0 * (1 + t) + m₀ 1 * (1 + t) + m₀ 2 * (1 + (t * t)⁻¹)) = _
      field_simp [ht.ne']; ring
    rwa [hexpr] at hd
  have hstanding : ∀ p ∈ W, ContDiffAt ℝ 2 U p ∧ Injective (fderiv ℝ U p) ∧
      (∀ q, ‖U q‖ = 1) ∧ U p ∈ interior (C : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ContDiffAt ℝ 2 (pseudoRadialFun K) (U p) ∧ ContDiffAt ℝ 2 XStar p ∧
      0 < gaussCurvature X N p ∧ 0 < gaussCurvature XStar U p := fun p hp ↦ by
    obtain ⟨hUC2, hU_inj, hUp_int, hρC2, hXStarC2, _, _, _, _, _, _, _, _, hκ_val, hκStar_val⟩ :=
      tzitzeica_local_facts hp
    obtain ⟨hp0, hp1⟩ := hp
    have hMp := hMp_pos hp0 hp1
    have hTp_pos : 0 < ‖tzitzeicaParam p‖ := norm_pos_iff.mpr fun h0 ↦ by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h0
      simp only [tzitzeicaParam_apply, PiLp.zero_apply] at this
      change 1 + p 0 = 0 at this; linarith
    have hDp_pos : 0 < tzitzeicaDualDenom p := by dsimp [tzitzeicaDualDenom]; positivity
    exact ⟨hUC2, hU_inj, hU_norm, hUp_int, hρC2, hXStarC2,
      by dsimp only [X, N, K, U]; rw [hκ_val]; positivity,
      by dsimp only [XStar, K, U]; rw [hκStar_val]; positivity⟩
  exact ⟨hW_open, hW_ne, hW_conv, isCPseudoCone_tzitzeicaTranslated, hstanding,
    hprimal_sphere.1, hprimal_sphere.2.1, hprimal_sphere.2.2, hnot_equi_const,
    hnot_proper_dual, hnot_improper_dual⟩

end TzitzeicaSectionFourCounterexample

end Papers.arxiv_2407_17320
