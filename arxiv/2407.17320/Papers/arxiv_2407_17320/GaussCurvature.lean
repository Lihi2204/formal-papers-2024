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

public import Papers.arxiv_2407_17320.RadialParametrization
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Gauss Curvature Reciprocity

Formalizes the dual determinant identities, dual Gauss curvature
positivity, the Gauss curvature product identity, equiaffine support reciprocity,
and reciprocity of constant equiaffine support functions from Section 4 (`\label{sec4}`,
lines 273–284 and 331–356) of Rolf Schneider, *"The copolarity of pseudo-cones"*
(`arXiv:2407.17320v1`).

## Main declarations

- `det_cons_dual_normal_eq`, `det_cons_dual_tangent_eq`, `dualGaussCurvature_pos`,
  `gaussCurvature_mul_dualGaussCurvature`, `equiaffineSupportFun_mul_dualEquiaffineSupportFun`,
  `dualEquiaffineSupportFun_eq_inv_of_const`.

## Source correspondence

Source preprint: `arXiv:2407.17320v1` (`main.tex`).
- `\label{4.9}` (lines 331–343): `det_cons_dual_normal_eq`.
- `\label{4.10}` (lines 345–353): `det_cons_dual_tangent_eq`.
- Curvature product and `\label{4.1}` (lines 274–276, 281, and 354–356):
  `dualGaussCurvature_pos`, `gaussCurvature_mul_dualGaussCurvature`,
  `equiaffineSupportFun_mul_dualEquiaffineSupportFun`, `dualEquiaffineSupportFun_eq_inv_of_const`.

## Formalization Notes

The proof of `\label{4.10}` (`det_cons_dual_tangent_eq`) uses the repaired plus sign in
`fderiv_copolarParam_eq`; the normal multiple cancels in the determinant, so
`\label{4.10}` and `\label{4.1}` hold as stated. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2407_17320

open Convex Filter Function Metric Set Topology
open scoped Pointwise RealInnerProductSpace

/-! ### Main Gauss curvature duality and affine hypersphere theorems -/

section GaussCurvatureDualityAndAffineSpheres

private lemma update_fin_cons_zero {m : ℕ} {α : Type*} (x₀ y : α) (w : Fin m → α) :
    Function.update (Fin.cons x₀ w : Fin (m + 1) → α) 0 y = Fin.cons y w := by
  ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

private lemma det_cons_smul_all {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (bE : OrthonormalBasis (Fin (m + 1)) ℝ E) (r : ℝ)
    (u : Fin (m + 1) → E) :
    bE.toBasis.det (fun i ↦ r • u i) = r ^ (m + 1) * bE.toBasis.det u := by
  simpa using bE.toBasis.det.map_smul_univ (fun _ : Fin (m + 1) ↦ r) u

private lemma det_cons_smul_head {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (bE : OrthonormalBasis (Fin (m + 1)) ℝ E) (c : ℝ) (x₀ : E)
    (w : Fin m → E) :
    bE.toBasis.det (Fin.cons (c • x₀) w) = c * bE.toBasis.det (Fin.cons x₀ w) := by
  rw [← update_fin_cons_zero x₀ (c • x₀) w, bE.toBasis.det.map_update_smul, smul_eq_mul,
    update_fin_cons_zero]

private lemma det_cons_sub_smul {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (bE : OrthonormalBasis (Fin (m + 1)) ℝ E) (x₀ : E)
    (w : Fin m → E) (c : Fin m → ℝ) :
    bE.toBasis.det (Fin.cons x₀ (fun α ↦ w α - c α • x₀)) =
      bE.toBasis.det (Fin.cons x₀ w) := by
  suffices h : ∀ k : ℕ, k ≤ m →
      bE.toBasis.det (Fin.cons x₀ (fun α : Fin m ↦ if α.1 < k then w α else w α - c α • x₀)) =
        bE.toBasis.det (Fin.cons x₀ (fun α : Fin m ↦ w α - c α • x₀)) by
    have hm := h m le_rfl
    have heq : (fun α : Fin m ↦ if α.1 < m then w α else w α - c α • x₀) = w :=
      funext fun α ↦ ite_eq_left_iff.mpr fun hlt ↦ absurd α.2 hlt
    rw [heq] at hm; exact hm.symm
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < m := Nat.lt_of_succ_le hk
    let α₀ : Fin m := ⟨k, hk_lt⟩
    let fk : Fin m → E := fun α ↦ if α.1 < k then w α else w α - c α • x₀
    let fk1 : Fin m → E := fun α ↦ if α.1 < k + 1 then w α else w α - c α • x₀
    have hupd1 : (Fin.cons x₀ fk1 : Fin (m + 1) → E) =
        Function.update (Fin.cons x₀ fk : Fin (m + 1) → E) (Fin.succ α₀) (w α₀) := by
      ext i; refine Fin.cases ?_ (fun α ↦ ?_) i
      · simp [Function.update_of_ne (Fin.succ_ne_zero α₀).symm]
      · simp only [Fin.cons_succ, Function.update_apply, Fin.succ_inj, fk, fk1, α₀]
        by_cases hα : α = ⟨k, hk_lt⟩
        · subst hα; simp
        · simp [hα, Nat.lt_succ_iff_lt_or_eq.trans (or_iff_left fun h ↦ hα (Fin.ext h))]
    have hupd0 : (Fin.cons x₀ fk : Fin (m + 1) → E) =
        Function.update (Fin.cons x₀ fk : Fin (m + 1) → E) (Fin.succ α₀) (w α₀ - c α₀ • x₀) := by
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
    rw [bE.toBasis.det.map_update_sub, bE.toBasis.det.map_update_smul, hzero, smul_eq_mul,
      mul_zero, sub_zero]

private lemma det_cons_sum_smul_eq_zero {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (bE : OrthonormalBasis (Fin (m + 1)) ℝ E)
    (w : Fin m → E) (c : Fin m → ℝ) (s : Finset (Fin m)) :
    bE.toBasis.det (Fin.cons (∑ α ∈ s, c α • w α) w) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ← update_fin_cons_zero (0 : E) 0 w, bE.toBasis.det.map_update_zero]
  | @insert α s' hα ih =>
    have hdup : bE.toBasis.det
        (Function.update (Fin.cons (0 : E) w : Fin (m + 1) → E) 0 (w α)) = 0 :=
      bE.toBasis.det.map_eq_zero_of_eq _ (i := 0) (j := Fin.succ α)
        (by simp) (Fin.succ_ne_zero α).symm
    rw [Finset.sum_insert hα, ← update_fin_cons_zero (0 : E) _ w, bE.toBasis.det.map_update_add,
      bE.toBasis.det.map_update_smul, smul_eq_mul, hdup, mul_zero, zero_add,
      update_fin_cons_zero, ih]

private lemma linearIndependent_of_det_ne_zero {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (bE : OrthonormalBasis ι ℝ E)
    {w : ι → E} (hw : bE.toBasis.det w ≠ 0) : LinearIndependent ℝ w := by
  by_contra hli; rw [Fintype.not_linearIndependent_iff] at hli
  obtain ⟨c, hsum, i₀, hi₀⟩ := hli
  have hzero : bE.toBasis.det (Function.update w i₀ (∑ i : ι, c i • w i)) = 0 := by
    rw [hsum]; exact bE.toBasis.det.map_update_zero w i₀
  have hrest : ∀ s : Finset ι, i₀ ∉ s →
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

private lemma det_cons_pos_eq_inner_mul_det_cons_normal {m : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (bV : Module.Basis (Fin m) ℝ V) (bE : OrthonormalBasis (Fin (m + 1)) ℝ E)
    {X N : V → E} {p : V} (hX_inj : Injective (fderiv ℝ X p)) (hN_norm : ‖N p‖ = 1)
    (horth : ∀ α : Fin m, ⟪N p, fderiv ℝ X p (bV α)⟫ = 0) (z : E) :
    bE.toBasis.det (Fin.cons z (fun α ↦ fderiv ℝ X p (bV α))) =
      ⟪z, N p⟫ * bE.toBasis.det (Fin.cons (N p) (fun α ↦ fderiv ℝ X p (bV α))) := by
  obtain ⟨hden_ne, _⟩ := det_cons_ne_zero_of_unit_orthogonal bV bE hX_inj hN_norm horth
  have hprod := det_cons_mul_det_cons_of_orth_right bE (N p) z
    (fun α ↦ fderiv ℝ X p (bV α)) (fun α ↦ fderiv ℝ X p (bV α)) horth
  conv_rhs at hprod => rw [← firstFundFormMatrix_def]
  rw [← det_cons_sq_eq_det_firstFundFormMatrix bV bE hN_norm horth, sq, mul_comm,
    real_inner_comm, ← mul_assoc] at hprod
  exact mul_right_cancel₀ hden_ne hprod

/-- **Dual normal determinant identity**:
`det(N*, N*₁, …, N*ₘ) = ‖X‖^{-n} ⟪X, N⟫ det(N, X₁, …, Xₘ)`. -/
theorem det_cons_dual_normal_eq {m : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (bV : Module.Basis (Fin m) ℝ V) (bE : OrthonormalBasis (Fin (m + 1)) ℝ E)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {U : V → E} {p : V} (hUC2 : ContDiffAt ℝ 2 U p) (hU_inj : Injective (fderiv ℝ U p))
    (hU_sph : ∀ᶠ q in 𝓝 p, ‖U q‖ = 1) (hUp : U p ∈ interior (C : Set E))
    (hρC2 : ContDiffAt ℝ 2 (pseudoRadialFun K) (U p)) :
    let X := radialParam K U; let N := radialOuterNormal K U; let NStar := U
    bE.toBasis.det (Fin.cons (NStar p) (fun α ↦ fderiv ℝ NStar p (bV α))) =
      ‖X p‖ ^ (-(Module.finrank ℝ E : ℤ)) * ⟪X p, N p⟫ *
        bE.toBasis.det (Fin.cons (N p) (fun α ↦ fderiv ℝ X p (bV α))) := by
  intro X N NStar
  obtain ⟨_, hX_inj, _, hN_nor_ev, _, hN_orth_ev, _, _, _, _, _⟩ :=
    localRadialSetup_properties hsal hint hK hUC2 hU_inj hU_sph hUp hρC2
  have h45 := radial_correspondence_four_five hsal hint hK hUC2 hU_inj hU_sph hUp hρC2
  have hdimE : Module.finrank ℝ E = m + 1 := by
    rw [Module.finrank_eq_card_basis bE.toBasis, Fintype.card_fin]
  have hvec : Fin.cons (NStar p) (fun α ↦ fderiv ℝ NStar p (bV α)) =
      fun i : Fin (m + 1) ↦ ‖X p‖⁻¹ •
        (Fin.cons (X p) (fun α ↦ fderiv ℝ X p (bV α) -
          (⟪X p, fderiv ℝ X p (bV α)⟫ / ‖X p‖ ^ 2) • X p) : Fin (m + 1) → E) i := by
    ext i; refine Fin.cases h45.self_of_nhds.1 (fun α ↦ ?_) i
    exact fderiv_dualOuterNormal_eq hsal hint hK hUC2 hU_inj hU_sph hUp hρC2 (bV α)
  rw [hvec, det_cons_smul_all, det_cons_sub_smul,
    show (‖X p‖⁻¹) ^ (m + 1) = ‖X p‖ ^ (-(Module.finrank ℝ E : ℤ)) by
      rw [hdimE, zpow_neg, zpow_natCast, inv_pow],
    det_cons_pos_eq_inner_mul_det_cons_normal bV bE hX_inj
      (hN_nor_ev.self_of_nhds.1).norm_eq_one (fun α ↦ hN_orth_ev.self_of_nhds (bV α)) (X p)]
  ring

/-- **Dual tangent determinant identity**:
`det(N*, X*₁, …, X*ₘ) = (-1)^n / (⟪X*, N*⟫ ⟪X, N⟫^n) * det(N, N₁, …, Nₘ)`. -/
theorem det_cons_dual_tangent_eq {m : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (bV : Module.Basis (Fin m) ℝ V) (bE : OrthonormalBasis (Fin (m + 1)) ℝ E)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {U : V → E} {p : V} (hUC2 : ContDiffAt ℝ 2 U p) (hU_inj : Injective (fderiv ℝ U p))
    (hU_sph : ∀ᶠ q in 𝓝 p, ‖U q‖ = 1) (hUp : U p ∈ interior (C : Set E))
    (hρC2 : ContDiffAt ℝ 2 (pseudoRadialFun K) (U p))
    (hκ : LinearMap.det (TauCeti.shapeOperator (radialParam K U) p
      (radialOuterNormal K U p)) ≠ 0) :
    let X := radialParam K U; let N := radialOuterNormal K U
    let XStar := copolarParam K U; let NStar := U
    bE.toBasis.det (Fin.cons (NStar p) (fun α ↦ fderiv ℝ XStar p (bV α))) =
      (-1 : ℝ) ^ Module.finrank ℝ E /
        (⟪XStar p, NStar p⟫ * ⟪X p, N p⟫ ^ Module.finrank ℝ E) *
        bE.toBasis.det (Fin.cons (N p) (fun α ↦ fderiv ℝ N p (bV α))) := by
  intro X N XStar NStar
  obtain ⟨hXC2, hX_inj, hX_in_ev, hN_nor_ev, hNC1, hN_orth_ev, _, _, hcp_ev, _, hNStar_orth_ev⟩ :=
    localRadialSetup_properties hsal hint hK hUC2 hU_inj hU_sph hUp hρC2
  have h45 := radial_correspondence_four_five hsal hint hK hUC2 hU_inj hU_sph hUp hρC2
  have hN_norm_ev : ∀ᶠ q in 𝓝 p, ‖N q‖ = 1 := hN_nor_ev.mono fun _ h ↦ h.1.norm_eq_one
  have hdimE : Module.finrank ℝ E = m + 1 := by
    rw [Module.finrank_eq_card_basis bE.toBasis, Fintype.card_fin]
  have hXN_ne : ⟪X p, N p⟫ ≠ 0 :=
    (inner_radialParam_outerNormal_neg hK hX_in_ev.self_of_nhds hN_nor_ev.self_of_nhds.1
      hcp_ev.self_of_nhds.1 h45.self_of_nhds.2.1).ne
  let w : Fin (m + 1) → E := Fin.cons (XStar p) (fun α ↦ fderiv ℝ XStar p (bV α))
  have hw_vec : w = fun i : Fin (m + 1) ↦ (-⟪X p, N p⟫)⁻¹ •
      (Fin.cons (N p) (fun α ↦ fderiv ℝ N p (bV α) -
        (-(⟪X p, fderiv ℝ N p (bV α)⟫ / (-⟪X p, N p⟫))) • N p) : Fin (m + 1) → E) i := by
    ext i; refine Fin.cases h45.self_of_nhds.2.1 (fun α ↦ ?_) i
    dsimp only [w, X, N, XStar]
    rw [Fin.cons_succ, fderiv_copolarParam_eq hsal hint hK hUC2 hU_inj hU_sph hUp hρC2 (bV α),
      Fin.cons_succ, neg_smul, sub_neg_eq_add]
  have hw_det : bE.toBasis.det w = (-⟪X p, N p⟫)⁻¹ ^ (m + 1) *
      bE.toBasis.det (Fin.cons (N p) (fun α ↦ fderiv ℝ N p (bV α))) := by
    rw [hw_vec, det_cons_smul_all, det_cons_sub_smul]
  have hNN_ne : bE.toBasis.det (Fin.cons (N p) (fun α ↦ fderiv ℝ N p (bV α))) ≠ 0 := by
    have hrat := det_cons_normal_div_det_cons_tangent bV bE hX_inj hN_norm_ev.self_of_nhds
      fun α ↦ hN_orth_ev.self_of_nhds (bV α)
    rw [← det_shapeOperator_eq_signedGaussCurvature bV hX_inj hXC2
      (hNC1.differentiableAt one_ne_zero) hN_orth_ev] at hrat
    intro h0; rw [h0, zero_div] at hrat
    exact mul_ne_zero (pow_ne_zero m (by norm_num)) hκ hrat.symm
  have hw_li : LinearIndependent ℝ w := linearIndependent_of_det_ne_zero bE <| by
    rw [hw_det]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (neg_ne_zero.mpr hXN_ne))) hNN_ne
  let bw : Module.Basis (Fin (m + 1)) ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank hw_li (by simp [hdimE])
  have hNStar_expand : NStar p = bw.repr (NStar p) 0 • XStar p +
      ∑ α : Fin m, bw.repr (NStar p) (Fin.succ α) • fderiv ℝ XStar p (bV α) := by
    have hsum := bw.sum_repr (NStar p); rw [Fin.sum_univ_succ] at hsum
    simpa [bw, coe_basisOfLinearIndependentOfCardEqFinrank, w] using hsum.symm
  have hcoeff0 : bw.repr (NStar p) 0 = (⟪XStar p, NStar p⟫)⁻¹ := by
    have h1 := congrArg (fun z ↦ ⟪z, NStar p⟫) hNStar_expand
    rw [real_inner_self_eq_norm_sq, hU_sph.self_of_nhds, one_pow, inner_add_left,
      real_inner_smul_left, sum_inner, Finset.sum_eq_zero fun α _ ↦ by
        rw [real_inner_smul_left, real_inner_comm, hNStar_orth_ev.self_of_nhds (bV α), mul_zero],
      add_zero] at h1
    exact eq_inv_of_mul_eq_one_left h1.symm
  have hcons_NStar : bE.toBasis.det (Fin.cons (NStar p) (fun α ↦ fderiv ℝ XStar p (bV α))) =
      bw.repr (NStar p) 0 * bE.toBasis.det w := by
    have hupd : (Fin.cons (NStar p) (fun α ↦ fderiv ℝ XStar p (bV α)) : Fin (m + 1) → E) =
        Function.update w 0 (NStar p) := (update_fin_cons_zero (XStar p) (NStar p) _).symm
    rw [hupd]; conv_lhs => rw [hNStar_expand]
    rw [bE.toBasis.det.map_update_add, bE.toBasis.det.map_update_smul, smul_eq_mul,
      update_fin_cons_zero, update_fin_cons_zero, det_cons_sum_smul_eq_zero, add_zero]
  rw [hcons_NStar, hcoeff0, hw_det, hdimE,
    show (-⟪X p, N p⟫)⁻¹ ^ (m + 1) = (-1 : ℝ) ^ (m + 1) / ⟪X p, N p⟫ ^ (m + 1) by
      rw [inv_neg, neg_eq_neg_one_mul, mul_pow, inv_pow, div_eq_mul_inv]]
  ring

private lemma radial_setup_nondeg_facts {m : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (bV : Module.Basis (Fin m) ℝ V) (bE : OrthonormalBasis (Fin (m + 1)) ℝ E)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {U : V → E} {p : V} (hUC2 : ContDiffAt ℝ 2 U p) (hU_inj : Injective (fderiv ℝ U p))
    (hU_sph : ∀ᶠ q in 𝓝 p, ‖U q‖ = 1) (hUp : U p ∈ interior (C : Set E))
    (hρC2 : ContDiffAt ℝ 2 (pseudoRadialFun K) (U p))
    (hκ : LinearMap.det (TauCeti.shapeOperator (radialParam K U) p
      (radialOuterNormal K U p)) ≠ 0) :
    let X := radialParam K U; let N := radialOuterNormal K U
    let XStar := copolarParam K U; let NStar := U
    0 < ‖X p‖ ∧ ⟪X p, N p⟫ < 0 ∧ ⟪XStar p, NStar p⟫ < 0 ∧
      bE.toBasis.det (Fin.cons (N p) (fun α ↦ fderiv ℝ X p (bV α))) ≠ 0 ∧
      bE.toBasis.det (Fin.cons (N p) (fun α ↦ fderiv ℝ N p (bV α))) ≠ 0 ∧
      bE.toBasis.det (Fin.cons (NStar p) (fun α ↦ fderiv ℝ XStar p (bV α))) ≠ 0 := by
  intro X N XStar NStar
  obtain ⟨hXC2, hX_inj, hX_in_ev, hN_nor_ev, hNC1, hN_orth_ev, _, _, hcp_ev, _, _⟩ :=
    localRadialSetup_properties hsal hint hK hUC2 hU_inj hU_sph hUp hρC2
  have h45 := radial_correspondence_four_five hsal hint hK hUC2 hU_inj hU_sph hUp hρC2
  have hN_norm_ev : ∀ᶠ q in 𝓝 p, ‖N q‖ = 1 := hN_nor_ev.mono fun _ h ↦ h.1.norm_eq_one
  have hx_pos : 0 < ‖X p‖ := norm_pos_iff.mpr hcp_ev.self_of_nhds.1.ne_zero.1
  have hXN_neg : ⟪X p, N p⟫ < 0 :=
    inner_radialParam_outerNormal_neg hK hX_in_ev.self_of_nhds hN_nor_ev.self_of_nhds.1
      hcp_ev.self_of_nhds.1 h45.self_of_nhds.2.1
  have hXSN_neg : ⟪XStar p, NStar p⟫ < 0 := by
    have h1 := h45.self_of_nhds.2.2.2; have hx' := hx_pos
    dsimp only [X, N, XStar, NStar] at h1 hx' ⊢; rw [h1] at hx'; linarith [inv_pos.mp hx']
  obtain ⟨hNX_ne, _⟩ := det_cons_ne_zero_of_unit_orthogonal bV bE hX_inj
    hN_norm_ev.self_of_nhds fun α ↦ hN_orth_ev.self_of_nhds (bV α)
  have hNN_ne : bE.toBasis.det (Fin.cons (N p) (fun α ↦ fderiv ℝ N p (bV α))) ≠ 0 := by
    have hrat := det_cons_normal_div_det_cons_tangent bV bE hX_inj hN_norm_ev.self_of_nhds
      fun α ↦ hN_orth_ev.self_of_nhds (bV α)
    rw [← det_shapeOperator_eq_signedGaussCurvature bV hX_inj hXC2
      (hNC1.differentiableAt one_ne_zero) hN_orth_ev] at hrat
    intro h0; rw [h0, zero_div] at hrat
    exact mul_ne_zero (pow_ne_zero m (by norm_num)) hκ hrat.symm
  have hden_ne : bE.toBasis.det (Fin.cons (NStar p) (fun α ↦ fderiv ℝ XStar p (bV α))) ≠ 0 := by
    rw [det_cons_dual_tangent_eq bV bE hsal hint hK hUC2 hU_inj hU_sph hUp hρC2 hκ]
    exact mul_ne_zero (div_ne_zero (pow_ne_zero _ (by norm_num))
      (mul_ne_zero hXSN_neg.ne (pow_ne_zero _ hXN_neg.ne))) hNN_ne
  exact ⟨hx_pos, hXN_neg, hXSN_neg, hNX_ne, hNN_ne, hden_ne⟩

/-- **Dual Gauss curvature positivity**: under `hκ ≠ 0`, `0 < dualGaussCurvature bV XStar NStar p`.
-/
theorem dualGaussCurvature_pos {m : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (bV : Module.Basis (Fin m) ℝ V) (bE : OrthonormalBasis (Fin (m + 1)) ℝ E)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {U : V → E} {p : V} (hUC2 : ContDiffAt ℝ 2 U p) (hU_inj : Injective (fderiv ℝ U p))
    (hU_sph : ∀ᶠ q in 𝓝 p, ‖U q‖ = 1) (hUp : U p ∈ interior (C : Set E))
    (hρC2 : ContDiffAt ℝ 2 (pseudoRadialFun K) (U p))
    (hκ : LinearMap.det (TauCeti.shapeOperator (radialParam K U) p
      (radialOuterNormal K U p)) ≠ 0) :
    0 < dualGaussCurvature bV (copolarParam K U) U p := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hNStar_orth_ev⟩ :=
    localRadialSetup_properties hsal hint hK hUC2 hU_inj hU_sph hUp hρC2
  obtain ⟨hx_pos, hXN_neg, _, hNX_ne, _, hden_ne⟩ :=
    radial_setup_nondeg_facts bV bE hsal hint hK hUC2 hU_inj hU_sph hUp hρC2 hκ
  have hnum_ne : bE.toBasis.det (Fin.cons (U p) (fun α ↦ fderiv ℝ U p (bV α))) ≠ 0 := by
    rw [det_cons_dual_normal_eq bV bE hsal hint hK hUC2 hU_inj hU_sph hUp hρC2]
    exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hx_pos.ne') hXN_neg.ne) hNX_ne
  rw [dualGaussCurvature_eq_abs_det_cons_div bV bE hU_inj hU_sph
    (hUC2.differentiableAt (by norm_num)) (fun α ↦ hNStar_orth_ev.self_of_nhds (bV α))]
  exact abs_pos.mpr (div_ne_zero hnum_ne hden_ne)

/-- **Gauss curvature product identity**:
$\kappa(K, X) \kappa(K^*, X^*) = \langle X, N \rangle^{n+1} \langle X^*, N^* \rangle^{n+1}$. -/
theorem gaussCurvature_mul_dualGaussCurvature {m : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (bV : Module.Basis (Fin m) ℝ V) (bE : OrthonormalBasis (Fin (m + 1)) ℝ E)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {U : V → E} {p : V} (hUC2 : ContDiffAt ℝ 2 U p) (hU_inj : Injective (fderiv ℝ U p))
    (hU_sph : ∀ᶠ q in 𝓝 p, ‖U q‖ = 1) (hUp : U p ∈ interior (C : Set E))
    (hρC2 : ContDiffAt ℝ 2 (pseudoRadialFun K) (U p))
    (hκ : LinearMap.det (TauCeti.shapeOperator (radialParam K U) p
      (radialOuterNormal K U p)) ≠ 0) :
    let X := radialParam K U; let N := radialOuterNormal K U
    let XStar := copolarParam K U; let NStar := U
    gaussCurvature X N p * dualGaussCurvature bV XStar NStar p =
      ⟪X p, N p⟫ ^ (Module.finrank ℝ E + 1) * ⟪XStar p, NStar p⟫ ^ (Module.finrank ℝ E + 1) := by
  intro X N XStar NStar
  obtain ⟨hXC2, hX_inj, _, hN_nor_ev, hNC1, hN_orth_ev, _, _, _, _, hNStar_orth_ev⟩ :=
    localRadialSetup_properties hsal hint hK hUC2 hU_inj hU_sph hUp hρC2
  have h45 := radial_correspondence_four_five hsal hint hK hUC2 hU_inj hU_sph hUp hρC2
  obtain ⟨_, hXN_neg, hXSN_neg, hNX_ne, hNN_ne, _⟩ :=
    radial_setup_nondeg_facts bV bE hsal hint hK hUC2 hU_inj hU_sph hUp hρC2 hκ
  rw [gaussCurvature_eq_abs_det_cons_div bV bE hX_inj hXC2
      (hN_nor_ev.self_of_nhds.1).norm_eq_one (hNC1.differentiableAt one_ne_zero) hN_orth_ev,
    dualGaussCurvature_eq_abs_det_cons_div bV bE hU_inj hU_sph
      (hUC2.differentiableAt (by norm_num)) (fun α ↦ hNStar_orth_ev.self_of_nhds (bV α)),
    det_cons_dual_normal_eq bV bE hsal hint hK hUC2 hU_inj hU_sph hUp hρC2,
    det_cons_dual_tangent_eq bV bE hsal hint hK hUC2 hU_inj hU_sph hUp hρC2 hκ, ← abs_mul]
  set n := Module.finrank ℝ E
  have hnorm_inv : ‖X p‖ ^ (-(n : ℤ)) = (-⟪XStar p, NStar p⟫) ^ n := by
    have h1 := h45.self_of_nhds.2.2.2; dsimp only [X, N, XStar, NStar] at h1 ⊢
    rw [h1, zpow_neg, zpow_natCast, inv_pow, inv_inv]
  have hcancel :
      (bE.toBasis.det (Fin.cons (N p) (fun α ↦ fderiv ℝ N p (bV α))) /
        bE.toBasis.det (Fin.cons (N p) (fun α ↦ fderiv ℝ X p (bV α)))) *
      ((‖X p‖ ^ (-(n : ℤ)) * ⟪X p, N p⟫ *
          bE.toBasis.det (Fin.cons (N p) (fun α ↦ fderiv ℝ X p (bV α)))) /
        ((-1 : ℝ) ^ n / (⟪XStar p, NStar p⟫ * ⟪X p, N p⟫ ^ n) *
          bE.toBasis.det (Fin.cons (N p) (fun α ↦ fderiv ℝ N p (bV α))))) =
      ⟪X p, N p⟫ ^ (n + 1) * ⟪XStar p, NStar p⟫ ^ (n + 1) := by
    rw [hnorm_inv, neg_pow ⟪XStar p, NStar p⟫ n]
    have hneg1 : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hNN_ne' : bE.toBasis.det (Fin.cons (N p) (fun α ↦ fderiv ℝ N p (bV α))) ≠ 0 := hNN_ne
    have hNX_ne' : bE.toBasis.det (Fin.cons (N p) (fun α ↦ fderiv ℝ X p (bV α))) ≠ 0 := hNX_ne
    field_simp [hNX_ne', hNN_ne', hneg1, hXN_neg.ne, hXSN_neg.ne]; ring
  rw [hcancel, abs_of_pos (by
    have heq : ⟪X p, N p⟫ ^ (n + 1) * ⟪XStar p, NStar p⟫ ^ (n + 1) =
        (⟪X p, N p⟫ * ⟪XStar p, NStar p⟫) ^ (n + 1) := by ring
    rw [heq]; exact pow_pos (mul_pos_of_neg_of_neg hXN_neg hXSN_neg) _)]

/-- **Equiaffine support reciprocity**:
$\varrho_{\mathrm{aff}}(K, X) \cdot \varrho_{\mathrm{aff}}(K^*, X^*) = 1$, and both factors are
strictly negative. -/
theorem equiaffineSupportFun_mul_dualEquiaffineSupportFun {m : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (bV : Module.Basis (Fin m) ℝ V) (bE : OrthonormalBasis (Fin (m + 1)) ℝ E)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {U : V → E} {p : V} (hUC2 : ContDiffAt ℝ 2 U p) (hU_inj : Injective (fderiv ℝ U p))
    (hU_sph : ∀ᶠ q in 𝓝 p, ‖U q‖ = 1) (hUp : U p ∈ interior (C : Set E))
    (hρC2 : ContDiffAt ℝ 2 (pseudoRadialFun K) (U p))
    (hκ : LinearMap.det (TauCeti.shapeOperator (radialParam K U) p
      (radialOuterNormal K U p)) ≠ 0) :
    let X := radialParam K U; let N := radialOuterNormal K U
    let XStar := copolarParam K U; let NStar := U
    equiaffineSupportFun X N p < 0 ∧ dualEquiaffineSupportFun bV XStar NStar p < 0 ∧
      equiaffineSupportFun X N p * dualEquiaffineSupportFun bV XStar NStar p = 1 := by
  intro X N XStar NStar
  obtain ⟨_, hXN_neg, hXSN_neg, _, _, _⟩ :=
    radial_setup_nondeg_facts bV bE hsal hint hK hUC2 hU_inj hU_sph hUp hρC2 hκ
  have hκ1_pos : 0 < gaussCurvature X N p := abs_pos.mpr hκ
  have hκ2_pos : 0 < dualGaussCurvature bV XStar NStar p :=
    dualGaussCurvature_pos bV bE hsal hint hK hUC2 hU_inj hU_sph hUp hρC2 hκ
  set n := Module.finrank ℝ E; set e : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
  have hden1_pos : 0 < gaussCurvature X N p ^ e := Real.rpow_pos_of_pos hκ1_pos e
  have hden2_pos : 0 < dualGaussCurvature bV XStar NStar p ^ e := Real.rpow_pos_of_pos hκ2_pos e
  have hrpow_prod : gaussCurvature X N p ^ e * dualGaussCurvature bV XStar NStar p ^ e =
      ⟪X p, N p⟫ * ⟪XStar p, NStar p⟫ := by
    rw [← Real.mul_rpow hκ1_pos.le hκ2_pos.le,
      gaussCurvature_mul_dualGaussCurvature bV bE hsal hint hK hUC2 hU_inj hU_sph hUp hρC2 hκ]
    have heq : ⟪X p, N p⟫ ^ (n + 1) * ⟪XStar p, NStar p⟫ ^ (n + 1) =
        ((-⟪X p, N p⟫) * (-⟪XStar p, NStar p⟫)) ^ (n + 1) := by ring
    rw [heq, ← Real.rpow_natCast ((-⟪X p, N p⟫) * (-⟪XStar p, NStar p⟫)) (n + 1),
      ← Real.rpow_mul (by nlinarith),
      show ((n + 1 : ℕ) : ℝ) * e = 1 by
        dsimp [e]; push_cast; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)],
      Real.rpow_one]; ring
  refine ⟨div_neg_of_neg_of_pos hXN_neg hden1_pos, div_neg_of_neg_of_pos hXSN_neg hden2_pos, ?_⟩
  rw [equiaffineSupportFun_def, dualEquiaffineSupportFun_def, div_mul_div_comm, hrpow_prod,
    div_self (mul_ne_zero hXN_neg.ne hXSN_neg.ne)]

/-- **Affine hypersphere constancy reciprocity**: if `equiaffineSupportFun X N q = c` on `W`,
then `c ≠ 0` and `dualEquiaffineSupportFun bV XStar NStar q = c⁻¹` on `W`. -/
theorem dualEquiaffineSupportFun_eq_inv_of_const {m : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (bV : Module.Basis (Fin m) ℝ V) (bE : OrthonormalBasis (Fin (m + 1)) ℝ E)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {U : V → E} {W : Set V} {c : ℝ}
    (hW : ∀ q ∈ W, ContDiffAt ℝ 2 U q ∧ Injective (fderiv ℝ U q) ∧
      (∀ᶠ y in 𝓝 q, ‖U y‖ = 1) ∧ U q ∈ interior (C : Set E) ∧
      ContDiffAt ℝ 2 (pseudoRadialFun K) (U q) ∧
      LinearMap.det (TauCeti.shapeOperator (radialParam K U) q
        (radialOuterNormal K U q)) ≠ 0)
    (hconst : ∀ q ∈ W, equiaffineSupportFun (radialParam K U) (radialOuterNormal K U) q = c) :
    ∀ q ∈ W, c ≠ 0 ∧ dualEquiaffineSupportFun bV (copolarParam K U) U q = c⁻¹ := by
  intro q hq
  obtain ⟨hUC2, hU_inj, hU_sph, hUq, hρC2, hκ⟩ := hW q hq
  obtain ⟨hneg, _, hprod⟩ :=
    equiaffineSupportFun_mul_dualEquiaffineSupportFun bV bE hsal hint hK hUC2 hU_inj hU_sph hUq
      hρC2 hκ
  rw [hconst q hq] at hneg hprod
  exact ⟨hneg.ne, eq_inv_of_mul_eq_one_right hprod⟩

end GaussCurvatureDualityAndAffineSpheres

end Papers.arxiv_2407_17320
