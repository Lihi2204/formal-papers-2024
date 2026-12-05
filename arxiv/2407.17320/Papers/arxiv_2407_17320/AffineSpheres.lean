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

public import Papers.arxiv_2407_17320.GaussCurvature
public import PaperLib.Geometry.AffineDifferentialGeometry.AffineSphere
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Equiaffine Support Constancy and Proper Blaschke Affine Hypersphere Reciprocity

Formalizes the canonical `TauCeti` proper Blaschke affine hypersphere bridges and origin-centered
copolar reciprocity deduced from equiaffine support reciprocity in Section 4
(`\label{sec4}`, lines 281–284) of Rolf Schneider, *"The copolarity of pseudo-cones"*
(`arXiv:2407.17320v1`).

## Main declarations

- `isEquiaffineAt_and_isProperAffineSphereOn_of_equiaffineSupportFun_const`,
  `blaschke_volume_matching_of_equiaffineSupportFun_const`,
  `isProperAffineSphereOn_and_blaschke_of_inner_sub_center`.
- `abs_inner_normal_pow_eq_gaussCurvature_of_blaschke`,
  `equiaffineSupportFun_eq_neg_inv_abs_of_isProperAffineSphereOn`,
  `copolar_isProperAffineSphereOn_and_blaschke_of_primal`.

## Source correspondence

Source preprint: `arXiv:2407.17320v1` (`main.tex`).
- Affine hypersphere observation (lines 281–283):
  `isEquiaffineAt_and_isProperAffineSphereOn_of_equiaffineSupportFun_const`,
  `blaschke_volume_matching_of_equiaffineSupportFun_const`,
  `abs_inner_normal_pow_eq_gaussCurvature_of_blaschke`,
  `equiaffineSupportFun_eq_neg_inv_abs_of_isProperAffineSphereOn`,
  `copolar_isProperAffineSphereOn_and_blaschke_of_primal`.

## Formalization Notes

Because `\label{4.2}` measures Euclidean support relative to the origin, copolarity preserves
*origin-centered* proper Blaschke affine hyperspheres
(`copolar_isProperAffineSphereOn_and_blaschke_of_primal`), whereas proper Blaschke affine
hyperspheres centered at $c_0 \ne 0$ need not map to proper or improper Blaschke affine
hyperspheres (`Papers.arxiv_2407_17320.AffineSphereWitnesses`). See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2407_17320

open Convex Filter Function Metric Set Topology
open scoped Pointwise RealInnerProductSpace

/-! ### Canonical `TauCeti` proper Blaschke affine hypersphere bridges and reciprocity -/

section AffineHypersphereBridges

private lemma linearIndependent_of_det_ne_zero' {ι E : Type*} [Fintype ι] [DecidableEq ι]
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

private lemma det_cons_pos_eq_inner_mul_det_cons_normal' {m : ℕ} {V E : Type*}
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

private lemma isTransversalAt_smul_sub_of_inner_orth {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V + 1)
    {X N : V → E} {c₀ : E} {q : V} {lam : ℝ} (hlam : lam ≠ 0) (hX_inj : Injective (fderiv ℝ X q))
    (horth : ∀ v : V, ⟪N q, fderiv ℝ X q v⟫ = 0) (hXN : ⟪X q - c₀, N q⟫ ≠ 0) :
    TauCeti.IsTransversalAt X (fun y ↦ -lam • (X y - c₀)) q := by
  rw [TauCeti.isTransversalAt_iff_of_finrank_eq_add_one hdim]
  refine ⟨hX_inj, ?_⟩
  rintro ⟨v, hv⟩
  have hv' : fderiv ℝ X q v = (-lam) • (X q - c₀) := hv
  have h0 := horth v
  rw [hv', real_inner_smul_right, real_inner_comm] at h0
  exact (mul_ne_zero (neg_ne_zero.mpr hlam) hXN) h0

private lemma isEquiaffineAt_and_isProperAffineSphereOn_sub_center {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V + 1)
    {X N : V → E} {W : Set V} {c₀ : E} {lam : ℝ} (hlam : lam ≠ 0)
    (hW : ∀ q ∈ W, Injective (fderiv ℝ X q) ∧ DifferentiableAt ℝ X q ∧ ‖N q‖ = 1 ∧
      (∀ v : V, ⟪N q, fderiv ℝ X q v⟫ = 0) ∧ ⟪X q - c₀, N q⟫ ≠ 0) :
    let ξ : V → E := fun q ↦ -lam • (X q - c₀)
    (∀ q ∈ W, TauCeti.IsEquiaffineAt X ξ q) ∧
      TauCeti.IsProperAffineSphereOn X ξ W c₀ lam := by
  intro ξ
  have hca_eq : ξ = fun q ↦ lam • TauCeti.centroaffineNormal c₀ X q := by
    ext q; dsimp only [ξ]; rw [TauCeti.centroaffineNormal_apply, neg_smul, ← smul_neg, neg_sub]
  have htrans : ∀ q ∈ W, TauCeti.IsTransversalAt X ξ q := fun q hq ↦
    let ⟨hX_inj, _, _, horth, hXN⟩ := hW q hq
    isTransversalAt_smul_sub_of_inner_orth hdim hlam hX_inj horth hXN
  rw [TauCeti.isProperAffineSphereOn_iff]
  refine ⟨fun q hq ↦ ?_, hlam, fun q hq ↦ ⟨htrans q hq, rfl⟩⟩
  obtain ⟨_, hX_diff, _, _, _⟩ := hW q hq
  have htrans_ca : TauCeti.IsTransversalAt X (TauCeti.centroaffineNormal c₀ X) q := by
    have hsm := (htrans q hq).smul_normal (φ := fun _ ↦ lam⁻¹) (inv_ne_zero hlam)
    have heq_ca : (fun y ↦ lam⁻¹ • ξ y) = TauCeti.centroaffineNormal c₀ X := by
      ext y; rw [hca_eq, inv_smul_smul₀ hlam]
    rwa [heq_ca] at hsm
  have hca_diff : DifferentiableAt ℝ (TauCeti.centroaffineNormal c₀ X) q := by
    rw [TauCeti.centroaffineNormal_def]; exact (differentiableAt_const c₀).sub hX_diff
  rw [TauCeti.isEquiaffineAt_iff]
  refine ⟨htrans q hq, ContinuousLinearMap.ext fun v ↦ ?_⟩
  rw [hca_eq, TauCeti.transversalOneForm_smul_normal htrans_ca hlam hca_diff
      (differentiableAt_const lam) v,
    TauCeti.transversalOneForm_centroaffineNormal htrans_ca hX_diff,
    fderiv_const_apply, zero_apply, mul_zero, add_zero]

/-- **Primal affine hypersphere bridge (`TauCeti`)**: if `equiaffineSupportFun X N q = c` on `W`
with `c ≠ 0`, then `ξ q := c⁻¹ • X q` makes `(X, ξ)` an equiaffine proper affine sphere on `W`
with center `0` and principal curvature `-c⁻¹`. -/
theorem isEquiaffineAt_and_isProperAffineSphereOn_of_equiaffineSupportFun_const {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V + 1)
    {X N : V → E} {W : Set V} {c : ℝ} (hc : c ≠ 0)
    (hW : ∀ q ∈ W, Injective (fderiv ℝ X q) ∧ DifferentiableAt ℝ X q ∧ ‖N q‖ = 1 ∧
      (∀ v : V, ⟪N q, fderiv ℝ X q v⟫ = 0) ∧ ⟪X q, N q⟫ ≠ 0) :
    let ξ : V → E := fun q ↦ c⁻¹ • X q
    (∀ q ∈ W, TauCeti.IsEquiaffineAt X ξ q) ∧
      TauCeti.IsProperAffineSphereOn X ξ W 0 (-c⁻¹) := by
  have h := isEquiaffineAt_and_isProperAffineSphereOn_sub_center (c₀ := (0 : E)) (lam := -c⁻¹)
    hdim (neg_ne_zero.mpr (inv_ne_zero hc)) fun q hq ↦ by simpa only [sub_zero] using hW q hq
  dsimp only at h
  have hξ : (fun q ↦ -(-c⁻¹) • (X q - 0)) = fun q ↦ c⁻¹ • X q := by ext q; simp
  rwa [hξ] at h

private lemma blaschke_volume_lhs_rhs_eq {m : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (bV : Module.Basis (Fin m) ℝ V) (bE : OrthonormalBasis (Fin (m + 1)) ℝ E)
    {X N ξ : V → E} {q : V} (htrans : TauCeti.IsTransversalAt X ξ q)
    (hXC2 : ContDiffAt ℝ 2 X q) (hN_norm : ∀ᶠ y in 𝓝 q, ‖N y‖ = 1)
    (hN_diff : DifferentiableAt ℝ N q)
    (horth_ev : ∀ᶠ y in 𝓝 q, ∀ v : V, ⟪N y, fderiv ℝ X y v⟫ = 0) :
    ⟪ξ q, N q⟫ ≠ 0 ∧ 0 < (firstFundFormMatrix bV X q).det ∧
      ‖bE.toBasis.det (Fin.cons (ξ q) (fun i ↦ fderiv ℝ X q (bV i)))‖ ^ 2 =
        |⟪ξ q, N q⟫| ^ 2 * (firstFundFormMatrix bV X q).det ∧
      |TauCeti.bilinFormDet bV (TauCeti.affineFundamentalForm X ξ q)| =
        (|⟪ξ q, N q⟫| ^ m)⁻¹ * gaussCurvature X N q * (firstFundFormMatrix bV X q).det := by
  have hX_inj := htrans.injective_fderiv
  have hdim : Module.finrank ℝ E = Module.finrank ℝ V + 1 := by
    rw [Module.finrank_eq_card_basis bE.toBasis, Module.finrank_eq_card_basis bV]; simp
  have hdimE : Module.finrank ℝ E = m + 1 := by
    rw [Module.finrank_eq_card_basis bE.toBasis, Fintype.card_fin]
  obtain ⟨hw_det, hg_pos⟩ := det_cons_ne_zero_of_unit_orthogonal bV bE hX_inj
    hN_norm.self_of_nhds fun α ↦ horth_ev.self_of_nhds (bV α)
  have hξN_ne : ⟪ξ q, N q⟫ ≠ 0 := by
    let w : Fin (m + 1) → E := Fin.cons (N q) (fun α ↦ fderiv ℝ X q (bV α))
    let bw : Module.Basis (Fin (m + 1)) ℝ E :=
      basisOfLinearIndependentOfCardEqFinrank (linearIndependent_of_det_ne_zero' bE hw_det)
        (by simp [hdimE])
    have hexp : ξ q = bw.repr (ξ q) 0 • N q +
        ∑ α : Fin m, bw.repr (ξ q) (Fin.succ α) • fderiv ℝ X q (bV α) := by
      have hs := bw.sum_repr (ξ q); rw [Fin.sum_univ_succ] at hs
      simpa [bw, coe_basisOfLinearIndependentOfCardEqFinrank, w] using hs.symm
    intro h0
    have hc0 : bw.repr (ξ q) 0 = 0 := by
      have h1 := congrArg (fun z ↦ ⟪z, N q⟫) hexp
      rw [h0, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hN_norm.self_of_nhds, one_pow, mul_one, sum_inner,
        Finset.sum_eq_zero fun α _ ↦ by
          rw [real_inner_smul_left, real_inner_comm, horth_ev.self_of_nhds (bV α), mul_zero],
        add_zero] at h1
      exact h1.symm
    apply htrans.notMem_range
    refine ⟨∑ α : Fin m, bw.repr (ξ q) (Fin.succ α) • bV α, ?_⟩
    conv_rhs => rw [hexp]
    rw [hc0, zero_smul, zero_add]; simp [map_sum, map_smul]
  have hlhs : ‖bE.toBasis.det (Fin.cons (ξ q) (fun i ↦ fderiv ℝ X q (bV i)))‖ ^ 2 =
      |⟪ξ q, N q⟫| ^ 2 * (firstFundFormMatrix bV X q).det := by
    rw [det_cons_pos_eq_inner_mul_det_cons_normal' bV bE hX_inj hN_norm.self_of_nhds
        (fun α ↦ horth_ev.self_of_nhds (bV α)) (ξ q),
      Real.norm_eq_abs, abs_mul, mul_pow, sq_abs (bE.toBasis.det _),
      det_cons_sq_eq_det_firstFundFormMatrix bV bE hN_norm.self_of_nhds
        fun α ↦ horth_ev.self_of_nhds (bV α)]
  have hconorm : ∀ z : E, TauCeti.conormalForm X ξ q z = ⟪ξ q, N q⟫⁻¹ * ⟪N q, z⟫ := fun z ↦ by
    have h0 := congrArg (fun w : E ↦ ⟪N q, w⟫)
      (htrans.fderiv_tangentialProj_add_conormalForm_smul z)
    rw [inner_add_right, horth_ev.self_of_nhds, zero_add, real_inner_smul_right,
      real_inner_comm (ξ q) (N q)] at h0
    rw [← h0, mul_comm (TauCeti.conormalForm X ξ q z), inv_mul_cancel_left₀ hξN_ne]
  have horth_range : N q ∈ (LinearMap.range (fderiv ℝ X q : V →ₗ[ℝ] E))ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨u, rfl⟩; rw [real_inner_comm]; exact horth_ev.self_of_nhds u
  have haff_form : TauCeti.affineFundamentalForm X ξ q =
      ⟪ξ q, N q⟫⁻¹ • TauCeti.affineFundamentalForm X N q := by
    ext v w
    rw [TauCeti.affineFundamentalForm_apply, smul_apply, smul_apply,
      TauCeti.affineFundamentalForm_apply, hconorm,
      TauCeti.conormalForm_eq_inner_of_unit_orthogonal hdim hX_inj horth_range
        hN_norm.self_of_nhds, smul_eq_mul]
  have hb_mat : (Matrix.of fun α β : Fin m ↦
      TauCeti.affineFundamentalForm X N q (bV α) (bV β)) = secondFundFormMatrix bV X N q := by
    ext α β
    rw [Matrix.of_apply, TauCeti.affineFundamentalForm_apply,
      TauCeti.conormalForm_eq_inner_of_unit_orthogonal hdim hX_inj horth_range
        hN_norm.self_of_nhds, secondFundFormMatrix_apply,
      inner_fderiv_normal_eq_neg_inner_second_fderiv hXC2 hN_diff horth_ev (bV α) (bV β)]
  have hb_abs : |(secondFundFormMatrix bV X N q).det| =
      gaussCurvature X N q * (firstFundFormMatrix bV X q).det := by
    rw [gaussCurvature_eq_abs_signedGaussCurvature bV hX_inj hXC2 hN_diff horth_ev,
      signedGaussCurvature_def, abs_div, abs_of_pos hg_pos, div_mul_cancel₀ _ hg_pos.ne']
  have hrhs : |TauCeti.bilinFormDet bV (TauCeti.affineFundamentalForm X ξ q)| =
      (|⟪ξ q, N q⟫| ^ m)⁻¹ * gaussCurvature X N q * (firstFundFormMatrix bV X q).det := by
    rw [haff_form, TauCeti.bilinFormDet_smul, TauCeti.bilinFormDet_def, hb_mat,
      Module.finrank_eq_card_basis bV, Fintype.card_fin, abs_mul, hb_abs, abs_pow, abs_inv,
      inv_pow, ← mul_assoc]
  exact ⟨hξN_ne, hg_pos, hlhs, hrhs⟩

/-- **General-center proper Blaschke affine hypersphere criterion**: if `ξ q = -lam • (X q - c₀)`
with `lam ≠ 0` satisfies `⟪X q - c₀, N q⟫ ≠ 0` and
`|⟪ξ q, N q⟫| ^ (m + 2) = gaussCurvature X N q` on `W`, then `(X, ξ)` is an equiaffine proper
Blaschke affine hypersphere on `W` centered at `c₀` with principal curvature `lam`. -/
theorem isProperAffineSphereOn_and_blaschke_of_inner_sub_center {m : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (bV : Module.Basis (Fin m) ℝ V) (bE : OrthonormalBasis (Fin (m + 1)) ℝ E)
    {X N : V → E} {W : Set V} {c₀ : E} {lam : ℝ} (hlam : lam ≠ 0)
    (hW : ∀ q ∈ W, Injective (fderiv ℝ X q) ∧ ContDiffAt ℝ 2 X q ∧
      (∀ᶠ y in 𝓝 q, ‖N y‖ = 1) ∧ DifferentiableAt ℝ N q ∧
      (∀ᶠ y in 𝓝 q, ∀ v : V, ⟪N y, fderiv ℝ X y v⟫ = 0) ∧
      ⟪X q - c₀, N q⟫ ≠ 0 ∧
      |⟪-lam • (X q - c₀), N q⟫| ^ (m + 2) = gaussCurvature X N q) :
    let ξ : V → E := fun q ↦ -lam • (X q - c₀)
    (∀ q ∈ W, TauCeti.IsEquiaffineAt X ξ q) ∧
      TauCeti.IsProperAffineSphereOn X ξ W c₀ lam ∧
      (∀ q ∈ W,
        ‖bE.toBasis.det (Fin.cons (ξ q) (fun i ↦ fderiv ℝ X q (bV i)))‖ ^ 2 =
          |TauCeti.bilinFormDet bV (TauCeti.affineFundamentalForm X ξ q)|) := by
  intro ξ
  have hdim : Module.finrank ℝ E = Module.finrank ℝ V + 1 := by
    rw [Module.finrank_eq_card_basis bE.toBasis, Module.finrank_eq_card_basis bV]; simp
  have hsp := isEquiaffineAt_and_isProperAffineSphereOn_sub_center (X := X) (N := N) (W := W)
    (c₀ := c₀) (lam := lam) hdim hlam fun q hq ↦ by
    obtain ⟨h1, h2, h3, _, h5, h6, _⟩ := hW q hq
    exact ⟨h1, h2.differentiableAt (by norm_num), h3.self_of_nhds, h5.self_of_nhds, h6⟩
  refine ⟨hsp.1, hsp.2, fun q hq ↦ ?_⟩
  obtain ⟨_, hXC2, hN_norm, hN_diff, horth_ev, _, hpow⟩ := hW q hq
  obtain ⟨hξN_ne, _, hlhs, hrhs⟩ := blaschke_volume_lhs_rhs_eq bV bE
    (hsp.2.isTransversalAt hq) hXC2 hN_norm hN_diff horth_ev
  rw [hlhs, hrhs, ← hpow, pow_add,
    inv_mul_cancel_left₀ (pow_ne_zero m (abs_ne_zero.mpr hξN_ne))]

/-- **Blaschke volume-matching identity on an affine hypersphere (`TauCeti`)**. -/
theorem blaschke_volume_matching_of_equiaffineSupportFun_const {m : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (bV : Module.Basis (Fin m) ℝ V) (bE : OrthonormalBasis (Fin (m + 1)) ℝ E)
    {X N : V → E} {q : V} {c : ℝ} (hc : c ≠ 0)
    (hX_inj : Injective (fderiv ℝ X q)) (hXC2 : ContDiffAt ℝ 2 X q)
    (hN_norm : ∀ᶠ y in 𝓝 q, ‖N y‖ = 1) (hN_diff : DifferentiableAt ℝ N q)
    (horth_ev : ∀ᶠ y in 𝓝 q, ∀ v : V, ⟪N y, fderiv ℝ X y v⟫ = 0)
    (hκ : LinearMap.det (TauCeti.shapeOperator X q (N q)) ≠ 0)
    (hconst : equiaffineSupportFun X N q = c) :
    let ξ : V → E := fun y ↦ c⁻¹ • X y
    ‖bE.toBasis.det (Fin.cons (ξ q) (fun i ↦ fderiv ℝ X q (bV i)))‖ ^ 2 =
      |TauCeti.bilinFormDet bV (TauCeti.affineFundamentalForm X ξ q)| := by
  intro ξ
  have hdim : Module.finrank ℝ E = Module.finrank ℝ V + 1 := by
    rw [Module.finrank_eq_card_basis bE.toBasis, Module.finrank_eq_card_basis bV]; simp
  have hdimE : Module.finrank ℝ E = m + 1 := by
    rw [Module.finrank_eq_card_basis bE.toBasis, Fintype.card_fin]
  have hκ_pos : 0 < gaussCurvature X N q := abs_pos.mpr hκ
  set e : ℝ := (1 : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)
  have hke_pos : 0 < gaussCurvature X N q ^ e := Real.rpow_pos_of_pos hκ_pos e
  have hXN_eq : ⟪X q, N q⟫ = c * gaussCurvature X N q ^ e := by
    rw [← hconst, equiaffineSupportFun_def, div_mul_cancel₀ _ hke_pos.ne']
  have hXN_ne : ⟪X q, N q⟫ ≠ 0 := by rw [hXN_eq]; exact mul_ne_zero hc hke_pos.ne'
  have htrans_ξ : TauCeti.IsTransversalAt X ξ q := by
    have ht := isTransversalAt_smul_sub_of_inner_orth (c₀ := (0 : E)) (lam := -c⁻¹) hdim
      (neg_ne_zero.mpr (inv_ne_zero hc)) hX_inj horth_ev.self_of_nhds (by simpa using hXN_ne)
    have hξ_eq : (fun y ↦ -(-c⁻¹) • (X y - 0)) = ξ := by ext y; simp [ξ]
    rwa [hξ_eq] at ht
  obtain ⟨_, _, hlhs, hrhs⟩ :=
    blaschke_volume_lhs_rhs_eq bV bE htrans_ξ hXC2 hN_norm hN_diff horth_ev
  have habs_ξN : |⟪ξ q, N q⟫| = gaussCurvature X N q ^ e := by
    dsimp only [ξ]
    rw [real_inner_smul_left, hXN_eq, inv_mul_cancel_left₀ hc, abs_of_pos hke_pos]
  rw [hlhs, hrhs, habs_ξN]; congr 1
  rw [← Real.rpow_natCast (gaussCurvature X N q ^ e) m, ← Real.rpow_mul hκ_pos.le,
    ← Real.rpow_natCast (gaussCurvature X N q ^ e) 2, ← Real.rpow_mul hκ_pos.le]
  conv_rhs => rhs; rw [← Real.rpow_one (gaussCurvature X N q)]
  rw [← Real.rpow_neg (by positivity), ← Real.rpow_add hκ_pos]
  congr 1; dsimp [e]; rw [hdimE]; push_cast
  field_simp [(by positivity : (m : ℝ) + 1 + 1 ≠ 0)]; ring

/-- **Euclidean curvature form of Blaschke volume matching**: for any $C^2$ codimension-one
immersion `X` with unit normal field `N` and any transversal normal `ξ` at `q`, Blaschke volume
matching at `q` forces `⟪ξ q, N q⟫ ≠ 0` and `|⟪ξ q, N q⟫| ^ (m + 2) = gaussCurvature X N q`. -/
theorem abs_inner_normal_pow_eq_gaussCurvature_of_blaschke {m : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (bV : Module.Basis (Fin m) ℝ V) (bE : OrthonormalBasis (Fin (m + 1)) ℝ E)
    {X N ξ : V → E} {q : V} (htrans : TauCeti.IsTransversalAt X ξ q)
    (hXC2 : ContDiffAt ℝ 2 X q) (hN_norm : ∀ᶠ y in 𝓝 q, ‖N y‖ = 1)
    (hN_diff : DifferentiableAt ℝ N q)
    (horth_ev : ∀ᶠ y in 𝓝 q, ∀ v : V, ⟪N y, fderiv ℝ X y v⟫ = 0)
    (hvol : ‖bE.toBasis.det (Fin.cons (ξ q) (fun i ↦ fderiv ℝ X q (bV i)))‖ ^ 2 =
      |TauCeti.bilinFormDet bV (TauCeti.affineFundamentalForm X ξ q)|) :
    ⟪ξ q, N q⟫ ≠ 0 ∧ |⟪ξ q, N q⟫| ^ (m + 2) = gaussCurvature X N q := by
  obtain ⟨hξN_ne, hg_pos, hlhs, hrhs⟩ :=
    blaschke_volume_lhs_rhs_eq bV bE htrans hXC2 hN_norm hN_diff horth_ev
  have heq : |⟪ξ q, N q⟫| ^ 2 = (|⟪ξ q, N q⟫| ^ m)⁻¹ * gaussCurvature X N q :=
    mul_right_cancel₀ hg_pos.ne' (hlhs.symm.trans (hvol.trans hrhs))
  refine ⟨hξN_ne, ?_⟩
  rw [pow_add, mul_comm (|⟪ξ q, N q⟫| ^ m), heq]
  field_simp [pow_ne_zero m (abs_ne_zero.mpr hξN_ne)]

/-- **Converse characterization of origin-centered proper Blaschke affine spheres**: if `(X, ξ)`
is a proper affine sphere on `W` centered at `0` with principal curvature `lam` satisfying Blaschke
volume matching on `W`, and `⟪X q, N q⟫ < 0` on `W`, then `0 < gaussCurvature X N q` and
`equiaffineSupportFun X N q = -|lam|⁻¹` for every `q ∈ W`. -/
theorem equiaffineSupportFun_eq_neg_inv_abs_of_isProperAffineSphereOn {m : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (bV : Module.Basis (Fin m) ℝ V) (bE : OrthonormalBasis (Fin (m + 1)) ℝ E)
    {X N ξ : V → E} {W : Set V} {lam : ℝ}
    (hsphere : TauCeti.IsProperAffineSphereOn X ξ W 0 lam)
    (hW : ∀ q ∈ W, ContDiffAt ℝ 2 X q ∧ (∀ᶠ y in 𝓝 q, ‖N y‖ = 1) ∧
      DifferentiableAt ℝ N q ∧ (∀ᶠ y in 𝓝 q, ∀ v : V, ⟪N y, fderiv ℝ X y v⟫ = 0) ∧
      ⟪X q, N q⟫ < 0)
    (hvol : ∀ q ∈ W,
      ‖bE.toBasis.det (Fin.cons (ξ q) (fun i ↦ fderiv ℝ X q (bV i)))‖ ^ 2 =
        |TauCeti.bilinFormDet bV (TauCeti.affineFundamentalForm X ξ q)|) :
    ∀ q ∈ W, 0 < gaussCurvature X N q ∧ equiaffineSupportFun X N q = -|lam|⁻¹ := by
  have hdimE : Module.finrank ℝ E = m + 1 := by
    rw [Module.finrank_eq_card_basis bE.toBasis, Fintype.card_fin]
  have hlam_pos : 0 < |lam| := abs_pos.mpr hsphere.lam_ne_zero
  intro q hq
  obtain ⟨hXC2, hN_norm, hN_diff, horth_ev, hXN_neg⟩ := hW q hq
  obtain ⟨hξN_ne, hpow⟩ := abs_inner_normal_pow_eq_gaussCurvature_of_blaschke bV bE
    (hsphere.isTransversalAt hq) hXC2 hN_norm hN_diff horth_ev (hvol q hq)
  have hκ_pos : 0 < gaussCurvature X N q := hpow ▸ pow_pos (abs_pos.mpr hξN_ne) (m + 2)
  have habs_ξN : |⟪ξ q, N q⟫| = |lam| * (-⟪X q, N q⟫) := by
    rw [hsphere.normal_eq hq, sub_zero, neg_smul, inner_neg_left, real_inner_smul_left,
      abs_neg, abs_mul, abs_of_neg hXN_neg]
  have hrpow : gaussCurvature X N q ^ ((1 : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)) =
      |lam| * (-⟪X q, N q⟫) := by
    have hnn : 0 ≤ |lam| * (-⟪X q, N q⟫) := mul_nonneg hlam_pos.le (neg_nonneg.mpr hXN_neg.le)
    rw [← hpow, habs_ξN, hdimE, ← Real.rpow_natCast _ (m + 2), ← Real.rpow_mul hnn]
    push_cast
    have hexp : ((m : ℝ) + 2) * (1 / ((m : ℝ) + 1 + 1)) = 1 := by
      field_simp [(by positivity : (m : ℝ) + 1 + 1 ≠ 0)]; ring
    rw [hexp, Real.rpow_one]
  refine ⟨hκ_pos, ?_⟩
  rw [equiaffineSupportFun_def, hrpow]
  field_simp [hlam_pos.ne', hXN_neg.ne]

private lemma injective_fderiv_of_det_cons_ne_zero' {m : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (bV : Module.Basis (Fin m) ℝ V) (bE : OrthonormalBasis (Fin (m + 1)) ℝ E)
    {X : V → E} {x₀ : E} {q : V}
    (hdet : bE.toBasis.det (Fin.cons x₀ (fun α ↦ fderiv ℝ X q (bV α))) ≠ 0) :
    Injective (fderiv ℝ X q) := by
  have hli := (linearIndependent_of_det_ne_zero' bE hdet).comp Fin.succ (Fin.succ_injective m)
  refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
  have hsum : ∑ α : Fin m, bV.repr v α • fderiv ℝ X q (bV α) = 0 := by
    have h := congrArg (fderiv ℝ X q) (bV.sum_repr v)
    rw [hv, map_sum] at h
    simpa [map_smul] using h
  have hrepr := Fintype.linearIndependent_iff.mp hli (bV.repr v) hsum
  rw [← bV.sum_repr v]
  exact Finset.sum_eq_zero fun α _ ↦ by rw [hrepr α, zero_smul]

/-- **Copolar reciprocity of origin-centered proper Blaschke affine hyperspheres**: if the radial
parametrization `X = radialParam K U` is a proper Blaschke affine hypersphere centered at `0` with
principal curvature `lam` on `W`, and the copolar parametrization `XStar = copolarParam K U` is
$C^2$ on `W`, then `ξStar q := (-|lam|⁻¹) • XStar q` makes `(XStar, ξStar)` an equiaffine proper
Blaschke affine hypersphere on `W` centered at `0` with principal curvature `|lam|⁻¹`. -/
theorem copolar_isProperAffineSphereOn_and_blaschke_of_primal {m : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (bV : Module.Basis (Fin m) ℝ V) (bE : OrthonormalBasis (Fin (m + 1)) ℝ E)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {U ξ : V → E} {W : Set V} {lam : ℝ}
    (hW : ∀ q ∈ W, ContDiffAt ℝ 2 U q ∧ Injective (fderiv ℝ U q) ∧
      (∀ᶠ y in 𝓝 q, ‖U y‖ = 1) ∧ U q ∈ interior (C : Set E) ∧
      ContDiffAt ℝ 2 (pseudoRadialFun K) (U q) ∧ ContDiffAt ℝ 2 (copolarParam K U) q)
    (hsphere : TauCeti.IsProperAffineSphereOn (radialParam K U) ξ W 0 lam)
    (hvol : ∀ q ∈ W,
      ‖bE.toBasis.det (Fin.cons (ξ q) (fun i ↦ fderiv ℝ (radialParam K U) q (bV i)))‖ ^ 2 =
        |TauCeti.bilinFormDet bV (TauCeti.affineFundamentalForm (radialParam K U) ξ q)|) :
    let XStar := copolarParam K U
    let ξStar : V → E := fun q ↦ (-|lam|⁻¹) • XStar q
    (∀ q ∈ W, TauCeti.IsEquiaffineAt XStar ξStar q) ∧
      TauCeti.IsProperAffineSphereOn XStar ξStar W 0 |lam|⁻¹ ∧
      (∀ q ∈ W,
        ‖bE.toBasis.det (Fin.cons (ξStar q) (fun i ↦ fderiv ℝ XStar q (bV i)))‖ ^ 2 =
          |TauCeti.bilinFormDet bV (TauCeti.affineFundamentalForm XStar ξStar q)|) := by
  intro XStar ξStar
  have hdim : Module.finrank ℝ E = Module.finrank ℝ V + 1 := by
    rw [Module.finrank_eq_card_basis bE.toBasis, Module.finrank_eq_card_basis bV]; simp
  have hcStar : (-|lam| : ℝ) ≠ 0 := neg_ne_zero.mpr (abs_ne_zero.mpr hsphere.lam_ne_zero)
  have hprimal_W : ∀ q ∈ W,
      ContDiffAt ℝ 2 (radialParam K U) q ∧
        (∀ᶠ y in 𝓝 q, ‖radialOuterNormal K U y‖ = 1) ∧
        DifferentiableAt ℝ (radialOuterNormal K U) q ∧
        (∀ᶠ y in 𝓝 q, ∀ v : V, ⟪radialOuterNormal K U y, fderiv ℝ (radialParam K U) y v⟫ = 0) ∧
        ⟪radialParam K U q, radialOuterNormal K U q⟫ < 0 := fun q hq ↦ by
    obtain ⟨hUC2, hU_inj, hU_sph, hUq, hρC2, _⟩ := hW q hq
    obtain ⟨hXC2, _, hX_in_ev, hN_nor_ev, hNC1, hN_orth_ev, _, _, hcp_ev, _, _⟩ :=
      localRadialSetup_properties hsal hint hK hUC2 hU_inj hU_sph hUq hρC2
    have h45 := radial_correspondence_four_five hsal hint hK hUC2 hU_inj hU_sph hUq hρC2
    exact ⟨hXC2, hN_nor_ev.mono fun _ h ↦ h.1.norm_eq_one, hNC1.differentiableAt one_ne_zero,
      hN_orth_ev, inner_radialParam_outerNormal_neg hK hX_in_ev.self_of_nhds
        hN_nor_ev.self_of_nhds.1 hcp_ev.self_of_nhds.1 h45.self_of_nhds.2.1⟩
  have hconv := equiaffineSupportFun_eq_neg_inv_abs_of_isProperAffineSphereOn bV bE hsphere
    hprimal_W hvol
  have hdual_facts : ∀ q ∈ W,
      Injective (fderiv ℝ XStar q) ∧ ContDiffAt ℝ 2 XStar q ∧
        (∀ᶠ y in 𝓝 q, ‖U y‖ = 1) ∧ DifferentiableAt ℝ U q ∧
        (∀ᶠ y in 𝓝 q, ∀ v : V, ⟪U y, fderiv ℝ XStar y v⟫ = 0) ∧
        ⟪XStar q, U q⟫ ≠ 0 ∧
        LinearMap.det (TauCeti.shapeOperator XStar q (U q)) ≠ 0 ∧
        equiaffineSupportFun XStar U q = -|lam| := fun q hq ↦ by
    obtain ⟨hUC2, hU_inj, hU_sph, hUq, hρC2, hXStarC2⟩ := hW q hq
    obtain ⟨hκ_pos, hequi_q⟩ := hconv q hq
    have hκ : LinearMap.det (TauCeti.shapeOperator (radialParam K U) q
        (radialOuterNormal K U q)) ≠ 0 := abs_pos.mp hκ_pos
    obtain ⟨hXC2, hX_inj, _, hN_nor_ev, hNC1, hN_orth_ev, _, _, _, _, hNStar_orth_ev⟩ :=
      localRadialSetup_properties hsal hint hK hUC2 hU_inj hU_sph hUq hρC2
    have h45 := radial_correspondence_four_five hsal hint hK hUC2 hU_inj hU_sph hUq hρC2
    have hXN_neg : ⟪radialParam K U q, radialOuterNormal K U q⟫ < 0 := (hprimal_W q hq).2.2.2.2
    have hXSN_neg : ⟪XStar q, U q⟫ < 0 := by
      have h1 := h45.self_of_nhds.2.2.2
      have hx_pos : 0 < ‖radialParam K U q‖ :=
        norm_pos_iff.mpr fun h0 ↦ by rw [h0, inner_zero_left] at hXN_neg; linarith
      dsimp only [XStar] at h1 ⊢; rw [h1] at hx_pos; linarith [inv_pos.mp hx_pos]
    have hNN_ne : bE.toBasis.det
        (Fin.cons (radialOuterNormal K U q)
          (fun α ↦ fderiv ℝ (radialOuterNormal K U) q (bV α))) ≠ 0 := by
      have hrat := det_cons_normal_div_det_cons_tangent bV bE hX_inj
        (hN_nor_ev.self_of_nhds.1).norm_eq_one fun α ↦ hN_orth_ev.self_of_nhds (bV α)
      rw [← det_shapeOperator_eq_signedGaussCurvature bV hX_inj hXC2
        (hNC1.differentiableAt one_ne_zero) hN_orth_ev] at hrat
      intro h0; rw [h0, zero_div] at hrat
      exact mul_ne_zero (pow_ne_zero m (by norm_num)) hκ hrat.symm
    have hden_ne : bE.toBasis.det (Fin.cons (U q) (fun α ↦ fderiv ℝ XStar q (bV α))) ≠ 0 := by
      rw [det_cons_dual_tangent_eq bV bE hsal hint hK hUC2 hU_inj hU_sph hUq hρC2 hκ]
      exact mul_ne_zero (div_ne_zero (pow_ne_zero _ (by norm_num))
        (mul_ne_zero hXSN_neg.ne (pow_ne_zero _ hXN_neg.ne))) hNN_ne
    have hXStar_inj : Injective (fderiv ℝ XStar q) :=
      injective_fderiv_of_det_cons_ne_zero' bV bE hden_ne
    have hU_diff : DifferentiableAt ℝ U q := hUC2.differentiableAt (by norm_num)
    have hκStar_eq := dualGaussCurvature_eq_gaussCurvature_of_contDiffAt bV bE hXStar_inj
      hXStarC2 hU_inj hU_sph hU_diff hNStar_orth_ev
    have hκStar_pos : 0 < gaussCurvature XStar U q :=
      hκStar_eq ▸ dualGaussCurvature_pos bV bE hsal hint hK hUC2 hU_inj hU_sph hUq hρC2 hκ
    obtain ⟨_, _, hprod⟩ := equiaffineSupportFun_mul_dualEquiaffineSupportFun bV bE hsal hint hK
      hUC2 hU_inj hU_sph hUq hρC2 hκ
    rw [hequi_q] at hprod
    have hdual_val : dualEquiaffineSupportFun bV XStar U q = -|lam| := by
      have hinv := eq_inv_of_mul_eq_one_right hprod
      rw [inv_neg, inv_inv] at hinv; exact hinv
    have hequi_dual : equiaffineSupportFun XStar U q = -|lam| := by
      rw [equiaffineSupportFun_def, ← hκStar_eq, ← dualEquiaffineSupportFun_def, hdual_val]
    exact ⟨hXStar_inj, hXStarC2, hU_sph, hU_diff, hNStar_orth_ev, hXSN_neg.ne,
      abs_pos.mp hκStar_pos, hequi_dual⟩
  have hsp_dual := isEquiaffineAt_and_isProperAffineSphereOn_of_equiaffineSupportFun_const
    (X := XStar) (N := U) (W := W) (c := -|lam|) hdim hcStar fun q hq ↦ by
    obtain ⟨h1, h2, h3, _, h5, h6, _, _⟩ := hdual_facts q hq
    exact ⟨h1, h2.differentiableAt (by norm_num), h3.self_of_nhds, h5.self_of_nhds, h6⟩
  have hξStar_eq : (fun q ↦ (-|lam|)⁻¹ • XStar q) = ξStar := by
    ext q; simp [ξStar, inv_neg]
  rw [hξStar_eq, inv_neg, neg_neg] at hsp_dual
  refine ⟨hsp_dual.1, hsp_dual.2, fun q hq ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, _, h7, h8⟩ := hdual_facts q hq
  have hbm := blaschke_volume_matching_of_equiaffineSupportFun_const bV bE
    hcStar h1 h2 h3 h4 h5 h7 h8
  dsimp only at hbm
  simpa only [hξStar_eq, inv_neg] using hbm

end AffineHypersphereBridges

end Papers.arxiv_2407_17320
