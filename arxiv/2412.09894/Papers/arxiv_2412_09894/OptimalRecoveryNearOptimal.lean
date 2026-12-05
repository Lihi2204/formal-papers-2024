module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, "Optimal Prediction of
   Multivalued Functions from Point Samples", arXiv:2412.09894,
   https://arxiv.org/abs/2412.09894. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachLocalTheory.MaximalProjection
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Papers.arxiv_2412_09894.OptimalRecoveryCore

import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Projection
import TauCeti.Analysis.Normed.Module.KadecSnobar

/-!
# Projection-Constant Near-Optimal Recovery in Complete and Finite-Dimensional Codomains

This module formalizes vector-valued near-optimal affine and linear recovery theorems from the
Appendix (`PropApp`) of Simon Foucart, *Optimal Prediction of Multivalued Functions from Point
Samples* (`arXiv:2412.09894`, v1), under standard Lean axioms.

## Main declarations

- `propAppFactor`, `propAppFactor_def`, `propAppFactor_lt_top`: the near-optimality factor
  $C(Z, M) = \min\{\mathrm{proj}(Z), 1 + \sqrt{M}\}$.
- `propApp_complete_affine`, `propApp_complete_linear_of_zero_mem`, `propApp_complete_symmetric`:
  near-optimal affine and linear recovery in any complete real normed codomain $Z$ with arbitrarily
  small $+ \varepsilon$ slack.
- `propApp_finiteDimensional_affine`, `propApp_finiteDimensional_linear_of_zero_mem`,
  `propApp_finiteDimensional_symmetric`: exact-factor ($2C$ or $C$) near-optimal affine and linear
  recovery in any finite-dimensional real normed codomain $Z$.

## Source correspondence

Corresponds to `main.tex`, Proposition `PropApp` (Appendix):
- Complete-codomain near-optimality (`propApp_complete_*`) and finite-dimensional exact-factor
  near-optimality (`propApp_finiteDimensional_*`).
-/

@[expose] public section

open Module Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_09894

/-- Near-optimality factor $C(Z, M) = \min\{\mathrm{proj}(Z), 1 + \sqrt{M}\} \in [0, \infty)$ for
vector-valued recovery in a real normed space $Z$ from $M$ scalar observations. -/
noncomputable def propAppFactor (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (M : ℕ) :
    ℝ≥0∞ :=
  min (NormedSpace.projectionConstant ℝ Z) (1 + ENNReal.ofReal √(M : ℝ))

/-- Defining formula for `propAppFactor`. -/
theorem propAppFactor_def (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (M : ℕ) :
    propAppFactor Z M = min (NormedSpace.projectionConstant ℝ Z) (1 + ENNReal.ofReal √(M : ℝ)) :=
  rfl

/-- `propAppFactor Z M` is always finite because it is bounded by `1 + √M`. -/
theorem propAppFactor_lt_top (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (M : ℕ) :
    propAppFactor Z M < ⊤ := by
  refine (min_le_right _ _).trans_lt ?_
  exact ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩

/-- Core linear-factorization lemma for complete codomains `Z`: produces a linear map
`A : (Fin M → ℝ) →ₗ[ℝ] Z` vanishing on a given complement `W_comp` of `(span S).map Λ` such that
`‖Γ x - A (Λ x)‖ ≤ (C + ε) * L * gauge(x)` across `span S`. -/
private theorem exists_linear_factor_complete {F Z : Type*}
    [AddCommGroup F] [Module ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {M : ℕ} {K : Set F} (hK_conv : Convex ℝ K) (hK_ne : K.Nonempty)
    (Λ : F →ₗ[ℝ] (Fin M → ℝ)) (Γ : F →ₗ[ℝ] Z)
    {L : ℝ} (hL_eq : infoLowerBound K Λ Γ = ENNReal.ofReal L) (hL_nn : 0 ≤ L)
    {ε : ℝ} (hε : 0 < ε)
    {W_comp : Submodule ℝ (Fin M → ℝ)}
    (hCompl : IsCompl (LinearMap.range (Λ.domRestrict (Submodule.span ℝ (symModelSet K))))
      W_comp) :
    ∃ A : (Fin M → ℝ) →ₗ[ℝ] Z,
      (∀ w ∈ W_comp, A w = 0) ∧
      ∀ x : Submodule.span ℝ (symModelSet K),
        ‖Γ x.1 - A (Λ x.1)‖ ≤ ((propAppFactor Z M).toReal + ε) * L *
          gauge {y : Submodule.span ℝ (symModelSet K) | (y : F) ∈ symModelSet K} x := by
  let S := symModelSet K
  let F₀ := Submodule.span ℝ S
  let S₀ : Set F₀ := {x : F₀ | (x : F) ∈ S}
  obtain ⟨hS₀_conv, hS₀_bal, hS₀_abs⟩ := symModelSet_span_properties hK_conv hK_ne
  let pSem : Seminorm ℝ F₀ := gaugeSeminorm hS₀_bal hS₀_conv hS₀_abs
  -- Form the Hausdorff normed quotient `Q = F₀ ⧸ ker pSem`.
  let N_ker : Submodule ℝ F₀ :=
    { carrier := {x : F₀ | pSem x = 0}
      zero_mem' := map_zero pSem
      add_mem' := fun {x y} hx hy ↦
        le_antisymm ((map_add_le_add pSem x y).trans_eq (by rw [hx, hy, add_zero]))
          (apply_nonneg pSem _)
      smul_mem' := fun r {x} _ ↦ by
        change pSem (r • x) = 0
        rw [map_smul_eq_mul]
        simp_all }
  let Q := F₀ ⧸ N_ker
  have hp_wellDef : ∀ x y : F₀, N_ker.quotientRel x y →
      pSem x = pSem y := fun x y hxy ↦ by
    have hsub : x - y ∈ N_ker := (Submodule.quotientRel_def N_ker).1 hxy
    have h0 : pSem (x - y) = 0 := hsub
    have h1 : pSem x ≤ pSem y := by
      calc pSem x = pSem ((x - y) + y) := by rw [sub_add_cancel]
        _ ≤ pSem (x - y) + pSem y := map_add_le_add pSem _ _
        _ = pSem y := by rw [h0, zero_add]
    have h2 : pSem y ≤ pSem x := by
      calc pSem y = pSem (x - (x - y)) := by rw [sub_sub_cancel]
        _ ≤ pSem x + pSem (-(x - y)) := by
            simpa [sub_eq_add_neg] using map_add_le_add pSem x (-(x - y))
        _ = pSem x := by rw [map_neg_eq_map, h0, add_zero]
    exact le_antisymm h1 h2
  let qNormFun : Q → ℝ := fun q ↦ Quotient.liftOn' q pSem hp_wellDef
  let qAddGroupNorm : AddGroupNorm Q :=
    { toFun := qNormFun
      map_zero' := map_zero pSem
      add_le' := fun q₁ q₂ ↦
        Quotient.inductionOn₂' q₁ q₂ fun x y ↦ map_add_le_add pSem x y
      neg' := fun q ↦ Quotient.inductionOn' q fun x ↦ map_neg_eq_map pSem x
      eq_zero_of_map_eq_zero' := fun q hq ↦
        Quotient.inductionOn' q (fun x hx ↦ (Submodule.Quotient.mk_eq_zero N_ker).2 hx) hq }
  let _ : NormedAddCommGroup Q := qAddGroupNorm.toNormedAddCommGroup
  have hQ_norm_mk : ∀ x : F₀, ‖(N_ker.mkQ x : Q)‖ = pSem x := fun _ ↦ rfl
  let _ : NormedSpace ℝ Q :=
    { norm_smul_le := fun r q ↦
        Quotient.inductionOn' q fun x ↦ (map_smul_eq_mul pSem r x).le }
  let K₀ : Submodule ℝ F₀ := LinearMap.ker (Λ.domRestrict F₀)
  let W₀ : Submodule ℝ Q := K₀.map N_ker.mkQ
  -- `Γ` vanishes on `K₀ ∩ N_ker`, so it descends to `T₀ : W₀ →L[ℝ] Z` with `‖T₀‖ ≤ L`.
  have hΓ_bound : ∀ x : F₀, x ∈ K₀ → ‖Γ x.1‖ ≤ L * pSem x :=
    fun x hx ↦ norm_gamma_le_gauge_on_ker Λ Γ hL_eq hL_nn hS₀_abs x hx
  have hker_sub : K₀ ⊓ N_ker ≤ LinearMap.ker (Γ.domRestrict F₀) := fun x ⟨hxK, hxN⟩ ↦ by
    have hle := hΓ_bound x hxK
    have hp0 : pSem x = 0 := hxN
    rw [hp0, mul_zero] at hle
    exact norm_le_zero_iff.1 hle
  let mkW₀ : K₀ →ₗ[ℝ] W₀ := N_ker.mkQ.restrict (p := K₀) (q := W₀) fun x hx ↦ ⟨x, hx, rfl⟩
  have hmkW₀_surj : Function.Surjective mkW₀ := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hmkW₀_ker : LinearMap.ker mkW₀ ≤ LinearMap.ker ((Γ.domRestrict F₀).domRestrict K₀) := by
    intro ⟨x, hxK⟩ hx_mk
    have hxN : x ∈ N_ker := by
      have h0 : N_ker.mkQ x = 0 := congrArg Subtype.val hx_mk
      exact (Submodule.Quotient.mk_eq_zero N_ker).1 h0
    exact hker_sub ⟨hxK, hxN⟩
  let T₀_lin : W₀ →ₗ[ℝ] Z :=
    ((LinearMap.ker mkW₀).liftQ ((Γ.domRestrict F₀).domRestrict K₀) hmkW₀_ker).comp
      (mkW₀.quotKerEquivOfSurjective hmkW₀_surj).symm.toLinearMap
  have hT₀_apply : ∀ (x : F₀) (hx : x ∈ K₀),
      T₀_lin ⟨N_ker.mkQ x, x, hx, rfl⟩ = Γ x.1 := fun x hx ↦ by
    let e := mkW₀.quotKerEquivOfSurjective hmkW₀_surj
    change (LinearMap.ker mkW₀).liftQ _ hmkW₀_ker (e.symm (mkW₀ ⟨x, hx⟩)) = Γ x.1
    have hq : e.symm (mkW₀ ⟨x, hx⟩) = Submodule.Quotient.mk ⟨x, hx⟩ :=
      e.injective (by rw [e.apply_symm_apply]; rfl)
    rw [hq, Submodule.liftQ_apply]
    rfl
  let T₀ : W₀ →L[ℝ] Z := T₀_lin.mkContinuous L fun w ↦ by
    rcases w with ⟨_, x, hx, rfl⟩
    rw [hT₀_apply x hx]
    exact hΓ_bound x hx
  have hT₀_norm : ‖T₀‖ ≤ L := LinearMap.mkContinuous_norm_le _ hL_nn _
  -- Codimension bound: `finrank ℝ (Q ⧸ W₀.topologicalClosure) ≤ M`.
  let W₁ : Submodule ℝ Q := W₀.topologicalClosure
  have hW₁_closed : IsClosed (W₁ : Set Q) := W₀.isClosed_topologicalClosure
  have hK₀_le_ker : K₀ ≤ LinearMap.ker (W₁.mkQ.comp N_ker.mkQ) := fun x hx ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact W₀.le_topologicalClosure ⟨x, hx, rfl⟩
  let surj_map : (F₀ ⧸ K₀) →ₗ[ℝ] (Q ⧸ W₁) := K₀.liftQ (W₁.mkQ.comp N_ker.mkQ) hK₀_le_ker
  have hsurj : Function.Surjective surj_map := fun z ↦ by
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective W₁ z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N_ker q
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  let inj_obs : (F₀ ⧸ K₀) →ₗ[ℝ] (Fin M → ℝ) :=
    (LinearMap.range (Λ.domRestrict F₀)).subtype.comp
      (Λ.domRestrict F₀).quotKerEquivRange.toLinearMap
  have hinj_obs : Function.Injective inj_obs :=
    Subtype.val_injective.comp (Λ.domRestrict F₀).quotKerEquivRange.injective
  have _ : FiniteDimensional ℝ (F₀ ⧸ K₀) :=
    FiniteDimensional.of_injective inj_obs hinj_obs
  have _ : FiniteDimensional ℝ (Q ⧸ W₁) :=
    surj_map.finiteDimensional_of_surjective (LinearMap.range_eq_top.2 hsurj)
  have hdim_le : Module.finrank ℝ (Q ⧸ W₁) ≤ M :=
    (surj_map.finrank_le_finrank_of_surjective hsurj).trans
      ((LinearMap.finrank_le_finrank_of_injective hinj_obs).trans (by simp))
  -- Extend `T₀ : W₀ →L[ℝ] Z` to `T' : Q →L[ℝ] Z` with `‖T'‖ ≤ (C + ε) * L`.
  set C_val : ℝ := (propAppFactor Z M).toReal
  have hC_nn : 0 ≤ C_val := ENNReal.toReal_nonneg
  have hC_eq : propAppFactor Z M = ENNReal.ofReal C_val :=
    (ENNReal.ofReal_toReal (propAppFactor_lt_top Z M).ne).symm
  have h_ext : ∃ T' : Q →L[ℝ] Z, (∀ w : W₀, T' w = T₀ w) ∧ ‖T'‖ ≤ (C_val + ε) * L := by
    rcases min_cases (NormedSpace.projectionConstant ℝ Z) (1 + ENNReal.ofReal √(M : ℝ)) with
      ⟨hmin_eq, _⟩ | ⟨hmin_eq, _⟩
    · -- Branch 1: `propAppFactor Z M = projectionConstant ℝ Z`.
      have hpc_lt : NormedSpace.projectionConstant ℝ Z < ENNReal.ofReal (C_val + ε) := by
        have hpc_eq : NormedSpace.projectionConstant ℝ Z = ENNReal.ofReal C_val := by
          rw [← hC_eq, propAppFactor_def, hmin_eq]
        rw [hpc_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos hC_nn hε)).2
          (lt_add_of_pos_right C_val hε)
      obtain ⟨T', hT'_ext, hT'_norm⟩ := exists_extension_of_projectionConstant_lt hpc_lt W₀ T₀
      refine ⟨T', hT'_ext, ?_⟩
      have hle : ‖T'‖ₑ ≤ ENNReal.ofReal ((C_val + ε) * L) := by
        calc ‖T'‖ₑ ≤ ENNReal.ofReal (C_val + ε) * ‖T₀‖ₑ := hT'_norm
          _ ≤ ENNReal.ofReal (C_val + ε) * ENNReal.ofReal L := by
              gcongr
              rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal hT₀_norm
          _ = ENNReal.ofReal ((C_val + ε) * L) :=
              (ENNReal.ofReal_mul (add_nonneg hC_nn hε.le)).symm
      rw [← ofReal_norm] at hle
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (add_nonneg hC_nn hε.le) hL_nn)).1 hle
    · -- Branch 2: `propAppFactor Z M = 1 + √M` via closure extension + Garling–Gordon.
      have hC_val : C_val = 1 + √(M : ℝ) := by
        have h1 : propAppFactor Z M = ENNReal.ofReal (1 + √(M : ℝ)) := by
          rw [propAppFactor_def, hmin_eq, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (Real.sqrt_nonneg _)]
        dsimp [C_val]
        rw [h1, ENNReal.toReal_ofReal (by positivity)]
      let ι_lin : W₀ →ₗ[ℝ] W₁ := W₀.inclusion W₀.le_topologicalClosure
      let ι : W₀ →L[ℝ] W₁ := ι_lin.mkContinuous 1 fun w ↦ by simp [ι_lin]
      have hι_dense : DenseRange ι := by
        intro y
        rw [Metric.mem_closure_iff]
        intro δ hδ
        have hy_cl : (y : Q) ∈ closure (W₀ : Set Q) := y.2
        rw [Metric.mem_closure_iff] at hy_cl
        obtain ⟨z, hzW₀, hdist⟩ := hy_cl δ hδ
        exact ⟨_, ⟨⟨z, hzW₀⟩, rfl⟩, hdist⟩
      have hι_unif : IsUniformInducing ι :=
        (Isometry.of_dist_eq (f := ι) fun _ _ ↦ rfl).isUniformInducing
      let T₁ : W₁ →L[ℝ] Z := T₀.extend ι
      have hT₁_ext : ∀ w : W₀, T₁ (ι w) = T₀ w := fun w ↦ T₀.extend_eq hι_dense hι_unif w
      have hT₁_norm : ‖T₁‖ ≤ L := by
        have h1 : ‖T₁‖ ≤ (1 : ℝ≥0) * ‖T₀‖ :=
          T₀.opNorm_extend_le hι_dense fun w ↦ by
            change ‖w.1‖ ≤ (1 : ℝ≥0) * ‖(ι w).1‖
            rw [NNReal.coe_one, one_mul]
            rfl
        have h1' : ‖T₁‖ ≤ ‖T₀‖ := by simpa only [NNReal.coe_one, one_mul] using h1
        exact h1'.trans hT₀_norm
      obtain ⟨R, hR_idem, hR_ker, hR_norm⟩ :=
        W₁.exists_isIdempotentElem_ker_eq_norm_le_sqrt_finrank_add hW₁_closed hε
      let P_map : Q →L[ℝ] Q := ContinuousLinearMap.id ℝ Q - R
      have hP_mem : ∀ q : Q, P_map q ∈ W₁ := fun q ↦ by
        rw [← hR_ker, LinearMap.mem_ker]
        change R (q - R q) = 0
        rw [map_sub, ← mul_apply_eq_comp, hR_idem.eq, sub_self]
      let P₁ : Q →L[ℝ] W₁ := P_map.codRestrict W₁ hP_mem
      have hP₁_norm : ‖P₁‖ ≤ C_val + ε := by
        have hsqrt : √(Module.finrank ℝ (Q ⧸ W₁) : ℝ) ≤ √(M : ℝ) :=
          Real.sqrt_le_sqrt (Nat.cast_le.2 hdim_le)
        have h1_le_C : 1 + ‖R‖ ≤ C_val + ε := by linarith [hC_val, hR_norm, hsqrt]
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q ↦ ?_
        calc ‖P₁ q‖ = ‖q - R q‖ := rfl
          _ ≤ ‖q‖ + ‖R q‖ := norm_sub_le _ _
          _ ≤ 1 * ‖q‖ + ‖R‖ * ‖q‖ := by rw [one_mul]; gcongr; exact R.le_opNorm q
          _ = (1 + ‖R‖) * ‖q‖ := by ring
          _ ≤ (C_val + ε) * ‖q‖ := mul_le_mul_of_nonneg_right h1_le_C (norm_nonneg q)
      let T' : Q →L[ℝ] Z := T₁.comp P₁
      refine ⟨T', fun w ↦ ?_, ?_⟩
      · have hRw : R (w : Q) = 0 := by
          have hw₁ : (w : Q) ∈ W₁ := W₀.le_topologicalClosure w.2
          rwa [← hR_ker, LinearMap.mem_ker] at hw₁
        have hP₁w : P₁ (w : Q) = ι w := by
          apply Subtype.ext
          change (w : Q) - R (w : Q) = (w : Q)
          rw [hRw, sub_zero]
        change T₁ (P₁ (w : Q)) = T₀ w
        rw [hP₁w, hT₁_ext]
      · calc ‖T'‖ ≤ ‖T₁‖ * ‖P₁‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ L * (C_val + ε) := by gcongr
          _ = (C_val + ε) * L := mul_comm _ _
  obtain ⟨T', hT'_ext, hT'_norm⟩ := h_ext
  let G₀ : F₀ →ₗ[ℝ] Z := T'.toLinearMap.comp N_ker.mkQ
  let H₀ : F₀ →ₗ[ℝ] Z := Γ.domRestrict F₀ - G₀
  have hker_le : K₀ ≤ LinearMap.ker H₀ := fun x hx ↦ by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    calc Γ x.1 = T₀ ⟨N_ker.mkQ x, x, hx, rfl⟩ := (hT₀_apply x hx).symm
      _ = T' (N_ker.mkQ x) := (hT'_ext ⟨N_ker.mkQ x, x, hx, rfl⟩).symm
      _ = G₀ x := rfl
  let A : (Fin M → ℝ) →ₗ[ℝ] Z := factorThroughObs Λ H₀ hker_le hCompl
  refine ⟨A, fun w hw ↦ factorThroughObs_apply_compl Λ H₀ hker_le hCompl hw, fun x ↦ ?_⟩
  have hA : A (Λ x.1) = Γ x.1 - G₀ x := factorThroughObs_apply_obs Λ H₀ hker_le hCompl x
  have hsub : Γ x.1 - A (Λ x.1) = T' (N_ker.mkQ x) := by
    rw [hA, sub_sub_cancel]
    rfl
  rw [hsub]
  calc ‖T' (N_ker.mkQ x)‖ ≤ ‖T'‖ * ‖N_ker.mkQ x‖ := T'.le_opNorm _
    _ ≤ ((C_val + ε) * L) * pSem x := by
        rw [hQ_norm_mk]
        exact mul_le_mul_of_nonneg_right hT'_norm (apply_nonneg pSem x)
    _ = (C_val + ε) * L * gauge S₀ x := rfl

/-- Deduces affine, origin-anchored linear, and origin-symmetric linear near-optimal recovery
bounds directly from a linear factor `A` satisfying `‖Γ x - A (Λ x)‖ ≤ B * L * gauge(x)`. -/
private theorem gwce_le_two_mul_of_linear_factor {F Z : Type*}
    [AddCommGroup F] [Module ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {M : ℕ} {K : Set F} {f₀ : F} (hf₀ : f₀ ∈ K)
    (Λ : F →ₗ[ℝ] (Fin M → ℝ)) (Γ : F →ₗ[ℝ] Z)
    {B L : ℝ} (hB_nn : 0 ≤ B) (hL_nn : 0 ≤ L) (hL_eq : infoLowerBound K Λ Γ = ENNReal.ofReal L)
    (A : (Fin M → ℝ) →ₗ[ℝ] Z)
    (hA : ∀ x : Submodule.span ℝ (symModelSet K),
      ‖Γ x.1 - A (Λ x.1)‖ ≤ B * L *
        gauge {y : Submodule.span ℝ (symModelSet K) | (y : F) ∈ symModelSet K} x) :
    let d := Γ f₀ - A (Λ f₀)
    let Δ : (Fin M → ℝ) →ᵃ[ℝ] Z := A.toAffineMap + AffineMap.const ℝ (Fin M → ℝ) d
    gwce K Λ Γ Δ ≤ 2 * ENNReal.ofReal B * infoLowerBound K Λ Γ := by
  intro d Δ
  rw [hL_eq, gwce_le_iff]
  intro f hf
  let S := symModelSet K
  let F₀ := Submodule.span ℝ S
  let S₀ : Set F₀ := {x : F₀ | (x : F) ∈ S}
  have huS : (1 / 2 : ℝ) • (f - f₀) ∈ S := mem_symModelSet_iff.2 ⟨f, hf, f₀, hf₀, rfl⟩
  let u : F₀ := ⟨(1 / 2 : ℝ) • (f - f₀), Submodule.subset_span huS⟩
  have hgu : gauge S₀ u ≤ 1 := gauge_le_one_of_mem huS
  have hrew : Γ f - Δ (Λ f) = (2 : ℝ) • (Γ u.1 - A (Λ u.1)) := by
    have hΔ : Δ (Λ f) = A (Λ f) + (Γ f₀ - A (Λ f₀)) := rfl
    have hu_coe : (2 : ℝ) • u.1 = f - f₀ := by
      change (2 : ℝ) • ((1 / 2 : ℝ) • (f - f₀)) = f - f₀
      rw [smul_smul]
      norm_num
    rw [hΔ, smul_sub, ← map_smul A, ← map_smul Λ, ← map_smul Γ, hu_coe, map_sub Γ, map_sub Λ,
      map_sub A]
    abel
  have hnorm : ‖Γ f - Δ (Λ f)‖ ≤ 2 * B * L := by
    rw [hrew, norm_smul, Real.norm_of_nonneg zero_le_two]
    calc 2 * ‖Γ u.1 - A (Λ u.1)‖ ≤ 2 * (B * L * gauge S₀ u) := by
          gcongr
          exact hA u
      _ ≤ 2 * (B * L * 1) := by gcongr
      _ = 2 * B * L := by ring
  calc ‖Γ f - Δ (Λ f)‖ₑ = ENNReal.ofReal ‖Γ f - Δ (Λ f)‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (2 * B * L) := ENNReal.ofReal_le_ofReal hnorm
    _ = 2 * ENNReal.ofReal B * ENNReal.ofReal L := by
        rw [ENNReal.ofReal_mul (mul_nonneg zero_le_two hB_nn),
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

/-- Helper: if `infoLowerBound K Λ Γ = ⊤` and `c ≠ 0`, any map `Δ` satisfies
`IsNearOptimalRecovery K Λ Γ c Δ`. -/
private theorem isNearOptimalRecovery_of_infoLowerBound_eq_top
    {F Y Z : Type*} [AddCommGroup F] [Module ℝ F] [AddCommGroup Y] [Module ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {K : Set F} {Λ : F →ₗ[ℝ] Y} {Γ : F →ₗ[ℝ] Z} {c : ℝ≥0∞}
    (htop : infoLowerBound K Λ Γ = ⊤) (hc : c ≠ 0) (Δ : Y → Z) :
    IsNearOptimalRecovery K Λ Γ c Δ := fun Δ' ↦ by
  have h := infoLowerBound_le_gwce K Λ Γ Δ'
  rw [htop] at h
  rw [top_le_iff.1 h, ENNReal.mul_top hc]
  exact le_top

/-- Near-optimal affine recovery in any complete normed codomain `Z`: for every convex model set
`K ⊆ F` and `ε > 0`, there exists an affine recovery map with near-optimality factor
`2 * (propAppFactor Z M + ENNReal.ofReal ε)`. -/
theorem propApp_complete_affine {F Z : Type*} [AddCommGroup F] [Module ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {M : ℕ} {K : Set F} (hK : Convex ℝ K) (Λ : F →ₗ[ℝ] (Fin M → ℝ)) (Γ : F →ₗ[ℝ] Z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Δ : (Fin M → ℝ) →ᵃ[ℝ] Z,
      IsNearOptimalRecovery K Λ Γ (2 * (propAppFactor Z M + ENNReal.ofReal ε)) Δ := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨0, fun _ ↦ by simp⟩
  by_cases htop : infoLowerBound K Λ Γ = ⊤
  · exact ⟨0, isNearOptimalRecovery_of_infoLowerBound_eq_top htop
      (mul_ne_zero (by norm_num) (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hε) le_add_self).ne') _⟩
  set L : ℝ := (infoLowerBound K Λ Γ).toReal
  have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
  have hL_eq : infoLowerBound K Λ Γ = ENNReal.ofReal L := (ENNReal.ofReal_toReal htop).symm
  obtain ⟨W_comp, hCompl⟩ :=
    (LinearMap.range (Λ.domRestrict (Submodule.span ℝ (symModelSet K)))).exists_isCompl
  obtain ⟨A, -, hA⟩ := exists_linear_factor_complete hK hK_ne Λ Γ hL_eq hL_nn hε hCompl
  obtain ⟨f₀, hf₀⟩ := hK_ne
  let d := Γ f₀ - A (Λ f₀)
  let Δ : (Fin M → ℝ) →ᵃ[ℝ] Z := A.toAffineMap + AffineMap.const ℝ (Fin M → ℝ) d
  refine ⟨Δ, fun Δ' ↦ ?_⟩
  set C_val : ℝ := (propAppFactor Z M).toReal
  have hC_nn : 0 ≤ C_val := ENNReal.toReal_nonneg
  have hB_eq : ENNReal.ofReal (C_val + ε) = propAppFactor Z M + ENNReal.ofReal ε := by
    rw [ENNReal.ofReal_add hC_nn hε.le, ENNReal.ofReal_toReal (propAppFactor_lt_top Z M).ne]
  have hle := gwce_le_two_mul_of_linear_factor hf₀ Λ Γ (add_nonneg hC_nn hε.le) hL_nn hL_eq A hA
  rw [hB_eq] at hle
  exact hle.trans (mul_le_mul_right (infoLowerBound_le_gwce K Λ Γ Δ') _)

/-- Near-optimal linear recovery in any complete normed codomain `Z` when `K` is convex and
contains the origin. -/
theorem propApp_complete_linear_of_zero_mem {F Z : Type*} [AddCommGroup F] [Module ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {M : ℕ} {K : Set F} (hK : Convex ℝ K) (h0 : (0 : F) ∈ K)
    (Λ : F →ₗ[ℝ] (Fin M → ℝ)) (Γ : F →ₗ[ℝ] Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ Δ : (Fin M → ℝ) →ₗ[ℝ] Z,
      IsNearOptimalRecovery K Λ Γ (2 * (propAppFactor Z M + ENNReal.ofReal ε)) Δ := by
  by_cases htop : infoLowerBound K Λ Γ = ⊤
  · exact ⟨0, isNearOptimalRecovery_of_infoLowerBound_eq_top htop
      (mul_ne_zero (by norm_num) (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hε) le_add_self).ne') _⟩
  set L : ℝ := (infoLowerBound K Λ Γ).toReal
  have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
  have hL_eq : infoLowerBound K Λ Γ = ENNReal.ofReal L := (ENNReal.ofReal_toReal htop).symm
  obtain ⟨W_comp, hCompl⟩ :=
    (LinearMap.range (Λ.domRestrict (Submodule.span ℝ (symModelSet K)))).exists_isCompl
  obtain ⟨A, -, hA⟩ := exists_linear_factor_complete hK ⟨0, h0⟩ Λ Γ hL_eq hL_nn hε hCompl
  refine ⟨A, fun Δ' ↦ ?_⟩
  set C_val : ℝ := (propAppFactor Z M).toReal
  have hC_nn : 0 ≤ C_val := ENNReal.toReal_nonneg
  have hB_eq : ENNReal.ofReal (C_val + ε) = propAppFactor Z M + ENNReal.ofReal ε := by
    rw [ENNReal.ofReal_add hC_nn hε.le, ENNReal.ofReal_toReal (propAppFactor_lt_top Z M).ne]
  have hle := gwce_le_two_mul_of_linear_factor h0 Λ Γ (add_nonneg hC_nn hε.le) hL_nn hL_eq A hA
  have hΔ_eq : (A.toAffineMap + AffineMap.const ℝ (Fin M → ℝ) (Γ 0 - A (Λ 0)) :
      (Fin M → ℝ) → Z) = A := by
    ext y
    change A y + (Γ 0 - A (Λ 0)) = A y
    simp
  have hle' : gwce K Λ Γ A ≤ 2 * (propAppFactor Z M + ENNReal.ofReal ε) * infoLowerBound K Λ Γ := by
    change gwce K Λ Γ (A.toAffineMap + AffineMap.const ℝ (Fin M → ℝ) (Γ 0 - A (Λ 0))) ≤ _ at hle
    rwa [hΔ_eq, hB_eq] at hle
  exact hle'.trans (mul_le_mul_right (infoLowerBound_le_gwce K Λ Γ Δ') _)

/-- Near-optimal linear recovery in any complete normed codomain `Z` with factor
`propAppFactor Z M + ENNReal.ofReal ε` when `K` is convex and symmetric about the origin. -/
theorem propApp_complete_symmetric {F Z : Type*} [AddCommGroup F] [Module ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {M : ℕ} {K : Set F} (hK : Convex ℝ K) (hsym : ∀ f ∈ K, -f ∈ K)
    (Λ : F →ₗ[ℝ] (Fin M → ℝ)) (Γ : F →ₗ[ℝ] Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ Δ : (Fin M → ℝ) →ₗ[ℝ] Z,
      IsNearOptimalRecovery K Λ Γ (propAppFactor Z M + ENNReal.ofReal ε) Δ := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨0, fun _ ↦ by simp⟩
  by_cases htop : infoLowerBound K Λ Γ = ⊤
  · exact ⟨0, isNearOptimalRecovery_of_infoLowerBound_eq_top htop
      (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hε) le_add_self).ne' _⟩
  set L : ℝ := (infoLowerBound K Λ Γ).toReal
  have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
  have hL_eq : infoLowerBound K Λ Γ = ENNReal.ofReal L := (ENNReal.ofReal_toReal htop).symm
  have hS_eq : symModelSet K = K := symModelSet_eq_self hK hsym
  obtain ⟨W_comp, hCompl⟩ :=
    (LinearMap.range (Λ.domRestrict (Submodule.span ℝ (symModelSet K)))).exists_isCompl
  obtain ⟨A, -, hA⟩ := exists_linear_factor_complete hK hK_ne Λ Γ hL_eq hL_nn hε hCompl
  refine ⟨A, fun Δ' ↦ ?_⟩
  set C_val : ℝ := (propAppFactor Z M).toReal
  have hC_nn : 0 ≤ C_val := ENNReal.toReal_nonneg
  have hB_eq : ENNReal.ofReal (C_val + ε) = propAppFactor Z M + ENNReal.ofReal ε := by
    rw [ENNReal.ofReal_add hC_nn hε.le, ENNReal.ofReal_toReal (propAppFactor_lt_top Z M).ne]
  have hgwce_le : gwce K Λ Γ A ≤ (propAppFactor Z M + ENNReal.ofReal ε) * infoLowerBound K Λ Γ := by
    rw [← hB_eq, hL_eq, gwce_le_iff]
    intro f hf
    have hfS : f ∈ symModelSet K := by rw [hS_eq]; exact hf
    let x : Submodule.span ℝ (symModelSet K) := ⟨f, Submodule.subset_span hfS⟩
    have hgx : gauge {y : Submodule.span ℝ (symModelSet K) | (y : F) ∈ symModelSet K} x ≤ 1 :=
      gauge_le_one_of_mem hfS
    have hnorm : ‖Γ f - A (Λ f)‖ ≤ (C_val + ε) * L :=
      (hA x).trans (mul_le_of_le_one_right (mul_nonneg (add_nonneg hC_nn hε.le) hL_nn) hgx)
    calc ‖Γ f - A (Λ f)‖ₑ = ENNReal.ofReal ‖Γ f - A (Λ f)‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal ((C_val + ε) * L) := ENNReal.ofReal_le_ofReal hnorm
      _ = ENNReal.ofReal (C_val + ε) * ENNReal.ofReal L :=
          ENNReal.ofReal_mul (add_nonneg hC_nn hε.le)
  exact hgwce_le.trans (mul_le_mul_right (infoLowerBound_le_gwce K Λ Γ Δ') _)

/-- Compactness limit in finite-dimensional codomains `Z`: eliminates the `+ ε` slack from
`exists_linear_factor_complete`, yielding an exact `propAppFactor Z M` linear factor. -/
private theorem exists_linear_factor_finiteDimensional {F Z : Type*}
    [AddCommGroup F] [Module ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {M : ℕ} {K : Set F} (hK_conv : Convex ℝ K) (hK_ne : K.Nonempty)
    (Λ : F →ₗ[ℝ] (Fin M → ℝ)) (Γ : F →ₗ[ℝ] Z)
    {L : ℝ} (hL_eq : infoLowerBound K Λ Γ = ENNReal.ofReal L) (hL_nn : 0 ≤ L) :
    ∃ A : (Fin M → ℝ) →ₗ[ℝ] Z,
      ∀ x : Submodule.span ℝ (symModelSet K),
        ‖Γ x.1 - A (Λ x.1)‖ ≤ (propAppFactor Z M).toReal * L *
          gauge {y : Submodule.span ℝ (symModelSet K) | (y : F) ∈ symModelSet K} x := by
  let S := symModelSet K
  let F₀ := Submodule.span ℝ S
  let S₀ : Set F₀ := {x : F₀ | (x : F) ∈ S}
  let V_Λ := LinearMap.range (Λ.domRestrict F₀)
  obtain ⟨W_comp, hCompl⟩ := V_Λ.exists_isCompl
  have hε_pos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k ↦ by positivity
  choose A_seq hA_compl hA_bound using fun k : ℕ ↦
    exists_linear_factor_complete hK_conv hK_ne Λ Γ hL_eq hL_nn (hε_pos k) hCompl
  -- Decompose each standard basis vector `Pi.single m 1` along `V_Λ ⊕ W_comp`.
  let projV := V_Λ.projectionOnto W_comp hCompl
  have hdecomp : ∀ y : Fin M → ℝ, y - (projV y : Fin M → ℝ) ∈ W_comp := fun y ↦ by
    have h := Submodule.projection_add_projection_eq_self hCompl y
    have hmem := (W_comp.projectionOnto V_Λ hCompl.symm y).2
    have heq : y - (projV y : Fin M → ℝ) = (W_comp.projectionOnto V_Λ hCompl.symm y : Fin M → ℝ) :=
      sub_eq_of_eq_add' h.symm
    rwa [heq]
  choose x_lift hx_lift using fun m : Fin M ↦ (projV (Pi.single m 1)).2
  set C_val : ℝ := (propAppFactor Z M).toReal
  have hC_nn : 0 ≤ C_val := ENNReal.toReal_nonneg
  let R_m : Fin M → ℝ := fun m ↦ ‖Γ (x_lift m).1‖ + (C_val + 1) * L * gauge S₀ (x_lift m)
  let R_max : ℝ := ∑ m : Fin M, (|R_m m| + 1)
  have hseq_bdd : ∀ (k : ℕ) (m : Fin M), ‖A_seq k (Pi.single m 1)‖ ≤ R_max := fun k m ↦ by
    have hw : A_seq k (Pi.single m 1 - (projV (Pi.single m 1) : Fin M → ℝ)) = 0 :=
      hA_compl k _ (hdecomp (Pi.single m 1))
    have hA_eq : A_seq k (Pi.single m 1) = A_seq k (Λ (x_lift m).1) := by
      have h1 : A_seq k (Pi.single m 1) = A_seq k (projV (Pi.single m 1) : Fin M → ℝ) :=
        sub_eq_zero.1 (by rwa [← (A_seq k).map_sub])
      rw [h1, ← hx_lift m]
      rfl
    have h1_le : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hbd := hA_bound k (x_lift m)
    have hnorm_le : ‖A_seq k (Λ (x_lift m).1)‖ ≤ R_m m := by
      have htri : ‖A_seq k (Λ (x_lift m).1)‖ ≤
          ‖Γ (x_lift m).1‖ + ‖Γ (x_lift m).1 - A_seq k (Λ (x_lift m).1)‖ := by
        calc ‖A_seq k (Λ (x_lift m).1)‖
            = ‖Γ (x_lift m).1 - (Γ (x_lift m).1 - A_seq k (Λ (x_lift m).1))‖ := by abel_nf
          _ ≤ ‖Γ (x_lift m).1‖ + ‖Γ (x_lift m).1 - A_seq k (Λ (x_lift m).1)‖ := norm_sub_le _ _
      have hmon : (C_val + 1 / ((k : ℝ) + 1)) * L * gauge S₀ (x_lift m) ≤
          (C_val + 1) * L * gauge S₀ (x_lift m) := by
        gcongr
        exact gauge_nonneg _
      linarith
    have hRm_le : R_m m ≤ R_max := by
      calc R_m m ≤ |R_m m| + 1 := by linarith [le_abs_self (R_m m)]
        _ ≤ ∑ j : Fin M, (|R_m j| + 1) :=
            Finset.single_le_sum (f := fun j : Fin M ↦ |R_m j| + 1) (fun j _ ↦ by positivity)
              (Finset.mem_univ m)
    rw [hA_eq]
    exact hnorm_le.trans hRm_le
  have _ : ProperSpace (Fin M → Z) := FiniteDimensional.proper ℝ (Fin M → Z)
  have hcomp : IsCompact (Metric.closedBall (0 : Fin M → Z) R_max) := isCompact_closedBall _ _
  let u_seq : ℕ → (Fin M → Z) := fun k m ↦ A_seq k (Pi.single m 1)
  have hu_mem : ∀ k : ℕ, u_seq k ∈ Metric.closedBall (0 : Fin M → Z) R_max := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    exact hseq_bdd k
  obtain ⟨u_lim, -, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq hu_mem
  let A_lim : (Fin M → ℝ) →ₗ[ℝ] Z :=
    { toFun := fun y ↦ ∑ m : Fin M, y m • u_lim m
      map_add' := fun y₁ y₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r y ↦ by simp [Finset.smul_sum, mul_smul] }
  have hA_tend : ∀ y : Fin M → ℝ, Tendsto (fun k ↦ A_seq (φ k) y) atTop (𝓝 (A_lim y)) := fun y ↦ by
    have hy_eq : ∀ k : ℕ, A_seq (φ k) y = ∑ m : Fin M, y m • u_seq (φ k) m := fun k ↦ by
      conv_lhs => rw [← Finset.univ_sum_single y]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hsmul : Pi.single m (y m) = y m • (Pi.single m 1 : Fin M → ℝ) := by
        ext j
        simp [Pi.single_apply]
      rw [hsmul, map_smul]
    simp_rw [hy_eq]
    exact tendsto_finsetSum Finset.univ fun m _ ↦
      tendsto_const_nhds.smul ((tendsto_pi_nhds.1 hφ_tend) m)
  refine ⟨A_lim, fun x ↦ ?_⟩
  have hlhs_tend : Tendsto (fun k ↦ ‖Γ x.1 - A_seq (φ k) (Λ x.1)‖) atTop
      (𝓝 ‖Γ x.1 - A_lim (Λ x.1)‖) :=
    (tendsto_const_nhds.sub (hA_tend (Λ x.1))).norm
  have hinv_tend : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp hφ_mono.tendsto_atTop
  have hrhs_tend : Tendsto
      (fun k : ℕ ↦ (C_val + 1 / ((φ k : ℝ) + 1)) * L * gauge S₀ x) atTop
      (𝓝 (C_val * L * gauge S₀ x)) := by
    simpa using (((tendsto_const_nhds.add hinv_tend).mul tendsto_const_nhds).mul tendsto_const_nhds)
  exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend
    (Eventually.of_forall fun k ↦ hA_bound (φ k) x)

/-- Exact-factor near-optimal affine recovery in any finite-dimensional real normed space `Z`: for
every convex model set `K ⊆ F`, there exists an affine recovery map with near-optimality factor
`2 * propAppFactor Z M`. -/
theorem propApp_finiteDimensional_affine {F Z : Type*} [AddCommGroup F] [Module ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {M : ℕ} {K : Set F} (hK : Convex ℝ K) (Λ : F →ₗ[ℝ] (Fin M → ℝ)) (Γ : F →ₗ[ℝ] Z) :
    ∃ Δ : (Fin M → ℝ) →ᵃ[ℝ] Z, IsNearOptimalRecovery K Λ Γ (2 * propAppFactor Z M) Δ := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨0, fun _ ↦ by simp⟩
  rcases subsingleton_or_nontrivial Z with hZ_sub | hZ_nt
  · refine ⟨0, fun Δ ↦ ?_⟩
    have h0 : gwce K Λ Γ (0 : (Fin M → ℝ) →ᵃ[ℝ] Z) = 0 := by
      rw [gwce_def]
      simp [Subsingleton.elim (Γ _) 0, Subsingleton.elim ((0 : (Fin M → ℝ) →ᵃ[ℝ] Z) _) 0]
    rw [h0]
    exact OrderBot.bot_le _
  by_cases htop : infoLowerBound K Λ Γ = ⊤
  · exact ⟨0, isNearOptimalRecovery_of_infoLowerBound_eq_top htop
      (mul_ne_zero (by norm_num)
        (zero_lt_one.trans_le (le_min NormedSpace.one_le_projectionConstant le_self_add)).ne') _⟩
  set L : ℝ := (infoLowerBound K Λ Γ).toReal
  have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
  have hL_eq : infoLowerBound K Λ Γ = ENNReal.ofReal L := (ENNReal.ofReal_toReal htop).symm
  obtain ⟨A, hA⟩ := exists_linear_factor_finiteDimensional hK hK_ne Λ Γ hL_eq hL_nn
  obtain ⟨f₀, hf₀⟩ := hK_ne
  let d := Γ f₀ - A (Λ f₀)
  let Δ : (Fin M → ℝ) →ᵃ[ℝ] Z := A.toAffineMap + AffineMap.const ℝ (Fin M → ℝ) d
  refine ⟨Δ, fun Δ' ↦ ?_⟩
  have hle := gwce_le_two_mul_of_linear_factor hf₀ Λ Γ ENNReal.toReal_nonneg hL_nn hL_eq A hA
  rw [ENNReal.ofReal_toReal (propAppFactor_lt_top Z M).ne] at hle
  exact hle.trans (mul_le_mul_right (infoLowerBound_le_gwce K Λ Γ Δ') _)

/-- Exact-factor near-optimal linear recovery in any finite-dimensional real normed space `Z` when
`K` is convex and contains `0`. -/
theorem propApp_finiteDimensional_linear_of_zero_mem {F Z : Type*} [AddCommGroup F] [Module ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {M : ℕ} {K : Set F} (hK : Convex ℝ K) (h0 : (0 : F) ∈ K)
    (Λ : F →ₗ[ℝ] (Fin M → ℝ)) (Γ : F →ₗ[ℝ] Z) :
    ∃ Δ : (Fin M → ℝ) →ₗ[ℝ] Z, IsNearOptimalRecovery K Λ Γ (2 * propAppFactor Z M) Δ := by
  rcases subsingleton_or_nontrivial Z with hZ_sub | hZ_nt
  · refine ⟨0, fun _ ↦ ?_⟩
    have h0' : gwce K Λ Γ (0 : (Fin M → ℝ) →ₗ[ℝ] Z) = 0 := by
      rw [gwce_def]
      simp [Subsingleton.elim (Γ _) 0]
    simp [h0']
  by_cases htop : infoLowerBound K Λ Γ = ⊤
  · exact ⟨0, isNearOptimalRecovery_of_infoLowerBound_eq_top htop
      (mul_ne_zero (by norm_num)
        (zero_lt_one.trans_le (le_min NormedSpace.one_le_projectionConstant le_self_add)).ne') _⟩
  set L : ℝ := (infoLowerBound K Λ Γ).toReal
  have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
  have hL_eq : infoLowerBound K Λ Γ = ENNReal.ofReal L := (ENNReal.ofReal_toReal htop).symm
  obtain ⟨A, hA⟩ := exists_linear_factor_finiteDimensional hK ⟨0, h0⟩ Λ Γ hL_eq hL_nn
  refine ⟨A, fun Δ' ↦ ?_⟩
  have hle := gwce_le_two_mul_of_linear_factor h0 Λ Γ ENNReal.toReal_nonneg hL_nn hL_eq A hA
  have hΔ_eq : (A.toAffineMap + AffineMap.const ℝ (Fin M → ℝ) (Γ 0 - A (Λ 0)) :
      (Fin M → ℝ) → Z) = A := by
    ext y
    change A y + (Γ 0 - A (Λ 0)) = A y
    simp
  have hle' : gwce K Λ Γ A ≤ 2 * propAppFactor Z M * infoLowerBound K Λ Γ := by
    change gwce K Λ Γ (A.toAffineMap + AffineMap.const ℝ (Fin M → ℝ) (Γ 0 - A (Λ 0))) ≤ _ at hle
    rwa [hΔ_eq, ENNReal.ofReal_toReal (propAppFactor_lt_top Z M).ne] at hle
  exact hle'.trans (mul_le_mul_right (infoLowerBound_le_gwce K Λ Γ Δ') _)

/-- Exact-factor near-optimal linear recovery in any finite-dimensional real normed space `Z` with
factor `propAppFactor Z M` when `K` is convex and symmetric about the origin. -/
theorem propApp_finiteDimensional_symmetric {F Z : Type*} [AddCommGroup F] [Module ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {M : ℕ} {K : Set F} (hK : Convex ℝ K) (hsym : ∀ f ∈ K, -f ∈ K)
    (Λ : F →ₗ[ℝ] (Fin M → ℝ)) (Γ : F →ₗ[ℝ] Z) :
    ∃ Δ : (Fin M → ℝ) →ₗ[ℝ] Z, IsNearOptimalRecovery K Λ Γ (propAppFactor Z M) Δ := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨0, fun _ ↦ by simp⟩
  rcases subsingleton_or_nontrivial Z with hZ_sub | hZ_nt
  · refine ⟨0, fun _ ↦ ?_⟩
    have h0' : gwce K Λ Γ (0 : (Fin M → ℝ) →ₗ[ℝ] Z) = 0 := by
      rw [gwce_def]
      simp [Subsingleton.elim (Γ _) 0]
    simp [h0']
  by_cases htop : infoLowerBound K Λ Γ = ⊤
  · exact ⟨0, isNearOptimalRecovery_of_infoLowerBound_eq_top htop
      (zero_lt_one.trans_le (le_min NormedSpace.one_le_projectionConstant le_self_add)).ne' _⟩
  set L : ℝ := (infoLowerBound K Λ Γ).toReal
  have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
  have hL_eq : infoLowerBound K Λ Γ = ENNReal.ofReal L := (ENNReal.ofReal_toReal htop).symm
  have hS_eq : symModelSet K = K := symModelSet_eq_self hK hsym
  obtain ⟨A, hA⟩ := exists_linear_factor_finiteDimensional hK hK_ne Λ Γ hL_eq hL_nn
  refine ⟨A, fun Δ' ↦ ?_⟩
  have hgwce_le : gwce K Λ Γ A ≤ propAppFactor Z M * infoLowerBound K Λ Γ := by
    rw [← ENNReal.ofReal_toReal (propAppFactor_lt_top Z M).ne, hL_eq, gwce_le_iff]
    intro f hf
    have hfS : f ∈ symModelSet K := by rw [hS_eq]; exact hf
    let x : Submodule.span ℝ (symModelSet K) := ⟨f, Submodule.subset_span hfS⟩
    have hgx : gauge {y : Submodule.span ℝ (symModelSet K) | (y : F) ∈ symModelSet K} x ≤ 1 :=
      gauge_le_one_of_mem hfS
    have hnorm : ‖Γ f - A (Λ f)‖ ≤ (propAppFactor Z M).toReal * L :=
      (hA x).trans (mul_le_of_le_one_right (mul_nonneg ENNReal.toReal_nonneg hL_nn) hgx)
    calc ‖Γ f - A (Λ f)‖ₑ = ENNReal.ofReal ‖Γ f - A (Λ f)‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal ((propAppFactor Z M).toReal * L) := ENNReal.ofReal_le_ofReal hnorm
      _ = ENNReal.ofReal (propAppFactor Z M).toReal * ENNReal.ofReal L :=
          ENNReal.ofReal_mul ENNReal.toReal_nonneg
  exact hgwce_le.trans (mul_le_mul_right (infoLowerBound_le_gwce K Λ Γ Δ') _)


end Papers.arxiv_2412_09894
