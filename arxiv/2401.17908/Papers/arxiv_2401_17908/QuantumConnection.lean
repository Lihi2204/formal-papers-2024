module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Naudts, "Duality of quantum
   geometries", arXiv:2401.17908 (v3), https://arxiv.org/abs/2401.17908. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17908.Basic

/-!
# Quantum Connections, Dual Connections, Alpha-Families, and Product Form

This module formalizes quantum parallel transport connections on a `QuantumManifold`, their
bounded transport actions on completed Kubo–Mori tangent Hilbert spaces, Hilbert-space adjoint
and dual connection theory, unitary connections together with their one-parameter alpha-families,
and connections of the product form. All results are proved under standard Lean axioms.

## Main declarations

- `QuantumConnection`, `transport_isUnit`, `transport_ringInverse`, `transport_injective`,
  `adjoint_transport_mul_symm`, `image_hatTransport_algebra`.
- `hatTransport`, `hatTransportOp`, `hatTransportOp_coe`, `norm_hatTransport_kuboMori_le`,
  `norm_hatTransportOp_le`, `dualTransportRaw`, `kuboMoriInner_hatTransport_eq_dualTransportRaw`,
  `adjoint_hatTransportOp_apply_coe`, `adjoint_hatTransportOp_coe_of_mem`.
- `IsDualConnection`, `isDualConnection_symm`, `isDualConnection_transport_eq`,
  `isDualConnection_unique`, `hatTransportOp_dual_eq_adjoint_symm`, `dualConnection`,
  `isDualConnection_dualConnection`, `metricOp_sq_eq_adjoint_mul_dual`.
- `IsUnitaryConnection`, `isUnitaryConnection_iff_mem_unitary`, `alphaTransport`,
  `alphaConnection`, `adjoint_alphaTransport`, `isDualConnection_alphaConnection`,
  `isSelfDual_alphaConnection_zero`.
- `IsProductForm`, `transport_mul_of_isProductForm`, `isProductForm_alphaConnection`.

## Source correspondence

Corresponds to `alpha_arxiv_v3.tex` (`arXiv:2401.17908v3`):
- Quantum connections, axioms A1–A4, boundedness, and adjoint: `sect:qc:dualdef`, `qc:pihatdef`,
  `qc:prop:dual`, `qc:adj`.
- Dual connections and existence: `sect:dualcon`, `qg:dual:def`, `dual:dualdef`, `dual:expl`,
  `dual:prop:exist`, `dual:dualexplic`.
- Unitary transport and alpha-families: `dual:dualdef3`, `qg:alpha:def`, `prop:existalpha`.
- Connections of the product form: `sect:prodform`, `qg:holo:prod`.

## Formalization Notes

None for the statements formalized here (`norm_hatTransportOp_le` proves the corrected norm bound
with `‖T_s⁻¹‖` rather than the proof subscript typo `‖T_t⁻¹‖` in `qc:prop:dual`).
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2401_17908

/-! ### 1. Quantum Connections and Bounded Transport Operators -/

/-- A quantum connection on a quantum manifold `M`, specified by bounded parallel transport
operators `transport γ t s` along smooth parameter paths satisfying identity, inverse, algebra
invariance, and wave-vector covariance. -/
structure QuantumConnection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (M : QuantumManifold H n) where
  /-- Parallel transport operator from parameter `s` to parameter `t` along `γ`. -/
  transport : ParamPath M → ℝ → ℝ → (H →L[ℂ] H)
  /-- Parallel transport from `t` to `t` is the identity operator. -/
  transport_self : ∀ (γ : ParamPath M) ⦃t⦄, t ∈ γ.dom → transport γ t t = 1
  /-- Reverse parallel transport is a two-sided inverse of forward parallel transport. -/
  transport_mul_symm :
    ∀ (γ : ParamPath M) ⦃t s⦄, t ∈ γ.dom → s ∈ γ.dom → transport γ t s * transport γ s t = 1
  /-- Conjugation by parallel transport maps tangent operators at `γ s` into those at `γ t`. -/
  conj_mem_algebra :
    ∀ (γ : ParamPath M) ⦃t s⦄, t ∈ γ.dom → s ∈ γ.dom →
      ∀ ⦃X⦄, X ∈ M.algebra (γ s) → transport γ t s * X * transport γ s t ∈ M.algebra (γ t)
  /-- Parallel transport carries the wave vector at `γ s` to the wave vector at `γ t`. -/
  transport_waveVec :
    ∀ (γ : ParamPath M) ⦃t s⦄, t ∈ γ.dom → s ∈ γ.dom →
      transport γ t s (M.waveVec (γ s)) = M.waveVec (γ t)
  /-- The adjoint of reverse parallel transport carries the wave vector at `γ s` to `γ t`. -/
  adjoint_transport_waveVec :
    ∀ (γ : ParamPath M) ⦃t s⦄, t ∈ γ.dom → s ∈ γ.dom →
      (transport γ s t).adjoint (M.waveVec (γ s)) = M.waveVec (γ t)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem adjoint_mul_eq (A B : H →L[ℂ] H) : (A * B).adjoint = B.adjoint * A.adjoint := by
  simpa only [← ContinuousLinearMap.star_eq_adjoint] using star_mul A B

private theorem adjoint_one_eq : (1 : H →L[ℂ] H).adjoint = 1 := by
  simpa only [← ContinuousLinearMap.star_eq_adjoint] using (star_one (H →L[ℂ] H))

private theorem adjoint_sq_eq (A : H →L[ℂ] H) : (A ^ 2).adjoint = A.adjoint ^ 2 := by
  simp only [pow_two, adjoint_mul_eq]

variable {n : ℕ} {M : QuantumManifold H n}

/-- Every parallel transport operator along a parameter path is invertible. -/
theorem transport_isUnit (C : QuantumConnection M) (γ : ParamPath M) {t s : ℝ}
    (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) : IsUnit (C.transport γ t s) :=
  ⟨⟨C.transport γ t s, C.transport γ s t, C.transport_mul_symm γ ht hs,
    C.transport_mul_symm γ hs ht⟩, rfl⟩

/-- The ring inverse of `C.transport γ t s` is `C.transport γ s t`. -/
theorem transport_ringInverse (C : QuantumConnection M) (γ : ParamPath M) {t s : ℝ}
    (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) : Ring.inverse (C.transport γ t s) = C.transport γ s t :=
  Ring.inverse_unit ⟨C.transport γ t s, C.transport γ s t, C.transport_mul_symm γ ht hs,
    C.transport_mul_symm γ hs ht⟩

/-- Every parallel transport operator along a parameter path is injective. -/
theorem transport_injective (C : QuantumConnection M) (γ : ParamPath M) {t s : ℝ}
    (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) : Function.Injective (C.transport γ t s) := fun _ _ h ↦ by
  simpa only [← mul_apply_eq_comp, C.transport_mul_symm γ hs ht, one_apply_eq_self] using
    congrArg (C.transport γ s t) h

/-- Adjoints of parallel transport operators cancel in reverse order. -/
theorem adjoint_transport_mul_symm (C : QuantumConnection M) (γ : ParamPath M) {t s : ℝ}
    (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) :
    (C.transport γ s t).adjoint * (C.transport γ t s).adjoint = 1 := by
  rw [← adjoint_mul_eq, C.transport_mul_symm γ ht hs, adjoint_one_eq]

/-- Conjugation action `X ↦ Π(γ)^t_s X Π(γ)^s_t` of a quantum connection on bounded operators. -/
noncomputable def hatTransport (C : QuantumConnection M) (γ : ParamPath M) (t s : ℝ)
    (X : H →L[ℂ] H) : H →L[ℂ] H :=
  C.transport γ t s * X * C.transport γ s t

/-- Definitional unfolding of `hatTransport`. -/
theorem hatTransport_def (C : QuantumConnection M) (γ : ParamPath M) (t s : ℝ) (X : H →L[ℂ] H) :
    hatTransport C γ t s X = C.transport γ t s * X * C.transport γ s t := rfl

/-- Conjugation transport from `t` to `t` is the identity map on operators. -/
theorem hatTransport_self (C : QuantumConnection M) (γ : ParamPath M) {t : ℝ}
    (ht : t ∈ γ.dom) (X : H →L[ℂ] H) : hatTransport C γ t t X = X := by
  rw [hatTransport_def, C.transport_self γ ht, one_mul, mul_one]

/-- Reverse conjugation transport is a left inverse of forward conjugation transport. -/
theorem hatTransport_symm_apply (C : QuantumConnection M) (γ : ParamPath M) {t s : ℝ}
    (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) (X : H →L[ℂ] H) :
    hatTransport C γ s t (hatTransport C γ t s X) = X := by
  rw [hatTransport_def, hatTransport_def, ← mul_assoc (C.transport γ s t),
    ← mul_assoc (C.transport γ s t), C.transport_mul_symm γ hs ht, one_mul, mul_assoc,
    C.transport_mul_symm γ hs ht, mul_one]

/-- Conjugation transport fixes the identity operator. -/
theorem hatTransport_one (C : QuantumConnection M) (γ : ParamPath M) {t s : ℝ}
    (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) : hatTransport C γ t s 1 = 1 := by
  rw [hatTransport_def, mul_one, C.transport_mul_symm γ ht hs]

/-- Conjugation transport maps `M.algebra (γ s)` onto `M.algebra (γ t)`. -/
theorem image_hatTransport_algebra (C : QuantumConnection M) (γ : ParamPath M) {t s : ℝ}
    (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) :
    (fun X ↦ hatTransport C γ t s X) '' (M.algebra (γ s) : Set (H →L[ℂ] H)) =
      (M.algebra (γ t) : Set (H →L[ℂ] H)) := by
  refine Set.Subset.antisymm (by rintro _ ⟨X, hX, rfl⟩; exact C.conj_mem_algebra γ ht hs hX) ?_
  exact fun Y hY ↦ ⟨hatTransport C γ s t Y, C.conj_mem_algebra γ hs ht hY,
    hatTransport_symm_apply C γ hs ht Y⟩

/-- Action of `hatTransport C γ t s X` on the wave vector at `γ t`. -/
theorem hatTransport_apply_waveVec (C : QuantumConnection M) (γ : ParamPath M) {t s : ℝ}
    (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) (X : H →L[ℂ] H) :
    hatTransport C γ t s X (M.waveVec (γ t)) = C.transport γ t s (X (M.waveVec (γ s))) := by
  rw [hatTransport_def, mul_apply_eq_comp, mul_apply_eq_comp, C.transport_waveVec γ hs ht]

/-- Bounded linear parallel transport operator on the completed Kubo–Mori tangent Hilbert spaces
`TangentHilbert M (γ s) →L[ℂ] TangentHilbert M (γ t)`. -/
noncomputable def hatTransportOp (C : QuantumConnection M) (γ : ParamPath M) {t s : ℝ}
    (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) : TangentHilbert M (γ s) →L[ℂ] TangentHilbert M (γ t) :=
  (tangentHilbertEquiv M (γ.mapsTo ht)).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((M.metricOp (γ t) * C.transport γ t s * CFC.rpow (M.metricOp (γ s)) (-1)).comp
      (tangentHilbertEquiv M (γ.mapsTo hs)).toLinearIsometry.toContinuousLinearMap)

/-- Action of `hatTransportOp` after conjugating by the canonical Hilbert-space identifications. -/
theorem tangentHilbertEquiv_hatTransportOp (C : QuantumConnection M) (γ : ParamPath M) {t s : ℝ}
    (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) (u : TangentHilbert M (γ s)) :
    tangentHilbertEquiv M (γ.mapsTo ht) (hatTransportOp C γ ht hs u) =
      (M.metricOp (γ t) * C.transport γ t s * CFC.rpow (M.metricOp (γ s)) (-1))
        (tangentHilbertEquiv M (γ.mapsTo hs) u) := by
  simp [hatTransportOp]

/-- On embedded tangent operators, `hatTransportOp` agrees with `hatTransport`. -/
theorem hatTransportOp_coe (C : QuantumConnection M) (γ : ParamPath M) {t s : ℝ}
    (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) (x : TangentPreHilbert M (γ s)) :
    hatTransportOp C γ ht hs (x : TangentHilbert M (γ s)) =
      (⟨⟨hatTransport C γ t s x.val.1, C.conj_mem_algebra γ ht hs x.val.2⟩⟩ :
        TangentPreHilbert M (γ t)) := by
  apply (tangentHilbertEquiv M (γ.mapsTo ht)).injective
  rw [tangentHilbertEquiv_hatTransportOp, tangentHilbertEquiv_coe, tangentHilbertEquiv_coe,
    hatTransport_apply_waveVec C γ ht hs, mul_apply_eq_comp,
    ← mul_apply_eq_comp (CFC.rpow (M.metricOp (γ s)) (-1)),
    rpow_neg_one_mul (M.isStrictlyPositive_metricOp (γ.mapsTo hs)), one_apply_eq_self,
    mul_apply_eq_comp]

private theorem opNorm_metric_transport_le (C : QuantumConnection M) (γ : ParamPath M) (t s : ℝ) :
    ‖M.metricOp (γ t) * C.transport γ t s * CFC.rpow (M.metricOp (γ s)) (-1)‖ ≤
      ‖M.metricOp (γ t)‖ * ‖C.transport γ t s‖ * ‖CFC.rpow (M.metricOp (γ s)) (-1)‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)

/-- Pointwise Kubo–Mori norm bound for `hatTransport`. -/
theorem norm_hatTransport_kuboMori_le (C : QuantumConnection M) (γ : ParamPath M) {t s : ℝ}
    (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) (X : H →L[ℂ] H) :
    ‖M.metricOp (γ t) (hatTransport C γ t s X (M.waveVec (γ t)))‖ ≤
      ‖M.metricOp (γ t)‖ * ‖C.transport γ t s‖ * ‖CFC.rpow (M.metricOp (γ s)) (-1)‖ *
        ‖M.metricOp (γ s) (X (M.waveVec (γ s)))‖ := by
  have heq :
      M.metricOp (γ t) (hatTransport C γ t s X (M.waveVec (γ t))) =
        (M.metricOp (γ t) * C.transport γ t s * CFC.rpow (M.metricOp (γ s)) (-1))
          (M.metricOp (γ s) (X (M.waveVec (γ s)))) := by
    rw [hatTransport_apply_waveVec C γ ht hs, mul_apply_eq_comp,
      ← mul_apply_eq_comp (CFC.rpow (M.metricOp (γ s)) (-1)),
      rpow_neg_one_mul (M.isStrictlyPositive_metricOp (γ.mapsTo hs)), one_apply_eq_self,
      mul_apply_eq_comp]
  rw [heq]
  exact (ContinuousLinearMap.le_opNorm _ _).trans <|
    mul_le_mul_of_nonneg_right (opNorm_metric_transport_le C γ t s) (norm_nonneg _)

/-- Operator norm bound for `hatTransportOp` on the completed tangent Hilbert spaces. -/
theorem norm_hatTransportOp_le (C : QuantumConnection M) (γ : ParamPath M) {t s : ℝ}
    (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) :
    ‖hatTransportOp C γ ht hs‖ ≤
      ‖M.metricOp (γ t)‖ * ‖C.transport γ t s‖ * ‖CFC.rpow (M.metricOp (γ s)) (-1)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  rw [← (tangentHilbertEquiv M (γ.mapsTo ht)).norm_map, tangentHilbertEquiv_hatTransportOp,
    ← (tangentHilbertEquiv M (γ.mapsTo hs)).norm_map u]
  exact (ContinuousLinearMap.le_opNorm _ _).trans <|
    mul_le_mul_of_nonneg_right (opNorm_metric_transport_le C γ t s) (norm_nonneg _)

/-- Raw dual parallel transport operator `Z^s_t = T_s^{-2} (Π(γ)^t_s)† T_t^2`. -/
noncomputable def dualTransportRaw (C : QuantumConnection M) (γ : ParamPath M)
    (s t : ℝ) : H →L[ℂ] H :=
  CFC.rpow (M.metricOp (γ s)) (-2) * (C.transport γ t s).adjoint * (M.metricOp (γ t)) ^ 2

/-- Definitional unfolding of `dualTransportRaw`. -/
theorem dualTransportRaw_def (C : QuantumConnection M) (γ : ParamPath M) (s t : ℝ) :
    dualTransportRaw C γ s t =
      CFC.rpow (M.metricOp (γ s)) (-2) * (C.transport γ t s).adjoint * (M.metricOp (γ t)) ^ 2 := rfl

/-- At equal endpoints, `dualTransportRaw` is the identity operator. -/
theorem dualTransportRaw_self (C : QuantumConnection M) (γ : ParamPath M) {t : ℝ}
    (ht : t ∈ γ.dom) : dualTransportRaw C γ t t = 1 := by
  rw [dualTransportRaw_def, C.transport_self γ ht, adjoint_one_eq, mul_one,
    rpow_neg_two_mul_sq (M.isStrictlyPositive_metricOp (γ.mapsTo ht))]

/-- Reversing the endpoints of `dualTransportRaw` gives a two-sided inverse. -/
theorem dualTransportRaw_mul_symm (C : QuantumConnection M) (γ : ParamPath M) {s t : ℝ}
    (hs : s ∈ γ.dom) (ht : t ∈ γ.dom) :
    dualTransportRaw C γ s t * dualTransportRaw C γ t s = 1 := by
  rw [dualTransportRaw_def, dualTransportRaw_def, mul_assoc, mul_assoc,
    ← mul_assoc ((M.metricOp (γ t)) ^ 2), ← mul_assoc ((M.metricOp (γ t)) ^ 2),
    sq_mul_rpow_neg_two (M.isStrictlyPositive_metricOp (γ.mapsTo ht)), one_mul,
    ← mul_assoc (C.transport γ t s).adjoint, adjoint_transport_mul_symm C γ hs ht, one_mul,
    rpow_neg_two_mul_sq (M.isStrictlyPositive_metricOp (γ.mapsTo hs))]

/-- `dualTransportRaw` carries the wave vector at `γ t` to the wave vector at `γ s`. -/
theorem dualTransportRaw_waveVec (C : QuantumConnection M) (γ : ParamPath M) {s t : ℝ}
    (hs : s ∈ γ.dom) (ht : t ∈ γ.dom) :
    dualTransportRaw C γ s t (M.waveVec (γ t)) = M.waveVec (γ s) := by
  rw [dualTransportRaw_def, mul_apply_eq_comp, mul_apply_eq_comp,
    metricOp_sq_waveVec M (γ.mapsTo ht), C.adjoint_transport_waveVec γ hs ht,
    metricOp_rpow_waveVec M (γ.mapsTo hs)]

/-- The adjoint of `dualTransportRaw C γ t s` carries the wave vector at `γ t` to `γ s`. -/
theorem adjoint_dualTransportRaw_waveVec (C : QuantumConnection M) (γ : ParamPath M) {s t : ℝ}
    (hs : s ∈ γ.dom) (ht : t ∈ γ.dom) :
    (dualTransportRaw C γ t s).adjoint (M.waveVec (γ t)) = M.waveVec (γ s) := by
  rw [dualTransportRaw_def, adjoint_mul_eq, adjoint_mul_eq, adjoint_sq_eq,
    ContinuousLinearMap.adjoint_adjoint, metricOp_adjoint M (γ.mapsTo hs),
    adjoint_rpow (M.isStrictlyPositive_metricOp (γ.mapsTo ht)), mul_apply_eq_comp,
    mul_apply_eq_comp, metricOp_rpow_waveVec M (γ.mapsTo ht), C.transport_waveVec γ hs ht,
    metricOp_sq_waveVec M (γ.mapsTo hs)]

/-- Adjoint relation for `hatTransport` and `dualTransportRaw` in the Kubo–Mori inner product. -/
theorem kuboMoriInner_hatTransport_eq_dualTransportRaw (C : QuantumConnection M) (γ : ParamPath M)
    {t s : ℝ} (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) (X Y : H →L[ℂ] H) :
    kuboMoriInner M (γ s) X (dualTransportRaw C γ s t * Y * dualTransportRaw C γ t s) =
      kuboMoriInner M (γ t) (hatTransport C γ t s X) Y := by
  have hTs_sq : (M.metricOp (γ s)) ^ 2 * dualTransportRaw C γ s t =
      (C.transport γ t s).adjoint * (M.metricOp (γ t)) ^ 2 := by
    rw [dualTransportRaw_def, ← mul_assoc, ← mul_assoc,
      sq_mul_rpow_neg_two (M.isStrictlyPositive_metricOp (γ.mapsTo hs)), one_mul]
  rw [kuboMoriInner_def, kuboMoriInner_def, hatTransport_apply_waveVec C γ ht hs,
    mul_apply_eq_comp, mul_apply_eq_comp, dualTransportRaw_waveVec C γ ht hs,
    ← ContinuousLinearMap.adjoint_inner_right, metricOp_adjoint M (γ.mapsTo hs),
    ← mul_apply_eq_comp, ← pow_two, ← mul_apply_eq_comp, hTs_sq, mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right, pow_two, mul_apply_eq_comp]
  nth_rw 1 [← metricOp_adjoint M (γ.mapsTo ht)]
  rw [ContinuousLinearMap.adjoint_inner_right]

/-- Action of `(hatTransportOp C γ ht hs).adjoint` after conjugating by `tangentHilbertEquiv`. -/
theorem tangentHilbertEquiv_adjoint_hatTransportOp (C : QuantumConnection M) (γ : ParamPath M)
    {t s : ℝ} (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) (v : TangentHilbert M (γ t)) :
    tangentHilbertEquiv M (γ.mapsTo hs) ((hatTransportOp C γ ht hs).adjoint v) =
      (M.metricOp (γ s) * dualTransportRaw C γ s t * CFC.rpow (M.metricOp (γ t)) (-1))
        (tangentHilbertEquiv M (γ.mapsTo ht) v) := by
  have hadj_op :
      (M.metricOp (γ t) * C.transport γ t s * CFC.rpow (M.metricOp (γ s)) (-1)).adjoint =
        M.metricOp (γ s) * dualTransportRaw C γ s t * CFC.rpow (M.metricOp (γ t)) (-1) := by
    have hsp_s := M.isStrictlyPositive_metricOp (γ.mapsTo hs)
    have hsp_t := M.isStrictlyPositive_metricOp (γ.mapsTo ht)
    have hTs : M.metricOp (γ s) * CFC.rpow (M.metricOp (γ s)) (-2) =
        CFC.rpow (M.metricOp (γ s)) (-1) := by
      nth_rw 1 [← rpow_one_eq_self hsp_s]; rw [rpow_mul_rpow hsp_s]; norm_num
    have hTt : (M.metricOp (γ t)) ^ 2 * CFC.rpow (M.metricOp (γ t)) (-1) = M.metricOp (γ t) := by
      rw [← rpow_two_eq_sq hsp_t, rpow_mul_rpow hsp_t]; norm_num; exact rpow_one_eq_self hsp_t
    rw [adjoint_mul_eq, adjoint_mul_eq, adjoint_rpow hsp_s, metricOp_adjoint M (γ.mapsTo ht),
      dualTransportRaw_def, ← mul_assoc (M.metricOp (γ s)), ← mul_assoc (M.metricOp (γ s)), hTs,
      mul_assoc, mul_assoc, hTt, ← mul_assoc]
  refine ext_inner_left ℂ fun w ↦ ?_
  have hu := (tangentHilbertEquiv M (γ.mapsTo hs)).apply_symm_apply w
  rw [← hu, tangentHilbertEquiv_inner M (γ.mapsTo hs), ContinuousLinearMap.adjoint_inner_right,
    ← tangentHilbertEquiv_inner M (γ.mapsTo ht), tangentHilbertEquiv_hatTransportOp, hu,
    ← ContinuousLinearMap.adjoint_inner_right, hadj_op]

/-- Action of `(hatTransportOp C γ ht hs).adjoint` on an embedded tangent operator, expressed via
`dualTransportRaw`. -/
theorem adjoint_hatTransportOp_apply_coe (C : QuantumConnection M) (γ : ParamPath M) {t s : ℝ}
    (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) (y : TangentPreHilbert M (γ t)) :
    tangentHilbertEquiv M (γ.mapsTo hs)
        ((hatTransportOp C γ ht hs).adjoint (y : TangentHilbert M (γ t))) =
      M.metricOp (γ s)
        ((dualTransportRaw C γ s t * y.val.1 * dualTransportRaw C γ t s) (M.waveVec (γ s))) := by
  rw [tangentHilbertEquiv_adjoint_hatTransportOp, tangentHilbertEquiv_coe, mul_apply_eq_comp,
    ← mul_apply_eq_comp (CFC.rpow (M.metricOp (γ t)) (-1)),
    rpow_neg_one_mul (M.isStrictlyPositive_metricOp (γ.mapsTo ht)), one_apply_eq_self,
    mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, dualTransportRaw_waveVec C γ ht hs]

/-- When conjugation by `dualTransportRaw` preserves membership in `M.algebra (γ s)`, the adjoint
of `hatTransportOp` maps an embedded tangent operator directly to its canonical image. -/
theorem adjoint_hatTransportOp_coe_of_mem (C : QuantumConnection M) (γ : ParamPath M) {t s : ℝ}
    (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) (y : TangentPreHilbert M (γ t))
    (hy : dualTransportRaw C γ s t * y.val.1 * dualTransportRaw C γ t s ∈ M.algebra (γ s)) :
    (hatTransportOp C γ ht hs).adjoint (y : TangentHilbert M (γ t)) =
      (⟨⟨dualTransportRaw C γ s t * y.val.1 * dualTransportRaw C γ t s, hy⟩⟩ :
        TangentPreHilbert M (γ s)) := by
  apply (tangentHilbertEquiv M (γ.mapsTo hs)).injective
  rw [adjoint_hatTransportOp_apply_coe, tangentHilbertEquiv_coe]

/-! ### 2. Dual Connections -/

/-- Two quantum connections `C` and `C'` are dual relative to the Kubo–Mori inner product when
their conjugation transports preserve `kuboMoriInner` along every smooth path. -/
def IsDualConnection (C C' : QuantumConnection M) : Prop :=
  ∀ (γ : ParamPath M) ⦃t s⦄, t ∈ γ.dom → s ∈ γ.dom →
    ∀ X ∈ M.algebra (γ s), ∀ Y ∈ M.algebra (γ s),
      kuboMoriInner M (γ t) (hatTransport C γ t s X) (hatTransport C' γ t s Y) =
        kuboMoriInner M (γ s) X Y

/-- Definitional characterization of `IsDualConnection`. -/
theorem isDualConnection_def (C C' : QuantumConnection M) :
    IsDualConnection C C' ↔
      ∀ (γ : ParamPath M) ⦃t s⦄, t ∈ γ.dom → s ∈ γ.dom →
        ∀ X ∈ M.algebra (γ s), ∀ Y ∈ M.algebra (γ s),
          kuboMoriInner M (γ t) (hatTransport C γ t s X) (hatTransport C' γ t s Y) =
            kuboMoriInner M (γ s) X Y := Iff.rfl

/-- Duality of quantum connections is symmetric. -/
theorem isDualConnection_symm (C C' : QuantumConnection M) :
    IsDualConnection C C' ↔ IsDualConnection C' C := by
  constructor <;>
  · intro h γ t s ht hs X hX Y hY
    rw [← kuboMoriInner_conj_symm, h γ ht hs Y hY X hX, kuboMoriInner_conj_symm]

private theorem dense_algebra_waveVec {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) :
    Dense ((fun X : H →L[ℂ] H ↦ X (M.waveVec θ)) '' (M.algebra θ : Set (H →L[ℂ] H))) := by
  rw [dense_iff_closure_eq, ← VonNeumannAlgebra.coe_cyclicSubspace,
    VonNeumannAlgebra.isCyclicVector_iff.mp (M.isCyclic_waveVec hθ), Submodule.top_coe]

/-- Any dual connection `C'` of `C` has transport operators given by `dualTransportRaw C`. -/
theorem isDualConnection_transport_eq (C C' : QuantumConnection M)
    (hdual : IsDualConnection C C') (γ : ParamPath M) {t s : ℝ}
    (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) : C'.transport γ t s = dualTransportRaw C γ t s := by
  have hdense := dense_algebra_waveVec (M := M) (γ.mapsTo hs)
  have hY_eq : ∀ Y ∈ M.algebra (γ s),
      C'.transport γ t s (Y (M.waveVec (γ s))) =
        dualTransportRaw C γ t s (Y (M.waveVec (γ s))) := by
    intro Y hY
    have hvec :
        (C.transport γ t s).adjoint
            (((M.metricOp (γ t)) ^ 2) (C'.transport γ t s (Y (M.waveVec (γ s))))) =
          ((M.metricOp (γ s)) ^ 2) (Y (M.waveVec (γ s))) := by
      refine ext_inner_left ℂ fun w ↦ congrFun
        (Continuous.ext_on hdense (continuous_id.inner continuous_const)
          (continuous_id.inner continuous_const) ?_) w
      rintro _ ⟨X, hX, rfl⟩
      dsimp only [id]
      have hkm := hdual γ ht hs X hX Y hY
      rw [kuboMoriInner_def, kuboMoriInner_def, hatTransport_apply_waveVec C γ ht hs,
        hatTransport_apply_waveVec C' γ ht hs] at hkm
      rw [ContinuousLinearMap.adjoint_inner_right, pow_two, mul_apply_eq_comp]
      nth_rw 1 [← metricOp_adjoint M (γ.mapsTo ht)]
      rw [ContinuousLinearMap.adjoint_inner_right, hkm,
        ← ContinuousLinearMap.adjoint_inner_right, metricOp_adjoint M (γ.mapsTo hs),
        ← mul_apply_eq_comp, ← pow_two]
    have hact := congrArg
      (fun w ↦ (CFC.rpow (M.metricOp (γ t)) (-2) * (C.transport γ s t).adjoint) w) hvec
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ← mul_apply_eq_comp (C.transport γ s t).adjoint,
      adjoint_transport_mul_symm C γ ht hs, one_apply_eq_self, ← mul_apply_eq_comp,
      rpow_neg_two_mul_sq (M.isStrictlyPositive_metricOp (γ.mapsTo ht)),
      one_apply_eq_self] at hact
    simpa only [dualTransportRaw_def, mul_apply_eq_comp] using hact
  ext w
  exact congrFun (Continuous.ext_on hdense (C'.transport γ t s).continuous
    (dualTransportRaw C γ t s).continuous (by rintro _ ⟨Y, hY, rfl⟩; exact hY_eq Y hY)) w

/-- A dual connection is uniquely determined on all smooth paths. -/
theorem isDualConnection_unique (C C₁ C₂ : QuantumConnection M)
    (h₁ : IsDualConnection C C₁) (h₂ : IsDualConnection C C₂)
    (γ : ParamPath M) {t s : ℝ} (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) :
    C₁.transport γ t s = C₂.transport γ t s :=
  (isDualConnection_transport_eq C C₁ h₁ γ ht hs).trans
    (isDualConnection_transport_eq C C₂ h₂ γ ht hs).symm

/-- Any two dual connections of `C` induce the same bounded operator on `TangentHilbert`. -/
theorem isDualConnection_hatTransportOp_unique (C C₁ C₂ : QuantumConnection M)
    (h₁ : IsDualConnection C C₁) (h₂ : IsDualConnection C C₂)
    (γ : ParamPath M) {t s : ℝ} (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) :
    hatTransportOp C₁ γ ht hs = hatTransportOp C₂ γ ht hs := by
  simp only [hatTransportOp, isDualConnection_unique C C₁ C₂ h₁ h₂ γ ht hs]

/-- On completed tangent Hilbert spaces, a dual connection equals the Hilbert-space adjoint of
the reverse parallel transport operator. -/
theorem hatTransportOp_dual_eq_adjoint_symm (C C' : QuantumConnection M)
    (hdual : IsDualConnection C C') (γ : ParamPath M) {t s : ℝ}
    (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) :
    hatTransportOp C' γ ht hs = (hatTransportOp C γ hs ht).adjoint := by
  ext u
  apply (tangentHilbertEquiv M (γ.mapsTo ht)).injective
  rw [tangentHilbertEquiv_hatTransportOp, tangentHilbertEquiv_adjoint_hatTransportOp,
    isDualConnection_transport_eq C C' hdual γ ht hs]

/-- Metric propagation identity for any pair of dual connections:
`T_s^2 = (Π(γ)^t_s)† T_t^2 Π'(γ)^t_s`. -/
theorem metricOp_sq_eq_adjoint_mul_of_isDual (C C' : QuantumConnection M)
    (hdual : IsDualConnection C C') (γ : ParamPath M) {t s : ℝ}
    (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) :
    (M.metricOp (γ s)) ^ 2 =
      (C.transport γ t s).adjoint * (M.metricOp (γ t)) ^ 2 * C'.transport γ t s := by
  rw [isDualConnection_transport_eq C C' hdual γ ht hs, dualTransportRaw_def, mul_assoc,
    mul_assoc, ← mul_assoc ((M.metricOp (γ t)) ^ 2),
    sq_mul_rpow_neg_two (M.isStrictlyPositive_metricOp (γ.mapsTo ht)), one_mul,
    ← mul_assoc (C.transport γ t s).adjoint, adjoint_transport_mul_symm C γ hs ht, one_mul]

section DualConstruction

variable (C : QuantumConnection M)
  (hmod : ∀ ⦃θ⦄, θ ∈ M.domain → ∀ ⦃X⦄, X ∈ M.algebra θ →
    CFC.rpow (M.metricOp θ) (-2) * star X * (M.metricOp θ) ^ 2 ∈ M.algebra θ)

/-- Construction of the unique dual quantum connection under modular invariance of `M.algebra`
with respect to conjugation by `T_θ^2`. -/
noncomputable def dualConnection : QuantumConnection M where
  transport γ t s := dualTransportRaw C γ t s
  transport_self γ _ ht := dualTransportRaw_self C γ ht
  transport_mul_symm γ _ _ ht hs := dualTransportRaw_mul_symm C γ ht hs
  conj_mem_algebra γ t s ht hs X hX := by
    let W : H →L[ℂ] H := CFC.rpow (M.metricOp (γ s)) (-2) * star X * (M.metricOp (γ s)) ^ 2
    have hZ : C.transport γ t s * W * C.transport γ s t ∈ M.algebra (γ t) :=
      C.conj_mem_algebra γ ht hs (hmod (γ.mapsTo hs) hX)
    have hfinal :
        CFC.rpow (M.metricOp (γ t)) (-2) *
            star (C.transport γ t s * W * C.transport γ s t) * (M.metricOp (γ t)) ^ 2 =
          dualTransportRaw C γ t s * X * dualTransportRaw C γ s t := by
      simp only [W, ContinuousLinearMap.star_eq_adjoint, adjoint_mul_eq, adjoint_sq_eq,
        ContinuousLinearMap.adjoint_adjoint, metricOp_adjoint M (γ.mapsTo hs),
        adjoint_rpow (M.isStrictlyPositive_metricOp (γ.mapsTo hs)), dualTransportRaw_def,
        mul_assoc]
    rw [← hfinal]
    exact hmod (γ.mapsTo ht) hZ
  transport_waveVec γ _ _ ht hs := dualTransportRaw_waveVec C γ ht hs
  adjoint_transport_waveVec γ _ _ ht hs := adjoint_dualTransportRaw_waveVec C γ ht hs

/-- Evaluation of the transport operator of `dualConnection`. -/
@[simp]
theorem dualConnection_transport (γ : ParamPath M) (t s : ℝ) :
    (dualConnection C hmod).transport γ t s = dualTransportRaw C γ t s := rfl

/-- `dualConnection C hmod` is dual to `C`. -/
theorem isDualConnection_dualConnection : IsDualConnection C (dualConnection C hmod) := by
  intro γ t s ht hs X _ Y _
  rw [← kuboMoriInner_hatTransport_eq_dualTransportRaw C γ ht hs]
  exact congrArg (kuboMoriInner M (γ s) X)
    (hatTransport_symm_apply (dualConnection C hmod) γ ht hs Y)

/-- The bounded tangent-space operator of `dualConnection C hmod` is the adjoint of the reverse
operator of `C`. -/
theorem hatTransportOp_dualConnection (γ : ParamPath M) {t s : ℝ}
    (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) :
    hatTransportOp (dualConnection C hmod) γ ht hs = (hatTransportOp C γ hs ht).adjoint :=
  hatTransportOp_dual_eq_adjoint_symm C (dualConnection C hmod)
    (isDualConnection_dualConnection C hmod) γ ht hs

/-- Taking the dual connection twice recovers the original parallel transport operators. -/
theorem dualConnection_dualConnection_transport (γ : ParamPath M) {t s : ℝ}
    (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) :
    (dualConnection (dualConnection C hmod) hmod).transport γ t s = C.transport γ t s :=
  (isDualConnection_transport_eq (dualConnection C hmod) C
    ((isDualConnection_symm C (dualConnection C hmod)).mp
      (isDualConnection_dualConnection C hmod)) γ ht hs).symm

/-- Metric propagation identity specialized to `dualConnection C hmod`. -/
theorem metricOp_sq_eq_adjoint_mul_dual (γ : ParamPath M) {t s : ℝ}
    (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) :
    (M.metricOp (γ s)) ^ 2 =
      (C.transport γ t s).adjoint * (M.metricOp (γ t)) ^ 2 *
        (dualConnection C hmod).transport γ t s :=
  metricOp_sq_eq_adjoint_mul_of_isDual C (dualConnection C hmod)
    (isDualConnection_dualConnection C hmod) γ ht hs

end DualConstruction

/-! ### 3. Unitary Transport and Alpha-Families -/

/-- A quantum connection is unitary when the adjoint of each parallel transport operator equals
its reverse transport operator. -/
def IsUnitaryConnection (C : QuantumConnection M) : Prop :=
  ∀ (γ : ParamPath M) ⦃t s⦄, t ∈ γ.dom → s ∈ γ.dom →
    (C.transport γ t s).adjoint = C.transport γ s t

/-- Definitional characterization of `IsUnitaryConnection`. -/
theorem isUnitaryConnection_def (C : QuantumConnection M) :
    IsUnitaryConnection C ↔
      ∀ (γ : ParamPath M) ⦃t s⦄, t ∈ γ.dom → s ∈ γ.dom →
        (C.transport γ t s).adjoint = C.transport γ s t := Iff.rfl

/-- A quantum connection is unitary if and only if every parallel transport operator belongs to
`unitary (H →L[ℂ] H)`. -/
theorem isUnitaryConnection_iff_mem_unitary (C : QuantumConnection M) :
    IsUnitaryConnection C ↔
      ∀ (γ : ParamPath M) ⦃t s⦄, t ∈ γ.dom → s ∈ γ.dom →
        C.transport γ t s ∈ unitary (H →L[ℂ] H) := by
  constructor
  · intro hU γ t s ht hs
    rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, hU γ ht hs]
    exact ⟨C.transport_mul_symm γ hs ht, C.transport_mul_symm γ ht hs⟩
  · intro hU γ t s ht hs
    have hmul : (C.transport γ t s).adjoint * C.transport γ t s = 1 := by
      simpa only [ContinuousLinearMap.star_eq_adjoint] using (Unitary.mem_iff.mp (hU γ ht hs)).1
    rw [← mul_one (C.transport γ t s).adjoint, ← C.transport_mul_symm γ ht hs, ← mul_assoc,
      hmul, one_mul]

/-- For a unitary connection, `dualTransportRaw` simplifies to `T_t^{-2} Π(γ)^t_s T_s^2`. -/
theorem dualTransportRaw_of_isUnitary (C : QuantumConnection M) (hU : IsUnitaryConnection C)
    (γ : ParamPath M) {t s : ℝ} (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) :
    dualTransportRaw C γ t s =
      CFC.rpow (M.metricOp (γ t)) (-2) * C.transport γ t s * (M.metricOp (γ s)) ^ 2 := by
  rw [dualTransportRaw_def, hU γ hs ht]

/-- One-parameter alpha-family transport operator `T_t^{-(1-α)} Π₁(γ)^t_s T_s^{1-α}`. -/
noncomputable def alphaTransport (C₁ : QuantumConnection M) (α : ℝ) (γ : ParamPath M)
    (t s : ℝ) : H →L[ℂ] H :=
  CFC.rpow (M.metricOp (γ t)) (-(1 - α)) * C₁.transport γ t s *
    CFC.rpow (M.metricOp (γ s)) (1 - α)

/-- Definitional unfolding of `alphaTransport`. -/
theorem alphaTransport_def (C₁ : QuantumConnection M) (α : ℝ) (γ : ParamPath M) (t s : ℝ) :
    alphaTransport C₁ α γ t s =
      CFC.rpow (M.metricOp (γ t)) (-(1 - α)) * C₁.transport γ t s *
        CFC.rpow (M.metricOp (γ s)) (1 - α) := rfl

/-- At `α = 1`, `alphaTransport` reproduces the base connection transport operator. -/
theorem alphaTransport_one (C₁ : QuantumConnection M) (γ : ParamPath M) {t s : ℝ}
    (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) : alphaTransport C₁ 1 γ t s = C₁.transport γ t s := by
  rw [alphaTransport_def, sub_self, neg_zero,
    rpow_zero_eq_one (M.isStrictlyPositive_metricOp (γ.mapsTo ht)),
    rpow_zero_eq_one (M.isStrictlyPositive_metricOp (γ.mapsTo hs)), one_mul, mul_one]

/-- At `α = -1`, `alphaTransport` of a unitary connection coincides with `dualTransportRaw`. -/
theorem alphaTransport_neg_one (C₁ : QuantumConnection M) (hU : IsUnitaryConnection C₁)
    (γ : ParamPath M) {t s : ℝ} (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) :
    alphaTransport C₁ (-1) γ t s = dualTransportRaw C₁ γ t s := by
  rw [alphaTransport_def, dualTransportRaw_of_isUnitary C₁ hU γ ht hs]
  have h2 : (1 : ℝ) - (-1) = 2 := by norm_num
  rw [h2, rpow_two_eq_sq (M.isStrictlyPositive_metricOp (γ.mapsTo hs))]

/-- Adjoint formula for the alpha-family transport operators: `(Π_α(γ)^t_s)† = Π_{2-α}(γ)^s_t`. -/
theorem adjoint_alphaTransport (C₁ : QuantumConnection M) (hU : IsUnitaryConnection C₁)
    (α : ℝ) (γ : ParamPath M) {t s : ℝ} (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) :
    (alphaTransport C₁ α γ t s).adjoint = alphaTransport C₁ (2 - α) γ s t := by
  rw [alphaTransport_def, alphaTransport_def, adjoint_mul_eq, adjoint_mul_eq,
    adjoint_rpow (M.isStrictlyPositive_metricOp (γ.mapsTo ht)),
    adjoint_rpow (M.isStrictlyPositive_metricOp (γ.mapsTo hs)), hU γ ht hs, ← mul_assoc]
  have h1 : 1 - α = -(1 - (2 - α)) := by ring
  have h2 : -(1 - α) = 1 - (2 - α) := by ring
  rw [← h1, ← h2]

section AlphaFamily

variable (C₁ : QuantumConnection M) (hU : IsUnitaryConnection C₁)
  (hmod : ∀ ⦃θ⦄, θ ∈ M.domain → ∀ (lam : ℝ), ∀ ⦃X⦄, X ∈ M.algebra θ →
    CFC.rpow (M.metricOp θ) lam * star X * CFC.rpow (M.metricOp θ) (-lam) ∈ M.algebra θ)

/-- The alpha-family quantum connection generated by a unitary connection `C₁` under one-parameter
modular closure of the tangent algebras. -/
noncomputable def alphaConnection (α : ℝ) : QuantumConnection M where
  transport γ t s := alphaTransport C₁ α γ t s
  transport_self γ t ht := by
    have hsp := M.isStrictlyPositive_metricOp (γ.mapsTo ht)
    rw [alphaTransport_def, C₁.transport_self γ ht, mul_one, rpow_mul_rpow hsp,
      neg_add_cancel, rpow_zero_eq_one hsp]
  transport_mul_symm γ t s ht hs := by
    have hspt := M.isStrictlyPositive_metricOp (γ.mapsTo ht)
    have hsps := M.isStrictlyPositive_metricOp (γ.mapsTo hs)
    rw [alphaTransport_def, alphaTransport_def, mul_assoc, mul_assoc,
      ← mul_assoc (CFC.rpow (M.metricOp (γ s)) (1 - α)),
      ← mul_assoc (CFC.rpow (M.metricOp (γ s)) (1 - α)), rpow_mul_rpow hsps, add_neg_cancel,
      rpow_zero_eq_one hsps, one_mul, ← mul_assoc (C₁.transport γ t s),
      C₁.transport_mul_symm γ ht hs, one_mul, rpow_mul_rpow hspt, neg_add_cancel,
      rpow_zero_eq_one hspt]
  conj_mem_algebra γ t s ht hs X hX := by
    let Y : H →L[ℂ] H :=
      CFC.rpow (M.metricOp (γ s)) (-(1 - α)) * star X * CFC.rpow (M.metricOp (γ s)) (1 - α)
    have hY : Y ∈ M.algebra (γ s) := by
      simpa only [Y, neg_neg] using hmod (γ.mapsTo hs) (-(1 - α)) hX
    have hZ : C₁.transport γ t s * Y * C₁.transport γ s t ∈ M.algebra (γ t) :=
      C₁.conj_mem_algebra γ ht hs hY
    have hfinal :
        CFC.rpow (M.metricOp (γ t)) (-(1 - α)) *
            star (C₁.transport γ t s * Y * C₁.transport γ s t) *
            CFC.rpow (M.metricOp (γ t)) (1 - α) =
          alphaTransport C₁ α γ t s * X * alphaTransport C₁ α γ s t := by
      simp only [Y, ContinuousLinearMap.star_eq_adjoint, adjoint_mul_eq,
        ContinuousLinearMap.adjoint_adjoint,
        adjoint_rpow (M.isStrictlyPositive_metricOp (γ.mapsTo hs)), hU γ hs ht, hU γ ht hs,
        alphaTransport_def, mul_assoc]
    rw [← hfinal]
    simpa only [neg_neg] using hmod (γ.mapsTo ht) (-(1 - α)) hZ
  transport_waveVec γ _ _ ht hs := by
    rw [alphaTransport_def, mul_apply_eq_comp, mul_apply_eq_comp,
      metricOp_rpow_waveVec M (γ.mapsTo hs), C₁.transport_waveVec γ ht hs,
      metricOp_rpow_waveVec M (γ.mapsTo ht)]
  adjoint_transport_waveVec γ _ _ ht hs := by
    rw [adjoint_alphaTransport C₁ hU α γ hs ht, alphaTransport_def, mul_apply_eq_comp,
      mul_apply_eq_comp, metricOp_rpow_waveVec M (γ.mapsTo hs), C₁.transport_waveVec γ ht hs,
      metricOp_rpow_waveVec M (γ.mapsTo ht)]

/-- Evaluation of the transport operator of `alphaConnection`. -/
@[simp]
theorem alphaConnection_transport (α : ℝ) (γ : ParamPath M) (t s : ℝ) :
    (alphaConnection C₁ hU hmod α).transport γ t s = alphaTransport C₁ α γ t s := rfl

/-- At `α = 1`, the transport operator of `alphaConnection` equals that of `C₁`. -/
theorem alphaConnection_one_transport (γ : ParamPath M) {t s : ℝ}
    (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) :
    (alphaConnection C₁ hU hmod 1).transport γ t s = C₁.transport γ t s :=
  alphaTransport_one C₁ γ ht hs

/-- At `α = -1`, the transport operator of `alphaConnection` equals `dualTransportRaw C₁`. -/
theorem alphaConnection_neg_one_transport (γ : ParamPath M) {t s : ℝ}
    (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) :
    (alphaConnection C₁ hU hmod (-1)).transport γ t s = dualTransportRaw C₁ γ t s :=
  alphaTransport_neg_one C₁ hU γ ht hs

/-- An alpha-family connection is unitary if and only if its transport operators agree with those
at parameter `2 - α`. -/
theorem isUnitaryConnection_alphaConnection_iff (α : ℝ) :
    IsUnitaryConnection (alphaConnection C₁ hU hmod α) ↔
      ∀ (γ : ParamPath M) ⦃t s⦄, t ∈ γ.dom → s ∈ γ.dom →
        alphaTransport C₁ α γ t s = alphaTransport C₁ (2 - α) γ t s := by
  constructor
  · intro h γ t s ht hs
    have h' := h γ hs ht
    rw [alphaConnection_transport, alphaConnection_transport,
      adjoint_alphaTransport C₁ hU α γ hs ht] at h'
    exact h'.symm
  · intro h γ t s ht hs
    rw [alphaConnection_transport, alphaConnection_transport,
      adjoint_alphaTransport C₁ hU α γ ht hs]
    exact (h γ hs ht).symm

/-- The `α = 1` member of the alpha-family is unitary. -/
theorem isUnitaryConnection_alphaConnection_one :
    IsUnitaryConnection (alphaConnection C₁ hU hmod 1) := by
  rw [isUnitaryConnection_alphaConnection_iff]
  intro γ t s _ _; norm_num

/-- The raw dual transport of `alphaConnection ... α` equals `alphaTransport C₁ (-α)`. -/
theorem dualTransportRaw_alphaConnection (α : ℝ) (γ : ParamPath M) {t s : ℝ}
    (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) :
    dualTransportRaw (alphaConnection C₁ hU hmod α) γ t s = alphaTransport C₁ (-α) γ t s := by
  have hspt := M.isStrictlyPositive_metricOp (γ.mapsTo ht)
  have hsps := M.isStrictlyPositive_metricOp (γ.mapsTo hs)
  have he1 : -(2 : ℝ) + -(1 - (2 - α)) = -(1 - -α) := by ring
  have he2 : (1 - (2 - α)) + (2 : ℝ) = 1 - -α := by ring
  rw [dualTransportRaw_def, alphaConnection_transport, adjoint_alphaTransport C₁ hU α γ hs ht,
    alphaTransport_def, alphaTransport_def, ← rpow_two_eq_sq hsps, ← mul_assoc,
    ← mul_assoc (CFC.rpow (M.metricOp (γ t)) (-2)), rpow_mul_rpow hspt, he1, mul_assoc,
    rpow_mul_rpow hsps, he2]

/-- In the alpha-family, the connections at `α` and `-α` are mutually dual. -/
theorem isDualConnection_alphaConnection (α : ℝ) :
    IsDualConnection (alphaConnection C₁ hU hmod α) (alphaConnection C₁ hU hmod (-α)) := by
  intro γ t s ht hs X _ Y _
  rw [← kuboMoriInner_hatTransport_eq_dualTransportRaw (alphaConnection C₁ hU hmod α) γ ht hs,
    dualTransportRaw_alphaConnection C₁ hU hmod α γ hs ht,
    dualTransportRaw_alphaConnection C₁ hU hmod α γ ht hs]
  exact congrArg (kuboMoriInner M (γ s) X)
    (hatTransport_symm_apply (alphaConnection C₁ hU hmod (-α)) γ ht hs Y)

/-- The `α = 0` member of the alpha-family is self-dual. -/
theorem isSelfDual_alphaConnection_zero :
    IsDualConnection (alphaConnection C₁ hU hmod 0) (alphaConnection C₁ hU hmod 0) := by
  simpa only [neg_zero] using isDualConnection_alphaConnection C₁ hU hmod 0

end AlphaFamily

/-! ### 4. Connections of the Product Form -/

/-- A quantum connection is of the product form with invertible operator field `V` if every
parallel transport operator factors as `V (γ t) * Ring.inverse (V (γ s))`. -/
def IsProductForm (C : QuantumConnection M)
    (V : EuclideanSpace ℝ (Fin n) → (H →L[ℂ] H)) : Prop :=
  (∀ ⦃θ⦄, θ ∈ M.domain → IsUnit (V θ)) ∧
    (∀ (γ : ParamPath M) ⦃t s⦄, t ∈ γ.dom → s ∈ γ.dom →
      C.transport γ t s = V (γ t) * Ring.inverse (V (γ s)))

/-- Definitional characterization of `IsProductForm`. -/
theorem isProductForm_def (C : QuantumConnection M)
    (V : EuclideanSpace ℝ (Fin n) → (H →L[ℂ] H)) :
    IsProductForm C V ↔
      (∀ ⦃θ⦄, θ ∈ M.domain → IsUnit (V θ)) ∧
        (∀ (γ : ParamPath M) ⦃t s⦄, t ∈ γ.dom → s ∈ γ.dom →
          C.transport γ t s = V (γ t) * Ring.inverse (V (γ s))) := Iff.rfl

/-- Product-form connections satisfy the path composition law `Π(γ)^t_s Π(γ)^s_p = Π(γ)^t_p`. -/
theorem transport_mul_of_isProductForm (C : QuantumConnection M)
    {V : EuclideanSpace ℝ (Fin n) → (H →L[ℂ] H)} (hP : IsProductForm C V)
    (γ : ParamPath M) {t s p : ℝ} (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) (hp : p ∈ γ.dom) :
    C.transport γ t s * C.transport γ s p = C.transport γ t p := by
  rw [hP.2 γ ht hs, hP.2 γ hs hp, hP.2 γ ht hp, mul_assoc,
    ← mul_assoc (Ring.inverse (V (γ s))), Ring.inverse_mul_cancel _ (hP.1 (γ.mapsTo hs)),
    one_mul]

/-- If a unitary connection `C₁` has product form with field `V`, then every member of its
alpha-family has product form with field `θ ↦ T_θ^{-(1-α)} V(θ)`. -/
theorem isProductForm_alphaConnection (C₁ : QuantumConnection M) (hU : IsUnitaryConnection C₁)
    (hmod : ∀ ⦃θ⦄, θ ∈ M.domain → ∀ (lam : ℝ), ∀ ⦃X⦄, X ∈ M.algebra θ →
      CFC.rpow (M.metricOp θ) lam * star X * CFC.rpow (M.metricOp θ) (-lam) ∈ M.algebra θ)
    (α : ℝ) {V : EuclideanSpace ℝ (Fin n) → (H →L[ℂ] H)} (hP : IsProductForm C₁ V) :
    IsProductForm (alphaConnection C₁ hU hmod α)
      (fun θ ↦ CFC.rpow (M.metricOp θ) (-(1 - α)) * V θ) := by
  refine ⟨fun θ hθ ↦ (isStrictlyPositive_rpow (M.isStrictlyPositive_metricOp hθ)
    (-(1 - α))).isUnit.mul (hP.1 hθ), fun γ t s ht hs ↦ ?_⟩
  rcases (isStrictlyPositive_rpow (M.isStrictlyPositive_metricOp (γ.mapsTo hs))
    (-(1 - α))).isUnit with ⟨u, hu⟩
  rcases hP.1 (γ.mapsTo hs) with ⟨v, hv⟩
  have hinv_mul : Ring.inverse (CFC.rpow (M.metricOp (γ s)) (-(1 - α)) * V (γ s)) =
      Ring.inverse (V (γ s)) * Ring.inverse (CFC.rpow (M.metricOp (γ s)) (-(1 - α))) := by
    rw [← hu, ← hv, ← Units.val_mul, Ring.inverse_unit, mul_inv_rev, Units.val_mul,
      Ring.inverse_unit, Ring.inverse_unit]
  have hinv_rpow : Ring.inverse (CFC.rpow (M.metricOp (γ s)) (-(1 - α))) =
      CFC.rpow (M.metricOp (γ s)) (1 - α) := by
    simpa only [neg_neg] using
      (rpow_neg_eq_ringInverse (M.isStrictlyPositive_metricOp (γ.mapsTo hs)) (-(1 - α))).symm
  rw [alphaConnection_transport, alphaTransport_def, hP.2 γ ht hs, hinv_mul, hinv_rpow]
  simp only [mul_assoc]

end Papers.arxiv_2401_17908
