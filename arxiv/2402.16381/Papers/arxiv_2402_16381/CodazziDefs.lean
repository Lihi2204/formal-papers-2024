module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilyes Aberaouze, Mohamed Boucetta,
   "Left-invariant Codazzi tensors and harmonic curvature on Lie groups endowed with a left
   invariant Lorentzian metric", arXiv:2402.16381, https://arxiv.org/abs/2402.16381. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16381.LorentzianAlgebra
public import Papers.arxiv_2402_16381.NormalFormsDefs

/-!
# Trilinear Codazzi Equation and Lorentzian Eigenspace Decompositions

Trilinear Lie-bracket formulation `codazziBracketEq` of the Codazzi condition on a real Lie
algebra equipped with a bilinear form, spanning and splitting reductions across orthogonal
direct sums, and eigenspace decomposition predicates (`IsDiagEigenspaceDecomp`,
`IsZZEigenspaceDecomp`, `IsA2SignedEigenspaceDecomp`, `IsA2EigenspaceDecomp`,
`IsA3EigenspaceDecomp`) together with positivity, projection, and normal-form bridge lemmas.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_16381

/-! ### 1. Bracket Codazzi Trilinear Equation and Spanning Reductions -/

section CodazziBracket

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- The trilinear Lie-bracket equation characterizing a `g`-self-adjoint Codazzi operator `A`
on `(L, g)`:
`2 g([u, v], A w) - g([A u, v], w) - g([u, A v], w) =`
`g([v, w], A u) - g([A v, w], u) + g([A u, w], v) - g([u, w], A v)`. -/
def codazziBracketEq (g : LinearMap.BilinForm ℝ L) (A : L →ₗ[ℝ] L) (u v w : L) : Prop :=
  2 * g ⁅u, v⁆ (A w) - g ⁅A u, v⁆ w - g ⁅u, A v⁆ w =
    g ⁅v, w⁆ (A u) - g ⁅A v, w⁆ u + g ⁅A u, w⁆ v - g ⁅u, w⁆ (A v)
theorem codazziBracketEq_def (g : LinearMap.BilinForm ℝ L) (A : L →ₗ[ℝ] L) (u v w : L) :
    codazziBracketEq g A u v w ↔ 2 * g ⁅u, v⁆ (A w) - g ⁅A u, v⁆ w - g ⁅u, A v⁆ w =
      g ⁅v, w⁆ (A u) - g ⁅A v, w⁆ u + g ⁅A u, w⁆ v - g ⁅u, w⁆ (A v) := Iff.rfl
@[simp, grind =] theorem codazziBracketEq_iff (g : LinearMap.BilinForm ℝ L) (A : L →ₗ[ℝ] L)
    (u v w : L) : codazziBracketEq g A u v w ↔ 2 * g ⁅u, v⁆ (A w) - g ⁅A u, v⁆ w - g ⁅u, A v⁆ w =
      g ⁅v, w⁆ (A u) - g ⁅A v, w⁆ u + g ⁅A u, w⁆ v - g ⁅u, w⁆ (A v) := Iff.rfl

theorem isCodazziOp_iff_codazziBracketEq [FiniteDimensional ℝ L] {g : LinearMap.BilinForm ℝ L}
    (hnd : g.Nondegenerate) (A : L →ₗ[ℝ] L) :
    IsCodazziOp g hnd A ↔ IsGSelfAdjoint g A ∧ ∀ u v w : L, codazziBracketEq g A u v w :=
  isCodazziOp_iff hnd A
theorem isCodazziOp_iff_forall_codazziBracketEq [FiniteDimensional ℝ L]
    {g : LinearMap.BilinForm ℝ L} (hnd : g.Nondegenerate) {A : L →ₗ[ℝ] L}
    (hA : IsGSelfAdjoint g A) :
    IsCodazziOp g hnd A ↔ ∀ u v w : L, codazziBracketEq g A u v w :=
  isCodazziOp_iff_of_isGSelfAdjoint hnd hA
theorem hasHarmonicCurvature_iff_codazziBracketEq [FiniteDimensional ℝ L]
    {g : LinearMap.BilinForm ℝ L} (hg : g.IsSymm) (hnd : g.Nondegenerate) :
    HasHarmonicCurvature g hnd ↔ ∀ u v w : L, codazziBracketEq g (ricciOp g hnd) u v w :=
  hasHarmonicCurvature_iff_bracket hg hnd

theorem codazziBracketEq_zero_left (g : LinearMap.BilinForm ℝ L) (A : L →ₗ[ℝ] L)
    (v w : L) : codazziBracketEq g A 0 v w := by simp [codazziBracketEq_def]
theorem codazziBracketEq_zero_middle (g : LinearMap.BilinForm ℝ L) (A : L →ₗ[ℝ] L)
    (u w : L) : codazziBracketEq g A u 0 w := by simp [codazziBracketEq_def]
theorem codazziBracketEq_zero_right (g : LinearMap.BilinForm ℝ L) (A : L →ₗ[ℝ] L)
    (u v : L) : codazziBracketEq g A u v 0 := by simp [codazziBracketEq_def]

section Trilinear
variable {g : LinearMap.BilinForm ℝ L} {A : L →ₗ[ℝ] L}

theorem codazziBracketEq.add_left {u₁ u₂ v w : L}
    (h₁ : codazziBracketEq g A u₁ v w) (h₂ : codazziBracketEq g A u₂ v w) :
    codazziBracketEq g A (u₁ + u₂) v w := by
  rw [codazziBracketEq_def] at h₁ h₂ ⊢; simp only [map_add, add_lie, LinearMap.add_apply]; linarith
theorem codazziBracketEq.add_middle {u v₁ v₂ w : L}
    (h₁ : codazziBracketEq g A u v₁ w) (h₂ : codazziBracketEq g A u v₂ w) :
    codazziBracketEq g A u (v₁ + v₂) w := by
  rw [codazziBracketEq_def] at h₁ h₂ ⊢
  simp only [map_add, add_lie, lie_add, LinearMap.add_apply]; linarith
theorem codazziBracketEq.add_right {u v w₁ w₂ : L}
    (h₁ : codazziBracketEq g A u v w₁) (h₂ : codazziBracketEq g A u v w₂) :
    codazziBracketEq g A u v (w₁ + w₂) := by
  rw [codazziBracketEq_def] at h₁ h₂ ⊢; simp only [map_add, lie_add, LinearMap.add_apply]; linarith
theorem codazziBracketEq.smul_left {u v w : L} (c : ℝ) (h : codazziBracketEq g A u v w) :
    codazziBracketEq g A (c • u) v w := by
  rw [codazziBracketEq_def] at h ⊢; have := congrArg (c * ·) h
  simp only [map_smul, smul_lie, LinearMap.smul_apply, smul_eq_mul]; linarith
theorem codazziBracketEq.smul_middle {u v w : L} (c : ℝ) (h : codazziBracketEq g A u v w) :
    codazziBracketEq g A u (c • v) w := by
  rw [codazziBracketEq_def] at h ⊢; have := congrArg (c * ·) h
  simp only [map_smul, smul_lie, lie_smul, LinearMap.smul_apply, smul_eq_mul]; linarith
theorem codazziBracketEq.smul_right {u v w : L} (c : ℝ) (h : codazziBracketEq g A u v w) :
    codazziBracketEq g A u v (c • w) := by
  rw [codazziBracketEq_def] at h ⊢; have := congrArg (c * ·) h
  simp only [map_smul, lie_smul, LinearMap.smul_apply, smul_eq_mul]; linarith

private theorem codazziBracketEq_mem_span_left {S : Set L} {v w : L}
    (hS : ∀ u ∈ S, codazziBracketEq g A u v w) {u : L} (hu : u ∈ Submodule.span ℝ S) :
    codazziBracketEq g A u v w :=
  Submodule.span_induction hS (codazziBracketEq_zero_left g A v w)
    (fun _ _ _ _ h₁ h₂ ↦ h₁.add_left h₂) (fun c _ _ h ↦ h.smul_left c) hu
private theorem codazziBracketEq_mem_span_middle {S : Set L} {u w : L}
    (hS : ∀ v ∈ S, codazziBracketEq g A u v w) {v : L} (hv : v ∈ Submodule.span ℝ S) :
    codazziBracketEq g A u v w :=
  Submodule.span_induction hS (codazziBracketEq_zero_middle g A u w)
    (fun _ _ _ _ h₁ h₂ ↦ h₁.add_middle h₂) (fun c _ _ h ↦ h.smul_middle c) hv
private theorem codazziBracketEq_mem_span_right {S : Set L} {u v : L}
    (hS : ∀ w ∈ S, codazziBracketEq g A u v w) {w : L} (hw : w ∈ Submodule.span ℝ S) :
    codazziBracketEq g A u v w :=
  Submodule.span_induction hS (codazziBracketEq_zero_right g A u v)
    (fun _ _ _ _ h₁ h₂ ↦ h₁.add_right h₂) (fun c _ _ h ↦ h.smul_right c) hw
end Trilinear

theorem codazziBracketEq_neg_op (g : LinearMap.BilinForm ℝ L) (A : L →ₗ[ℝ] L) (u v w : L) :
    codazziBracketEq g (-A) u v w ↔ codazziBracketEq g A u v w := by
  simp only [codazziBracketEq_def, LinearMap.neg_apply, neg_lie, lie_neg, map_neg]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
theorem isCodazziOp_neg_iff [FiniteDimensional ℝ L] {g : LinearMap.BilinForm ℝ L}
    (hnd : g.Nondegenerate) (A : L →ₗ[ℝ] L) : IsCodazziOp g hnd (-A) ↔ IsCodazziOp g hnd A := by
  simp only [isCodazziOp_iff_codazziBracketEq, codazziBracketEq_neg_op]
  exact and_congr ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩ Iff.rfl

theorem codazziBracketEq_self_left (g : LinearMap.BilinForm ℝ L) (A : L →ₗ[ℝ] L)
    (u w : L) : codazziBracketEq g A u u w := by
  rw [codazziBracketEq_def, lie_self, map_zero, LinearMap.zero_apply,
    ← lie_skew u (A u), map_neg, LinearMap.neg_apply]; ring
theorem codazziBracketEq_swap (g : LinearMap.BilinForm ℝ L) (A : L →ₗ[ℝ] L) (u v w : L) :
    codazziBracketEq g A u v w ↔ codazziBracketEq g A v u w := by
  simp only [codazziBracketEq_def]; rw [← lie_skew u v, ← lie_skew u (A v), ← lie_skew (A u) v]
  simp only [map_neg, LinearMap.neg_apply]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem forall_codazziBracketEq_iff_mem_set {g : LinearMap.BilinForm ℝ L} {A : L →ₗ[ℝ] L}
    {S : Set L} (hS : Submodule.span ℝ S = ⊤) :
    (∀ u v w : L, codazziBracketEq g A u v w) ↔
      ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, codazziBracketEq g A u v w := by
  refine ⟨fun h u _ v _ w _ ↦ h u v w, fun h u v w ↦ ?_⟩
  have hmem (x : L) : x ∈ Submodule.span ℝ S := hS ▸ Submodule.mem_top
  exact codazziBracketEq_mem_span_left (fun u₀ hu₀ ↦ codazziBracketEq_mem_span_middle
    (fun v₀ hv₀ ↦ codazziBracketEq_mem_span_right
      (fun w₀ hw₀ ↦ h u₀ hu₀ v₀ hv₀ w₀ hw₀) (hmem w)) (hmem v)) (hmem u)

theorem forall_codazziBracketEq_iff_split {ι : Type*} {g : LinearMap.BilinForm ℝ L}
    {A : L →ₗ[ℝ] L} {H : ι → Submodule ℝ L} {F : Set L}
    (htop : (⨆ i, H i) ⊔ Submodule.span ℝ F = ⊤) :
    (∀ u v w : L, codazziBracketEq g A u v w) ↔
      (∀ i j k, ∀ u ∈ H i, ∀ v ∈ H j, ∀ w ∈ H k, codazziBracketEq g A u v w) ∧
      (∀ u ∈ F, ∀ v ∈ F, ∀ w ∈ F, codazziBracketEq g A u v w) ∧
      (∀ i j, ∀ u ∈ H i, ∀ v ∈ H j, ∀ w ∈ F, codazziBracketEq g A u v w) ∧
      (∀ i j, ∀ u ∈ H i, ∀ v ∈ F, ∀ w ∈ H j, codazziBracketEq g A u v w) ∧
      (∀ i, ∀ u ∈ F, ∀ v ∈ F, ∀ w ∈ H i, codazziBracketEq g A u v w) ∧
      (∀ i, ∀ u ∈ F, ∀ v ∈ H i, ∀ w ∈ F, codazziBracketEq g A u v w) := by
  let S : Set L := (⋃ i, (H i : Set L)) ∪ F
  have hS : Submodule.span ℝ S = ⊤ := by
    rw [Submodule.span_union, Submodule.span_iUnion]; simpa only [Submodule.span_eq] using htop
  rw [forall_codazziBracketEq_iff_mem_set hS]
  have inH {i} {x : L} (hx : x ∈ H i) : x ∈ S := Or.inl (Set.mem_iUnion.mpr ⟨i, hx⟩)
  refine ⟨fun h ↦ ⟨fun i j k u hu v hv w hw ↦ h u (inH hu) v (inH hv) w (inH hw),
    fun u hu v hv w hw ↦ h u (Or.inr hu) v (Or.inr hv) w (Or.inr hw),
    fun i j u hu v hv w hw ↦ h u (inH hu) v (inH hv) w (Or.inr hw),
    fun i j u hu v hv w hw ↦ h u (inH hu) v (Or.inr hv) w (inH hw),
    fun i u hu v hv w hw ↦ h u (Or.inr hu) v (Or.inr hv) w (inH hw),
    fun i u hu v hv w hw ↦ h u (Or.inr hu) v (inH hv) w (Or.inr hw)⟩, ?_⟩
  rintro ⟨hh, hl, hhl0, hhl1, hlh0, hlh1⟩ u hu v hv w hw
  rcases hu with hu | hu <;> rcases hv with hv | hv <;> rcases hw with hw | hw
  · obtain ⟨i, hu⟩ := Set.mem_iUnion.mp hu; obtain ⟨j, hv⟩ := Set.mem_iUnion.mp hv
    obtain ⟨k, hw⟩ := Set.mem_iUnion.mp hw; exact hh i j k u hu v hv w hw
  · obtain ⟨i, hu⟩ := Set.mem_iUnion.mp hu; obtain ⟨j, hv⟩ := Set.mem_iUnion.mp hv
    exact hhl0 i j u hu v hv w hw
  · obtain ⟨i, hu⟩ := Set.mem_iUnion.mp hu; obtain ⟨j, hw⟩ := Set.mem_iUnion.mp hw
    exact hhl1 i j u hu v hv w hw
  · obtain ⟨i, hu⟩ := Set.mem_iUnion.mp hu
    exact (codazziBracketEq_swap g A u v w).mpr (hlh1 i v hv u hu w hw)
  · obtain ⟨i, hv⟩ := Set.mem_iUnion.mp hv; obtain ⟨j, hw⟩ := Set.mem_iUnion.mp hw
    exact (codazziBracketEq_swap g A u v w).mpr (hhl1 i j v hv u hu w hw)
  · obtain ⟨i, hv⟩ := Set.mem_iUnion.mp hv; exact hlh1 i u hu v hv w hw
  · obtain ⟨i, hw⟩ := Set.mem_iUnion.mp hw; exact hlh0 i u hu v hv w hw
  · exact hl u hu v hv w hw

theorem forall_codazziBracketEq_iff_iSup {ι : Type*} {g : LinearMap.BilinForm ℝ L}
    {A : L →ₗ[ℝ] L} {H : ι → Submodule ℝ L} (htop : (⨆ i, H i) = ⊤) :
    (∀ u v w : L, codazziBracketEq g A u v w) ↔
      ∀ i j k, ∀ u ∈ H i, ∀ v ∈ H j, ∀ w ∈ H k, codazziBracketEq g A u v w := by
  have htop' : (⨆ i, H i) ⊔ Submodule.span ℝ (∅ : Set L) = ⊤ := by simp [htop]
  simpa using forall_codazziBracketEq_iff_split (g := g) (A := A) htop'

theorem forall_codazziBracketEq_iff_pair {ι : Type*} {g : LinearMap.BilinForm ℝ L}
    {A : L →ₗ[ℝ] L} {H : ι → Submodule ℝ L} {e eb : L}
    (htop : (⨆ i, H i) ⊔ Submodule.span ℝ {e, eb} = ⊤) :
    (∀ u v w : L, codazziBracketEq g A u v w) ↔
      (∀ i j k, ∀ u ∈ H i, ∀ v ∈ H j, ∀ w ∈ H k, codazziBracketEq g A u v w) ∧
      (codazziBracketEq g A e eb e ∧ codazziBracketEq g A e eb eb) ∧
      (∀ i j, ∀ u ∈ H i, ∀ v ∈ H j, codazziBracketEq g A u v e ∧ codazziBracketEq g A u v eb) ∧
      (∀ i j, ∀ u ∈ H i, ∀ w ∈ H j, codazziBracketEq g A u e w ∧ codazziBracketEq g A u eb w) ∧
      (∀ i, ∀ w ∈ H i, codazziBracketEq g A e eb w) ∧
      (∀ i, ∀ v ∈ H i, codazziBracketEq g A e v e ∧ codazziBracketEq g A e v eb ∧
        codazziBracketEq g A eb v e ∧ codazziBracketEq g A eb v eb) := by
  rw [forall_codazziBracketEq_iff_split htop]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hl, hhl0, hhl1, hlh0, hlh1⟩
    exact ⟨⟨hl e (by simp) eb (by simp) e (by simp), hl e (by simp) eb (by simp) eb (by simp)⟩,
      fun i j u hu v hv ↦ ⟨hhl0 i j u hu v hv e (by simp), hhl0 i j u hu v hv eb (by simp)⟩,
      fun i j u hu w hw ↦ ⟨hhl1 i j u hu e (by simp) w hw, hhl1 i j u hu eb (by simp) w hw⟩,
      fun i w hw ↦ hlh0 i e (by simp) eb (by simp) w hw,
      fun i v hv ↦ ⟨hlh1 i e (by simp) v hv e (by simp), hlh1 i e (by simp) v hv eb (by simp),
        hlh1 i eb (by simp) v hv e (by simp), hlh1 i eb (by simp) v hv eb (by simp)⟩⟩
  · rintro ⟨⟨h1, h2⟩, hhl0, hhl1, hlh0, hlh1⟩
    refine ⟨?_, fun i j u hu v hv w hw ↦ ?_, fun i j u hu v hv w hw ↦ ?_,
      fun i u hu v hv w hw ↦ ?_, fun i u hu v hv w hw ↦ ?_⟩
    · rintro u (rfl | rfl) v (rfl | rfl) w (rfl | rfl)
      · exact codazziBracketEq_self_left g A _ _
      · exact codazziBracketEq_self_left g A _ _
      · exact h1
      · exact h2
      · exact (codazziBracketEq_swap g A _ _ _).mpr h1
      · exact (codazziBracketEq_swap g A _ _ _).mpr h2
      · exact codazziBracketEq_self_left g A _ _
      · exact codazziBracketEq_self_left g A _ _
    · rcases hw with rfl | rfl; exacts [(hhl0 i j u hu v hv).1, (hhl0 i j u hu v hv).2]
    · rcases hv with rfl | rfl; exacts [(hhl1 i j u hu w hw).1, (hhl1 i j u hu w hw).2]
    · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact codazziBracketEq_self_left g A _ _
      · exact hlh0 i w hw
      · exact (codazziBracketEq_swap g A _ _ _).mpr (hlh0 i w hw)
      · exact codazziBracketEq_self_left g A _ _
    · rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
      exacts [(hlh1 i v hv).1, (hlh1 i v hv).2.1, (hlh1 i v hv).2.2.1, (hlh1 i v hv).2.2.2]

theorem codazziBracketEq_eig_eig_eig {g : LinearMap.BilinForm ℝ L} {A : L →ₗ[ℝ] L}
    {u v w : L} {α β γ : ℝ} (hu : A u = α • u) (hv : A v = β • v) (hw : A w = γ • w) :
    codazziBracketEq g A u v w ↔
      (2 * γ - α - β) * g ⁅u, v⁆ w = (α - β) * (g ⁅v, w⁆ u + g ⁅u, w⁆ v) := by
  rw [codazziBracketEq_def, hu, hv, hw]
  simp only [smul_lie, lie_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
theorem codazziBracketEq_eig_same {g : LinearMap.BilinForm ℝ L} {A : L →ₗ[ℝ] L}
    {u v w : L} {α : ℝ} (hu : A u = α • u) (hv : A v = α • v) (hw : A w = α • w) :
    codazziBracketEq g A u v w :=
  (codazziBracketEq_eig_eig_eig hu hv hw).mpr (by ring)

end CodazziBracket

/-! ### 2. Eigenspace and Normal-Form Decomposition Predicates -/

section EigenspaceDecomp

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*}

/-- Diagonal eigenspace decomposition `V = ⨁_i H_i` of a `g`-self-adjoint operator `A` with
distinct real eigenvalues `α i`. -/
def IsDiagEigenspaceDecomp (g : LinearMap.BilinForm ℝ V) (A : V →ₗ[ℝ] V)
    (H : ι → Submodule ℝ V) (α : ι → ℝ) : Prop :=
  IsGSelfAdjoint g A ∧ Function.Injective α ∧ (⨆ i, H i) = ⊤ ∧ (∀ i, ∀ u ∈ H i, A u = α i • u)
theorem isDiagEigenspaceDecomp_def (g : LinearMap.BilinForm ℝ V) (A : V →ₗ[ℝ] V)
    (H : ι → Submodule ℝ V) (α : ι → ℝ) : IsDiagEigenspaceDecomp g A H α ↔
      IsGSelfAdjoint g A ∧ Function.Injective α ∧ (⨆ i, H i) = ⊤ ∧
        (∀ i, ∀ u ∈ H i, A u = α i • u) := Iff.rfl
@[simp, grind =] theorem isDiagEigenspaceDecomp_iff (g : LinearMap.BilinForm ℝ V) (A : V →ₗ[ℝ] V)
    (H : ι → Submodule ℝ V) (α : ι → ℝ) : IsDiagEigenspaceDecomp g A H α ↔
      IsGSelfAdjoint g A ∧ Function.Injective α ∧ (⨆ i, H i) = ⊤ ∧
        (∀ i, ∀ u ∈ H i, A u = α i • u) := Iff.rfl

/-- Type `{n-2, z\bar{z}}` eigenspace decomposition `V = (⨁_i H_i) ⊕ span{e, eb}` of a
`g`-self-adjoint operator `A` with `b ≠ 0`, `A e = a • e - b • eb`, and `A eb = b • e + a • eb`. -/
def IsZZEigenspaceDecomp (g : LinearMap.BilinForm ℝ V) (A : V →ₗ[ℝ] V)
    (H : ι → Submodule ℝ V) (e eb : V) (α : ι → ℝ) (a b : ℝ) : Prop :=
  IsGSelfAdjoint g A ∧ b ≠ 0 ∧ Function.Injective α ∧
    (⨆ i, H i) ⊔ Submodule.span ℝ {e, eb} = ⊤ ∧ (∀ i, ∀ u ∈ H i, g u e = 0 ∧ g u eb = 0) ∧
    g e e = 0 ∧ g eb eb = 0 ∧ g e eb = 1 ∧ (∀ i, ∀ u ∈ H i, A u = α i • u) ∧
    A e = a • e - b • eb ∧ A eb = b • e + a • eb
theorem isZZEigenspaceDecomp_def (g : LinearMap.BilinForm ℝ V) (A : V →ₗ[ℝ] V)
    (H : ι → Submodule ℝ V) (e eb : V) (α : ι → ℝ) (a b : ℝ) :
    IsZZEigenspaceDecomp g A H e eb α a b ↔ IsGSelfAdjoint g A ∧ b ≠ 0 ∧ Function.Injective α ∧
      (⨆ i, H i) ⊔ Submodule.span ℝ {e, eb} = ⊤ ∧ (∀ i, ∀ u ∈ H i, g u e = 0 ∧ g u eb = 0) ∧
      g e e = 0 ∧ g eb eb = 0 ∧ g e eb = 1 ∧ (∀ i, ∀ u ∈ H i, A u = α i • u) ∧
      A e = a • e - b • eb ∧ A eb = b • e + a • eb := Iff.rfl
@[simp, grind =] theorem isZZEigenspaceDecomp_iff (g : LinearMap.BilinForm ℝ V) (A : V →ₗ[ℝ] V)
    (H : ι → Submodule ℝ V) (e eb : V) (α : ι → ℝ) (a b : ℝ) :
    IsZZEigenspaceDecomp g A H e eb α a b ↔ IsGSelfAdjoint g A ∧ b ≠ 0 ∧ Function.Injective α ∧
      (⨆ i, H i) ⊔ Submodule.span ℝ {e, eb} = ⊤ ∧ (∀ i, ∀ u ∈ H i, g u e = 0 ∧ g u eb = 0) ∧
      g e e = 0 ∧ g eb eb = 0 ∧ g e eb = 1 ∧ (∀ i, ∀ u ∈ H i, A u = α i • u) ∧
      A e = a • e - b • eb ∧ A eb = b • e + a • eb := Iff.rfl

/-- Signed type `{n, a2}` eigenspace decomposition `V = (⨁_i H_i) ⊕ span{e, eb}` of a
`g`-self-adjoint operator `A` with `ε ∈ {1, -1}`, `A e = a • e`, and `A eb = ε • e + a • eb`. -/
def IsA2SignedEigenspaceDecomp (g : LinearMap.BilinForm ℝ V) (A : V →ₗ[ℝ] V)
    (H : ι → Submodule ℝ V) (e eb : V) (α : ι → ℝ) (a ε : ℝ) : Prop :=
  IsGSelfAdjoint g A ∧ (ε = 1 ∨ ε = -1) ∧ Function.Injective α ∧
    (⨆ i, H i) ⊔ Submodule.span ℝ {e, eb} = ⊤ ∧ (∀ i, ∀ u ∈ H i, g u e = 0 ∧ g u eb = 0) ∧
    g e e = 0 ∧ g eb eb = 0 ∧ g e eb = 1 ∧ (∀ i, ∀ u ∈ H i, A u = α i • u) ∧
    A e = a • e ∧ A eb = ε • e + a • eb
theorem isA2SignedEigenspaceDecomp_def (g : LinearMap.BilinForm ℝ V) (A : V →ₗ[ℝ] V)
    (H : ι → Submodule ℝ V) (e eb : V) (α : ι → ℝ) (a ε : ℝ) :
    IsA2SignedEigenspaceDecomp g A H e eb α a ε ↔
      IsGSelfAdjoint g A ∧ (ε = 1 ∨ ε = -1) ∧ Function.Injective α ∧
        (⨆ i, H i) ⊔ Submodule.span ℝ {e, eb} = ⊤ ∧ (∀ i, ∀ u ∈ H i, g u e = 0 ∧ g u eb = 0) ∧
        g e e = 0 ∧ g eb eb = 0 ∧ g e eb = 1 ∧ (∀ i, ∀ u ∈ H i, A u = α i • u) ∧
        A e = a • e ∧ A eb = ε • e + a • eb := Iff.rfl
@[simp, grind =] theorem isA2SignedEigenspaceDecomp_iff (g : LinearMap.BilinForm ℝ V)
    (A : V →ₗ[ℝ] V) (H : ι → Submodule ℝ V) (e eb : V) (α : ι → ℝ) (a ε : ℝ) :
    IsA2SignedEigenspaceDecomp g A H e eb α a ε ↔
      IsGSelfAdjoint g A ∧ (ε = 1 ∨ ε = -1) ∧ Function.Injective α ∧
        (⨆ i, H i) ⊔ Submodule.span ℝ {e, eb} = ⊤ ∧ (∀ i, ∀ u ∈ H i, g u e = 0 ∧ g u eb = 0) ∧
        g e e = 0 ∧ g eb eb = 0 ∧ g e eb = 1 ∧ (∀ i, ∀ u ∈ H i, A u = α i • u) ∧
        A e = a • e ∧ A eb = ε • e + a • eb := Iff.rfl

/-- Positive-sign (`ε = 1`) type `{n, a2}` eigenspace decomposition: `A e = a • e` and
`A eb = e + a • eb`. -/
def IsA2EigenspaceDecomp (g : LinearMap.BilinForm ℝ V) (A : V →ₗ[ℝ] V)
    (H : ι → Submodule ℝ V) (e eb : V) (α : ι → ℝ) (a : ℝ) : Prop :=
  IsA2SignedEigenspaceDecomp g A H e eb α a 1
theorem isA2EigenspaceDecomp_def (g : LinearMap.BilinForm ℝ V) (A : V →ₗ[ℝ] V)
    (H : ι → Submodule ℝ V) (e eb : V) (α : ι → ℝ) (a : ℝ) :
    IsA2EigenspaceDecomp g A H e eb α a ↔ IsA2SignedEigenspaceDecomp g A H e eb α a 1 := Iff.rfl
@[simp, grind =] theorem isA2EigenspaceDecomp_iff (g : LinearMap.BilinForm ℝ V) (A : V →ₗ[ℝ] V)
    (H : ι → Submodule ℝ V) (e eb : V) (α : ι → ℝ) (a : ℝ) :
    IsA2EigenspaceDecomp g A H e eb α a ↔ IsGSelfAdjoint g A ∧ Function.Injective α ∧
      (⨆ i, H i) ⊔ Submodule.span ℝ {e, eb} = ⊤ ∧ (∀ i, ∀ u ∈ H i, g u e = 0 ∧ g u eb = 0) ∧
      g e e = 0 ∧ g eb eb = 0 ∧ g e eb = 1 ∧ (∀ i, ∀ u ∈ H i, A u = α i • u) ∧
      A e = a • e ∧ A eb = e + a • eb := by
  simp [isA2EigenspaceDecomp_def, isA2SignedEigenspaceDecomp_def]

/-- Type `{n, a3}` eigenspace decomposition `V = (⨁_i H_i) ⊕ span{e, f₀, eb}` of a
`g`-self-adjoint operator `A` with `A e = a • e`, `A f₀ = e + a • f₀`, and `A eb = f₀ + a • eb`. -/
def IsA3EigenspaceDecomp (g : LinearMap.BilinForm ℝ V) (A : V →ₗ[ℝ] V)
    (H : ι → Submodule ℝ V) (e f₀ eb : V) (α : ι → ℝ) (a : ℝ) : Prop :=
  IsGSelfAdjoint g A ∧ Function.Injective α ∧
    (⨆ i, H i) ⊔ Submodule.span ℝ {e, f₀, eb} = ⊤ ∧
    (∀ i, ∀ u ∈ H i, g u e = 0 ∧ g u f₀ = 0 ∧ g u eb = 0) ∧
    g e e = 0 ∧ g eb eb = 0 ∧ g e f₀ = 0 ∧ g eb f₀ = 0 ∧ g e eb = 1 ∧ g f₀ f₀ = 1 ∧
    (∀ i, ∀ u ∈ H i, A u = α i • u) ∧ A e = a • e ∧ A f₀ = e + a • f₀ ∧ A eb = f₀ + a • eb
theorem isA3EigenspaceDecomp_def (g : LinearMap.BilinForm ℝ V) (A : V →ₗ[ℝ] V)
    (H : ι → Submodule ℝ V) (e f₀ eb : V) (α : ι → ℝ) (a : ℝ) :
    IsA3EigenspaceDecomp g A H e f₀ eb α a ↔ IsGSelfAdjoint g A ∧ Function.Injective α ∧
      (⨆ i, H i) ⊔ Submodule.span ℝ {e, f₀, eb} = ⊤ ∧
      (∀ i, ∀ u ∈ H i, g u e = 0 ∧ g u f₀ = 0 ∧ g u eb = 0) ∧
      g e e = 0 ∧ g eb eb = 0 ∧ g e f₀ = 0 ∧ g eb f₀ = 0 ∧ g e eb = 1 ∧ g f₀ f₀ = 1 ∧
      (∀ i, ∀ u ∈ H i, A u = α i • u) ∧
      A e = a • e ∧ A f₀ = e + a • f₀ ∧ A eb = f₀ + a • eb := Iff.rfl
@[simp, grind =] theorem isA3EigenspaceDecomp_iff (g : LinearMap.BilinForm ℝ V) (A : V →ₗ[ℝ] V)
    (H : ι → Submodule ℝ V) (e f₀ eb : V) (α : ι → ℝ) (a : ℝ) :
    IsA3EigenspaceDecomp g A H e f₀ eb α a ↔ IsGSelfAdjoint g A ∧ Function.Injective α ∧
      (⨆ i, H i) ⊔ Submodule.span ℝ {e, f₀, eb} = ⊤ ∧
      (∀ i, ∀ u ∈ H i, g u e = 0 ∧ g u f₀ = 0 ∧ g u eb = 0) ∧
      g e e = 0 ∧ g eb eb = 0 ∧ g e f₀ = 0 ∧ g eb f₀ = 0 ∧ g e eb = 1 ∧ g f₀ f₀ = 1 ∧
      (∀ i, ∀ u ∈ H i, A u = α i • u) ∧
      A e = a • e ∧ A f₀ = e + a • f₀ ∧ A eb = f₀ + a • eb := Iff.rfl

section DecompProps
variable {g : LinearMap.BilinForm ℝ V} {A : V →ₗ[ℝ] V} {H : ι → Submodule ℝ V}
  {e f₀ eb : V} {α : ι → ℝ} {a b ε : ℝ}

theorem IsA2SignedEigenspaceDecomp.neg_of_neg_one
    (h : IsA2SignedEigenspaceDecomp g A H e eb α a (-1)) :
    IsA2EigenspaceDecomp g (-A) H e eb (-α) (-a) := by
  rcases h with ⟨hA, -, hα, htop, horth, hee, heb, heeb, hAH, hAe, hAeb⟩
  rw [isA2EigenspaceDecomp_iff]
  refine ⟨hA.neg, neg_injective.comp hα, htop, horth, hee, heb, heeb,
    fun i u hu ↦ by simp [hAH i u hu], by simp [hAe], ?_⟩
  simp only [LinearMap.neg_apply, hAeb]; module
theorem IsA2SignedEigenspaceDecomp.to_a2_or_neg (h : IsA2SignedEigenspaceDecomp g A H e eb α a ε) :
    (ε = 1 ∧ IsA2EigenspaceDecomp g A H e eb α a) ∨
      (ε = -1 ∧ IsA2EigenspaceDecomp g (-A) H e eb (-α) (-a)) := by
  rcases h.2.1 with rfl | rfl; exacts [Or.inl ⟨rfl, h⟩, Or.inr ⟨rfl, h.neg_of_neg_one⟩]

theorem eigenspace_ortho_of_ne (hA : IsGSelfAdjoint g A) (hα : Function.Injective α)
    (hH : ∀ i, ∀ u ∈ H i, A u = α i • u) {i j : ι} (hij : i ≠ j) :
    ∀ u ∈ H i, ∀ v ∈ H j, g u v = 0 := by
  intro u hu v hv; have h1 := hA u v
  rw [hH i u hu, hH j v hv, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul,
    smul_eq_mul] at h1
  exact (mul_eq_zero.mp (show (α i - α j) * g u v = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr (hα.ne hij))
theorem IsDiagEigenspaceDecomp.ortho_of_ne (h : IsDiagEigenspaceDecomp g A H α)
    {i j : ι} (hij : i ≠ j) : ∀ u ∈ H i, ∀ v ∈ H j, g u v = 0 :=
  eigenspace_ortho_of_ne h.1 h.2.1 h.2.2.2 hij
theorem IsZZEigenspaceDecomp.ortho_of_ne (h : IsZZEigenspaceDecomp g A H e eb α a b)
    {i j : ι} (hij : i ≠ j) : ∀ u ∈ H i, ∀ v ∈ H j, g u v = 0 :=
  eigenspace_ortho_of_ne h.1 h.2.2.1 h.2.2.2.2.2.2.2.2.1 hij
theorem IsA2SignedEigenspaceDecomp.ortho_of_ne (h : IsA2SignedEigenspaceDecomp g A H e eb α a ε)
    {i j : ι} (hij : i ≠ j) : ∀ u ∈ H i, ∀ v ∈ H j, g u v = 0 :=
  eigenspace_ortho_of_ne h.1 h.2.2.1 h.2.2.2.2.2.2.2.2.1 hij
theorem IsA2EigenspaceDecomp.ortho_of_ne (h : IsA2EigenspaceDecomp g A H e eb α a)
    {i j : ι} (hij : i ≠ j) : ∀ u ∈ H i, ∀ v ∈ H j, g u v = 0 :=
  IsA2SignedEigenspaceDecomp.ortho_of_ne h hij
theorem IsA3EigenspaceDecomp.ortho_of_ne (h : IsA3EigenspaceDecomp g A H e f₀ eb α a)
    {i j : ι} (hij : i ≠ j) : ∀ u ∈ H i, ∀ v ∈ H j, g u v = 0 :=
  eigenspace_ortho_of_ne h.1 h.2.1 h.2.2.2.2.2.2.2.2.2.2.1 hij

theorem mem_iSup_iff_exists_sum [Fintype ι] (H : ι → Submodule ℝ V) (x : V) :
    x ∈ (⨆ i, H i) ↔ ∃ f : ι → V, (∀ i, f i ∈ H i) ∧ ∑ i, f i = x := by
  classical
  refine ⟨fun hx ↦ ?_, fun ⟨f, hf, hsum⟩ ↦ hsum ▸ Submodule.sum_mem_iSup hf⟩
  let N : Submodule ℝ V :=
    { carrier := {y : V | ∃ f : ι → V, (∀ i, f i ∈ H i) ∧ ∑ i, f i = y}
      zero_mem' := ⟨0, fun i ↦ (H i).zero_mem, by simp⟩
      add_mem' := fun ⟨f₁, hf₁, hs₁⟩ ⟨f₂, hf₂, hs₂⟩ ↦ ⟨f₁ + f₂, fun i ↦ (H i).add_mem (hf₁ i)
        (hf₂ i), by simp [Finset.sum_add_distrib, hs₁, hs₂]⟩
      smul_mem' := fun c _ ⟨f, hf, hs⟩ ↦ ⟨c • f, fun i ↦ (H i).smul_mem c (hf i),
        by simp [← Finset.smul_sum, hs]⟩ }
  exact (Submodule.mem_iSup H).mp hx N fun i u hu ↦ ⟨fun j ↦ if j = i then u else 0,
    fun j ↦ by dsimp only; split_ifs with hji <;> [exact hji ▸ hu; exact (H j).zero_mem], by simp⟩

private theorem iSup_ortho_of_forall {z : V} (hz : ∀ i, ∀ u ∈ H i, g u z = 0)
    {x : V} (hx : x ∈ ⨆ i, H i) : g x z = 0 := by
  have hle : (⨆ i, H i) ≤ LinearMap.ker (g.flip z) :=
    iSup_le fun i _ hu ↦ LinearMap.mem_ker.mpr (hz i _ hu)
  exact LinearMap.mem_ker.mp (hle hx)

theorem IsDiagEigenspaceDecomp.eq_zero_of_ortho_mem (h : IsDiagEigenspaceDecomp g A H α)
    (hnd : g.Nondegenerate) {i : ι} {u : V} (hu : u ∈ H i) (horth : ∀ v ∈ H i, g u v = 0) :
    u = 0 := by
  apply hnd.1 u; intro z
  have hle : (⨆ j, H j) ≤ LinearMap.ker (g u) := iSup_le fun j v hv ↦ LinearMap.mem_ker.mpr <| by
    by_cases hij : i = j; · subst hij; exact horth v hv
    · exact h.ortho_of_ne hij u hu v hv
  exact LinearMap.mem_ker.mp (hle (h.2.2.1 ▸ Submodule.mem_top))

private theorem pos_of_lorentzian_compl (hg : IsLorentzianBilin g) {U : Submodule ℝ V}
    {S : Set V} (htop : U ⊔ Submodule.span ℝ S = ⊤) (horth : ∀ u ∈ U, ∀ s ∈ S, g u s = 0)
    {v₀ : V} (hv₀S : v₀ ∈ Submodule.span ℝ S) (hv₀ : g v₀ v₀ < 0) :
    ∀ u ∈ U, u ≠ 0 → 0 < g u u := by
  have : Module.Finite ℝ V := by_contra fun hnf ↦ one_ne_zero (hg.sigNeg_eq.symm.trans
    (QuadraticForm.sigNeg_eq_zero_of_not_finite g.toQuadraticMap hnf))
  have horth_span : ∀ u ∈ U, ∀ w ∈ Submodule.span ℝ S, g u w = 0 := fun u hu w hw ↦
    LinearMap.mem_ker.mp (Submodule.span_le.mpr (fun s hs ↦ horth u hu s hs) hw)
  have hnonneg : ∀ u ∈ U, 0 ≤ g u u := by
    intro u hu; by_contra! hneg
    have huv : g u v₀ = 0 := horth_span u hu v₀ hv₀S
    have hvu : g v₀ u = 0 := (hg.symm.eq v₀ u).trans huv
    have hli : LinearIndependent ℝ ![v₀, u] := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
      rw [Fin.sum_univ_two] at hc
      have h0 : c 0 = 0 := by
        have h := congrArg (fun z ↦ g z v₀) hc
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
          LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
          map_zero, huv] at h; nlinarith
      have h1 : c 1 = 0 := by
        have h := congrArg (fun z ↦ g z u) hc
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
          LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
          map_zero, hvu] at h; nlinarith
      intro k; fin_cases k <;> assumption
    let W := Submodule.span ℝ (Set.range ![v₀, u])
    have hWpos : ((-g.toQuadraticMap).restrict W).PosDef := by
      rintro ⟨x, hxW⟩ hx0
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hxW
      have hx_eq : x = c 0 • v₀ + c 1 • u := by simpa [Fin.sum_univ_two] using hc.symm
      have hc_ne : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
        by_contra! h0; apply hx0; ext; simp [hx_eq, h0.1, h0.2]
      change 0 < -g x x
      have hgxx : g x x = c 0 ^ 2 * g v₀ v₀ + c 1 ^ 2 * g u u := by
        simp only [hx_eq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, huv, hvu]; ring
      rw [hgxx]
      rcases hc_ne with hc0 | hc1
      · nlinarith [sq_pos_of_ne_zero hc0, sq_nonneg (c 1)]
      · nlinarith [sq_pos_of_ne_zero hc1, sq_nonneg (c 0)]
    have hle := le_sigNeg_of_negDef (Q := g.toQuadraticMap) hWpos
    rw [finrank_span_eq_card hli, Fintype.card_fin, hg.sigNeg_eq] at hle; omega
  intro u hu hne
  refine lt_of_le_of_ne (hnonneg u hu) fun h0 ↦ hne (hg.nondegenerate.1 u fun z ↦ ?_)
  have huU : ∀ w ∈ U, g u w = 0 := by
    intro w hw; by_contra hc
    have hpol (t : ℝ) : 0 ≤ 2 * t * g u w + t ^ 2 * g w w := by
      have hge := hnonneg (u + t • w) (U.add_mem hu (U.smul_mem t hw))
      have hexp : g (u + t • w) (u + t • w) = g u u + 2 * t * g u w + t ^ 2 * g w w := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hg.symm.eq w u]; ring
      linarith
    by_cases hww : g w w = 0
    · have h1 := hpol (-g u w); rw [hww] at h1; nlinarith [sq_pos_of_ne_zero hc]
    · have hwpos : 0 < g w w := lt_of_le_of_ne (hnonneg w hw) (Ne.symm hww)
      have h1 := hpol (-g u w / g w w)
      have hcalc : 2 * (-g u w / g w w) * g u w + (-g u w / g w w) ^ 2 * g w w =
          -(g u w ^ 2 / g w w) := by field_simp; ring
      rw [hcalc] at h1; linarith [div_pos (sq_pos_of_ne_zero hc) hwpos]
  obtain ⟨u₁, hu₁, w₁, hw₁, rfl⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : z ∈ _)
  rw [map_add, huU u₁ hu₁, horth_span u hu w₁ hw₁, add_zero]

private theorem null_pair_sub_mem {U : Submodule ℝ V} (hg : g.IsSymm)
    (htop : U ⊔ Submodule.span ℝ {e, eb} = ⊤) (horth : ∀ u ∈ U, g u e = 0 ∧ g u eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (heeb : g e eb = 1) (x : V) :
    x - g x eb • e - g x e • eb ∈ U := by
  have hebe : g eb e = 1 := (hg.eq eb e).trans heeb
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : x ∈ _)
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hw; obtain ⟨hue, hueb⟩ := horth u hu
  have hgeb : g (u + (c • e + d • eb)) eb = c := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hueb, heeb, heb]; ring
  have hge : g (u + (c • e + d • eb)) e = d := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hue, hee, hebe]; ring
  rw [hgeb, hge, show u + (c • e + d • eb) - c • e - d • eb = u by abel]; exact hu

private theorem null_triple_sub_mem {U : Submodule ℝ V} (hg : g.IsSymm)
    (htop : U ⊔ Submodule.span ℝ {e, f₀, eb} = ⊤)
    (horth : ∀ u ∈ U, g u e = 0 ∧ g u f₀ = 0 ∧ g u eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (hef₀ : g e f₀ = 0) (hebf₀ : g eb f₀ = 0)
    (heeb : g e eb = 1) (hf₀f₀ : g f₀ f₀ = 1) (x : V) :
    x - g x eb • e - g x f₀ • f₀ - g x e • eb ∈ U := by
  have hebe : g eb e = 1 := (hg.eq eb e).trans heeb
  have hf₀e : g f₀ e = 0 := (hg.eq f₀ e).trans hef₀
  have hf₀eb : g f₀ eb = 0 := (hg.eq f₀ eb).trans hebf₀
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : x ∈ _)
  have hrng : ({e, f₀, eb} : Set V) = Set.range ![e, f₀, eb] := by
    ext z; constructor
    · rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  rw [hrng] at hw; obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
  have hw_eq : w = c 0 • e + c 1 • f₀ + c 2 • eb := by simpa [Fin.sum_univ_three] using hc.symm
  subst hw_eq; obtain ⟨hue, huf₀, hueb⟩ := horth u hu
  have hgeb : g (u + (c 0 • e + c 1 • f₀ + c 2 • eb)) eb = c 0 := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hueb, heeb, hf₀eb, heb]; ring
  have hgf₀ : g (u + (c 0 • e + c 1 • f₀ + c 2 • eb)) f₀ = c 1 := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      huf₀, hef₀, hf₀f₀, hebf₀]; ring
  have hge : g (u + (c 0 • e + c 1 • f₀ + c 2 • eb)) e = c 2 := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hue, hee, hf₀e, hebe]; ring
  rw [hgeb, hgf₀, hge,
    show u + (c 0 • e + c 1 • f₀ + c 2 • eb) - c 0 • e - c 1 • f₀ - c 2 • eb = u by abel]; exact hu

private theorem null_pair_pos {U : Submodule ℝ V} (hg : IsLorentzianBilin g)
    (htop : U ⊔ Submodule.span ℝ {e, eb} = ⊤) (horth : ∀ u ∈ U, g u e = 0 ∧ g u eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (heeb : g e eb = 1) :
    ∀ u ∈ U, u ≠ 0 → 0 < g u u := by
  have hebe : g eb e = 1 := (hg.symm.eq eb e).trans heeb
  refine pos_of_lorentzian_compl (v₀ := e - eb) hg htop
    (fun u hu _ hs ↦ by rcases hs with rfl | rfl; exacts [(horth u hu).1, (horth u hu).2])
    (Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))) ?_
  have h : g (e - eb) (e - eb) = -2 := by
    simp only [map_sub, LinearMap.sub_apply, hee, heb, heeb, hebe]; ring
  linarith

theorem IsZZEigenspaceDecomp.ortho_of_mem_iSup (h : IsZZEigenspaceDecomp g A H e eb α a b)
    {x : V} (hx : x ∈ ⨆ i, H i) : g x e = 0 ∧ g x eb = 0 :=
  ⟨iSup_ortho_of_forall (fun i u hu ↦ (h.2.2.2.2.1 i u hu).1) hx,
    iSup_ortho_of_forall (fun i u hu ↦ (h.2.2.2.2.1 i u hu).2) hx⟩
theorem IsZZEigenspaceDecomp.sub_mem_iSup (h : IsZZEigenspaceDecomp g A H e eb α a b)
    (hg : g.IsSymm) (x : V) : x - g x eb • e - g x e • eb ∈ ⨆ i, H i :=
  null_pair_sub_mem hg h.2.2.2.1 (fun _ hu ↦ h.ortho_of_mem_iSup hu)
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 x
theorem IsZZEigenspaceDecomp.mem_iSup_iff (h : IsZZEigenspaceDecomp g A H e eb α a b)
    (hg : g.IsSymm) (x : V) : x ∈ (⨆ i, H i) ↔ g x e = 0 ∧ g x eb = 0 :=
  ⟨fun hx ↦ h.ortho_of_mem_iSup hx, fun ⟨hxe, hxeb⟩ ↦ by
    simpa [hxe, hxeb] using h.sub_mem_iSup hg x⟩
theorem IsZZEigenspaceDecomp.eq_add_null_pair (h : IsZZEigenspaceDecomp g A H e eb α a b)
    (hg : g.IsSymm) (x : V) :
    x = (x - g x eb • e - g x e • eb) + g x eb • e + g x e • eb ∧
      x - g x eb • e - g x e • eb ∈ ⨆ i, H i := ⟨by abel, h.sub_mem_iSup hg x⟩
theorem IsZZEigenspaceDecomp.pos_of_mem_iSup (h : IsZZEigenspaceDecomp g A H e eb α a b)
    (hg : IsLorentzianBilin g) : ∀ u ∈ ⨆ i, H i, u ≠ 0 → 0 < g u u :=
  null_pair_pos hg h.2.2.2.1 (fun _ hu ↦ h.ortho_of_mem_iSup hu)
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1
theorem IsZZEigenspaceDecomp.posDef_restrict_iSup (h : IsZZEigenspaceDecomp g A H e eb α a b)
    (hg : IsLorentzianBilin g) : (g.toQuadraticMap.restrict (⨆ i, H i)).PosDef :=
  fun ⟨u, hu⟩ hne ↦ h.pos_of_mem_iSup hg u hu (fun h0 ↦ hne (Subtype.ext h0))
theorem IsZZEigenspaceDecomp.eq_zero_of_ortho_mem (h : IsZZEigenspaceDecomp g A H e eb α a b)
    (hg : IsLorentzianBilin g) {i : ι} {u : V} (hu : u ∈ H i) (horth : ∀ v ∈ H i, g u v = 0) :
    u = 0 :=
  by_contra fun hne ↦ absurd (horth u hu) (h.pos_of_mem_iSup hg u (le_iSup H i hu) hne).ne'

theorem IsA2SignedEigenspaceDecomp.ortho_of_mem_iSup
    (h : IsA2SignedEigenspaceDecomp g A H e eb α a ε) {x : V} (hx : x ∈ ⨆ i, H i) :
    g x e = 0 ∧ g x eb = 0 :=
  ⟨iSup_ortho_of_forall (fun i u hu ↦ (h.2.2.2.2.1 i u hu).1) hx,
    iSup_ortho_of_forall (fun i u hu ↦ (h.2.2.2.2.1 i u hu).2) hx⟩
theorem IsA2SignedEigenspaceDecomp.sub_mem_iSup (h : IsA2SignedEigenspaceDecomp g A H e eb α a ε)
    (hg : g.IsSymm) (x : V) : x - g x eb • e - g x e • eb ∈ ⨆ i, H i :=
  null_pair_sub_mem hg h.2.2.2.1 (fun _ hu ↦ h.ortho_of_mem_iSup hu)
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 x
theorem IsA2SignedEigenspaceDecomp.mem_iSup_iff (h : IsA2SignedEigenspaceDecomp g A H e eb α a ε)
    (hg : g.IsSymm) (x : V) : x ∈ (⨆ i, H i) ↔ g x e = 0 ∧ g x eb = 0 :=
  ⟨fun hx ↦ h.ortho_of_mem_iSup hx, fun ⟨hxe, hxeb⟩ ↦ by
    simpa [hxe, hxeb] using h.sub_mem_iSup hg x⟩
theorem IsA2SignedEigenspaceDecomp.eq_add_null_pair
    (h : IsA2SignedEigenspaceDecomp g A H e eb α a ε) (hg : g.IsSymm) (x : V) :
    x = (x - g x eb • e - g x e • eb) + g x eb • e + g x e • eb ∧
      x - g x eb • e - g x e • eb ∈ ⨆ i, H i := ⟨by abel, h.sub_mem_iSup hg x⟩
theorem IsA2SignedEigenspaceDecomp.pos_of_mem_iSup
    (h : IsA2SignedEigenspaceDecomp g A H e eb α a ε) (hg : IsLorentzianBilin g) :
    ∀ u ∈ ⨆ i, H i, u ≠ 0 → 0 < g u u :=
  null_pair_pos hg h.2.2.2.1 (fun _ hu ↦ h.ortho_of_mem_iSup hu)
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1
theorem IsA2SignedEigenspaceDecomp.posDef_restrict_iSup
    (h : IsA2SignedEigenspaceDecomp g A H e eb α a ε) (hg : IsLorentzianBilin g) :
    (g.toQuadraticMap.restrict (⨆ i, H i)).PosDef :=
  fun ⟨u, hu⟩ hne ↦ h.pos_of_mem_iSup hg u hu (fun h0 ↦ hne (Subtype.ext h0))
theorem IsA2SignedEigenspaceDecomp.eq_zero_of_ortho_mem
    (h : IsA2SignedEigenspaceDecomp g A H e eb α a ε) (hg : IsLorentzianBilin g)
    {i : ι} {u : V} (hu : u ∈ H i) (horth : ∀ v ∈ H i, g u v = 0) : u = 0 :=
  by_contra fun hne ↦ absurd (horth u hu) (h.pos_of_mem_iSup hg u (le_iSup H i hu) hne).ne'

theorem IsA2EigenspaceDecomp.ortho_of_mem_iSup (h : IsA2EigenspaceDecomp g A H e eb α a)
    {x : V} (hx : x ∈ ⨆ i, H i) : g x e = 0 ∧ g x eb = 0 :=
  IsA2SignedEigenspaceDecomp.ortho_of_mem_iSup h hx
theorem IsA2EigenspaceDecomp.sub_mem_iSup (h : IsA2EigenspaceDecomp g A H e eb α a)
    (hg : g.IsSymm) (x : V) : x - g x eb • e - g x e • eb ∈ ⨆ i, H i :=
  IsA2SignedEigenspaceDecomp.sub_mem_iSup h hg x
theorem IsA2EigenspaceDecomp.mem_iSup_iff (h : IsA2EigenspaceDecomp g A H e eb α a)
    (hg : g.IsSymm) (x : V) : x ∈ (⨆ i, H i) ↔ g x e = 0 ∧ g x eb = 0 :=
  IsA2SignedEigenspaceDecomp.mem_iSup_iff h hg x
theorem IsA2EigenspaceDecomp.eq_add_null_pair (h : IsA2EigenspaceDecomp g A H e eb α a)
    (hg : g.IsSymm) (x : V) :
    x = (x - g x eb • e - g x e • eb) + g x eb • e + g x e • eb ∧
      x - g x eb • e - g x e • eb ∈ ⨆ i, H i :=
  IsA2SignedEigenspaceDecomp.eq_add_null_pair h hg x
theorem IsA2EigenspaceDecomp.pos_of_mem_iSup (h : IsA2EigenspaceDecomp g A H e eb α a)
    (hg : IsLorentzianBilin g) : ∀ u ∈ ⨆ i, H i, u ≠ 0 → 0 < g u u :=
  IsA2SignedEigenspaceDecomp.pos_of_mem_iSup h hg
theorem IsA2EigenspaceDecomp.posDef_restrict_iSup (h : IsA2EigenspaceDecomp g A H e eb α a)
    (hg : IsLorentzianBilin g) : (g.toQuadraticMap.restrict (⨆ i, H i)).PosDef :=
  IsA2SignedEigenspaceDecomp.posDef_restrict_iSup h hg
theorem IsA2EigenspaceDecomp.eq_zero_of_ortho_mem (h : IsA2EigenspaceDecomp g A H e eb α a)
    (hg : IsLorentzianBilin g) {i : ι} {u : V} (hu : u ∈ H i) (horth : ∀ v ∈ H i, g u v = 0) :
    u = 0 := IsA2SignedEigenspaceDecomp.eq_zero_of_ortho_mem h hg hu horth

theorem IsA3EigenspaceDecomp.ortho_of_mem_iSup (h : IsA3EigenspaceDecomp g A H e f₀ eb α a)
    {x : V} (hx : x ∈ ⨆ i, H i) : g x e = 0 ∧ g x f₀ = 0 ∧ g x eb = 0 :=
  ⟨iSup_ortho_of_forall (fun i u hu ↦ (h.2.2.2.1 i u hu).1) hx,
    iSup_ortho_of_forall (fun i u hu ↦ (h.2.2.2.1 i u hu).2.1) hx,
    iSup_ortho_of_forall (fun i u hu ↦ (h.2.2.2.1 i u hu).2.2) hx⟩
theorem IsA3EigenspaceDecomp.sub_mem_iSup (h : IsA3EigenspaceDecomp g A H e f₀ eb α a)
    (hg : g.IsSymm) (x : V) : x - g x eb • e - g x f₀ • f₀ - g x e • eb ∈ ⨆ i, H i :=
  null_triple_sub_mem hg h.2.2.1 (fun _ hu ↦ h.ortho_of_mem_iSup hu)
    h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 x
theorem IsA3EigenspaceDecomp.mem_iSup_iff (h : IsA3EigenspaceDecomp g A H e f₀ eb α a)
    (hg : g.IsSymm) (x : V) : x ∈ (⨆ i, H i) ↔ g x e = 0 ∧ g x f₀ = 0 ∧ g x eb = 0 :=
  ⟨fun hx ↦ h.ortho_of_mem_iSup hx, fun ⟨hxe, hxf₀, hxeb⟩ ↦ by
    simpa [hxe, hxf₀, hxeb] using h.sub_mem_iSup hg x⟩
theorem IsA3EigenspaceDecomp.eq_add_null_triple (h : IsA3EigenspaceDecomp g A H e f₀ eb α a)
    (hg : g.IsSymm) (x : V) :
    x = (x - g x eb • e - g x f₀ • f₀ - g x e • eb) + g x eb • e + g x f₀ • f₀ + g x e • eb ∧
      x - g x eb • e - g x f₀ • f₀ - g x e • eb ∈ ⨆ i, H i := ⟨by abel, h.sub_mem_iSup hg x⟩
theorem IsA3EigenspaceDecomp.pos_of_mem_iSup (h : IsA3EigenspaceDecomp g A H e f₀ eb α a)
    (hg : IsLorentzianBilin g) : ∀ u ∈ ⨆ i, H i, u ≠ 0 → 0 < g u u := by
  have hebe : g eb e = 1 := (hg.symm.eq eb e).trans h.2.2.2.2.2.2.2.2.1
  refine pos_of_lorentzian_compl (v₀ := e - eb) hg h.2.2.1
    (fun u hu _ hs ↦ by rcases hs with rfl | rfl | rfl; exacts [(h.ortho_of_mem_iSup hu).1,
      (h.ortho_of_mem_iSup hu).2.1, (h.ortho_of_mem_iSup hu).2.2])
    (Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))) ?_
  have hneg : g (e - eb) (e - eb) = -2 := by
    simp only [map_sub, LinearMap.sub_apply, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.1, hebe]; ring
  linarith
theorem IsA3EigenspaceDecomp.posDef_restrict_iSup (h : IsA3EigenspaceDecomp g A H e f₀ eb α a)
    (hg : IsLorentzianBilin g) : (g.toQuadraticMap.restrict (⨆ i, H i)).PosDef :=
  fun ⟨u, hu⟩ hne ↦ h.pos_of_mem_iSup hg u hu (fun h0 ↦ hne (Subtype.ext h0))
theorem IsA3EigenspaceDecomp.eq_zero_of_ortho_mem (h : IsA3EigenspaceDecomp g A H e f₀ eb α a)
    (hg : IsLorentzianBilin g) {i : ι} {u : V} (hu : u ∈ H i) (horth : ∀ v ∈ H i, g u v = 0) :
    u = 0 :=
  by_contra fun hne ↦ absurd (horth u hu) (h.pos_of_mem_iSup hg u (le_iSup H i hu) hne).ne'

end DecompProps

end EigenspaceDecomp

/-! ### 3. Bridges from Basis Normal Forms to Eigenspace Decompositions -/

section NormalFormBridges

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem isGSelfAdjoint_of_span {g : LinearMap.BilinForm ℝ V} {A : V →ₗ[ℝ] V}
    {T : Set V} (hT : Submodule.span ℝ T = ⊤) (hAT : ∀ x ∈ T, ∀ y ∈ T, g (A x) y = g x (A y)) :
    IsGSelfAdjoint g A := fun u v ↦
  Submodule.span_induction (fun x hx ↦ Submodule.span_induction (fun y hy ↦ hAT x hx y hy)
    (by simp) (fun _ _ _ _ h₁ h₂ ↦ by simp [map_add, h₁, h₂])
    (fun c _ _ h ↦ by simp [map_smul, smul_eq_mul, h]) (hT ▸ Submodule.mem_top : v ∈ _))
    (by simp) (fun _ _ _ _ h₁ h₂ ↦ by simp [map_add, LinearMap.add_apply, h₁, h₂])
    (fun c _ _ h ↦ by simp [map_smul, LinearMap.smul_apply, smul_eq_mul, h])
    (hT ▸ Submodule.mem_top : u ∈ _)

private theorem group_eigenvectors {κ : Type*} [Finite κ] {A : V →ₗ[ℝ] V}
    (v : κ → V) (α₀ : κ → ℝ) (hv : ∀ k, A (v k) = α₀ k • v k) :
    ∃ (S : Finset ℝ) (H : S → Submodule ℝ V),
      (⨆ c : S, H c) = Submodule.span ℝ (Set.range v) ∧ (∀ c : S, ∀ x ∈ H c, A x = c.val • x) ∧
      ∀ g : LinearMap.BilinForm ℝ V, ∀ z : V, (∀ k, g (v k) z = 0) →
        ∀ c : S, ∀ x ∈ H c, g x z = 0 := by
  classical
  let _ := Fintype.ofFinite κ
  let S : Finset ℝ := Finset.univ.image α₀
  let H : S → Submodule ℝ V := fun c ↦ Submodule.span ℝ {x : V | ∃ k : κ, α₀ k = c.val ∧ v k = x}
  refine ⟨S, H, ?_, fun c x hx ↦ ?_, fun g z hz c x hx ↦ ?_⟩
  · rw [← Submodule.span_iUnion]; congr 1; ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨fun ⟨_, k, _, hvk⟩ ↦ ⟨k, hvk⟩, fun ⟨k, hvk⟩ ↦
      ⟨⟨α₀ k, Finset.mem_image_of_mem α₀ (Finset.mem_univ k)⟩, k, rfl, hvk⟩⟩
  · exact Submodule.span_induction (fun _ ⟨k, hk, hvk⟩ ↦ by rw [← hvk, hv k, hk]) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by simp [map_add, smul_add, h₁, h₂])
      (fun r _ _ h ↦ by rw [map_smul, h, smul_comm]) hx
  · exact Submodule.span_induction (fun _ ⟨k, _, hvk⟩ ↦ hvk ▸ hz k) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by simp [map_add, LinearMap.add_apply, h₁, h₂])
      (fun r _ _ h ↦ by simp [map_smul, LinearMap.smul_apply, smul_eq_mul, h]) hx

private theorem isGSelfAdjoint_of_block {n : ℕ} {g : LinearMap.BilinForm ℝ V} (hgSymm : g.IsSymm)
    {A : V →ₗ[ℝ] V} {u : Fin n → V} {α₀ : Fin n → ℝ} {F : Set V}
    (hsp : Submodule.span ℝ (Set.range u ∪ F) = ⊤)
    (huu : ∀ i j, g (u i) (u j) = if i = j then 1 else 0) (huF : ∀ i, ∀ z ∈ F, g (u i) z = 0)
    (hAu : ∀ i, A (u i) = α₀ i • u i) (hAF_mem : ∀ z ∈ F, A z ∈ Submodule.span ℝ F)
    (hFF : ∀ x ∈ F, ∀ y ∈ F, g (A x) y = g x (A y)) : IsGSelfAdjoint g A := by
  have horth_span (i : Fin n) {w : V} (hw : w ∈ Submodule.span ℝ F) : g (u i) w = 0 :=
    LinearMap.mem_ker.mp (Submodule.span_le.mpr (fun z hz ↦ huF i z hz) hw)
  refine isGSelfAdjoint_of_span hsp ?_
  rintro x (⟨i, rfl⟩ | hxF) y (⟨j, rfl⟩ | hyF)
  · rw [hAu i, hAu j, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, huu i j]
    by_cases hij : i = j <;> simp [hij]
  · rw [hAu i, map_smul, LinearMap.smul_apply, smul_eq_mul, huF i y hyF, mul_zero,
      horth_span i (hAF_mem y hyF)]
  · rw [hAu j, map_smul, smul_eq_mul, hgSymm.eq x (u j), huF j x hxF, mul_zero,
      hgSymm.eq (A x) (u j), horth_span j (hAF_mem x hxF)]
  · exact hFF x hxF y hyF

theorem IsDiagNormalForm.exists_eigenspaceDecomp {g : LinearMap.BilinForm ℝ V} {A : V →ₗ[ℝ] V}
    (h : IsDiagNormalForm g A) :
    ∃ (S : Finset ℝ) (H : S → Submodule ℝ V), IsDiagEigenspaceDecomp g A H Subtype.val := by
  rcases h with ⟨B, α₀, hAB, hgB⟩; obtain ⟨S, H, hiSup, hAH, -⟩ := group_eigenvectors B α₀ hAB
  have hSA : IsGSelfAdjoint g A := by
    refine isGSelfAdjoint_of_span B.span_eq ?_; rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [hAB i, hAB j, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, hgB i j]
    by_cases hij : i = j <;> simp [hij]
  exact ⟨S, H, hSA, Subtype.val_injective, hiSup.trans B.span_eq, hAH⟩

omit [AddCommGroup V] [Module ℝ V] in
private theorem range_sum_elim_fin2 {n : ℕ} (u : Fin n → V) (e eb : V) :
    Set.range (Sum.elim u ![e, eb]) = Set.range u ∪ {e, eb} := by
  ext x; constructor
  · rintro ⟨i | j, rfl⟩; · exact Or.inl ⟨i, rfl⟩
    · fin_cases j <;> simp
  · rintro (⟨i, rfl⟩ | rfl | rfl); exacts [⟨Sum.inl i, rfl⟩, ⟨Sum.inr 0, rfl⟩, ⟨Sum.inr 1, rfl⟩]

theorem IsZZNormalForm.exists_eigenspaceDecomp {g : LinearMap.BilinForm ℝ V} {A : V →ₗ[ℝ] V}
    (h : IsZZNormalForm g A) (hgSymm : g.IsSymm) :
    ∃ (S : Finset ℝ) (H : S → Submodule ℝ V) (e eb : V) (a b : ℝ),
      IsZZEigenspaceDecomp g A H e eb Subtype.val a b := by
  rcases h with ⟨_, u, e, eb, α₀, a, b, hb, _, hsp, huu, hue, hee, heb, heeb, hAu, hAe, hAeb⟩
  obtain ⟨S, H, hiSup, hAH, horth⟩ := group_eigenvectors u α₀ hAu
  have hsp' : Submodule.span ℝ (Set.range u ∪ {e, eb}) = ⊤ := range_sum_elim_fin2 u e eb ▸ hsp
  have htop : (⨆ c : S, H c) ⊔ Submodule.span ℝ {e, eb} = ⊤ := by
    rw [hiSup, ← Submodule.span_union, hsp']
  have hebe : g eb e = 1 := (hgSymm.eq eb e).trans heeb
  have heF : e ∈ Submodule.span ℝ {e, eb} := Submodule.subset_span (by simp)
  have hebF : eb ∈ Submodule.span ℝ {e, eb} := Submodule.subset_span (by simp)
  have hSA : IsGSelfAdjoint g A := isGSelfAdjoint_of_block hgSymm hsp' huu
    (fun i _ hz ↦ by rcases hz with rfl | rfl; exacts [(hue i).1, (hue i).2]) hAu
    (fun _ hz ↦ by rcases hz with rfl | rfl
                   · rw [hAe]; exact Submodule.sub_mem _ (Submodule.smul_mem _ _ heF)
                       (Submodule.smul_mem _ _ hebF)
                   · rw [hAeb]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ heF)
                       (Submodule.smul_mem _ _ hebF))
    (fun x hx y hy ↦ by
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp only [hAe, hAeb, map_add, map_sub, map_smul, LinearMap.add_apply,
          LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hee, heb, heeb, hebe] <;> ring)
  exact ⟨S, H, e, eb, a, b, hSA, hb, Subtype.val_injective, htop,
    fun c x hx ↦ ⟨horth g e (fun k ↦ (hue k).1) c x hx, horth g eb (fun k ↦ (hue k).2) c x hx⟩,
    hee, heb, heeb, hAH, hAe, hAeb⟩

theorem IsA2NormalForm.exists_eigenspaceDecomp {g : LinearMap.BilinForm ℝ V} {A : V →ₗ[ℝ] V}
    (h : IsA2NormalForm g A) (hgSymm : g.IsSymm) :
    ∃ (S : Finset ℝ) (H : S → Submodule ℝ V) (e eb : V) (a ε : ℝ),
      IsA2SignedEigenspaceDecomp g A H e eb Subtype.val a ε := by
  rcases h with ⟨_, u, e, eb, α₀, a, ε, hε, _, hsp, huu, hue, hee, heb, heeb, hAu, hAe, hAeb⟩
  obtain ⟨S, H, hiSup, hAH, horth⟩ := group_eigenvectors u α₀ hAu
  have hsp' : Submodule.span ℝ (Set.range u ∪ {e, eb}) = ⊤ := range_sum_elim_fin2 u e eb ▸ hsp
  have htop : (⨆ c : S, H c) ⊔ Submodule.span ℝ {e, eb} = ⊤ := by
    rw [hiSup, ← Submodule.span_union, hsp']
  have hebe : g eb e = 1 := (hgSymm.eq eb e).trans heeb
  have heF : e ∈ Submodule.span ℝ {e, eb} := Submodule.subset_span (by simp)
  have hebF : eb ∈ Submodule.span ℝ {e, eb} := Submodule.subset_span (by simp)
  have hSA : IsGSelfAdjoint g A := isGSelfAdjoint_of_block hgSymm hsp' huu
    (fun i _ hz ↦ by rcases hz with rfl | rfl; exacts [(hue i).1, (hue i).2]) hAu
    (fun _ hz ↦ by rcases hz with rfl | rfl
                   · rw [hAe]; exact Submodule.smul_mem _ _ heF
                   · rw [hAeb]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ heF)
                       (Submodule.smul_mem _ _ hebF))
    (fun x hx y hy ↦ by
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp only [hAe, hAeb, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, hee, heb, heeb, hebe] <;> ring)
  exact ⟨S, H, e, eb, a, ε, hSA, hε, Subtype.val_injective, htop,
    fun c x hx ↦ ⟨horth g e (fun k ↦ (hue k).1) c x hx, horth g eb (fun k ↦ (hue k).2) c x hx⟩,
    hee, heb, heeb, hAH, hAe, hAeb⟩

theorem IsA3NormalForm.exists_eigenspaceDecomp {g : LinearMap.BilinForm ℝ V} {A : V →ₗ[ℝ] V}
    (h : IsA3NormalForm g A) (hgSymm : g.IsSymm) :
    ∃ (S : Finset ℝ) (H : S → Submodule ℝ V) (e f₀ eb : V) (a : ℝ),
      IsA3EigenspaceDecomp g A H e f₀ eb Subtype.val a := by
  rcases h with ⟨_, u, e, f₀, eb, α₀, a, _, hsp, huu, hue, hee, heb, hef₀, hebf₀, heeb, hf₀f₀,
    hAu, hAe, hAf₀, hAeb⟩
  obtain ⟨S, H, hiSup, hAH, horth⟩ := group_eigenvectors u α₀ hAu
  have hrng : Set.range (Sum.elim u ![e, f₀, eb]) = Set.range u ∪ {e, f₀, eb} := by
    ext x; constructor
    · rintro ⟨i | j, rfl⟩; · exact Or.inl ⟨i, rfl⟩
      · fin_cases j <;> simp
    · rintro (⟨i, rfl⟩ | rfl | rfl | rfl)
      exacts [⟨Sum.inl i, rfl⟩, ⟨Sum.inr 0, rfl⟩, ⟨Sum.inr 1, rfl⟩, ⟨Sum.inr 2, rfl⟩]
  have hsp' : Submodule.span ℝ (Set.range u ∪ {e, f₀, eb}) = ⊤ := hrng ▸ hsp
  have htop : (⨆ c : S, H c) ⊔ Submodule.span ℝ {e, f₀, eb} = ⊤ := by
    rw [hiSup, ← Submodule.span_union, hsp']
  have hebe : g eb e = 1 := (hgSymm.eq eb e).trans heeb
  have hf₀e : g f₀ e = 0 := (hgSymm.eq f₀ e).trans hef₀
  have hf₀eb : g f₀ eb = 0 := (hgSymm.eq f₀ eb).trans hebf₀
  have heF : e ∈ Submodule.span ℝ {e, f₀, eb} := Submodule.subset_span (by simp)
  have hf₀F : f₀ ∈ Submodule.span ℝ {e, f₀, eb} := Submodule.subset_span (by simp)
  have hebF : eb ∈ Submodule.span ℝ {e, f₀, eb} := Submodule.subset_span (by simp)
  have hSA : IsGSelfAdjoint g A := isGSelfAdjoint_of_block hgSymm hsp' huu
    (fun i _ hz ↦ by rcases hz with rfl | rfl | rfl; exacts [(hue i).1, (hue i).2.1, (hue i).2.2])
    hAu (fun _ hz ↦ by
      rcases hz with rfl | rfl | rfl
      · rw [hAe]; exact Submodule.smul_mem _ _ heF
      · rw [hAf₀]; exact Submodule.add_mem _ heF (Submodule.smul_mem _ _ hf₀F)
      · rw [hAeb]; exact Submodule.add_mem _ hf₀F (Submodule.smul_mem _ _ hebF))
    (fun x hx y hy ↦ by
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        simp only [hAe, hAf₀, hAeb, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, hee, heb, hef₀, hebf₀, heeb, hf₀f₀, hebe, hf₀e, hf₀eb] <;> ring)
  exact ⟨S, H, e, f₀, eb, a, hSA, Subtype.val_injective, htop,
    fun c x hx ↦ ⟨horth g e (fun k ↦ (hue k).1) c x hx,
      horth g f₀ (fun k ↦ (hue k).2.1) c x hx, horth g eb (fun k ↦ (hue k).2.2) c x hx⟩,
    hee, heb, hef₀, hebf₀, heeb, hf₀f₀, hAH, hAe, hAf₀, hAeb⟩

end NormalFormBridges

end Papers.arxiv_2402_16381
