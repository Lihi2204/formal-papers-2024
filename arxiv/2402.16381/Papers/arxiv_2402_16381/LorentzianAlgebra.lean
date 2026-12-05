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


public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.LinearAlgebra.QuadraticForm.Signature
public import PaperLib.Geometry.MetricLieGroup.BottConnection
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Algebraic Lorentzian Lie Algebras, Curvature, and Codazzi Operators

Algebraic infrastructure for finite-dimensional real Lie algebras equipped with a
Lorentzian bilinear form: metric adjoints, Levi-Civita product, curvature and Ricci
operators, Codazzi operators, harmonic curvature, Ricci parallelism, the Ricci trace
formula, and Euclidean skew-adjoint Lie algebra lemmas.
-/

@[expose] public section

open scoped RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2402_16381


section BilinearForms

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A bilinear form `g` on a finite-dimensional real vector space `V` is **Lorentzian** if it is
symmetric, nondegenerate, and has negative inertia index `1`. -/
def IsLorentzianBilin (g : LinearMap.BilinForm ℝ V) : Prop :=
  g.IsSymm ∧ g.Nondegenerate ∧ sigNeg g.toQuadraticMap = 1
theorem isLorentzianBilin_def (g : LinearMap.BilinForm ℝ V) :
    IsLorentzianBilin g ↔ g.IsSymm ∧ g.Nondegenerate ∧ sigNeg g.toQuadraticMap = 1 := Iff.rfl
@[simp, grind =] theorem isLorentzianBilin_iff (g : LinearMap.BilinForm ℝ V) :
    IsLorentzianBilin g ↔ g.IsSymm ∧ g.Nondegenerate ∧ sigNeg g.toQuadraticMap = 1 := Iff.rfl

namespace IsLorentzianBilin
theorem symm {g : LinearMap.BilinForm ℝ V} (hg : IsLorentzianBilin g) : g.IsSymm := hg.1
theorem nondegenerate {g : LinearMap.BilinForm ℝ V} (hg : IsLorentzianBilin g) : g.Nondegenerate :=
  hg.2.1
theorem sigNeg_eq {g : LinearMap.BilinForm ℝ V} (hg : IsLorentzianBilin g) :
    sigNeg g.toQuadraticMap = 1 := hg.2.2
section
variable {g : LinearMap.BilinForm ℝ V}
theorem sigPos_add_one (hg : IsLorentzianBilin g) :
    sigPos g.toQuadraticMap + 1 = Module.finrank ℝ V := by
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate g.toQuadraticMap
    (hg.nondegenerate.toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp hg.symm))
  rwa [hg.sigNeg_eq] at hsum
theorem sigPos_eq (hg : IsLorentzianBilin g) :
    sigPos g.toQuadraticMap = Module.finrank ℝ V - 1 := by
  have h := hg.sigPos_add_one; omega
theorem finrank_pos (hg : IsLorentzianBilin g) : 0 < Module.finrank ℝ V := by
  have h := hg.sigPos_add_one; omega
theorem congr (hg : IsLorentzianBilin g) {W : Type*} [AddCommGroup W] [Module ℝ W]
    (e : V ≃ₗ[ℝ] W) : IsLorentzianBilin (g.congr e) :=
  ⟨⟨fun u v ↦ by simp only [LinearMap.BilinForm.congr_apply, hg.symm.eq]⟩,
    hg.nondegenerate.congr e,
    (QuadraticMap.Equivalent.sigNeg_eq
      ⟨⟨e.symm, fun x ↦ by simp [LinearMap.BilinForm.congr_apply]⟩⟩).trans hg.sigNeg_eq⟩
end
end IsLorentzianBilin

theorem isLorentzianBilin_congr_iff {W : Type*} [AddCommGroup W] [Module ℝ W]
    (g : LinearMap.BilinForm ℝ V) (e : V ≃ₗ[ℝ] W) :
    IsLorentzianBilin (g.congr e) ↔ IsLorentzianBilin g :=
  ⟨fun h ↦ by
    have h' := h.congr e.symm; rw [show (g.congr e).congr e.symm = g by ext u v; simp] at h'
    exact h', fun h ↦ h.congr e⟩
theorem isLorentzianBilin_iff_of_isometry {W : Type*} [AddCommGroup W] [Module ℝ W]
    {g : LinearMap.BilinForm ℝ V} {g' : LinearMap.BilinForm ℝ W}
    (e : V ≃ₗ[ℝ] W) (he : ∀ u v : V, g' (e u) (e v) = g u v) :
    IsLorentzianBilin g' ↔ IsLorentzianBilin g := by
  rw [show g' = g.congr e by ext u v; simp [← he (e.symm u) (e.symm v)]]
  exact isLorentzianBilin_congr_iff g e
theorem isLorentzianBilin_of_isCompl [FiniteDimensional ℝ V]
    (g : LinearMap.BilinForm ℝ V) (hsymm : g.IsSymm) (hnd : g.Nondegenerate)
    {A B : Submodule ℝ V} (hAB : IsCompl A B) (hA_dim : Module.finrank ℝ A = 1)
    (hA_neg : ∀ x ∈ A, x ≠ 0 → g x x < 0) (hB_nonneg : ∀ x ∈ B, 0 ≤ g x x) :
    IsLorentzianBilin g :=
  ⟨hsymm, hnd, (QuadraticForm.sigNeg_eq_finrank_of_isCompl_of_negDef g.toQuadraticMap hAB
    (fun ⟨x, hx⟩ hx0 ↦ by
      rw [QuadraticMap.restrict_apply, neg_apply, LinearMap.BilinMap.toQuadraticMap_apply, neg_pos]
      exact hA_neg x hx (by simpa only [ne_eq, Submodule.mk_eq_zero] using hx0))
    (fun x hx ↦ hB_nonneg x hx)).trans hA_dim⟩
theorem isLorentzianBilin_of_hyperbolic_split [FiniteDimensional ℝ V]
    (g : LinearMap.BilinForm ℝ V) (hsymm : g.IsSymm) (e eb : V) (H : Submodule ℝ V)
    (hee : g e e = 0) (hbb : g eb eb = 0) (heb : g e eb = 1) (heH : ∀ u ∈ H, g e u = 0)
    (hbH : ∀ u ∈ H, g eb u = 0) (hHpos : ∀ u ∈ H, u ≠ 0 → 0 < g u u)
    (hspan : ∀ v : V, ∃ a b : ℝ, ∃ u ∈ H, v = a • e + b • eb + u) : IsLorentzianBilin g := by
  have hbe : g eb e = 1 := by rw [hsymm.eq, heb]
  have hHu_e : ∀ u ∈ H, g u e = 0 := fun u hu ↦ by rw [hsymm.eq, heH u hu]
  have hHu_b : ∀ u ∈ H, g u eb = 0 := fun u hu ↦ by rw [hsymm.eq, hbH u hu]
  have hnd : g.Nondegenerate := LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun v hv ↦ by
    obtain ⟨a, b, u, hu, rfl⟩ := hspan v
    have hve := hv e; have hvb := hv eb; have hvu := hv u
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hee, heb, hbe, hbb, heH u hu, hbH u hu, hHu_e u hu, hHu_b u hu] at hve hvb hvu
    have hu0 : u = 0 := by_contra fun hne ↦ by have := hHpos u hu hne; linarith
    simp [show a = 0 by linarith, show b = 0 by linarith, hu0]
  have hAB : IsCompl (Submodule.span ℝ {e - eb}) (Submodule.span ℝ {e + eb} ⊔ H) := by
    rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff, eq_top_iff]; refine ⟨?_, ?_⟩
    · rintro x hxA hxB; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxA
      obtain ⟨y, hy, u, hu, hxy⟩ := Submodule.mem_sup.mp hxB
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hy
      have h1 := congrArg (fun w ↦ g w e) hxy; have h2 := congrArg (fun w ↦ g w eb) hxy
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, hee, heb, hbe, hbb, hHu_e u hu, hHu_b u hu] at h1 h2
      simp [show c = 0 by linarith]
    · intro v _; obtain ⟨a, b, u, hu, rfl⟩ := hspan v
      rw [show a • e + b • eb + u =
        ((a - b) / 2) • (e - eb) + (((a + b) / 2) • (e + eb) + u) by module]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) hu)
  have hne : e - eb ≠ 0 := fun h0 ↦ by
    have := congrArg (fun w ↦ g w e) h0; simp [hee, hbe] at this
  refine isLorentzianBilin_of_isCompl g hsymm hnd hAB (finrank_span_singleton hne) ?_ ?_
  · rintro x hx hx0; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hg_eq : g (c • (e - eb)) (c • (e - eb)) = -2 * (c * c) := by
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hee, heb, hbe, hbb]; ring
    nlinarith [mul_self_pos.mpr (show c ≠ 0 from fun h ↦ hx0 (by simp [h]))]
  · rintro x hx; obtain ⟨y, hy, u, hu, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hg_eq : g (d • (e + eb) + u) (d • (e + eb) + u) = 2 * (d * d) + g u u := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hee, heb, hbe, hbb, heH u hu, hbH u hu, hHu_e u hu, hHu_b u hu]; ring
    have hu_nn : 0 ≤ g u u := by by_cases hu0 : u = 0 <;> [simp [hu0]; exact (hHpos u hu hu0).le]
    nlinarith [mul_self_nonneg d]
theorem isLorentzianBilin_minkowskiBilin3 :
    IsLorentzianBilin TauCeti.Manifold.minkowskiBilin3 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ {b 1}
  have hH : ∀ u ∈ H, u 0 = 0 ∧ u 2 = 0 := fun u hu ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu; simp [b]
  refine isLorentzianBilin_of_hyperbolic_split TauCeti.Manifold.minkowskiBilin3
    TauCeti.Manifold.minkowskiBilin3_isSymm ((1 / 2 : ℝ) • (b 0 + b 2)) (b 0 - b 2) H
    (by simp [b]) (by simp [b]) (by simp [b]; norm_num)
    (fun u hu ↦ by obtain ⟨h0, h2⟩ := hH u hu; simp [b, h0, h2])
    (fun u hu ↦ by obtain ⟨h0, h2⟩ := hH u hu; simp [b, h0, h2])
    (fun u hu hne ↦ by
      obtain ⟨h0, h2⟩ := hH u hu
      have hu1 : u 1 ≠ 0 := fun h ↦ hne (by ext i; fin_cases i <;> simp [h0, h, h2])
      simpa [h0, h2] using mul_self_pos.mpr hu1)
    (fun v ↦ ⟨v 0 + v 2, (v 0 - v 2) / 2, v 1 • b 1,
      Submodule.smul_mem H (v 1) (Submodule.subset_span (Set.mem_singleton (b 1))),
      by ext i; fin_cases i <;> simp [b] <;> ring⟩)

section AdjointPreds
variable (g : LinearMap.BilinForm ℝ V)

/-- An endomorphism `A : V →ₗ[ℝ] V` is **`g`-self-adjoint** if `g (A u) v = g u (A v)`. -/
def IsGSelfAdjoint (A : V →ₗ[ℝ] V) : Prop := ∀ u v : V, g (A u) v = g u (A v)
theorem isGSelfAdjoint_def (A : V →ₗ[ℝ] V) :
    IsGSelfAdjoint g A ↔ ∀ u v : V, g (A u) v = g u (A v) := Iff.rfl
@[simp, grind =] theorem isGSelfAdjoint_iff (A : V →ₗ[ℝ] V) :
    IsGSelfAdjoint g A ↔ ∀ u v : V, g (A u) v = g u (A v) := Iff.rfl
theorem isGSelfAdjoint_zero : IsGSelfAdjoint g (0 : V →ₗ[ℝ] V) := fun u v ↦ by simp
theorem isGSelfAdjoint_id : IsGSelfAdjoint g (LinearMap.id : V →ₗ[ℝ] V) := fun _ _ ↦ rfl
theorem IsGSelfAdjoint.add {g : LinearMap.BilinForm ℝ V} {A B : V →ₗ[ℝ] V}
    (hA : IsGSelfAdjoint g A) (hB : IsGSelfAdjoint g B) : IsGSelfAdjoint g (A + B) :=
  fun u v ↦ by simp only [LinearMap.add_apply, map_add, hA u v, hB u v]
theorem IsGSelfAdjoint.smul {g : LinearMap.BilinForm ℝ V} (c : ℝ) {A : V →ₗ[ℝ] V}
    (hA : IsGSelfAdjoint g A) : IsGSelfAdjoint g (c • A) :=
  fun u v ↦ by simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, hA u v]
theorem IsGSelfAdjoint.neg {g : LinearMap.BilinForm ℝ V} {A : V →ₗ[ℝ] V}
    (hA : IsGSelfAdjoint g A) : IsGSelfAdjoint g (-A) :=
  fun u v ↦ by simp only [LinearMap.neg_apply, map_neg, hA u v]
theorem IsGSelfAdjoint.sub {g : LinearMap.BilinForm ℝ V} {A B : V →ₗ[ℝ] V}
    (hA : IsGSelfAdjoint g A) (hB : IsGSelfAdjoint g B) : IsGSelfAdjoint g (A - B) :=
  fun u v ↦ by simp only [LinearMap.sub_apply, map_sub, hA u v, hB u v]

/-- An endomorphism `A : V →ₗ[ℝ] V` is **`g`-skew-adjoint** if `g (A u) v = -g u (A v)`. -/
def IsGSkewAdjoint (A : V →ₗ[ℝ] V) : Prop := ∀ u v : V, g (A u) v = -g u (A v)
theorem isGSkewAdjoint_def (A : V →ₗ[ℝ] V) :
    IsGSkewAdjoint g A ↔ ∀ u v : V, g (A u) v = -g u (A v) := Iff.rfl
@[simp, grind =] theorem isGSkewAdjoint_iff (A : V →ₗ[ℝ] V) :
    IsGSkewAdjoint g A ↔ ∀ u v : V, g (A u) v = -g u (A v) := Iff.rfl
theorem isGSkewAdjoint_zero : IsGSkewAdjoint g (0 : V →ₗ[ℝ] V) := fun u v ↦ by simp
theorem IsGSkewAdjoint.add {g : LinearMap.BilinForm ℝ V} {A B : V →ₗ[ℝ] V}
    (hA : IsGSkewAdjoint g A) (hB : IsGSkewAdjoint g B) : IsGSkewAdjoint g (A + B) :=
  fun u v ↦ by simp only [LinearMap.add_apply, map_add, hA u v, hB u v]; ring
theorem IsGSkewAdjoint.smul {g : LinearMap.BilinForm ℝ V} (c : ℝ) {A : V →ₗ[ℝ] V}
    (hA : IsGSkewAdjoint g A) : IsGSkewAdjoint g (c • A) :=
  fun u v ↦ by simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, hA u v]; ring
theorem IsGSkewAdjoint.neg {g : LinearMap.BilinForm ℝ V} {A : V →ₗ[ℝ] V}
    (hA : IsGSkewAdjoint g A) : IsGSkewAdjoint g (-A) :=
  fun u v ↦ by simp only [LinearMap.neg_apply, map_neg, hA u v]
theorem IsGSkewAdjoint.sub {g : LinearMap.BilinForm ℝ V} {A B : V →ₗ[ℝ] V}
    (hA : IsGSkewAdjoint g A) (hB : IsGSkewAdjoint g B) : IsGSkewAdjoint g (A - B) :=
  fun u v ↦ by simp only [LinearMap.sub_apply, map_sub, hA u v, hB u v]; ring
theorem IsGSkewAdjoint.comm {g : LinearMap.BilinForm ℝ V} {A B : V →ₗ[ℝ] V}
    (hA : IsGSkewAdjoint g A) (hB : IsGSkewAdjoint g B) :
    IsGSkewAdjoint g (A.comp B - B.comp A) := fun u v ↦ by
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
  rw [hA (B u) v, hB u (A v), hB (A u) v, hA u (B v)]; ring
theorem IsGSkewAdjoint.comp_self {g : LinearMap.BilinForm ℝ V} {A : V →ₗ[ℝ] V}
    (hA : IsGSkewAdjoint g A) : IsGSelfAdjoint g (A.comp A) :=
  fun u v ↦ by simp only [LinearMap.comp_apply, hA (A u) v, hA u (A v), neg_neg]

end AdjointPreds

section AdjointOp

variable [FiniteDimensional ℝ V] (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)

/-- The **metric adjoint** `A^*` of `A : V →ₗ[ℝ] V` with respect to nondegenerate `g`. -/
def gAdjoint (A : V →ₗ[ℝ] V) : V →ₗ[ℝ] V := g.metricOp hnd (g.compRight A)
theorem gAdjoint_def (A : V →ₗ[ℝ] V) : gAdjoint g hnd A = g.metricOp hnd (g.compRight A) := rfl
@[simp, grind =] theorem apply_gAdjoint (A : V →ₗ[ℝ] V) (u v : V) :
    g (gAdjoint g hnd A u) v = g u (A v) := by rw [gAdjoint_def, g.apply_metricOp_apply hnd]; rfl
theorem apply_apply_gAdjoint {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) (A : V →ₗ[ℝ] V) (u v : V) :
    g u (gAdjoint g hnd A v) = g (A u) v := by rw [hg.eq u, apply_gAdjoint, hg.eq v]
theorem eq_gAdjoint_iff {g : LinearMap.BilinForm ℝ V} (hnd : g.Nondegenerate)
    (A B : V →ₗ[ℝ] V) : B = gAdjoint g hnd A ↔ ∀ u v : V, g (B u) v = g u (A v) := by
  refine ⟨fun h u v ↦ h ▸ apply_gAdjoint g hnd A u v, fun h ↦ ?_⟩
  ext u; refine sub_eq_zero.mp (hnd.1 (B u - gAdjoint g hnd A u) fun v ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, h u v, apply_gAdjoint, sub_self]
private theorem gAdjoint_eq_of {A B : V →ₗ[ℝ] V} (h : ∀ u v : V, g (B u) v = g u (A v)) :
    gAdjoint g hnd A = B := ((eq_gAdjoint_iff hnd A B).2 h).symm
@[simp] theorem gAdjoint_zero : gAdjoint g hnd (0 : V →ₗ[ℝ] V) = 0 :=
  gAdjoint_eq_of g hnd fun u v ↦ by simp
@[simp] theorem gAdjoint_id : gAdjoint g hnd (LinearMap.id : V →ₗ[ℝ] V) = LinearMap.id :=
  gAdjoint_eq_of g hnd fun _ _ ↦ rfl
@[simp] theorem gAdjoint_add (A B : V →ₗ[ℝ] V) :
    gAdjoint g hnd (A + B) = gAdjoint g hnd A + gAdjoint g hnd B :=
  gAdjoint_eq_of g hnd fun u v ↦ by simp only [LinearMap.add_apply, map_add, apply_gAdjoint]
@[simp] theorem gAdjoint_smul (c : ℝ) (A : V →ₗ[ℝ] V) :
    gAdjoint g hnd (c • A) = c • gAdjoint g hnd A :=
  gAdjoint_eq_of g hnd fun u v ↦ by
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, apply_gAdjoint]
@[simp] theorem gAdjoint_neg (A : V →ₗ[ℝ] V) : gAdjoint g hnd (-A) = -gAdjoint g hnd A :=
  gAdjoint_eq_of g hnd fun u v ↦ by simp only [LinearMap.neg_apply, map_neg, apply_gAdjoint]
@[simp] theorem gAdjoint_sub (A B : V →ₗ[ℝ] V) :
    gAdjoint g hnd (A - B) = gAdjoint g hnd A - gAdjoint g hnd B :=
  gAdjoint_eq_of g hnd fun u v ↦ by simp only [LinearMap.sub_apply, map_sub, apply_gAdjoint]
theorem gAdjoint_comp (A B : V →ₗ[ℝ] V) :
    gAdjoint g hnd (A.comp B) = (gAdjoint g hnd B).comp (gAdjoint g hnd A) :=
  gAdjoint_eq_of g hnd fun u v ↦ by simp only [LinearMap.comp_apply, apply_gAdjoint]
@[simp] theorem gAdjoint_gAdjoint {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) (A : V →ₗ[ℝ] V) : gAdjoint g hnd (gAdjoint g hnd A) = A :=
  gAdjoint_eq_of g hnd fun u v ↦ (apply_apply_gAdjoint hg hnd A u v).symm
@[simp] theorem trace_gAdjoint {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) (A : V →ₗ[ℝ] V) :
    LinearMap.trace ℝ V (gAdjoint g hnd A) = LinearMap.trace ℝ V A := by
  rw [gAdjoint_def, ← LinearMap.BilinForm.metricTrace_def,
    LinearMap.BilinForm.metricTrace_compRight hg hnd A]
theorem isGSelfAdjoint_iff_gAdjoint_eq {g : LinearMap.BilinForm ℝ V} (_hg : g.IsSymm)
    (hnd : g.Nondegenerate) (A : V →ₗ[ℝ] V) : IsGSelfAdjoint g A ↔ gAdjoint g hnd A = A := by
  rw [eq_comm, eq_gAdjoint_iff hnd A A, isGSelfAdjoint_iff]
theorem isGSkewAdjoint_iff_gAdjoint_eq_neg {g : LinearMap.BilinForm ℝ V} (_hg : g.IsSymm)
    (hnd : g.Nondegenerate) (A : V →ₗ[ℝ] V) : IsGSkewAdjoint g A ↔ gAdjoint g hnd A = -A := by
  rw [eq_comm, eq_gAdjoint_iff hnd A (-A), isGSkewAdjoint_iff]
  simp only [LinearMap.neg_apply, map_neg]
  exact forall₂_congr fun u v ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
theorem trace_eq_zero_of_isGSkewAdjoint {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) {A : V →ₗ[ℝ] V} (hA : IsGSkewAdjoint g A) :
    LinearMap.trace ℝ V A = 0 := by
  have htr := congrArg (LinearMap.trace ℝ V) ((isGSkewAdjoint_iff_gAdjoint_eq_neg hg hnd A).1 hA)
  rw [trace_gAdjoint hg hnd A, map_neg] at htr; linarith

end AdjointOp

end BilinearForms

/-! ### 2. Algebraic Levi-Civita Connection, Curvature, Ricci Tensor, and Codazzi Tensors -/

section LieAlgebraCurvature

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  (g : LinearMap.BilinForm ℝ L) (hnd : g.Nondegenerate)

/-- The algebraic Levi-Civita product on `(L, g)` defined via Koszul's formula. -/
def leviCivita : L →ₗ[ℝ] L →ₗ[ℝ] L := LieAlgebra.pseudoLeviCivita g hnd
theorem leviCivita_def : leviCivita g hnd = LieAlgebra.pseudoLeviCivita g hnd := rfl
@[simp, grind =] theorem apply_leviCivita (u v w : L) :
    g (leviCivita g hnd u v) w = (1 / 2 : ℝ) * (g ⁅u, v⁆ w - g ⁅v, w⁆ u + g ⁅w, u⁆ v) :=
  LieAlgebra.apply_pseudoLeviCivita g hnd u v w
theorem two_mul_apply_leviCivita (u v w : L) :
    2 * g (leviCivita g hnd u v) w = g ⁅u, v⁆ w - g ⁅v, w⁆ u + g ⁅w, u⁆ v :=
  LieAlgebra.two_mul_apply_pseudoLeviCivita g hnd u v w
theorem eq_leviCivita_iff (u v w : L) :
    w = leviCivita g hnd u v ↔ ∀ z : L, 2 * g w z = g ⁅u, v⁆ z - g ⁅v, z⁆ u + g ⁅z, u⁆ v :=
  LieAlgebra.eq_pseudoLeviCivita_iff g hnd u v w
theorem leviCivita_sub_swap (u v : L) : leviCivita g hnd u v - leviCivita g hnd v u = ⁅u, v⁆ :=
  LieAlgebra.pseudoLeviCivita_sub_swap g hnd u v
theorem apply_leviCivita_add {g : LinearMap.BilinForm ℝ L} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) (u v w : L) :
    g (leviCivita g hnd u v) w + g v (leviCivita g hnd u w) = 0 :=
  LieAlgebra.apply_pseudoLeviCivita_add hg hnd u v w
theorem isGSkewAdjoint_leviCivita {g : LinearMap.BilinForm ℝ L} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) (u : L) : IsGSkewAdjoint g (leviCivita g hnd u) :=
  fun v w ↦ eq_neg_of_add_eq_zero_left (apply_leviCivita_add hg hnd u v w)

/-- The algebraic curvature operator `K(u, v) = L_⁅u, v⁆ - [L_u, L_v]` on `(L, g)`. -/
def curvOp : L →ₗ[ℝ] L →ₗ[ℝ] L →ₗ[ℝ] L := LinearMap.mk₂ ℝ (fun u v ↦ leviCivita g hnd ⁅u, v⁆ -
      ((leviCivita g hnd u).comp (leviCivita g hnd v) -
        (leviCivita g hnd v).comp (leviCivita g hnd u)))
    (fun _ _ _ ↦ by ext w; simp only [add_lie, map_add, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.comp_apply]; abel)
    (fun _ _ _ ↦ by ext w; simp only [smul_lie, map_smul, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.comp_apply, smul_sub])
    (fun _ _ _ ↦ by ext w; simp only [lie_add, map_add, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.comp_apply]; abel)
    (fun _ _ _ ↦ by ext w; simp only [lie_smul, map_smul, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.comp_apply, smul_sub])
theorem curvOp_def (u v : L) : curvOp g hnd u v = leviCivita g hnd ⁅u, v⁆ -
    ((leviCivita g hnd u).comp (leviCivita g hnd v) -
      (leviCivita g hnd v).comp (leviCivita g hnd u)) := rfl
@[simp, grind =] theorem curvOp_apply (u v w : L) :
    curvOp g hnd u v w = leviCivita g hnd ⁅u, v⁆ w -
      (leviCivita g hnd u (leviCivita g hnd v w) - leviCivita g hnd v (leviCivita g hnd u w)) :=
        rfl
theorem curvOp_skew (u v : L) : curvOp g hnd u v = -curvOp g hnd v u := by
  ext w; simp only [curvOp_apply, LinearMap.neg_apply, ← lie_skew u v, map_neg]; abel
@[simp] theorem curvOp_self (u : L) : curvOp g hnd u u = 0 := by
  ext w; simp only [curvOp_apply, lie_self, map_zero, sub_self, LinearMap.zero_apply]
theorem curvOp_bianchi (u v w : L) :
    curvOp g hnd u v w + curvOp g hnd v w u + curvOp g hnd w u v = 0 := by
  have htor := leviCivita_sub_swap g hnd
  have hsub (a b c : L) : leviCivita g hnd a (leviCivita g hnd c b) -
      leviCivita g hnd a (leviCivita g hnd b c) = -leviCivita g hnd a ⁅b, c⁆ := by
    rw [← map_sub, htor c b, (lie_skew c b).symm, map_neg]
  simp only [curvOp_apply]
  have hre : (leviCivita g hnd ⁅u, v⁆ w - (leviCivita g hnd u (leviCivita g hnd v w) -
        leviCivita g hnd v (leviCivita g hnd u w))) +
      (leviCivita g hnd ⁅v, w⁆ u - (leviCivita g hnd v (leviCivita g hnd w u) -
        leviCivita g hnd w (leviCivita g hnd v u))) +
      (leviCivita g hnd ⁅w, u⁆ v - (leviCivita g hnd w (leviCivita g hnd u v) -
        leviCivita g hnd u (leviCivita g hnd w v))) =
      (leviCivita g hnd ⁅u, v⁆ w - leviCivita g hnd w ⁅u, v⁆) +
        (leviCivita g hnd ⁅v, w⁆ u - leviCivita g hnd u ⁅v, w⁆) +
        (leviCivita g hnd ⁅w, u⁆ v - leviCivita g hnd v ⁅w, u⁆) := by
    simp only [sub_eq_add_neg, ← hsub u v w, ← hsub v w u, ← hsub w u v]; abel
  rw [hre, htor, htor, htor, (lie_skew ⁅u, v⁆ w).symm, (lie_skew ⁅v, w⁆ u).symm,
    (lie_skew ⁅w, u⁆ v).symm, ← neg_add, ← neg_add, lie_jacobi, neg_zero]
theorem isGSkewAdjoint_curvOp {g : LinearMap.BilinForm ℝ L} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) (u v : L) : IsGSkewAdjoint g (curvOp g hnd u v) := by
  intro w z; have hsk := isGSkewAdjoint_leviCivita hg hnd
  simp only [curvOp_apply, map_sub, LinearMap.sub_apply]
  rw [hsk ⁅u, v⁆ w z, hsk u (leviCivita g hnd v w) z, hsk v w (leviCivita g hnd u z),
    hsk v (leviCivita g hnd u w) z, hsk u w (leviCivita g hnd v z)]; ring
theorem apply_curvOp_swap_pairs {g : LinearMap.BilinForm ℝ L} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) (u v w z : L) :
    g (curvOp g hnd u v w) z = g (curvOp g hnd w z u) v := by
  have hb (a b c d : L) :
      g (curvOp g hnd a b c) d + g (curvOp g hnd b c a) d + g (curvOp g hnd c a b) d = 0 := by
    simpa only [map_add, map_zero, LinearMap.add_apply, LinearMap.zero_apply] using
      congrArg (fun x ↦ g x d) (curvOp_bianchi g hnd a b c)
  have hsk1 : ∀ a b c d : L, g (curvOp g hnd a b c) d = -g (curvOp g hnd b a c) d :=
    fun a b c d ↦ by rw [curvOp_skew g hnd a b, LinearMap.neg_apply, map_neg, LinearMap.neg_apply]
  have hsk2 : ∀ a b c d : L, g (curvOp g hnd a b c) d = -g (curvOp g hnd a b d) c :=
    fun a b c d ↦ by rw [isGSkewAdjoint_curvOp hg hnd a b c d, hg.eq c (curvOp g hnd a b d)]
  have e1 := hb u v w z; have e2 := hb v w z u; have e3 := hb w z u v; have e4 := hb z u v w
  rw [hsk2 v w u z, hsk1 w u v z, hsk2 u w v z] at e1
  rw [hsk2 w z v u, hsk1 z v w u, hsk2 v z w u] at e2
  rw [hsk2 z u w v] at e3; rw [hsk2 u v z w] at e4; linarith

/-- The algebraic **Ricci bilinear form** `ric(u, v) = tr(w ↦ K(u, w) v)`. -/
def ricciBilin : LinearMap.BilinForm ℝ L where
  toFun u :=
    { toFun := fun v ↦ LinearMap.trace ℝ L ((curvOp g hnd u).flip v)
      map_add' := fun _ _ ↦ by simp only [map_add]
      map_smul' := fun _ _ ↦ by simp only [map_smul, smul_eq_mul, RingHom.id_apply] }
  map_add' x y := by
    ext v; have hfl : (curvOp g hnd x + curvOp g hnd y).flip =
      (curvOp g hnd x).flip + (curvOp g hnd y).flip := by ext w z; rfl
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, hfl, map_add]
  map_smul' c x := by
    ext v; have hfl : (c • curvOp g hnd x).flip = c • (curvOp g hnd x).flip := by ext w z; rfl
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, hfl, map_smul,
      smul_eq_mul, RingHom.id_apply]
theorem ricciBilin_def (u v : L) :
    ricciBilin g hnd u v = LinearMap.trace ℝ L ((curvOp g hnd u).flip v) := rfl
theorem ricciBilin_eq_trace_curvOp (u v : L) : ricciBilin g hnd u v = LinearMap.trace ℝ L
      { toFun := fun w ↦ curvOp g hnd u w v
        map_add' := fun _ _ ↦ by simp only [map_add, LinearMap.add_apply]
        map_smul' := fun _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply] } :=
  rfl
theorem ricciBilin_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ L) (u v : L) :
    ricciBilin g hnd u v = ∑ i, g (curvOp g hnd u (g.dualBasis hnd b i) v) (b i) := by
  rw [ricciBilin_def, ← LinearMap.BilinForm.metricTrace_compLeft g hnd ((curvOp g hnd u).flip v),
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis g hnd _ b]; rfl
theorem ricciBilin_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ L) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0) (u v : L) :
    ricciBilin g hnd u v = ∑ i, ε i * g (curvOp g hnd u (b i) v) (b i) := by
  rw [ricciBilin_def, ← LinearMap.BilinForm.metricTrace_compLeft g hnd ((curvOp g hnd u).flip v),
    LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal g hnd _ b ε hε hb]; rfl
theorem ricciBilin_comm {g : LinearMap.BilinForm ℝ L} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) (u v : L) : ricciBilin g hnd u v = ricciBilin g hnd v u := by
  let b := Module.finBasis ℝ L; let d := g.dualBasis hnd b
  let B : LinearMap.BilinForm ℝ L := LinearMap.mk₂ ℝ (fun x y ↦ g (curvOp g hnd v x u) y)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
    (fun _ _ _ ↦ by simp only [map_add]) (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul])
  have h1 : ricciBilin g hnd u v = ∑ i, B (b i) (d i) := by
    rw [ricciBilin_eq_sum_dualBasis g hnd b u v]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change g (curvOp g hnd u (d i) v) (b i) = g (curvOp g hnd v (b i) u) (d i)
    rw [isGSkewAdjoint_curvOp hg hnd u (d i) v (b i), hg.eq v (curvOp g hnd u (d i) (b i)),
      apply_curvOp_swap_pairs hg hnd u (d i) (b i) v, curvOp_skew g hnd (b i) v,
      LinearMap.neg_apply, map_neg, LinearMap.neg_apply, neg_neg]
  rw [h1, ricciBilin_eq_sum_dualBasis g hnd b v u]
  have hcomm : ∑ i, B (b i) (d i) = ∑ i, B (d i) (b i) := by
    rw [← LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm hg hnd B b,
      ← LinearMap.BilinForm.metricTrace_eq_sum_dualBasis g hnd B b]
  exact hcomm
theorem ricciBilin_isSymm {g : LinearMap.BilinForm ℝ L} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) : (ricciBilin g hnd).IsSymm := ⟨ricciBilin_comm hg hnd⟩

/-- The algebraic **Ricci operator** `Ric : L →ₗ[ℝ] L` raising an index of `ricciBilin` via `g`. -/
def ricciOp : L →ₗ[ℝ] L := g.metricOp hnd (ricciBilin g hnd)
theorem ricciOp_def : ricciOp g hnd = g.metricOp hnd (ricciBilin g hnd) := rfl
@[simp, grind =] theorem apply_ricciOp (u v : L) : g (ricciOp g hnd u) v = ricciBilin g hnd u v :=
  g.apply_metricOp_apply hnd (ricciBilin g hnd) u v
theorem isGSelfAdjoint_ricciOp {g : LinearMap.BilinForm ℝ L} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) : IsGSelfAdjoint g (ricciOp g hnd) :=
  fun u v ↦ LinearMap.BilinForm.apply_metricOp_comm hg hnd (ricciBilin_isSymm hg hnd) u v
theorem apply_ricciOp_comm {g : LinearMap.BilinForm ℝ L} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) (u v : L) : g (ricciOp g hnd u) v = g u (ricciOp g hnd v) :=
  isGSelfAdjoint_ricciOp hg hnd u v

/-- An endomorphism `A : L →ₗ[ℝ] L` is a **Codazzi operator** on `(L, g)` if it is `g`-self-adjoint
and satisfies `g (L_u v) (A w) + g (L_u w) (A v) = g (L_v u) (A w) + g (L_v w) (A u)`. -/
def IsCodazziOp (A : L →ₗ[ℝ] L) : Prop := IsGSelfAdjoint g A ∧ ∀ u v w : L,
    g (leviCivita g hnd u v) (A w) + g (leviCivita g hnd u w) (A v) =
      g (leviCivita g hnd v u) (A w) + g (leviCivita g hnd v w) (A u)
theorem isCodazziOp_def (A : L →ₗ[ℝ] L) : IsCodazziOp g hnd A ↔ IsGSelfAdjoint g A ∧ ∀ u v w : L,
      g (leviCivita g hnd u v) (A w) + g (leviCivita g hnd u w) (A v) =
        g (leviCivita g hnd v u) (A w) + g (leviCivita g hnd v w) (A u) := Iff.rfl
@[simp, grind =] theorem isCodazziOp_iff_eq (A : L →ₗ[ℝ] L) :
    IsCodazziOp g hnd A ↔ IsGSelfAdjoint g A ∧ ∀ u v w : L,
      g (leviCivita g hnd u v) (A w) + g (leviCivita g hnd u w) (A v) =
        g (leviCivita g hnd v u) (A w) + g (leviCivita g hnd v w) (A u) := Iff.rfl
private theorem codazzi_eq_iff_bracket_eq {g : LinearMap.BilinForm ℝ L}
    (hnd : g.Nondegenerate) (A : L →ₗ[ℝ] L) (u v w : L) :
    (g (leviCivita g hnd u v) (A w) + g (leviCivita g hnd u w) (A v) =
        g (leviCivita g hnd v u) (A w) + g (leviCivita g hnd v w) (A u)) ↔
      2 * g ⁅u, v⁆ (A w) - g ⁅A u, v⁆ w - g ⁅u, A v⁆ w =
        g ⁅v, w⁆ (A u) - g ⁅A v, w⁆ u + g ⁅A u, w⁆ v - g ⁅u, w⁆ (A v) := by
  have htor : g (leviCivita g hnd u v) (A w) - g (leviCivita g hnd v u) (A w) =
      g ⁅u, v⁆ (A w) := by rw [← LinearMap.sub_apply, ← map_sub, leviCivita_sub_swap]
  have hk1 := two_mul_apply_leviCivita g hnd v w (A u)
  have hk2 := two_mul_apply_leviCivita g hnd u w (A v)
  rw [(lie_skew w (A u)).symm, map_neg, LinearMap.neg_apply] at hk1
  rw [(lie_skew w (A v)).symm, map_neg, LinearMap.neg_apply,
    (lie_skew (A v) u).symm, map_neg, LinearMap.neg_apply] at hk2
  constructor <;> intro h <;> linarith
theorem isCodazziOp_iff {g : LinearMap.BilinForm ℝ L}
    (hnd : g.Nondegenerate) (A : L →ₗ[ℝ] L) :
    IsCodazziOp g hnd A ↔ IsGSelfAdjoint g A ∧ ∀ u v w : L,
      2 * g ⁅u, v⁆ (A w) - g ⁅A u, v⁆ w - g ⁅u, A v⁆ w =
        g ⁅v, w⁆ (A u) - g ⁅A v, w⁆ u + g ⁅A u, w⁆ v - g ⁅u, w⁆ (A v) :=
  and_congr_right fun _ ↦ forall₃_congr fun u v w ↦ codazzi_eq_iff_bracket_eq hnd A u v w
theorem isCodazziOp_iff_of_isGSelfAdjoint {g : LinearMap.BilinForm ℝ L}
    (hnd : g.Nondegenerate) {A : L →ₗ[ℝ] L} (hA : IsGSelfAdjoint g A) :
    IsCodazziOp g hnd A ↔ ∀ u v w : L, 2 * g ⁅u, v⁆ (A w) - g ⁅A u, v⁆ w - g ⁅u, A v⁆ w =
        g ⁅v, w⁆ (A u) - g ⁅A v, w⁆ u + g ⁅A u, w⁆ v - g ⁅u, w⁆ (A v) := by
  rw [isCodazziOp_iff hnd A, and_iff_right hA]
theorem isCodazziOp_smul_id {g : LinearMap.BilinForm ℝ L} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) (c : ℝ) : IsCodazziOp g hnd (c • (LinearMap.id : L →ₗ[ℝ] L)) := by
  rw [isCodazziOp_iff_of_isGSelfAdjoint hnd ((isGSelfAdjoint_id g).smul c)]; intro u v w
  simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_lie, lie_smul, map_smul, smul_eq_mul,
    hg.eq ⁅u, v⁆ w, hg.eq ⁅v, w⁆ u, hg.eq ⁅u, w⁆ v]; ring

/-- A metric Lie algebra `(L, g)` has **harmonic curvature** if `ricciOp g hnd` is Codazzi. -/
def HasHarmonicCurvature : Prop := IsCodazziOp g hnd (ricciOp g hnd)
theorem hasHarmonicCurvature_def :
    HasHarmonicCurvature g hnd ↔ IsCodazziOp g hnd (ricciOp g hnd) := Iff.rfl
@[simp, grind =] theorem hasHarmonicCurvature_iff :
    HasHarmonicCurvature g hnd ↔ IsCodazziOp g hnd (ricciOp g hnd) := Iff.rfl
theorem hasHarmonicCurvature_iff_bracket {g : LinearMap.BilinForm ℝ L} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) :
    HasHarmonicCurvature g hnd ↔ ∀ u v w : L,
      2 * g ⁅u, v⁆ (ricciOp g hnd w) - g ⁅ricciOp g hnd u, v⁆ w - g ⁅u, ricciOp g hnd v⁆ w =
        g ⁅v, w⁆ (ricciOp g hnd u) - g ⁅ricciOp g hnd v, w⁆ u +
          g ⁅ricciOp g hnd u, w⁆ v - g ⁅u, w⁆ (ricciOp g hnd v) :=
  isCodazziOp_iff_of_isGSelfAdjoint hnd (isGSelfAdjoint_ricciOp hg hnd)

/-- A metric Lie algebra `(L, g)` is **Ricci-parallel** if `L_u (Ric v) = Ric (L_u v)`. -/
def IsRicciParallel : Prop :=
  ∀ u v : L, leviCivita g hnd u (ricciOp g hnd v) = ricciOp g hnd (leviCivita g hnd u v)
theorem isRicciParallel_def : IsRicciParallel g hnd ↔
      ∀ u v : L, leviCivita g hnd u (ricciOp g hnd v) = ricciOp g hnd (leviCivita g hnd u v) :=
  Iff.rfl
@[simp, grind =] theorem isRicciParallel_iff : IsRicciParallel g hnd ↔
      ∀ u v : L, leviCivita g hnd u (ricciOp g hnd v) = ricciOp g hnd (leviCivita g hnd u v) :=
  Iff.rfl
theorem IsRicciParallel.hasHarmonicCurvature {g : LinearMap.BilinForm ℝ L} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) (hp : IsRicciParallel g hnd) : HasHarmonicCurvature g hnd := by
  refine ⟨isGSelfAdjoint_ricciOp hg hnd, fun u v w ↦ ?_⟩
  have hzero : ∀ a b c : L, g (leviCivita g hnd a b) (ricciOp g hnd c) +
        g (leviCivita g hnd a c) (ricciOp g hnd b) = 0 := fun a b c ↦ by
    have h1 := apply_leviCivita_add hg hnd a c (ricciOp g hnd b)
    rw [hp a b, hg.eq c (ricciOp g hnd (leviCivita g hnd a b)), apply_ricciOp_comm hg hnd] at h1
    linarith
  rw [hzero u v w, hzero v u w]
theorem isRicciParallel_iff_bilin {g : LinearMap.BilinForm ℝ L} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) :
    IsRicciParallel g hnd ↔ ∀ u v w : L, ricciBilin g hnd (leviCivita g hnd u v) w +
        ricciBilin g hnd v (leviCivita g hnd u w) = 0 := by
  refine ⟨fun hp u v w ↦ ?_, fun hb u v ↦ ?_⟩
  · rw [← apply_ricciOp, ← apply_ricciOp, ← hp u v,
      apply_leviCivita_add hg hnd u (ricciOp g hnd v) w]
  · refine sub_eq_zero.mp (hnd.1 _ fun w ↦ ?_); rw [map_sub, LinearMap.sub_apply]
    have h1 := apply_leviCivita_add hg hnd u (ricciOp g hnd v) w
    have h2 := hb u v w; rw [← apply_ricciOp, ← apply_ricciOp] at h2; linarith

end LieAlgebraCurvature

/-! ### 3. The Ricci Curvature Trace Formula -/

section RicciTraceFormula

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  (g : LinearMap.BilinForm ℝ L) (hnd : g.Nondegenerate)

/-- The **mean curvature vector** `H ∈ L` of `(L, g)`, characterized by `g H u = tr(ad u)`. -/
def meanCurvVec : L := g.metricSharp hnd
    { toFun := fun x ↦ LinearMap.trace ℝ L (LieAlgebra.ad ℝ L x : L →ₗ[ℝ] L)
      map_add' := fun x y ↦ by
        rw [show (LieAlgebra.ad ℝ L (x + y) : L →ₗ[ℝ] L) =
          (LieAlgebra.ad ℝ L x : L →ₗ[ℝ] L) + (LieAlgebra.ad ℝ L y : L →ₗ[ℝ] L) by ext w; simp,
          map_add]
      map_smul' := fun c x ↦ by
        rw [show (LieAlgebra.ad ℝ L (c • x) : L →ₗ[ℝ] L) =
          c • (LieAlgebra.ad ℝ L x : L →ₗ[ℝ] L) by ext w; simp, map_smul, RingHom.id_apply] }
@[simp, grind =] theorem apply_meanCurvVec (u : L) :
    g (meanCurvVec g hnd) u = LinearMap.trace ℝ L (LieAlgebra.ad ℝ L u : L →ₗ[ℝ] L) :=
  g.apply_metricSharp_apply hnd _ u
theorem apply_lie_meanCurvVec {g : LinearMap.BilinForm ℝ L} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) (u v : L) : g ⁅u, v⁆ (meanCurvVec g hnd) = 0 := by
  rw [hg.eq, apply_meanCurvVec]
  have had : (LieAlgebra.ad ℝ L ⁅u, v⁆ : L →ₗ[ℝ] L) =
      (LieAlgebra.ad ℝ L u : L →ₗ[ℝ] L) * (LieAlgebra.ad ℝ L v : L →ₗ[ℝ] L) -
        (LieAlgebra.ad ℝ L v : L →ₗ[ℝ] L) * (LieAlgebra.ad ℝ L u : L →ₗ[ℝ] L) := by
    ext w; change ⁅⁅u, v⁆, w⁆ = ⁅u, ⁅v, w⁆⁆ - ⁅v, ⁅u, w⁆⁆
    have hj := lie_jacobi w u v; rw [(lie_skew w u).symm, lie_neg] at hj
    rw [← sub_eq_zero, (lie_skew ⁅u, v⁆ w).symm, show -⁅w, ⁅u, v⁆⁆ - (⁅u, ⁅v, w⁆⁆ - ⁅v, ⁅u, w⁆⁆) =
        -(⁅w, ⁅u, v⁆⁆ + ⁅u, ⁅v, w⁆⁆ + -⁅v, ⁅u, w⁆⁆) by abel, hj, neg_zero]
  rw [had, map_sub, LinearMap.trace_mul_comm, sub_self]

/-- The skew-adjoint operator `J_u : L →ₗ[ℝ] L` defined by `J_u v = (ad v)^* u`. -/
def adJ : L →ₗ[ℝ] L →ₗ[ℝ] L :=
  LinearMap.mk₂ ℝ (fun u v ↦ gAdjoint g hnd (LieAlgebra.ad ℝ L v : L →ₗ[ℝ] L) u)
    (fun _ _ _ ↦ by simp only [map_add]) (fun _ _ _ ↦ by simp only [map_smul])
    (fun u v₁ v₂ ↦ by
      rw [show (LieAlgebra.ad ℝ L (v₁ + v₂) : L →ₗ[ℝ] L) =
        (LieAlgebra.ad ℝ L v₁ : L →ₗ[ℝ] L) + (LieAlgebra.ad ℝ L v₂ : L →ₗ[ℝ] L) by ext w; simp,
        gAdjoint_add, LinearMap.add_apply])
    (fun c u v ↦ by
      rw [show (LieAlgebra.ad ℝ L (c • v) : L →ₗ[ℝ] L) =
        c • (LieAlgebra.ad ℝ L v : L →ₗ[ℝ] L) by ext w; simp,
        gAdjoint_smul, LinearMap.smul_apply])
theorem adJ_def (u v : L) :
    adJ g hnd u v = gAdjoint g hnd (LieAlgebra.ad ℝ L v : L →ₗ[ℝ] L) u := rfl
@[simp, grind =] theorem apply_adJ (u v w : L) : g (adJ g hnd u v) w = g u ⁅v, w⁆ := by
  rw [adJ_def, apply_gAdjoint]; rfl
theorem isGSkewAdjoint_adJ {g : LinearMap.BilinForm ℝ L} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) (u : L) : IsGSkewAdjoint g (adJ g hnd u) :=
  fun v w ↦ by rw [apply_adJ, hg.eq v, apply_adJ, ← lie_skew w v, map_neg, neg_neg]

section DualBasisHelpers
variable {g : LinearMap.BilinForm ℝ L} (hnd : g.Nondegenerate)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ L)

omit [FiniteDimensional ℝ L] in
private theorem eq_sum_dualBasis (x : L) : x = ∑ i, g x (b i) • g.dualBasis hnd b i := by
  conv_lhs => rw [← (g.dualBasis hnd b).sum_repr x]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.BilinForm.dualBasis_repr_apply]
omit [FiniteDimensional ℝ L] in
private theorem eq_sum_basis_dual (hg : g.IsSymm) (x : L) :
    x = ∑ i, g x (g.dualBasis hnd b i) • b i := by
  have hdb := LinearMap.BilinForm.dualBasis_dualBasis hnd hg b
  conv_lhs => rw [← b.sum_repr x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; conv_lhs => rw [← hdb]
  exact LinearMap.BilinForm.dualBasis_repr_apply hnd (g.dualBasis hnd b) x i
omit [FiniteDimensional ℝ L] in
private theorem sum_dualBasis_apply_left (F : L →ₗ[ℝ] L) (x z : L) :
    ∑ i, g x (b i) * g (F (g.dualBasis hnd b i)) z = g (F x) z := by
  conv_rhs => rw [eq_sum_dualBasis hnd b x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
omit [FiniteDimensional ℝ L] in
private theorem sum_dualBasis_apply_left_neg (F : L →ₗ[ℝ] L) (x z : L) :
    ∑ i, -g x (b i) * g (F (g.dualBasis hnd b i)) z = -g (F x) z := by
  simp_rw [neg_mul, Finset.sum_neg_distrib, sum_dualBasis_apply_left]
omit [FiniteDimensional ℝ L] in
private theorem sum_dualBasis_apply_right (hg : g.IsSymm) (F : L →ₗ[ℝ] L) (x z : L) :
    ∑ i, g x (g.dualBasis hnd b i) * g (F (b i)) z = g (F x) z := by
  conv_rhs => rw [eq_sum_basis_dual hnd b hg x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
omit [FiniteDimensional ℝ L] in
private theorem sum_dualBasis_apply_right_neg (hg : g.IsSymm) (F : L →ₗ[ℝ] L) (x z : L) :
    ∑ i, -g x (g.dualBasis hnd b i) * g (F (b i)) z = -g (F x) z := by
  simp_rw [neg_mul, Finset.sum_neg_distrib, sum_dualBasis_apply_right hnd b hg]
omit [FiniteDimensional ℝ L] in
private theorem g_eq_sum_dualBasis (hg : g.IsSymm) (x y : L) :
    g x y = ∑ i, g x (b i) * g y (g.dualBasis hnd b i) := by
  simpa only [LinearMap.id_apply, hg.eq y] using
    (sum_dualBasis_apply_left hnd b LinearMap.id x y).symm
private theorem trace_eq_sum_dualBasis (T : L →ₗ[ℝ] L) :
    LinearMap.trace ℝ L T = ∑ i, g (T (g.dualBasis hnd b i)) (b i) := by
  rw [← LinearMap.BilinForm.metricTrace_compLeft g hnd T,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis g hnd _ b]; rfl
private theorem sum_dualBasis_comm (hg : g.IsSymm) (B : LinearMap.BilinForm ℝ L) :
    ∑ i, B (g.dualBasis hnd b i) (b i) = ∑ i, B (b i) (g.dualBasis hnd b i) := by
  rw [← LinearMap.BilinForm.metricTrace_eq_sum_dualBasis g hnd B b,
    ← LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm hg hnd B b]
private theorem sum_leviCivita_dualBasis_eq (hg : g.IsSymm) (w : L) :
    ∑ i, g (leviCivita g hnd (g.dualBasis hnd b i) w) (b i) = -g (meanCurvVec g hnd) w := by
  let d := g.dualBasis hnd b
  have hsum_lie : ∑ i, ⁅b i, d i⁆ = 0 := by
    have h0 : ∑ i, ⁅d i, b i⁆ = 0 := by
      refine sub_eq_zero.mp (hnd.1 _ fun z ↦ ?_); rw [sub_zero, map_sum, LinearMap.sum_apply]
      have htr := trace_eq_zero_of_isGSkewAdjoint hg hnd (isGSkewAdjoint_adJ hg hnd z)
      rw [trace_eq_sum_dualBasis hnd b] at htr; simpa only [apply_adJ, hg.eq z] using htr
    simpa only [← lie_skew (d _) (b _), Finset.sum_neg_distrib, neg_eq_zero] using h0
  have h2 : 2 * ∑ i, g (leviCivita g hnd (d i) w) (b i) =
      ∑ i, (g ⁅d i, w⁆ (b i) - g ⁅w, b i⁆ (d i) + g ⁅b i, d i⁆ w) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ two_mul_apply_leviCivita g hnd (d i) w (b i)
  have ht1 : ∑ i, g ⁅d i, w⁆ (b i) = -g (meanCurvVec g hnd) w := by
    rw [apply_meanCurvVec, trace_eq_sum_dualBasis hnd b]
    simp only [LieAlgebra.ad_apply, ← lie_skew (d _) w, map_neg, LinearMap.neg_apply,
      Finset.sum_neg_distrib]; rfl
  have ht2 : ∑ i, g ⁅w, b i⁆ (d i) = g (meanCurvVec g hnd) w := by
    have hdb := LinearMap.BilinForm.dualBasis_dualBasis hnd hg b
    rw [apply_meanCurvVec, trace_eq_sum_dualBasis hnd d]; simp only [d, hdb, LieAlgebra.ad_apply]
  have ht3 : ∑ i, g ⁅b i, d i⁆ w = 0 := by
    rw [← LinearMap.sum_apply, ← map_sum, hsum_lie, map_zero, LinearMap.zero_apply]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ht1, ht2, ht3] at h2; linarith
end DualBasisHelpers

/-- The Ricci curvature trace formula on a finite-dimensional real metric Lie algebra:
`ric(u, v) = -1/2 tr(ad u ∘ ad v) - 1/2 tr((ad u)^* ∘ ad v) - 1/4 tr(J_u ∘ J_v)
  - 1/2 (g ⁅H, u⁆ v + g ⁅H, v⁆ u)`. -/
theorem ricciBilin_eq_trace_formula {g : LinearMap.BilinForm ℝ L} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) (u v : L) :
    ricciBilin g hnd u v = -(1 / 2 : ℝ) * LinearMap.trace ℝ L
          ((LieAlgebra.ad ℝ L u : L →ₗ[ℝ] L).comp (LieAlgebra.ad ℝ L v : L →ₗ[ℝ] L)) -
        (1 / 2 : ℝ) * LinearMap.trace ℝ L ((gAdjoint g hnd (LieAlgebra.ad ℝ L u : L →ₗ[ℝ] L)).comp
            (LieAlgebra.ad ℝ L v : L →ₗ[ℝ] L)) -
        (1 / 4 : ℝ) * LinearMap.trace ℝ L ((adJ g hnd u).comp (adJ g hnd v)) -
        (1 / 2 : ℝ) * (g ⁅meanCurvVec g hnd, u⁆ v + g ⁅meanCurvVec g hnd, v⁆ u) := by
  let b := Module.finBasis ℝ L; let d := g.dualBasis hnd b
  have hdb : g.dualBasis hnd d = b := LinearMap.BilinForm.dualBasis_dualBasis hnd hg b
  let S : ℝ := ∑ i, g ⁅b i, ⁅u, d i⁆⁆ v
  let adL : L →ₗ[ℝ] (L →ₗ[ℝ] L) :=
    { toFun := fun x ↦ (LieAlgebra.ad ℝ L x : L →ₗ[ℝ] L)
      map_add' := fun x y ↦ by ext w; simp
      map_smul' := fun c x ↦ by ext w; simp }
  have hadL : ∀ x y : L, adL x y = ⁅x, y⁆ := fun _ _ ↦ rfl
  have htr_ad : LinearMap.trace ℝ L
      ((LieAlgebra.ad ℝ L u : L →ₗ[ℝ] L).comp (LieAlgebra.ad ℝ L v : L →ₗ[ℝ] L)) =
      ∑ i, g ⁅u, ⁅v, d i⁆⁆ (b i) := by rw [trace_eq_sum_dualBasis hnd b]; rfl
  have htr_ad' : LinearMap.trace ℝ L
      ((LieAlgebra.ad ℝ L u : L →ₗ[ℝ] L).comp (LieAlgebra.ad ℝ L v : L →ₗ[ℝ] L)) =
      ∑ i, g ⁅u, ⁅v, b i⁆⁆ (d i) := by
    rw [trace_eq_sum_dualBasis hnd d]; simp only [d, hdb, LinearMap.comp_apply,
      LieAlgebra.ad_apply]
  have htr_adj : LinearMap.trace ℝ L ((gAdjoint g hnd (LieAlgebra.ad ℝ L u : L →ₗ[ℝ] L)).comp
        (LieAlgebra.ad ℝ L v : L →ₗ[ℝ] L)) = ∑ i, g ⁅v, d i⁆ ⁅u, b i⁆ := by
    rw [trace_eq_sum_dualBasis hnd b]; exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, apply_gAdjoint]; rfl
  have htr_adj' : LinearMap.trace ℝ L ((gAdjoint g hnd (LieAlgebra.ad ℝ L u : L →ₗ[ℝ] L)).comp
        (LieAlgebra.ad ℝ L v : L →ₗ[ℝ] L)) = ∑ i, g ⁅v, b i⁆ ⁅u, d i⁆ := by
    rw [trace_eq_sum_dualBasis hnd d]; exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [d, hdb, LinearMap.comp_apply, LieAlgebra.ad_apply, apply_gAdjoint]
  have htr_J : LinearMap.trace ℝ L ((adJ g hnd u).comp (adJ g hnd v)) =
      ∑ i, ∑ j, g ⁅d i, b j⁆ v * g ⁅d j, b i⁆ u := by
    rw [trace_eq_sum_dualBasis hnd b]; simp only [LinearMap.comp_apply]
    rw [Finset.sum_congr rfl fun i _ ↦ isGSkewAdjoint_adJ hg hnd u (adJ g hnd v (d i)) (b i),
      Finset.sum_neg_distrib, neg_eq_iff_eq_neg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [g_eq_sum_dualBasis hnd b hg (adJ g hnd v (d i)) (adJ g hnd u (b i)),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [d, apply_adJ, (lie_skew (d j) (b i)).symm, map_neg, LinearMap.neg_apply,
        hg.eq v, hg.eq u]; ring
  have hp1 : ∑ i, g (leviCivita g hnd ⁅u, d i⁆ v) (b i) = -(1 / 2 : ℝ) * LinearMap.trace ℝ L
          ((LieAlgebra.ad ℝ L u : L →ₗ[ℝ] L).comp (LieAlgebra.ad ℝ L v : L →ₗ[ℝ] L)) -
        (1 / 2 : ℝ) * LinearMap.trace ℝ L ((gAdjoint g hnd (LieAlgebra.ad ℝ L u : L →ₗ[ℝ] L)).comp
            (LieAlgebra.ad ℝ L v : L →ₗ[ℝ] L)) + (1 / 2 : ℝ) * S := by
    have h1 : ∑ i, g ⁅⁅u, d i⁆, v⁆ (b i) = -LinearMap.trace ℝ L
        ((LieAlgebra.ad ℝ L u : L →ₗ[ℝ] L).comp (LieAlgebra.ad ℝ L v : L →ₗ[ℝ] L)) := by
      rw [show (LieAlgebra.ad ℝ L u : L →ₗ[ℝ] L).comp (LieAlgebra.ad ℝ L v : L →ₗ[ℝ] L) =
        (LieAlgebra.ad ℝ L u : L →ₗ[ℝ] L) * (LieAlgebra.ad ℝ L v : L →ₗ[ℝ] L) from rfl,
        LinearMap.trace_mul_comm, trace_eq_sum_dualBasis hnd b]
      simp only [← lie_skew ⁅u, d _⁆ v, map_neg, LinearMap.neg_apply, Finset.sum_neg_distrib]; rfl
    have h3 : ∑ i, g (leviCivita g hnd ⁅u, d i⁆ v) (b i) =
        (1 / 2 : ℝ) * (∑ i, g ⁅⁅u, d i⁆, v⁆ (b i) - ∑ i, g ⁅v, b i⁆ ⁅u, d i⁆ + S) := by
      simp only [apply_leviCivita]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [h3, h1, ← htr_adj']; ring
  have hp2 : -∑ i, g (leviCivita g hnd u (leviCivita g hnd (d i) v)) (b i) =
      -(1 / 2 : ℝ) * S - (1 / 4 : ℝ) * LinearMap.trace ℝ L ((adJ g hnd u).comp (adJ g hnd v)) := by
    have hmet : -∑ i, g (leviCivita g hnd u (leviCivita g hnd (d i) v)) (b i) =
        ∑ i, g (leviCivita g hnd (d i) v) (leviCivita g hnd u (b i)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
        linarith [apply_leviCivita_add hg hnd u (leviCivita g hnd (d i) v) (b i)]
    have h4 : 4 * ∑ i, g (leviCivita g hnd (d i) v) (leviCivita g hnd u (b i)) =
        ∑ i, ∑ j, (2 * g (leviCivita g hnd (d i) v) (b j)) *
          (2 * g (leviCivita g hnd u (b i)) (d j)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [g_eq_sum_dualBasis hnd b hg (leviCivita g hnd (d i) v) (leviCivita g hnd u (b i)),
        Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hexp : ∀ i j,
        (2 * g (leviCivita g hnd (d i) v) (b j)) * (2 * g (leviCivita g hnd u (b i)) (d j)) =
          (-g ⁅v, d i⁆ (b j) * g ⁅u, b i⁆ (d j)) + (g ⁅v, d i⁆ (b j) * g ⁅u, d j⁆ (b i)) +
          (-g ⁅v, b j⁆ (d i) * g ⁅u, b i⁆ (d j)) + (g ⁅v, b j⁆ (d i) * g ⁅u, d j⁆ (b i)) +
          (-g ⁅v, d i⁆ (b j) * g ⁅d j, b i⁆ u) + (-g ⁅v, b j⁆ (d i) * g ⁅d j, b i⁆ u) +
          (-g ⁅d i, b j⁆ v * g ⁅u, b i⁆ (d j)) + (g ⁅d i, b j⁆ v * g ⁅u, d j⁆ (b i)) +
          (-g ⁅d i, b j⁆ v * g ⁅d j, b i⁆ u) := fun i j ↦ by
      rw [two_mul_apply_leviCivita, two_mul_apply_leviCivita, ← lie_skew v (d i),
        ← lie_skew (d i) (b j), ← lie_skew (b i) (d j), ← lie_skew u (d j)]
      simp only [map_neg, LinearMap.neg_apply]; ring
    simp_rw [hexp, Finset.sum_add_distrib] at h4
    have hc1 : ∑ i, ∑ j, (-g ⁅v, d i⁆ (b j) * g ⁅u, b i⁆ (d j)) = -∑ i, g ⁅v, d i⁆ ⁅u, b i⁆ := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [g_eq_sum_dualBasis hnd b hg ⁅v, d i⁆ ⁅u, b i⁆, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hc2 : ∑ i, ∑ j, (g ⁅v, d i⁆ (b j) * g ⁅u, d j⁆ (b i)) = ∑ i, g ⁅u, ⁅v, d i⁆⁆ (b i) :=
      Finset.sum_congr rfl fun i _ ↦ sum_dualBasis_apply_left hnd b (adL u) ⁅v, d i⁆ (b i)
    have hc3 : ∑ i, ∑ j, (-g ⁅v, b j⁆ (d i) * g ⁅u, b i⁆ (d j)) = -∑ j, g ⁅u, ⁅v, b j⁆⁆ (d j) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦
        sum_dualBasis_apply_right_neg hnd b hg (adL u) ⁅v, b j⁆ (d j)
    have hc4 : ∑ i, ∑ j, (g ⁅v, b j⁆ (d i) * g ⁅u, d j⁆ (b i)) = ∑ j, g ⁅v, b j⁆ ⁅u, d j⁆ := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by
        simpa only [d, LinearMap.id_apply, hg.eq ⁅u, d j⁆ (b _)] using
          sum_dualBasis_apply_right hnd b hg LinearMap.id ⁅v, b j⁆ ⁅u, d j⁆
    have hc5 : ∑ i, ∑ j, (-g ⁅v, d i⁆ (b j) * g ⁅d j, b i⁆ u) = ∑ i, g ⁅b i, ⁅v, d i⁆⁆ u :=
      Finset.sum_congr rfl fun i _ ↦ by
        simpa only [LinearMap.flip_apply, hadL, ← lie_skew (b i) ⁅v, d i⁆, map_neg,
          LinearMap.neg_apply, neg_neg] using
          sum_dualBasis_apply_left_neg hnd b (adL.flip (b i)) ⁅v, d i⁆ u
    let mkLieB (z w0 : L) : LinearMap.BilinForm ℝ L := LinearMap.mk₂ ℝ (fun x y ↦ g ⁅x, ⁅z, y⁆⁆ w0)
      (fun _ _ _ ↦ by simp only [add_lie, map_add, LinearMap.add_apply])
      (fun _ _ _ ↦ by simp only [smul_lie, map_smul, LinearMap.smul_apply, smul_eq_mul])
      (fun _ _ _ ↦ by simp only [lie_add, map_add, LinearMap.add_apply])
      (fun _ _ _ ↦ by simp only [lie_smul, map_smul, LinearMap.smul_apply, smul_eq_mul])
    have hc6 : ∑ i, ∑ j, (-g ⁅v, b j⁆ (d i) * g ⁅d j, b i⁆ u) = -∑ i, g ⁅b i, ⁅v, d i⁆⁆ u := by
      rw [Finset.sum_comm, show ∑ j, ∑ i, (-g ⁅v, b j⁆ (d i) * g ⁅d j, b i⁆ u) =
          -∑ j, mkLieB v u (d j) (b j) by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦
          sum_dualBasis_apply_right_neg hnd b hg (adL (d j)) ⁅v, b j⁆ u]
      exact congrArg Neg.neg (sum_dualBasis_comm hnd b hg (mkLieB v u))
    have hc7 : ∑ i, ∑ j, (-g ⁅d i, b j⁆ v * g ⁅u, b i⁆ (d j)) = -S := by
      have hmid : ∑ i, ∑ j, (-g ⁅d i, b j⁆ v * g ⁅u, b i⁆ (d j)) =
          -∑ i, mkLieB u v (d i) (b i) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsum := sum_dualBasis_apply_right_neg hnd b hg (adL (d i)) ⁅u, b i⁆ v
        rw [hadL] at hsum
        have hsub : ∑ j, -(g ⁅d i, b j⁆ v) * g ⁅u, b i⁆ (d j) = -g ⁅d i, ⁅u, b i⁆⁆ v := by
          rw [← hsum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hadL]; ring
        change _ = -g ⁅d i, ⁅u, b i⁆⁆ v; exact hsub
      rw [hmid]; exact congrArg Neg.neg (sum_dualBasis_comm hnd b hg (mkLieB u v))
    have hc8 : ∑ i, ∑ j, (g ⁅d i, b j⁆ v * g ⁅u, d j⁆ (b i)) = -S := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsum := sum_dualBasis_apply_left hnd b (adL.flip (b j)) ⁅u, d j⁆ v
      simp only [LinearMap.flip_apply, hadL, ← lie_skew ⁅u, d j⁆ (b j), map_neg,
        LinearMap.neg_apply] at hsum
      simpa only [mul_comm] using hsum
    have hc9 : ∑ i, ∑ j, (-g ⁅d i, b j⁆ v * g ⁅d j, b i⁆ u) =
        -LinearMap.trace ℝ L ((adJ g hnd u).comp (adJ g hnd v)) := by
      rw [htr_J, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, ← htr_ad, ← htr_ad', ← htr_adj, ← htr_adj']
      at h4; linarith
  have hp3 : ∑ i, g (leviCivita g hnd (d i) (leviCivita g hnd u v)) (b i) =
      -(1 / 2 : ℝ) * (g ⁅meanCurvVec g hnd, u⁆ v + g ⁅meanCurvVec g hnd, v⁆ u) := by
    rw [sum_leviCivita_dualBasis_eq hnd b hg (leviCivita g hnd u v),
      hg.eq (meanCurvVec g hnd) (leviCivita g hnd u v), apply_leviCivita,
      apply_lie_meanCurvVec hg hnd u v, ← lie_skew v (meanCurvVec g hnd), map_neg,
      LinearMap.neg_apply]; ring
  rw [ricciBilin_eq_sum_dualBasis g hnd b u v]
  have hsplit : ∑ i, g (curvOp g hnd u (d i) v) (b i) =
      ∑ i, g (leviCivita g hnd ⁅u, d i⁆ v) (b i) +
        (-∑ i, g (leviCivita g hnd u (leviCivita g hnd (d i) v)) (b i)) +
        ∑ i, g (leviCivita g hnd (d i) (leviCivita g hnd u v)) (b i) := by
    simp only [curvOp_apply, map_sub, LinearMap.sub_apply, Finset.sum_sub_distrib]; ring
  rw [hsplit, hp1, hp2, hp3]; ring

end RicciTraceFormula

/-! ### 4. Elementary Euclidean Skew-Adjoint Lie Lemmas -/

section SkewAdjointEuclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem trace_comp_self_of_skewAdjoint (A : E →ₗ[ℝ] E) (hA : ∀ x y : E, ⟪A x, y⟫ = -⟪x, A y⟫) :
    LinearMap.trace ℝ E (A.comp A) = -∑ i, ‖A (stdOrthonormalBasis ℝ E i)‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner (A.comp A) b, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [LinearMap.comp_apply, real_inner_comm, hA, real_inner_self_eq_norm_sq]
theorem trace_comp_self_nonpos_of_skewAdjoint (A : E →ₗ[ℝ] E)
    (hA : ∀ x y : E, ⟪A x, y⟫ = -⟪x, A y⟫) : LinearMap.trace ℝ E (A.comp A) ≤ 0 := by
  rw [trace_comp_self_of_skewAdjoint A hA]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
theorem eq_zero_of_skewAdjoint_of_trace_comp_self_eq_zero (A : E →ₗ[ℝ] E)
    (hA : ∀ x y : E, ⟪A x, y⟫ = -⟪x, A y⟫) (htr : LinearMap.trace ℝ E (A.comp A) = 0) :
    A = 0 := by
  rw [trace_comp_self_of_skewAdjoint A hA, neg_eq_zero] at htr
  have hzero : ∀ i, A (stdOrthonormalBasis ℝ E i) = 0 := fun i ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).1 htr i (Finset.mem_univ i)))
  exact (stdOrthonormalBasis ℝ E).toBasis.ext fun i ↦ by simp [hzero i]
theorem eq_zero_of_skewAdjoint_comm_eq_smul (A K : E →ₗ[ℝ] E)
    (hA : ∀ x y : E, ⟪A x, y⟫ = -⟪x, A y⟫) {c : ℝ} (hc : c ≠ 0)
    (hcomm : A.comp K - K.comp A = c • A) : A = 0 := by
  have htr : c * LinearMap.trace ℝ E (A.comp A) = 0 := by
    rw [show c * LinearMap.trace ℝ E (A.comp A) = LinearMap.trace ℝ E (A.comp (c • A)) by
        rw [LinearMap.comp_smul, map_smul, smul_eq_mul], ← hcomm, LinearMap.comp_sub, map_sub,
      show A.comp (A.comp K) = A * (A.comp K) from rfl, LinearMap.trace_mul_comm,
      show (A.comp K) * A = (A.comp K).comp A from rfl, LinearMap.comp_assoc, sub_self]
  exact eq_zero_of_skewAdjoint_of_trace_comp_self_eq_zero A hA
    ((mul_eq_zero.mp htr).resolve_left hc)
theorem eq_zero_of_skewAdjoint_comm_comm_eq_pos_smul (A C : E →ₗ[ℝ] E)
    (hA : ∀ x y : E, ⟪A x, y⟫ = -⟪x, A y⟫) (hC : ∀ x y : E, ⟪C x, y⟫ = -⟪x, C y⟫)
    {r : ℝ} (hr : 0 < r)
    (hcomm : C.comp (C.comp A - A.comp C) - (C.comp A - A.comp C).comp C = r • A) : A = 0 := by
  let D : E →ₗ[ℝ] E := C.comp A - A.comp C
  have hD : ∀ x y : E, ⟪D x, y⟫ = -⟪x, D y⟫ := fun x y ↦ by
    simp only [D, LinearMap.sub_apply, LinearMap.comp_apply, inner_sub_left, inner_sub_right]
    rw [hC (A x) y, hA x (C y), hA (C x) y, hC x (A y)]; ring
  have htr : r * LinearMap.trace ℝ E (A.comp A) = -LinearMap.trace ℝ E (D.comp D) := by
    rw [show r * LinearMap.trace ℝ E (A.comp A) = LinearMap.trace ℝ E (A.comp (r • A)) by
        rw [LinearMap.comp_smul, map_smul, smul_eq_mul], ← hcomm, LinearMap.comp_sub, map_sub,
      ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
      show (A.comp D).comp C = (A.comp D) * C from rfl, LinearMap.trace_mul_comm,
      show C * (A.comp D) = (C.comp A).comp D from rfl, ← map_sub, ← LinearMap.sub_comp,
      show A.comp C - C.comp A = -D by simp [D], LinearMap.neg_comp, map_neg]
  have hle : r * LinearMap.trace ℝ E (A.comp A) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hr.le (trace_comp_self_nonpos_of_skewAdjoint A hA)
  have hge : 0 ≤ -LinearMap.trace ℝ E (D.comp D) :=
    neg_nonneg.mpr (trace_comp_self_nonpos_of_skewAdjoint D hD)
  exact eq_zero_of_skewAdjoint_of_trace_comp_self_eq_zero A hA
    ((mul_eq_zero.mp (by linarith)).resolve_left hr.ne')
theorem eq_zero_of_skewAdjoint_sl2_relations (A B C : E →ₗ[ℝ] E)
    (hA : ∀ x y : E, ⟪A x, y⟫ = -⟪x, A y⟫) (hB : ∀ x y : E, ⟪B x, y⟫ = -⟪x, B y⟫)
    (hC : ∀ x y : E, ⟪C x, y⟫ = -⟪x, C y⟫) {p q : ℝ} (hpq : p ≠ 0 ∨ q ≠ 0)
    (hAB : A.comp B - B.comp A = C) (hCA : C.comp A - A.comp C = p • A + q • B)
    (hCB : C.comp B - B.comp C = q • A - p • B) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have hr : 0 < p ^ 2 + q ^ 2 := by rcases hpq with hp | hq <;> positivity
  have hcomm : ∀ (X Y : E →ₗ[ℝ] E) (a b : ℝ), C.comp X - X.comp C = a • X + b • Y →
      C.comp Y - Y.comp C = b • X - a • Y →
      C.comp (C.comp X - X.comp C) - (C.comp X - X.comp C).comp C =
        (a ^ 2 + b ^ 2) • X := fun X Y a b hCX hCY ↦ by
    have hX := fun x ↦ congrArg (fun f : E →ₗ[ℝ] E ↦ f x) hCX
    have hY := fun x ↦ congrArg (fun f : E →ₗ[ℝ] E ↦ f x) hCY
    rw [hCX]; ext x; simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.smul_apply, map_add, map_smul] at hX hY ⊢
    calc a • C (X x) + b • C (Y x) - (a • X (C x) + b • Y (C x))
        = a • (C (X x) - X (C x)) + b • (C (Y x) - Y (C x)) := by module
      _ = a • (a • X x + b • Y x) + b • (b • X x - a • Y x) := by rw [hX x, hY x]
      _ = (a ^ 2 + b ^ 2) • X x := by module
  have hA0 := eq_zero_of_skewAdjoint_comm_comm_eq_pos_smul A C hA hC hr (hcomm A B p q hCA hCB)
  have hB0 := eq_zero_of_skewAdjoint_comm_comm_eq_pos_smul B C hB hC hr (by
    have h1 : C.comp B - B.comp C = (-p) • B + q • A := by rw [hCB]; ext x; simp; module
    have h2 : C.comp A - A.comp C = q • B - (-p) • A := by rw [hCA]; ext x; simp; module
    simpa only [neg_sq, add_comm (q ^ 2)] using hcomm B A (-p) q h1 h2)
  exact ⟨hA0, hB0, by rw [← hAB, hA0, hB0, LinearMap.zero_comp, sub_self]⟩

end SkewAdjointEuclidean

end Papers.arxiv_2402_16381
