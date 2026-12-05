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


public import Papers.arxiv_2402_16381.NormalFormsDefs
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.InnerProductSpace.Spectral.Relative
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.QuadraticForm.Real

/-!
# Linear-Algebraic and Spectral Helpers for Lorentzian Normal Forms
-/

public section

noncomputable section

namespace Papers.arxiv_2402_16381

open Module
open scoped RealInnerProductSpace

section ClassificationHelpers

lemma range_fin2 {V : Type*} (a b : V) : Set.range ![a, b] = {a, b} := by
  ext x; constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]

lemma range_fin3 {V : Type*} (a b c : V) : Set.range ![a, b, c] = {a, b, c} := by
  ext x; constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
lemma bilin_nondegenerate_of_symm (B : LinearMap.BilinForm ℝ V) (hSymm : B.IsSymm)
    (hLeft : ∀ x : V, (∀ y : V, B x y = 0) → x = 0) : B.Nondegenerate :=
  ⟨hLeft, fun y hy => hLeft y fun z => (hSymm.eq y z).trans (hy z)⟩

omit [FiniteDimensional ℝ V] in
lemma toQuadraticMap_nondegenerate (g : LinearMap.BilinForm ℝ V)
    (hgSymm : g.IsSymm) (hgNd : g.Nondegenerate) : g.toQuadraticMap.Nondegenerate := by
  have hker : LinearMap.ker g.toQuadraticMap.polarBilin = ⊥ := by
    rw [eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker] at hx
    apply hgNd.1 x; intro y
    have hxy : QuadraticMap.polar g.toQuadraticMap x y = 0 := LinearMap.congr_fun hx y
    rw [LinearMap.BilinMap.polar_toQuadraticMap] at hxy
    have h2 : g x y + g y x = 0 := hxy; rw [hgSymm.eq y x, ← two_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  refine ⟨?_, ?_⟩
  · rw [eq_bot_iff]; intro x hx; exact hker ▸ LinearMap.mem_ker.mpr hx.2
  · rw [hker]; simp

lemma finrank_le_one_of_totally_isotropic (g : LinearMap.BilinForm ℝ V)
    (hgSymm : g.IsSymm) (hgNd : g.Nondegenerate) (hgSig : _root_.sigNeg g.toQuadraticMap = 1)
    {W : Submodule ℝ V} (hW : ∀ w ∈ W, g w w = 0) : Module.finrank ℝ W ≤ 1 := by
  have hle := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := g.toQuadraticMap) (V := W)
    fun w hw => (hW w hw).le
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate g.toQuadraticMap
    (toQuadraticMap_nondegenerate g hgSymm hgNd)
  rw [hgSig] at hsum; omega

lemma not_linearIndependent_of_ortho_null (g : LinearMap.BilinForm ℝ V)
    (hgSymm : g.IsSymm) (hgNd : g.Nondegenerate) (hgSig : _root_.sigNeg g.toQuadraticMap = 1)
    {x y : V} (hxx : g x x = 0) (hyy : g y y = 0) (hxy : g x y = 0) :
    ¬ LinearIndependent ℝ ![x, y] := by
  intro hli
  have hW : ∀ w ∈ Submodule.span ℝ {x, y}, g w w = 0 := fun w hw => by
    obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hw
    have hyx : g y x = 0 := hgSymm.eq x y ▸ hxy
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hxx, hyy, hxy, hyx, mul_zero, add_zero]
  have hle := finrank_le_one_of_totally_isotropic g hgSymm hgNd hgSig hW
  have hcard : Module.finrank ℝ (Submodule.span ℝ {x, y}) = 2 := by
    rw [← range_fin2, finrank_span_eq_card hli, Fintype.card_fin]
  omega

lemma sigNeg_orthogonal_of_isCompl (g : LinearMap.BilinForm ℝ V) (hgSymm : g.IsSymm)
    {W : Submodule ℝ V} (hcomp : IsCompl W (g.orthogonal W)) :
    _root_.sigNeg g.toQuadraticMap =
      _root_.sigNeg (g.toQuadraticMap.restrict W) +
        _root_.sigNeg (g.toQuadraticMap.restrict (g.orthogonal W)) := by
  let e : ((g.toQuadraticMap.restrict W).prod
      (g.toQuadraticMap.restrict (g.orthogonal W))).IsometryEquiv g.toQuadraticMap :=
    { toLinearEquiv := Submodule.prodEquivOfIsCompl W (g.orthogonal W) hcomp
      map_app' := fun ⟨w, u⟩ => by
        change g (w.1 + u.1) (w.1 + u.1) = g w.1 w.1 + g u.1 u.1
        have hwu : g w.1 u.1 = 0 := u.2 w.1 w.2
        have huw : g u.1 w.1 = 0 := hgSymm.eq w.1 u.1 ▸ hwu
        simp only [map_add, LinearMap.add_apply, hwu, huw, add_zero, zero_add] }
  rw [← QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩, QuadraticForm.sigNeg_prod]

lemma sigNeg_restrict_eq_one_of_neg (g : LinearMap.BilinForm ℝ V)
    (hgSig : _root_.sigNeg g.toQuadraticMap = 1)
    {W : Submodule ℝ V} {v : V} (hv : v ∈ W) (hvv : g v v < 0) :
    _root_.sigNeg (g.toQuadraticMap.restrict W) = 1 := by
  have hv0 : v ≠ 0 := by rintro rfl; exact absurd hvv (by simp)
  let L : Submodule ℝ W := Submodule.span ℝ {(⟨v, hv⟩ : W)}
  have hLpos : ((-(g.toQuadraticMap.restrict W)).restrict L).PosDef := by
    rintro ⟨⟨x, hxW⟩, hxL⟩ hx0; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxL
    have hc0 : c ≠ 0 := by
      rintro rfl; apply hx0; ext; exact ((zero_smul ℝ v).symm.trans (congrArg Subtype.val hc)).symm
    have hx_eq : x = c • v := congrArg Subtype.val hc.symm
    change 0 < -(g x x)
    simp only [hx_eq, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [show -(c * (c * g v v)) = c ^ 2 * -g v v by ring]
    exact mul_pos (sq_pos_of_ne_zero hc0) (neg_pos.mpr hvv)
  have h1 : 1 ≤ _root_.sigNeg (g.toQuadraticMap.restrict W) := by
    have hle := _root_.le_sigNeg_of_negDef (Q := g.toQuadraticMap.restrict W) hLpos
    have hrk : Module.finrank ℝ L = 1 := finrank_span_singleton (mt (congrArg Subtype.val) hv0)
    omega
  have h2 : _root_.sigNeg (g.toQuadraticMap.restrict W) ≤ 1 :=
    (QuadraticForm.sigNeg_restrict_le g.toQuadraticMap W).trans_eq hgSig
  omega

lemma posDef_orthogonal_of_sigNeg_eq_one (g : LinearMap.BilinForm ℝ V)
    (hgSymm : g.IsSymm) (hgNd : g.Nondegenerate) (hgSig : _root_.sigNeg g.toQuadraticMap = 1)
    (f : V →ₗ[ℝ] V) (hf : ∀ u v, g (f u) v = g u (f v))
    {W : Submodule ℝ V} (hWinv : ∀ w ∈ W, f w ∈ W) (hWNd : (g.restrict W).Nondegenerate)
    (hWSig : _root_.sigNeg (g.toQuadraticMap.restrict W) = 1) :
    IsCompl W (g.orthogonal W) ∧ (∀ u ∈ g.orthogonal W, f u ∈ g.orthogonal W) ∧
      (g.toQuadraticMap.restrict (g.orthogonal W)).PosDef := by
  have hcomp : IsCompl W (g.orthogonal W) :=
    (g.restrict_nondegenerate_iff_isCompl_orthogonal hgSymm.isRefl).mp hWNd
  refine ⟨hcomp, fun u hu w hw => (hf w u).symm.trans (hu (f w) (hWinv w hw)), ?_⟩
  have hUNd : (g.restrict (g.orthogonal W)).Nondegenerate :=
    g.nondegenerate_restrict_orthogonal_of_isCompl hgSymm.isRefl hgNd hcomp
  have hUSig : _root_.sigNeg (g.toQuadraticMap.restrict (g.orthogonal W)) = 0 := by
    have hsum := sigNeg_orthogonal_of_isCompl g hgSymm hcomp; omega
  have hUSymm : (g.restrict (g.orthogonal W)).IsSymm := ⟨fun x y => hgSymm.eq x.1 y.1⟩
  have hpd :=
    (g.restrict (g.orthogonal W)).posDef_toQuadraticMap_iff_finrank_ker_eq_zero_and_sigNeg_eq_zero
      hUSymm
  exact hpd.mpr
    ⟨by simp [(LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot).mp hUNd], hUSig⟩

lemma exists_orthonormal_eigenvectors_of_posDef (g : LinearMap.BilinForm ℝ V)
    (hgSymm : g.IsSymm) (f : V →ₗ[ℝ] V) (hf : ∀ u v, g (f u) v = g u (f v))
    {W : Submodule ℝ V} (hWinv : ∀ w ∈ W, f w ∈ W)
    (hWpos : (g.toQuadraticMap.restrict W).PosDef) :
    ∃ (u : Fin (Module.finrank ℝ W) → V) (α : Fin (Module.finrank ℝ W) → ℝ),
      (∀ i, u i ∈ W) ∧ LinearIndependent ℝ u ∧ Submodule.span ℝ (Set.range u) = W ∧
      (∀ i j, g (u i) (u j) = if i = j then 1 else 0) ∧ (∀ i, f (u i) = α i • u i) := by
  have hWSymm : (g.restrict W).IsSymm := ⟨fun x y => hgSymm.eq x.1 y.1⟩
  obtain ⟨e, he⟩ := LinearMap.BilinForm.exists_linearEquiv_euclideanSpace_apply_apply
    hWSymm (fun x hx => (hWpos x hx : 0 < (g.restrict W) x x))
  let d := Module.finrank ℝ W; let fW : W →ₗ[ℝ] W := f.restrict hWinv
  let T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    e.symm.toLinearMap ∘ₗ fW ∘ₗ e.toLinearMap
  have hTSymm : T.IsSymmetric := by
    rw [LinearMap.IsSymmetric]; intro x y
    have h1 : inner ℝ (T x) y = (g.restrict W) (fW (e x)) (e y) := by
      simpa [T] using (he (e.symm (fW (e x))) y).symm
    have h2 : inner ℝ x (T y) = (g.restrict W) (e x) (fW (e y)) := by
      simpa [T] using (he x (e.symm (fW (e y)))).symm
    rw [h1, h2]; exact hf (e x).1 (e y).1
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  let b := hTSymm.eigenvectorBasis hdim; let α := hTSymm.eigenvalues hdim
  have hli_b : LinearIndependent ℝ fun i => (e (b i) : V) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
    have hcW : ∑ i, c i • e (b i) = 0 := Subtype.ext (by simpa using hc)
    exact Fintype.linearIndependent_iff.mp (b.toBasis.map e).linearIndependent c hcW
  have hspW : Submodule.span ℝ (Set.range fun i => (e (b i) : V)) = W := by
    calc Submodule.span ℝ (Set.range fun i => (e (b i) : V))
        = (Submodule.span ℝ (Set.range (b.toBasis.map e))).map W.subtype := by
            rw [Submodule.map_span, ← Set.range_comp]; rfl
      _ = W := by rw [(b.toBasis.map e).span_eq, Submodule.map_top, Submodule.range_subtype]
  refine ⟨fun i => (e (b i) : V), α, fun i => (e (b i)).2, hli_b, hspW,
    fun i j => (he (b i) (b j)).trans (orthonormal_iff_ite.mp b.orthonormal i j), fun i => by
      have h := congrArg (fun x : W => (x : V)) (congrArg e (hTSymm.apply_eigenvectorBasis hdim i))
      change (e (e.symm (fW (e (b i)))) : V) = (e (α i • b i) : V) at h
      rw [e.apply_symm_apply, e.map_smul] at h; exact h⟩

lemma extend_lorentz_block {k : ℕ} (g : LinearMap.BilinForm ℝ V) (hgSymm : g.IsSymm)
    (hgNd : g.Nondegenerate) (hgSig : _root_.sigNeg g.toQuadraticMap = 1)
    (f : V →ₗ[ℝ] V) (hf : ∀ u v, g (f u) v = g u (f v))
    (w : Fin k → V) (hwli : LinearIndependent ℝ w)
    (hWinv : ∀ x ∈ Submodule.span ℝ (Set.range w), f x ∈ Submodule.span ℝ (Set.range w))
    (hWNd : (g.restrict (Submodule.span ℝ (Set.range w))).Nondegenerate)
    (hWSig : _root_.sigNeg (g.toQuadraticMap.restrict (Submodule.span ℝ (Set.range w))) = 1) :
    k ≤ Module.finrank ℝ V ∧
      ∃ (u : Fin (Module.finrank ℝ V - k) → V) (α : Fin (Module.finrank ℝ V - k) → ℝ),
        LinearIndependent ℝ (Sum.elim u w) ∧ Submodule.span ℝ (Set.range (Sum.elim u w)) = ⊤ ∧
        (∀ i j, g (u i) (u j) = if i = j then 1 else 0) ∧
        (∀ i j, g (u i) (w j) = 0) ∧ (∀ i, f (u i) = α i • u i) := by
  let W := Submodule.span ℝ (Set.range w)
  obtain ⟨hcomp, hUinv, hUPos⟩ :=
    posDef_orthogonal_of_sigNeg_eq_one g hgSymm hgNd hgSig f hf hWinv hWNd hWSig
  obtain ⟨u, α, huU, huli, husp, huu, hfu⟩ :=
    exists_orthonormal_eigenvectors_of_posDef g hgSymm f hf hUinv hUPos
  have hli : LinearIndependent ℝ (Sum.elim u w) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
    rw [Fintype.sum_sum_type] at hc; simp only [Sum.elim_inl, Sum.elim_inr] at hc
    have hU0 : ∑ i, c (Sum.inl i) • u i = 0 :=
      Submodule.disjoint_def.mp hcomp.disjoint _
        (by rw [eq_neg_of_add_eq_zero_left hc]
            exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)))
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (huU i))
    have hW0 : ∑ j, c (Sum.inr j) • w j = 0 := by simpa [hU0] using hc
    intro x; rcases x with i | j
    · exact Fintype.linearIndependent_iff.mp huli _ hU0 i
    · exact Fintype.linearIndependent_iff.mp hwli _ hW0 j
  have hsp : Submodule.span ℝ (Set.range (Sum.elim u w)) = ⊤ := by
    have hrng : Set.range (Sum.elim u w) = Set.range u ∪ Set.range w := by
      ext z; simp only [Set.mem_range, Sum.exists, Sum.elim_inl, Sum.elim_inr, Set.mem_union]
    rw [hrng, Submodule.span_union, husp, hcomp.symm.sup_eq_top]
  have hdimV : Module.finrank ℝ (g.orthogonal W) + k = Module.finrank ℝ V := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hcomp.symm
    rwa [finrank_span_eq_card hwli, Fintype.card_fin] at hadd
  have hk : k ≤ Module.finrank ℝ V := by omega
  let eFin := finCongr (by omega : Module.finrank ℝ (g.orthogonal W) = Module.finrank ℝ V - k)
  let u' : Fin (Module.finrank ℝ V - k) → V := u ∘ eFin.symm
  refine ⟨hk, u', α ∘ eFin.symm, ?_, ?_,
    fun i j => by simpa [u', eFin.symm.injective.eq_iff] using huu (eFin.symm i) (eFin.symm j),
    fun i j => hgSymm.eq (w j) (u' i) ▸ huU (eFin.symm i) (w j) (Submodule.subset_span ⟨j, rfl⟩),
    fun i => hfu (eFin.symm i)⟩
  · convert hli.comp (Equiv.sumCongr eFin (Equiv.refl (Fin k))).symm (Equiv.injective _)
    ext x; rcases x with i | j <;> rfl
  · rw [← hsp]; congr 1; ext x
    simp only [Set.mem_range, Sum.exists, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, u']
    constructor
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩); exacts [Or.inl ⟨eFin.symm i, rfl⟩, Or.inr ⟨j, rfl⟩]
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩); exacts [Or.inl ⟨eFin i, by simp⟩, Or.inr ⟨j, rfl⟩]

lemma witt_plane_props (g : LinearMap.BilinForm ℝ V) (hgSymm : g.IsSymm)
    (hgSig : _root_.sigNeg g.toQuadraticMap = 1)
    {e eb : V} (hee : g e e = 0) (heb : g eb eb = 0) (heeb : g e eb = 1) :
    LinearIndependent ℝ ![e, eb] ∧
      (g.restrict (Submodule.span ℝ (Set.range ![e, eb]))).Nondegenerate ∧
      _root_.sigNeg (g.toQuadraticMap.restrict (Submodule.span ℝ (Set.range ![e, eb]))) = 1 := by
  have hebe : g eb e = 1 := hgSymm.eq e eb ▸ heeb
  have hwli : LinearIndependent ℝ ![e, eb] := by
    refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
    have h0v : ![e, eb] 0 = e := rfl; have h1v : ![e, eb] 1 = eb := rfl
    rw [Fin.sum_univ_two, h0v, h1v] at hc
    have hc1 : c 1 = 0 := by simpa [hee, heeb] using congrArg (g e) hc
    have hc0 : c 0 = 0 := by simpa [hebe, heb] using congrArg (g eb) hc
    intro i; fin_cases i <;> assumption
  let W := Submodule.span ℝ (Set.range ![e, eb])
  have heW : e ∈ W := Submodule.subset_span ⟨0, rfl⟩
  have hebW : eb ∈ W := Submodule.subset_span ⟨1, rfl⟩
  have hWNd : (g.restrict W).Nondegenerate := by
    refine bilin_nondegenerate_of_symm (g.restrict W) ⟨fun u v => hgSymm.eq u.1 v.1⟩
      fun ⟨w, hw⟩ h => ?_
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
    have hw_eq : w = c 0 • e + c 1 • eb := by simpa [Fin.sum_univ_two] using hc.symm
    have hc1 : c 1 = 0 := by
      have h1 := h ⟨e, heW⟩; change g w e = 0 at h1; rw [hw_eq] at h1; simpa [hee, hebe] using h1
    have hc0 : c 0 = 0 := by
      have h2 := h ⟨eb, hebW⟩; change g w eb = 0 at h2; rw [hw_eq] at h2; simpa [heeb, heb] using h2
    ext; simp [hw_eq, hc0, hc1]
  have hnegW : g (e - eb) (e - eb) = -2 := by
    simp only [map_sub, LinearMap.sub_apply, hee, heb, heeb, hebe]; ring
  exact ⟨hwli, hWNd, sigNeg_restrict_eq_one_of_neg g hgSig (Submodule.sub_mem W heW hebW)
    (by rw [hnegW]; norm_num)⟩

private lemma exists_complex_plane_of_minpoly_root (T : V →ₗ[ℝ] V) (z : ℂ)
    (hz : (minpoly ℝ T).eval₂ (algebraMap ℝ ℂ) z = 0) (hz_im : z.im ≠ 0) :
    ∃ x y : V, x ≠ 0 ∧ T x = z.re • x - z.im • y ∧ T y = z.im • x + z.re • y := by
  open Polynomial in
  let a := z.re; let b := z.im; let P := minpoly ℝ T
  let Q : ℝ[X] := X ^ 2 - C (2 * a) * X + C (a ^ 2 + b ^ 2)
  have hQ_eq : Q = X ^ 2 + C (-(2 * a)) * X + C (a ^ 2 + b ^ 2) := by simp [Q, sub_eq_add_neg]
  have hlt_deg : (C (-(2 * a)) * X : ℝ[X]).natDegree < (X ^ 2 : ℝ[X]).natDegree := by
    rw [natDegree_X_pow]; exact (natDegree_C_mul_le _ _).trans_lt (by simp)
  have hQ_natDeg : Q.natDegree = 2 := by
    rw [hQ_eq, natDegree_add_C, natDegree_add_eq_left_of_natDegree_lt hlt_deg, natDegree_X_pow]
  have hQ_monic : Q.Monic := by
    rw [Polynomial.Monic, leadingCoeff, hQ_natDeg]
    simp only [Q, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C]; norm_num
  have hQ_eval : Q.eval₂ (algebraMap ℝ ℂ) z = 0 := by
    rw [eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C, eval₂_C]
    apply Complex.ext <;> simp [a, b, sq] <;> ring
  let r := P %ₘ Q; let q := P /ₘ Q
  have hPq : P = r + Q * q := (Polynomial.modByMonic_add_div P Q).symm
  have hr_natDeg : r.natDegree < 2 := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hlt := Polynomial.degree_modByMonic_lt P hQ_monic
      rw [Polynomial.degree_eq_natDegree hQ_monic.ne_zero, hQ_natDeg,
        Polynomial.degree_eq_natDegree hr0] at hlt
      exact Nat.cast_lt.mp hlt
  have hr_eq : r = C (r.coeff 0) + C (r.coeff 1) * X := by
    simpa [Finset.sum_range_succ, ← Polynomial.C_mul_X_pow_eq_monomial] using
      Polynomial.as_sum_range' r 2 hr_natDeg
  have hr_eval : r.eval₂ (algebraMap ℝ ℂ) z = 0 := by
    have h0 : P.eval₂ (algebraMap ℝ ℂ) z = 0 := hz
    rw [hPq, eval₂_add, eval₂_mul, hQ_eval, zero_mul, add_zero] at h0; exact h0
  rw [hr_eq, eval₂_add, eval₂_mul, eval₂_C, eval₂_C, eval₂_X] at hr_eval
  have hc1 : r.coeff 1 = 0 := by
    have him := congrArg Complex.im hr_eval
    simp only [Complex.add_im, Complex.mul_im, Complex.zero_im] at him
    change 0 + (r.coeff 1 * z.im + 0 * z.re) = 0 at him
    exact (mul_eq_zero.mp (by linarith)).resolve_right hz_im
  have hc0 : r.coeff 0 = 0 := by
    have hre := congrArg Complex.re hr_eval
    simp only [Complex.add_re, Complex.mul_re, Complex.zero_re, hc1] at hre
    change r.coeff 0 + (0 * z.re - 0 * z.im) = 0 at hre; linarith
  have hP_mul : P = Q * q := by simpa [show r = 0 by rw [hr_eq, hc0, hc1]; simp] using hPq
  have hP_monic : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral T)
  have hq0 : q ≠ 0 := fun hq => by rw [hq, mul_zero] at hP_mul; exact hP_monic.ne_zero hP_mul
  have hq_monic : q.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hP_mul
    rw [hP_monic.leadingCoeff, leadingCoeff_mul, hQ_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hq_deg : q.degree < P.degree := by
    rw [hP_mul, Polynomial.degree_mul, Polynomial.degree_eq_natDegree hQ_monic.ne_zero, hQ_natDeg,
      Polynomial.degree_eq_natDegree hq0, ← Nat.cast_add, Nat.cast_lt]; omega
  obtain ⟨w, hw⟩ : ∃ w : V, Polynomial.aeval T q w ≠ 0 := by
    by_contra! h; exact absurd (minpoly.min ℝ T hq_monic (LinearMap.ext h)) (not_le_of_gt hq_deg)
  let x := Polynomial.aeval T q w
  have hxQ : Polynomial.aeval T Q x = 0 := by
    change Polynomial.aeval T Q (Polynomial.aeval T q w) = 0
    rw [← mul_apply_eq_comp, ← map_mul, ← hP_mul]
    exact congrFun (congrArg DFunLike.coe (minpoly.aeval ℝ T)) w
  have hTxx : T (T x) - (2 * a) • T x + (a ^ 2 + b ^ 2) • x = 0 := by
    have h1 : (T * T) x = T (T x) := rfl
    have h2 : ((a • (1 : V →ₗ[ℝ] V) + a • (1 : V →ₗ[ℝ] V)) * T) x = (2 * a) • T x := by
      change a • T x + a • T x = (2 * a) • T x; module
    have h3 : (a • (1 : V →ₗ[ℝ] V) * (a • (1 : V →ₗ[ℝ] V)) +
        b • (1 : V →ₗ[ℝ] V) * (b • (1 : V →ₗ[ℝ] V))) x = (a ^ 2 + b ^ 2) • x := by
      change a • a • x + b • b • x = (a ^ 2 + b ^ 2) • x; module
    rw [← h1, ← h2, ← h3, ← hxQ]; simp [Q, two_mul, sq]
  let y := b⁻¹ • (a • x - T x)
  refine ⟨x, y, hw, ?_, ?_⟩
  · dsimp only [y]; rw [smul_smul, mul_inv_cancel₀ hz_im, one_smul]; module
  · have hTTx : T (T x) = (2 * a) • T x - (a ^ 2 + b ^ 2) • x := by
      rw [← sub_eq_zero]; convert hTxx using 1; module
    simp only [y, map_smul, map_sub, hTTx]
    have h1 : b⁻¹ • (a • T x - ((2 * a) • T x - (a ^ 2 + b ^ 2) • x)) =
        (b⁻¹ * (a ^ 2 + b ^ 2)) • x - (b⁻¹ * a) • T x := by module
    have h2 : b • x + a • (b⁻¹ • (a • x - T x)) =
        (b + a * b⁻¹ * a) • x - (a * b⁻¹) • T x := by module
    rw [h1, h2]; congr 1
    · congr 1; field_simp; ring
    · congr 1; ring

omit [FiniteDimensional ℝ V] in
private lemma minpoly_ne_one_of_pos (hV : 0 < Module.finrank ℝ V) (T : V →ₗ[ℝ] V) :
    minpoly ℝ T ≠ 1 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hV
  intro h1
  have haeval := minpoly.aeval ℝ T; change Polynomial.aeval T (minpoly ℝ T) = 0 at haeval
  rw [h1, map_one] at haeval
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact hv (by simpa using congrFun (congrArg DFunLike.coe haeval) v)

lemma exists_eigenvector_or_complex_plane (hV : 0 < Module.finrank ℝ V) (f : V →ₗ[ℝ] V) :
    (∃ (μ : ℝ) (v : V), v ≠ 0 ∧ f v = μ • v) ∨
      (∃ (a b : ℝ) (x y : V), b ≠ 0 ∧ x ≠ 0 ∧ f x = a • x - b • y ∧ f y = b • x + a • y) := by
  open Polynomial in
  let P := minpoly ℝ f
  have hP_monic : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral f)
  have hP_pos : 0 < P.natDegree := hP_monic.natDegree_pos.mpr (minpoly_ne_one_of_pos hV f)
  let Pℂ := P.map (algebraMap ℝ ℂ)
  have hPℂ_deg : Pℂ.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (hP_monic.map (algebraMap ℝ ℂ)).ne_zero,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
    exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hP_pos)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root Pℂ hPℂ_deg
  rw [Polynomial.IsRoot, Polynomial.eval_map] at hz
  by_cases hzim : z.im = 0
  · left
    have hroot : P.IsRoot z.re := by
      rw [Polynomial.IsRoot, ← (algebraMap ℝ ℂ).injective.eq_iff, map_zero]
      have hz_eq : (algebraMap ℝ ℂ) z.re = z := Complex.ext rfl hzim.symm
      calc (algebraMap ℝ ℂ) (P.eval z.re)
          = P.eval₂ (algebraMap ℝ ℂ) ((algebraMap ℝ ℂ) z.re) := by
              simp [Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range]
        _ = P.eval₂ (algebraMap ℝ ℂ) z := by rw [hz_eq]
        _ = 0 := hz
    obtain ⟨v, hv1, hv0⟩ := (Module.End.hasEigenvalue_of_isRoot hroot).exists_hasEigenvector
    exact ⟨z.re, v, hv0, Module.End.mem_eigenspace_iff.mp hv1⟩
  · right
    obtain ⟨x, y, hx0, hfx, hfy⟩ := exists_complex_plane_of_minpoly_root f z hz hzim
    exact ⟨z.re, z.im, x, y, hzim, hx0, hfx, hfy⟩

lemma exists_pow_eq_zero_of_no_nonzero_eigenvalue (hV : 0 < Module.finrank ℝ V)
    (T : V →ₗ[ℝ] V) (hReal : ∀ μ : ℝ, Module.End.HasEigenvalue T μ → μ = 0)
    (hComplex : ¬ ∃ (a b : ℝ) (x y : V),
      b ≠ 0 ∧ x ≠ 0 ∧ T x = a • x - b • y ∧ T y = b • x + a • y) :
    ∃ m : ℕ, 0 < m ∧ T ^ m = 0 := by
  open Polynomial in
  let P := minpoly ℝ T
  have hP_monic : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral T)
  let Pℂ := P.map (algebraMap ℝ ℂ)
  have hPℂ_monic : Pℂ.Monic := hP_monic.map (algebraMap ℝ ℂ)
  have hroots : ∀ z ∈ Pℂ.roots, z = 0 := by
    intro z hz
    rw [Polynomial.mem_roots hPℂ_monic.ne_zero, Polynomial.IsRoot, Polynomial.eval_map] at hz
    by_cases hzim : z.im = 0
    · have hroot : P.IsRoot z.re := by
        rw [Polynomial.IsRoot, ← (algebraMap ℝ ℂ).injective.eq_iff, map_zero]
        have hz_eq : (algebraMap ℝ ℂ) z.re = z := Complex.ext rfl hzim.symm
        calc (algebraMap ℝ ℂ) (P.eval z.re)
            = P.eval₂ (algebraMap ℝ ℂ) ((algebraMap ℝ ℂ) z.re) := by
                simp [Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range]
          _ = P.eval₂ (algebraMap ℝ ℂ) z := by rw [hz_eq]
          _ = 0 := hz
      exact Complex.ext (hReal z.re (Module.End.hasEigenvalue_of_isRoot hroot)) hzim
    · obtain ⟨x, y, hx0, hTx, hTy⟩ := exists_complex_plane_of_minpoly_root T z hz hzim
      exact False.elim (hComplex ⟨z.re, z.im, x, y, hzim, hx0, hTx, hTy⟩)
  have hsp : Pℂ.Splits := IsAlgClosed.splits Pℂ
  have hPℂ_eq : Pℂ = X ^ Pℂ.natDegree := by
    have hrep : Pℂ.roots = Multiset.replicate Pℂ.natDegree 0 :=
      Multiset.eq_replicate.mpr ⟨hsp.natDegree_eq_card_roots.symm, hroots⟩
    have hprod := hsp.eq_prod_roots
    rw [hPℂ_monic.leadingCoeff, C_1, one_mul, hrep, Multiset.map_replicate, C_0, sub_zero,
      Multiset.prod_replicate] at hprod
    exact hprod
  have hP_eq : P = X ^ P.natDegree := by
    apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
    rw [Polynomial.map_pow, Polynomial.map_X,
      ← Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
    exact hPℂ_eq
  refine ⟨P.natDegree, hP_monic.natDegree_pos.mpr (minpoly_ne_one_of_pos hV T), ?_⟩
  have haeval := minpoly.aeval ℝ T; change Polynomial.aeval T P = 0 at haeval
  rwa [hP_eq, map_pow, Polynomial.aeval_X] at haeval

lemma exists_hyperbolicPlane_of_complex_plane (g : LinearMap.BilinForm ℝ V)
    (hgSymm : g.IsSymm) (hgNd : g.Nondegenerate) (hgSig : _root_.sigNeg g.toQuadraticMap = 1)
    (f : V →ₗ[ℝ] V) (hf : ∀ u v, g (f u) v = g u (f v))
    {a b : ℝ} (hb : b ≠ 0) {x y : V} (hx0 : x ≠ 0)
    (hfx : f x = a • x - b • y) (hfy : f y = b • x + a • y) :
    ∃ (e eb : V) (b' : ℝ),
      b' ≠ 0 ∧ Submodule.span ℝ {e, eb} ≤ Submodule.span ℝ {x, y} ∧
      g e e = 0 ∧ g eb eb = 0 ∧ g e eb = 1 ∧ f e = a • e - b' • eb ∧ f eb = b' • e + a • eb := by
  have hxy_li : LinearIndependent ℝ ![x, y] := by
    refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
    have h0v : ![x, y] 0 = x := rfl; have h1v : ![x, y] 1 = y := rfl
    rw [Fin.sum_univ_two, h0v, h1v] at hc
    have hfc : f (c 0 • x + c 1 • y) = 0 := by rw [hc, map_zero]
    rw [map_add, map_smul, map_smul, hfx, hfy] at hfc
    have hcomb : b • (c 1 • x - c 0 • y) = 0 := by
      calc b • (c 1 • x - c 0 • y)
          = (c 0 • (a • x - b • y) + c 1 • (b • x + a • y)) - a • (c 0 • x + c 1 • y) := by module
        _ = 0 - a • 0 := by rw [hfc, hc]
        _ = 0 := by simp
    have hc_orth : c 1 • x - c 0 • y = 0 := (smul_eq_zero.mp hcomb).resolve_left hb
    have hx_zero : (c 0 ^ 2 + c 1 ^ 2) • x = 0 := by
      have hcomb2 : c 0 • (c 0 • x + c 1 • y) + c 1 • (c 1 • x - c 0 • y) =
          (c 0 ^ 2 + c 1 ^ 2) • x := by module
      rw [hc, hc_orth, smul_zero, smul_zero, add_zero] at hcomb2; exact hcomb2.symm
    have hc01 : c 0 ^ 2 + c 1 ^ 2 = 0 := (smul_eq_zero.mp hx_zero).resolve_right hx0
    intro i; fin_cases i
    · exact (by nlinarith : c 0 = 0)
    · exact (by nlinarith : c 1 = 0)
  have hyy_eq : ∀ {u v : V}, f u = a • u - b • v → f v = b • u + a • v → g v v = -g u u := by
    intro u v hfu hfv; have h := hf u v; rw [hfu, hfv] at h
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul] at h
    exact eq_neg_of_add_eq_zero_right
      ((mul_eq_zero.mp (by linear_combination -h : b * (g u u + g v v) = 0)).resolve_left hb)
  let xRot : ℝ → V := fun t => (1 - t) • x + t • y
  let yRot : ℝ → V := fun t => -t • x + (1 - t) • y
  let φ : ℝ → ℝ := fun t => g (xRot t) (yRot t)
  have hφ_cont : Continuous φ := by
    have hφ_eq : φ = fun t => (1 - t) * (-t) * g x x + (1 - t) * (1 - t) * g x y +
        t * (-t) * g y x + t * (1 - t) * g y y := by
      ext t; simp only [φ, xRot, yRot, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul]; ring
    rw [hφ_eq]; fun_prop
  have hφ0 : φ 0 = g x y := by simp [φ, xRot, yRot]
  have hφ1 : φ 1 = -g x y := by simp [φ, xRot, yRot, hgSymm.eq y x]
  obtain ⟨t, -, ht⟩ : ∃ t ∈ Set.Icc (0 : ℝ) 1, φ t = 0 := by
    rcases le_total 0 (g x y) with hpos | hneg
    · exact intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hφ_cont.continuousOn
        ⟨by linarith, by linarith⟩
    · exact intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hφ_cont.continuousOn
        ⟨by linarith, by linarith⟩
  let x₁ := xRot t; let y₁ := yRot t
  have hx₁_sp : x₁ ∈ Submodule.span ℝ {x, y} :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hy₁_sp : y₁ ∈ Submodule.span ℝ {x, y} :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hfx₁ : f x₁ = a • x₁ - b • y₁ := by
    simp only [x₁, y₁, xRot, yRot, map_add, map_smul, hfx, hfy]; module
  have hfy₁ : f y₁ = b • x₁ + a • y₁ := by
    simp only [x₁, y₁, xRot, yRot, map_add, map_smul, hfx, hfy]; module
  have hx₁y₁ : g x₁ y₁ = 0 := ht
  have hy₁y₁ : g y₁ y₁ = -g x₁ x₁ := hyy_eq hfx₁ hfy₁
  have hx₁y₁_li : LinearIndependent ℝ ![x₁, y₁] := by
    refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
    have h0v : ![x₁, y₁] 0 = x₁ := rfl; have h1v : ![x₁, y₁] 1 = y₁ := rfl
    rw [Fin.sum_univ_two, h0v, h1v] at hc
    have hc' : ((1 - t) * c 0 - t * c 1) • x + (t * c 0 + (1 - t) * c 1) • y = 0 := by
      convert hc using 1; simp only [x₁, y₁, xRot, yRot]; module
    have h0 := Fintype.linearIndependent_iff.mp hxy_li
      ![(1 - t) * c 0 - t * c 1, t * c 0 + (1 - t) * c 1]
      (by simpa [Fin.sum_univ_two] using hc')
    have hu0 : (1 - t) * c 0 - t * c 1 = 0 := h0 0
    have hu1 : t * c 0 + (1 - t) * c 1 = 0 := h0 1
    have hpos : 0 < (1 - t) ^ 2 + t ^ 2 := by nlinarith
    intro i; fin_cases i
    · exact (mul_eq_zero.mp (by linear_combination (1 - t) * hu0 + t * hu1 :
        ((1 - t) ^ 2 + t ^ 2) * c 0 = 0)).resolve_left hpos.ne'
    · exact (mul_eq_zero.mp (by linear_combination -t * hu0 + (1 - t) * hu1 :
        ((1 - t) ^ 2 + t ^ 2) * c 1 = 0)).resolve_left hpos.ne'
  have hx₁_ne : g x₁ x₁ ≠ 0 := fun h0 =>
    not_linearIndependent_of_ortho_null g hgSymm hgNd hgSig h0 (by rw [hy₁y₁, h0, neg_zero])
      hx₁y₁ hx₁y₁_li
  obtain ⟨x₂, y₂, hx₂_sp, hy₂_sp, hx₂_pos, hx₂y₂, hy₂y₂, hfx₂, hfy₂⟩ :
      ∃ x₂ y₂ : V, x₂ ∈ Submodule.span ℝ {x, y} ∧ y₂ ∈ Submodule.span ℝ {x, y} ∧
        0 < g x₂ x₂ ∧ g x₂ y₂ = 0 ∧ g y₂ y₂ = -g x₂ x₂ ∧
        f x₂ = a • x₂ - b • y₂ ∧ f y₂ = b • x₂ + a • y₂ := by
    rcases hx₁_ne.lt_or_gt with hneg | hpos
    · refine ⟨y₁, -x₁, hy₁_sp, Submodule.neg_mem _ hx₁_sp, by linarith,
        by simp [hgSymm.eq y₁ x₁, hx₁y₁], by simp [hy₁y₁],
        by rw [hfy₁]; module, by rw [map_neg, hfx₁]; module⟩
    · exact ⟨x₁, y₁, hx₁_sp, hy₁_sp, hpos, hx₁y₁, hy₁y₁, hfx₁, hfy₁⟩
  let r := (Real.sqrt (g x₂ x₂))⁻¹
  have hr_sq : r ^ 2 * g x₂ x₂ = 1 := by
    rw [inv_pow, Real.sq_sqrt hx₂_pos.le, inv_mul_cancel₀ hx₂_pos.ne']
  let u' := r • x₂; let v' := r • y₂
  have hu'u' : g u' u' = 1 := by
    simp only [u', map_smul, LinearMap.smul_apply, smul_eq_mul]; linear_combination hr_sq
  have hv'v' : g v' v' = -1 := by
    simp only [v', map_smul, LinearMap.smul_apply, smul_eq_mul, hy₂y₂]; linear_combination -hr_sq
  have hu'v' : g u' v' = 0 := by
    simp only [u', v', map_smul, LinearMap.smul_apply, smul_eq_mul, hx₂y₂, mul_zero]
  have hv'u' : g v' u' = 0 := hgSymm.eq u' v' ▸ hu'v'
  let s := (Real.sqrt 2)⁻¹
  have hs_sq : s ^ 2 * 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), inv_mul_cancel₀ (by norm_num)]
  let e := s • (u' + v'); let eb := s • (u' - v')
  refine ⟨e, eb, -b, neg_ne_zero.mpr hb, Submodule.span_le.mpr ?_,
    by simp only [e, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
      hu'u', hv'v', hu'v', hv'u']; ring,
    by simp only [eb, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
      hu'u', hv'v', hu'v', hv'u']; ring,
    by simp only [e, eb, map_smul, map_add, map_sub, LinearMap.smul_apply, LinearMap.add_apply,
      smul_eq_mul, hu'u', hv'v', hu'v', hv'u']; linear_combination hs_sq,
    by simp only [e, eb, u', v', map_smul, map_add, hfx₂, hfy₂]; module,
    by simp only [e, eb, u', v', map_smul, map_sub, hfx₂, hfy₂]; module⟩
  rintro z (rfl | rfl)
  · exact Submodule.smul_mem _ _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ hx₂_sp) (Submodule.smul_mem _ _ hy₂_sp))
  · exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.smul_mem _ _ hx₂_sp) (Submodule.smul_mem _ _ hy₂_sp))

omit [FiniteDimensional ℝ V] in
lemma witt2_span_invariant (f : V →ₗ[ℝ] V) (e eb : V)
    (hfe : f e ∈ Submodule.span ℝ (Set.range ![e, eb]))
    (hfeb : f eb ∈ Submodule.span ℝ (Set.range ![e, eb])) :
    ∀ z ∈ Submodule.span ℝ (Set.range ![e, eb]),
      f z ∈ Submodule.span ℝ (Set.range ![e, eb]) := by
  intro z hz; rw [range_fin2] at hz; obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hz
  rw [map_add, map_smul, map_smul]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hfe) (Submodule.smul_mem _ _ hfeb)

lemma exists_zzNormalForm_of_complex_plane (g : LinearMap.BilinForm ℝ V)
    (hgSymm : g.IsSymm) (hgNd : g.Nondegenerate) (hgSig : _root_.sigNeg g.toQuadraticMap = 1)
    (f : V →ₗ[ℝ] V) (hf : ∀ u v, g (f u) v = g u (f v))
    {a b : ℝ} (hb : b ≠ 0) {x y : V} (hx0 : x ≠ 0)
    (hfx : f x = a • x - b • y) (hfy : f y = b • x + a • y) : IsZZNormalForm g f := by
  obtain ⟨e, eb, b', hb', _, hee, heb, heeb, hfe, hfeb⟩ :=
    exists_hyperbolicPlane_of_complex_plane g hgSymm hgNd hgSig f hf hb hx0 hfx hfy
  obtain ⟨hwli, hWNd, hWSig⟩ := witt_plane_props g hgSymm hgSig hee heb heeb
  have h1 : e ∈ Submodule.span ℝ (Set.range ![e, eb]) := Submodule.subset_span ⟨0, rfl⟩
  have h2 : eb ∈ Submodule.span ℝ (Set.range ![e, eb]) := Submodule.subset_span ⟨1, rfl⟩
  have hWinv := witt2_span_invariant f e eb
    (by rw [hfe]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2))
    (by rw [hfeb]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2))
  obtain ⟨hn2, u, α, hli, hsp, huu, huw, hfu⟩ :=
    extend_lorentz_block g hgSymm hgNd hgSig f hf ![e, eb] hwli hWinv hWNd hWSig
  exact ⟨hn2, u, e, eb, α, a, b', hb', hli, hsp, huu,
    fun i => ⟨huw i 0, huw i 1⟩, hee, heb, heeb, hfu, hfe, hfeb⟩


end ClassificationHelpers

end Papers.arxiv_2402_16381
