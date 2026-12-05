module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrique Vitório,
   "The Spectral Flow of a Restriction to a Subspace and the Maslov Indices in a
   Symplectic Reduction", arXiv:2410.06930 (2026-06-24),
   https://arxiv.org/abs/2410.06930. Original paper copyright (c) 2024-2026
   Henrique Vitório, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import PaperLib.Analysis.Spectral.HilbertInertia
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Order.Separable

/-!
# Spectral Symmetries and Orthogonal Subspace Rotations on Separable Hilbert Spaces

Supplies the functional-calculus retraction, countable Hilbert basis conjugacy, unitary algebra
lemmas, and explicit planar rotations between isometric orthogonal closed subspaces used to prove
path-connectedness of strongly indefinite invertible self-adjoint operators in
`Papers.arxiv_2410_06930.UnitaryConnected`.

## Main declarations

* `exists_hilbertBasis_nat`: every separable infinite-dimensional real Hilbert space admits a
  Hilbert basis indexed by `ℕ`.
* `cfc_retraction_to_symmetry`: straight-line retraction in `GL(H) ∩ ℱ̂_*(H)` from `A` to the
  involutive symmetry `cfc sgn A`.
* `symmetry_unitary_conjugacy`: any two strongly indefinite self-adjoint symmetries on a separable
  real Hilbert space are unitarily conjugate.
* `UnitarySet`, `rotSub`, `rotSub_properties`: explicit unitary path rotating an orthogonal pair
  of closed subspaces `(M, N)` along a linear isometry `J : M ≃ₗᵢ[ℝ] N`.

## Source correspondence

Supports the path-connectedness ingredient cited in `sectionproof` (`lemmanondegenerate`) of
`Spectralflow_Maslovreduction.tex`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2410_06930

open Module Submodule Topology TopologicalSpace Filter ContinuousLinearMap
open scoped InnerProductSpace ENNReal

section SeparableCountableBasis

lemma not_finiteDimensional_of_negInertia_eq_top {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : H →L[ℝ] H} (hneg : A.negInertia = ⊤) :
    ¬ FiniteDimensional ℝ H := by
  intro _
  have hle : A.negInertia ≤ (Module.finrank ℝ H : ℕ∞) := negInertia_eq_iSup A ▸
    iSup₂_le fun V _ ↦ iSup_le fun _ ↦ Nat.cast_le.mpr (Submodule.finrank_le V)
  rw [hneg, top_le_iff] at hle
  exact ENat.natCast_ne_top _ hle

lemma separableSpace_submodule {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [SeparableSpace H] (G : Submodule ℝ H) :
    SeparableSpace G :=
  inferInstanceAs (SeparableSpace (G : Set H))

theorem exists_hilbertBasis_nat {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G] [SeparableSpace G]
    (hinf : ¬ FiniteDimensional ℝ G) :
    Nonempty (HilbertBasis ℕ ℝ G) := by
  classical
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℝ G
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense G
  have hdist {x y : G} (hx : x ∈ w) (hy : y ∈ w) (hne : x ≠ y) :
      (1 : ℝ) < dist x y := by
    have ho := b.orthonormal
    have hn : ∀ z ∈ w, ‖z‖ = 1 := fun z hz ↦ by simpa [hb] using ho.1 ⟨z, hz⟩
    have hin : ⟪x, y⟫_ℝ = 0 := by
      have h0 := ho.2 (by exact fun h ↦ hne (congrArg Subtype.val h) :
        (⟨x, hx⟩ : w) ≠ ⟨y, hy⟩)
      simpa [hb] using h0
    have hin' : ⟪y, x⟫_ℝ = 0 := (real_inner_comm x y).symm ▸ hin
    have hsq : dist x y ^ 2 = 2 := by
      rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
        inner_sub_right, hin, hin', real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        hn x hx, hn y hy]
      ring
    nlinarith [dist_nonneg (x := x) (y := y)]
  have hchoose : ∀ x : w, ∃ d : D, dist (x : G) d < 1 / 2 := fun x ↦ by
    obtain ⟨d, hdD, hdx⟩ := Metric.mem_closure_iff.mp (hDd.closure_eq ▸ Set.mem_univ (x : G))
      (1 / 2) (by norm_num)
    exact ⟨⟨d, hdD⟩, hdx⟩
  choose f hf using hchoose
  have hfinj : Function.Injective f := fun x y hxy ↦ by
    by_contra hne
    have h1 := hdist x.2 y.2 (fun h ↦ hne (Subtype.ext h))
    have h2 : dist (x : G) (y : G) ≤ dist (x : G) (f x) + dist (y : G) (f y) := by
      calc dist (x : G) (y : G) ≤ dist (x : G) (f x) + dist (f x : G) (y : G) :=
            dist_triangle _ _ _
        _ = dist (x : G) (f x) + dist (y : G) (f y) := by rw [hxy, dist_comm (f y : G) (y : G)]
    linarith [hf x, hf y]
  have : Countable D := hDc.to_subtype
  have : Countable w := hfinj.countable
  have : Infinite w := not_finite_iff_infinite.mp fun hfin ↦ by
    have hfinSpan : FiniteDimensional ℝ ↥(Submodule.span ℝ w) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_coe_iff.mpr hfin)
    have hcl := (Submodule.span ℝ w).isClosed_of_finiteDimensional
    have hsp : Submodule.span ℝ w = ⊤ := by
      have hd := b.dense_span
      have hr : Set.range (b : w → G) = w := by rw [hb]; exact Subtype.range_coe
      simpa only [hr, hcl.submodule_topologicalClosure_eq] using hd
    have htop_fin : FiniteDimensional ℝ ↥(⊤ : Submodule ℝ G) := hsp ▸ hfinSpan
    exact hinf Submodule.topEquiv.finiteDimensional
  obtain ⟨e⟩ := nonempty_denumerable w
  let e' : w ≃ ℕ := Denumerable.eqv w
  let v : ℕ → G := fun n ↦ ((e'.symm n : w) : G)
  have hv_orth : Orthonormal ℝ v := by
    have hbo : Orthonormal ℝ (fun x : w ↦ (x : G)) := by simpa [hb] using b.orthonormal
    exact hbo.comp e'.symm e'.symm.injective
  have hv_span : ⊤ ≤ (Submodule.span ℝ (Set.range v)).topologicalClosure := by
    have hr : Set.range v = Set.range (b : w → G) := by
      rw [hb, Subtype.range_coe]
      ext x
      simp only [Set.mem_range, v]
      exact ⟨fun ⟨n, hn⟩ ↦ hn ▸ (e'.symm n).2, fun hx ↦ ⟨e' ⟨x, hx⟩, by simp⟩⟩
    rw [hr, b.dense_span]
  exact ⟨HilbertBasis.mk hv_orth hv_span⟩

end SeparableCountableBasis

section CFCRetraction

lemma cfc_retraction_to_symmetry {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →L[ℝ] H}
    (hA_sa : IsSelfAdjoint A) (hA_inv : A.IsInvertible)
    (hA_neg : A.negInertia = ⊤) (hA_pos : A.posInertia = ⊤) :
    let sgn : ℝ → ℝ := fun x ↦ if 0 < x then 1 else -1
    let S : H →L[ℝ] H := cfc sgn A
    IsSelfAdjoint S ∧ S * S = 1 ∧
      JoinedIn {T : H →L[ℝ] H | IsSelfAdjoint T ∧ T.IsInvertible} A S ∧
      ¬ FiniteDimensional ℝ ↥(1 - S).ker ∧
      ¬ FiniteDimensional ℝ ↥(1 + S).ker := by
  intro sgn S
  obtain ⟨eA, heA⟩ := hA_inv
  have h0 : (0 : ℝ) ∉ spectrum ℝ A := by
    rw [← heA]
    exact (spectrum.zero_notMem_iff ℝ).mpr ((ContinuousLinearEquiv.unitsEquiv ℝ H).symm eA).isUnit
  have h_piece_cont (c₁ c₂ : ℝ) (g : ℝ → ℝ)
      (hg1 : ∀ x, 0 < x → g x = c₁) (hg2 : ∀ x, x < 0 → g x = c₂) :
      ContinuousOn g (spectrum ℝ A) :=
    (ContinuousOn.union_of_isOpen (continuousOn_const.congr fun x hx ↦ hg1 x hx)
      (continuousOn_const.congr fun x hx ↦ hg2 x hx) isOpen_Ioi isOpen_Iio).mono fun x hx ↦ by
      rcases lt_or_gt_of_ne (show x ≠ 0 from fun h ↦ h0 (h ▸ hx)) with h | h
      exacts [Or.inr h, Or.inl h]
  have hsgn_cont : ContinuousOn sgn (spectrum ℝ A) :=
    h_piece_cont 1 (-1) sgn
      (fun _ h ↦ ite_eq_left_iff.mpr fun hn ↦ (hn h).elim)
      (fun _ h ↦ ite_eq_right_iff.mpr fun hp ↦ (not_lt_of_gt h hp).elim)
  have hS_sa : IsSelfAdjoint S := cfc_predicate sgn A
  have hSS : S * S = 1 := by
    rw [← cfc_mul (a := A) sgn sgn hsgn_cont hsgn_cont, ← cfc_one (R := ℝ) A]
    refine cfc_congr fun x _ ↦ ?_
    dsimp only [Pi.mul_apply, Pi.one_apply, sgn]; split_ifs <;> norm_num
  have hpath : JoinedIn {T : H →L[ℝ] H | IsSelfAdjoint T ∧ T.IsInvertible} A S := by
    let γ : ℝ → H →L[ℝ] H := fun t ↦ (1 - t) • A + t • S
    refine JoinedIn.ofLine (f := γ) ?_
      (by simp only [γ, sub_zero, one_smul, zero_smul, add_zero])
      (by simp only [γ, sub_self, zero_smul, one_smul, zero_add]) ?_
    · exact ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const) |>.continuousOn
    · rintro _ ⟨t, ht, rfl⟩
      have hT_sa : IsSelfAdjoint (γ t) := by
        rw [isSelfAdjoint_iff', map_add, map_smul, map_smul, hA_sa.adjoint_eq, hS_sa.adjoint_eq]
      let f : ℝ → ℝ := fun x ↦ (1 - t) * x + t * sgn x
      have hf_cont : ContinuousOn f (spectrum ℝ A) :=
        (continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul hsgn_cont)
      have hγ_cfc : γ t = cfc f A := by
        dsimp only [γ, f, S]
        rw [cfc_add (a := A) (fun x ↦ (1 - t) * x) (fun x ↦ t * sgn x)
            (continuousOn_const.mul continuousOn_id) (continuousOn_const.mul hsgn_cont),
          cfc_const_mul (a := A) (1 - t) (fun x : ℝ ↦ x) continuousOn_id,
          show cfc (fun x : ℝ ↦ x) A = A from cfc_id ℝ A,
          cfc_const_mul (a := A) t sgn hsgn_cont]
      have h0_notMem : (0 : ℝ) ∉ spectrum ℝ (γ t) := by
        rw [hγ_cfc, cfc_map_spectrum (R := ℝ) f A hA_sa hf_cont]
        rintro ⟨x, hx, hfx⟩
        rcases lt_or_gt_of_ne (show x ≠ 0 from fun h ↦ h0 (h ▸ hx)) with h | h
        · have hsx : sgn x = -1 := ite_eq_right_iff.mpr fun hp ↦ (not_lt_of_gt h hp).elim
          have hf_lt : f x < 0 := by
            dsimp only [f]; rw [hsx]
            rcases eq_or_lt_of_le ht.2 with rfl | ht1
            · linarith
            · have : (1 - t) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) h.le
              rcases eq_or_lt_of_le ht.1 with rfl | ht0 <;> linarith
          linarith
        · have hsx : sgn x = 1 := ite_eq_left_iff.mpr fun hn ↦ (hn h).elim
          have hf_gt : 0 < f x := by
            dsimp only [f]; rw [hsx]
            rcases eq_or_lt_of_le ht.1 with rfl | ht0
            · linarith
            · have : 0 ≤ (1 - t) * x := mul_nonneg (sub_nonneg.mpr ht.2) h.le
              linarith
          linarith
      obtain ⟨u, hu⟩ := (spectrum.zero_notMem_iff ℝ).mp h0_notMem
      exact ⟨hT_sa, ⟨ContinuousLinearEquiv.unitsEquiv ℝ H u, by
        ext x; exact DFunLike.congr_fun hu x⟩⟩
  let χp : ℝ → ℝ := fun x ↦ if 0 < x then 1 else 0
  let χm : ℝ → ℝ := fun x ↦ if x < 0 then 1 else 0
  have hχp_cont : ContinuousOn χp (spectrum ℝ A) :=
    h_piece_cont 1 0 χp
      (fun _ h ↦ ite_eq_left_iff.mpr fun hn ↦ (hn h).elim)
      (fun _ h ↦ ite_eq_right_iff.mpr fun hp ↦ (not_lt_of_gt h hp).elim)
  have hχm_cont : ContinuousOn χm (spectrum ℝ A) :=
    h_piece_cont 0 1 χm
      (fun _ h ↦ ite_eq_right_iff.mpr fun hn ↦ (not_lt_of_gt h hn).elim)
      (fun _ h ↦ ite_eq_left_iff.mpr fun hp ↦ (hp h).elim)
  let Pp : H →L[ℝ] H := cfc χp A
  let Pm : H →L[ℝ] H := cfc χm A
  have hsum1 : Pp + Pm = 1 := by
    rw [← cfc_add (a := A) χp χm hχp_cont hχm_cont, ← cfc_one (R := ℝ) A]
    refine cfc_congr fun x hx ↦ ?_
    rcases lt_or_gt_of_ne (show x ≠ 0 from fun h ↦ h0 (h ▸ hx)) with h | h <;>
      simp [χp, χm, h, not_lt_of_gt h]
  have hPpPm : Pp * Pm = 0 := by
    rw [← cfc_mul (a := A) χp χm hχp_cont hχm_cont, ← cfc_zero (R := ℝ) A]
    refine cfc_congr fun x _ ↦ ?_
    dsimp only [Pi.mul_apply, Pi.zero_apply, χp, χm]
    split_ifs <;> [linarith; norm_num; norm_num; norm_num]
  have hPmPp : Pm * Pp = 0 := by
    rw [← cfc_mul (a := A) χm χp hχm_cont hχp_cont, ← cfc_zero (R := ℝ) A]
    refine cfc_congr fun x _ ↦ ?_
    dsimp only [Pi.mul_apply, Pi.zero_apply, χp, χm]
    split_ifs <;> [linarith; norm_num; norm_num; norm_num]
  have hS_sub : S = Pp - Pm := by
    dsimp only [S, Pp, Pm]
    rw [← cfc_sub (a := A) χp χm hχp_cont hχm_cont]
    refine cfc_congr fun x hx ↦ ?_
    rcases lt_or_gt_of_ne (show x ≠ 0 from fun h ↦ h0 (h ▸ hx)) with h | h <;>
      simp [sgn, χp, χm, h, not_lt_of_gt h]
  have h1mS : 1 - S = (2 : ℝ) • Pm := by rw [← hsum1, hS_sub, two_smul]; abel
  have h1pS : 1 + S = (2 : ℝ) • Pp := by rw [← hsum1, hS_sub, two_smul]; abel
  have hPp_nonneg (v : H) : 0 ≤ ⟪Pp v, A (Pp v)⟫_ℝ := by
    have hP_sa : IsSelfAdjoint Pp := cfc_predicate χp A
    have hle : (0 : H →L[ℝ] H) ≤ Pp * A * Pp := by
      have heq : cfc (fun x ↦ χp x * id x * χp x) A = Pp * A * Pp := by
        rw [cfc_mul (a := A) (fun x ↦ χp x * id x) χp (hχp_cont.mul continuousOn_id) hχp_cont,
          cfc_mul (a := A) χp id hχp_cont continuousOn_id, cfc_id ℝ A]
      rw [← heq, ← cfc_zero (R := ℝ) A]
      refine cfc_mono (fun x _ ↦ ?_) continuousOn_const
        ((hχp_cont.mul continuousOn_id).mul hχp_cont)
      dsimp only [Pi.zero_apply, χp]; split_ifs with h
      · dsimp only [id]; positivity
      · simp
    have hpos := (nonneg_iff_isPositive.mp hle).re_inner_nonneg_left v
    change 0 ≤ ⟪(Pp * A * Pp) v, v⟫_ℝ at hpos
    have heq_in : ⟪(Pp * A * Pp) v, v⟫_ℝ = ⟪Pp v, A (Pp v)⟫_ℝ := by
      change ⟪Pp (A (Pp v)), v⟫_ℝ = _
      nth_rw 1 [← hP_sa.adjoint_eq]
      rw [adjoint_inner_left, real_inner_comm]
    exact heq_in ▸ hpos
  have hPm_nonpos (v : H) : ⟪Pm v, A (Pm v)⟫_ℝ ≤ 0 := by
    have hP_sa : IsSelfAdjoint Pm := cfc_predicate χm A
    have hle : Pm * A * Pm ≤ (0 : H →L[ℝ] H) := by
      have heq : cfc (fun x ↦ χm x * id x * χm x) A = Pm * A * Pm := by
        rw [cfc_mul (a := A) (fun x ↦ χm x * id x) χm (hχm_cont.mul continuousOn_id) hχm_cont,
          cfc_mul (a := A) χm id hχm_cont continuousOn_id, cfc_id ℝ A]
      rw [← heq, ← cfc_zero (R := ℝ) A]
      refine cfc_mono (fun x _ ↦ ?_) ((hχm_cont.mul continuousOn_id).mul hχm_cont)
        continuousOn_const
      dsimp only [Pi.zero_apply, χm]; split_ifs with h
      · have : (1 : ℝ) * id x * 1 = x := by simp
        linarith
      · simp
    have hneg := (nonneg_iff_isPositive.mp (sub_nonneg.mpr hle)).re_inner_nonneg_left v
    simp only [RCLike.re_to_real, zero_sub, neg_apply, inner_neg_left, neg_nonneg] at hneg
    change ⟪(Pm * A * Pm) v, v⟫_ℝ ≤ 0 at hneg
    have heq_in : ⟪(Pm * A * Pm) v, v⟫_ℝ = ⟪Pm v, A (Pm v)⟫_ℝ := by
      change ⟪Pm (A (Pm v)), v⟫_ℝ = _
      nth_rw 1 [← hP_sa.adjoint_eq]
      rw [adjoint_inner_left, real_inner_comm]
    exact heq_in ▸ hneg
  have hinf_pos : ¬ FiniteDimensional ℝ ↥(1 - S).ker := by
    intro hfin
    set n := Module.finrank ℝ ↥(1 - S).ker
    have hgt : ¬ A.posInertia ≤ (n : ℕ∞) := by
      rw [hA_pos]; exact not_le_of_gt (ENat.natCast_lt_top n)
    rw [posInertia_le_iff] at hgt; push Not at hgt
    obtain ⟨V, _, hV_pos, hV_dim⟩ := hgt
    have hinj : Function.Injective (Pp.toLinearMap.domRestrict V) :=
      (injective_iff_map_eq_zero _).mpr fun v hv ↦ by
        by_contra hvne; have hv0 : (v : H) ≠ 0 := fun h ↦ hvne (Subtype.ext h)
        have hPmv : Pm (v : H) = (v : H) := by
          have h1 : (Pp + Pm) (v : H) = (v : H) := by rw [hsum1]; rfl
          rwa [add_apply, show Pp (v : H) = 0 from hv, zero_add] at h1
        have hle := hPm_nonpos (v : H)
        rw [hPmv, ← innerBilinForm_apply] at hle
        exact hle.not_gt (hV_pos (v : H) v.2 hv0)
    have hV_map_le : V.map Pp.toLinearMap ≤ (1 - S).ker := by
      rintro _ ⟨v, _, rfl⟩
      rw [LinearMap.mem_ker, coe_coe, h1mS, smul_apply]
      change (2 : ℝ) • ((Pm * Pp) v) = 0
      rw [hPmPp, zero_apply, smul_zero]
    have hle_fin : Module.finrank ℝ V ≤ Module.finrank ℝ ↥(1 - S).ker := by
      rw [← LinearMap.finrank_range_of_inj hinj, LinearMap.range_domRestrict]
      exact Submodule.finrank_mono hV_map_le
    exact absurd (Nat.cast_le (α := ℕ∞) |>.mpr hle_fin) (not_le_of_gt hV_dim)
  have hinf_neg : ¬ FiniteDimensional ℝ ↥(1 + S).ker := by
    intro hfin
    set n := Module.finrank ℝ ↥(1 + S).ker
    have hgt : ¬ A.negInertia ≤ (n : ℕ∞) := by
      rw [hA_neg]; exact not_le_of_gt (ENat.natCast_lt_top n)
    rw [negInertia_le_iff] at hgt; push Not at hgt
    obtain ⟨V, _, hV_neg, hV_dim⟩ := hgt
    have hinj : Function.Injective (Pm.toLinearMap.domRestrict V) :=
      (injective_iff_map_eq_zero _).mpr fun v hv ↦ by
        by_contra hvne; have hv0 : (v : H) ≠ 0 := fun h ↦ hvne (Subtype.ext h)
        have hPpv : Pp (v : H) = (v : H) := by
          have h1 : (Pp + Pm) (v : H) = (v : H) := by rw [hsum1]; rfl
          rwa [add_apply, show Pm (v : H) = 0 from hv, add_zero] at h1
        have hge := hPp_nonneg (v : H)
        rw [hPpv, ← innerBilinForm_apply] at hge
        exact hge.not_gt (hV_neg (v : H) v.2 hv0)
    have hV_map_le : V.map Pm.toLinearMap ≤ (1 + S).ker := by
      rintro _ ⟨v, _, rfl⟩
      rw [LinearMap.mem_ker, coe_coe, h1pS, smul_apply]
      change (2 : ℝ) • ((Pp * Pm) v) = 0
      rw [hPpPm, zero_apply, smul_zero]
    have hle_fin : Module.finrank ℝ V ≤ Module.finrank ℝ ↥(1 + S).ker := by
      rw [← LinearMap.finrank_range_of_inj hinj, LinearMap.range_domRestrict]
      exact Submodule.finrank_mono hV_map_le
    exact absurd (Nat.cast_le (α := ℕ∞) |>.mpr hle_fin) (not_le_of_gt hV_dim)
  exact ⟨hS_sa, hSS, hpath, hinf_pos, hinf_neg⟩

theorem symmetry_unitary_conjugacy {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] {S S' : H →L[ℝ] H}
    (hS_sa : IsSelfAdjoint S) (hSS : S * S = 1)
    (hS_pos : ¬ FiniteDimensional ℝ ↥(1 - S).ker)
    (hS_neg : ¬ FiniteDimensional ℝ ↥(1 + S).ker)
    (hS'_sa : IsSelfAdjoint S') (hS'S' : S' * S' = 1)
    (hS'_pos : ¬ FiniteDimensional ℝ ↥(1 - S').ker)
    (hS'_neg : ¬ FiniteDimensional ℝ ↥(1 + S').ker) :
    ∃ U : H ≃ₗᵢ[ℝ] H, S' = (U : H →L[ℝ] H) ∘L S ∘L (U.symm : H →L[ℝ] H) := by
  have eig_setup (T : H →L[ℝ] H) (hT_sa : IsSelfAdjoint T) (hTT : T * T = 1)
      (hT_pos : ¬ FiniteDimensional ℝ ↥(1 - T).ker)
      (hT_neg : ¬ FiniteDimensional ℝ ↥(1 + T).ker) :
      ∃ b : HilbertBasis (ℕ ⊕ ℕ) ℝ H,
        (∀ n : ℕ, T (b (Sum.inl n)) = b (Sum.inl n)) ∧
        (∀ n : ℕ, T (b (Sum.inr n)) = -b (Sum.inr n)) := by
    let Ep : Submodule ℝ H := (1 - T).ker
    let Em : Submodule ℝ H := (1 + T).ker
    have hEp_cl : IsClosed (Ep : Set H) := isClosed_singleton.preimage (1 - T).continuous
    have hEm_cl : IsClosed (Em : Set H) := isClosed_singleton.preimage (1 + T).continuous
    have : CompleteSpace Ep := hEp_cl.completeSpace_coe
    have : CompleteSpace Em := hEm_cl.completeSpace_coe
    have : SeparableSpace Ep := separableSpace_submodule Ep
    have : SeparableSpace Em := separableSpace_submodule Em
    obtain ⟨bp⟩ := exists_hilbertBasis_nat hT_pos
    obtain ⟨bm⟩ := exists_hilbertBasis_nat hT_neg
    have hTp : ∀ x ∈ Ep, T x = x := fun x hx ↦ by
      change x - T x = 0 at hx; exact (sub_eq_zero.mp hx).symm
    have hTm : ∀ x ∈ Em, T x = -x := fun x hx ↦ by
      change x + T x = 0 at hx; exact eq_neg_of_add_eq_zero_right hx
    have horth : ∀ x ∈ Ep, ∀ y ∈ Em, ⟪x, y⟫_ℝ = 0 := fun x hx y hy ↦ by
      have h1 : ⟪x, y⟫_ℝ = -⟪x, y⟫_ℝ := calc
        ⟪x, y⟫_ℝ = ⟪T x, y⟫_ℝ := by rw [hTp x hx]
        _ = ⟪x, T.adjoint y⟫_ℝ := (adjoint_inner_right T x y).symm
        _ = ⟪x, T y⟫_ℝ := by rw [hT_sa.adjoint_eq]
        _ = ⟪x, -y⟫_ℝ := by rw [hTm y hy]
        _ = -⟪x, y⟫_ℝ := inner_neg_right _ _
      linarith
    let v : ℕ ⊕ ℕ → H := Sum.elim (fun n ↦ (bp n : H)) (fun n ↦ (bm n : H))
    have hv_orth : Orthonormal ℝ v := orthonormal_iff_ite.mpr fun s t ↦ by
      rcases s with i | i <;> rcases t with j | j <;> simp only [v, Sum.elim_inl, Sum.elim_inr]
      · rw [← Submodule.coe_inner]; simpa using orthonormal_iff_ite.mp bp.orthonormal i j
      · exact horth _ (bp i).2 _ (bm j).2
      · rw [real_inner_comm]; exact horth _ (bp j).2 _ (bm i).2
      · rw [← Submodule.coe_inner]; simpa using orthonormal_iff_ite.mp bm.orthonormal i j
    have hv_bot : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro z hz
      have hzp : ∀ n, ⟪(bp n : H), z⟫_ℝ = 0 := fun n ↦
        hz _ (Submodule.subset_span ⟨Sum.inl n, rfl⟩)
      have hzm : ∀ n, ⟪(bm n : H), z⟫_ℝ = 0 := fun n ↦
        hz _ (Submodule.subset_span ⟨Sum.inr n, rfl⟩)
      let zp : H := (1 / 2 : ℝ) • (1 + T) z
      let zm : H := (1 / 2 : ℝ) • (1 - T) z
      have hzp_mem : zp ∈ Ep := by
        rw [LinearMap.mem_ker, coe_coe]; dsimp only [zp]
        rw [map_smul, show (1 - T) ((1 + T) z) = ((1 - T) * (1 + T)) z from rfl,
          show (1 - T) * (1 + T) = 1 - T * T by noncomm_ring, hTT, sub_self, zero_apply, smul_zero]
      have hzm_mem : zm ∈ Em := by
        rw [LinearMap.mem_ker, coe_coe]; dsimp only [zm]
        rw [map_smul, show (1 + T) ((1 - T) z) = ((1 + T) * (1 - T)) z from rfl,
          show (1 + T) * (1 - T) = 1 - T * T by noncomm_ring, hTT, sub_self, zero_apply, smul_zero]
      have hz_sum : z = zp + zm := by
        change z = (1 / 2 : ℝ) • (z + T z) + (1 / 2 : ℝ) • (z - T z)
        module
      have hzp0 : (⟨zp, hzp_mem⟩ : Ep) = 0 := by
        apply bp.repr.injective; ext n; rw [bp.repr_apply_apply, map_zero]
        change ⟪(bp n : H), zp⟫_ℝ = 0
        have h0 : ⟪(bp n : H), zp + zm⟫_ℝ = 0 := hz_sum ▸ hzp n
        rwa [inner_add_right, horth _ (bp n).2 _ hzm_mem, add_zero] at h0
      have hzm0 : (⟨zm, hzm_mem⟩ : Em) = 0 := by
        apply bm.repr.injective; ext n; rw [bm.repr_apply_apply, map_zero]
        change ⟪(bm n : H), zm⟫_ℝ = 0
        have h0 : ⟪(bm n : H), zp + zm⟫_ℝ = 0 := hz_sum ▸ hzm n
        have h0_comm : ⟪(bm n : H), zp⟫_ℝ = 0 := by
          rw [real_inner_comm]; exact horth _ hzp_mem _ (bm n).2
        rwa [inner_add_right, h0_comm, zero_add] at h0
      have hzp_val : zp = 0 := congrArg Subtype.val hzp0
      have hzm_val : zm = 0 := congrArg Subtype.val hzm0
      rw [hz_sum, hzp_val, hzm_val, add_zero]
    let b := HilbertBasis.mkOfOrthogonalEqBot hv_orth hv_bot
    refine ⟨b, fun n ↦ ?_, fun n ↦ ?_⟩
    · rw [HilbertBasis.coe_mkOfOrthogonalEqBot]; exact hTp _ (bp n).2
    · rw [HilbertBasis.coe_mkOfOrthogonalEqBot]; exact hTm _ (bm n).2
  obtain ⟨b, hb_pos, hb_neg⟩ := eig_setup S hS_sa hSS hS_pos hS_neg
  obtain ⟨b', hb'_pos, hb'_neg⟩ := eig_setup S' hS'_sa hS'S' hS'_pos hS'_neg
  let U : H ≃ₗᵢ[ℝ] H := b.repr.trans b'.repr.symm
  refine ⟨U, ContinuousLinearMap.ext fun x ↦ ?_⟩
  have hU_on (s : ℕ ⊕ ℕ) : U (b s) = b' s := by
    change b'.repr.symm (b.repr (b s)) = b' s
    rw [b.repr_self, b'.repr_symm_single]
  have hagree : (U : H →L[ℝ] H) ∘L S = S' ∘L (U : H →L[ℝ] H) := by
    let K := ((U : H →L[ℝ] H) ∘L S - S' ∘L (U : H →L[ℝ] H)).ker
    have hsp : Submodule.span ℝ (Set.range b) ≤ K := fun y hy ↦ by
      rw [LinearMap.mem_ker]; change U (S y) - S' (U y) = 0; rw [sub_eq_zero]
      induction hy using Submodule.span_induction with
      | mem _ hs =>
        obtain ⟨s, rfl⟩ := hs
        rcases s with n | n
        · rw [hb_pos, hU_on, hb'_pos]
        · rw [hb_neg, map_neg, hU_on, hb'_neg]
      | zero => simp
      | add _ _ _ _ ih1 ih2 => simp only [map_add] at ih1 ih2 ⊢; rw [ih1, ih2]
      | smul c _ _ ih => simp only [map_smul] at ih ⊢; rw [ih]
    have hcl : IsClosed (K : Set H) :=
      isClosed_singleton.preimage ((U : H →L[ℝ] H) ∘L S - S' ∘L (U : H →L[ℝ] H)).continuous
    have htop : K = ⊤ := top_le_iff.mp <|
      b.dense_span.symm.trans_le (Submodule.topologicalClosure_minimal _ hsp hcl)
    refine ContinuousLinearMap.ext fun y ↦ ?_
    have hy : y ∈ K := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hy; exact sub_eq_zero.mp hy
  have h1 := DFunLike.congr_fun hagree (U.symm x)
  simp only [comp_apply] at h1
  change U (S (U.symm x)) = S' (U (U.symm x)) at h1
  rw [U.apply_symm_apply] at h1
  exact h1.symm

end CFCRetraction

section UnitaryAlgebraAndRotations

/-- The set of orthogonal/unitary operators `T : H →L[ℝ] H` satisfying `T† ∘L T = 1` and
`T ∘L T† = 1`. -/
def UnitarySet (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : Set (H →L[ℝ] H) :=
  {T : H →L[ℝ] H | T.adjoint ∘L T = 1 ∧ T ∘L T.adjoint = 1}

lemma id_mem_unitarySet (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : (1 : H →L[ℝ] H) ∈ UnitarySet H := by
  have hadj : (1 : H →L[ℝ] H).adjoint = 1 := (IsSelfAdjoint.one (H →L[ℝ] H)).adjoint_eq
  exact ⟨by rw [hadj]; rfl, by rw [hadj]; rfl⟩

lemma adjoint_lie {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℝ] H₂) :
    ContinuousLinearMap.adjoint (U : H₁ →L[ℝ] H₂) = (U.symm : H₂ →L[ℝ] H₁) :=
  ContinuousLinearMap.ext fun y ↦ ext_inner_right ℝ fun x ↦ by
    rw [adjoint_inner_left, ← U.apply_symm_apply y]
    change ⟪U (U.symm y), U x⟫_ℝ = ⟪U.symm (U (U.symm y)), x⟫_ℝ
    rw [U.symm_apply_apply]; exact U.inner_map_map (U.symm y) x

lemma linearIsometryEquiv_mem_unitarySet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (U : H ≃ₗᵢ[ℝ] H) :
    (U : H →L[ℝ] H) ∈ UnitarySet H := by
  have hadj := adjoint_lie U
  exact ⟨by rw [hadj]; ext x; exact U.symm_apply_apply x,
    by rw [hadj]; ext x; exact U.apply_symm_apply x⟩

lemma comp_mem_unitarySet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {U V : H →L[ℝ] H}
    (hU : U ∈ UnitarySet H) (hV : V ∈ UnitarySet H) : U ∘L V ∈ UnitarySet H := by
  refine ⟨ContinuousLinearMap.ext fun x ↦ ?_, ContinuousLinearMap.ext fun x ↦ ?_⟩
  · rw [adjoint_comp, comp_apply, comp_apply, comp_apply,
      show U.adjoint (U (V x)) = (U.adjoint ∘L U) (V x) from rfl, hU.1, one_apply_eq_self]
    exact DFunLike.congr_fun hV.1 x
  · rw [adjoint_comp, comp_apply, comp_apply, comp_apply,
      show V (V.adjoint (U.adjoint x)) = (V ∘L V.adjoint) (U.adjoint x) from rfl, hV.2,
      one_apply_eq_self]
    exact DFunLike.congr_fun hU.2 x

lemma conj_mem_unitarySet {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂] (Φ : H₁ ≃ₗᵢ[ℝ] H₂) {A : H₂ →L[ℝ] H₂}
    (hA : A ∈ UnitarySet H₂) :
    ((Φ.symm : H₂ →L[ℝ] H₁) ∘L A ∘L (Φ : H₁ →L[ℝ] H₂)) ∈ UnitarySet H₁ := by
  have hΦ_adj := adjoint_lie Φ
  have hΦs_adj : ContinuousLinearMap.adjoint (Φ.symm : H₂ →L[ℝ] H₁) = (Φ : H₁ →L[ℝ] H₂) := by
    rw [← hΦ_adj, adjoint_adjoint]
  refine ⟨ContinuousLinearMap.ext fun x ↦ ?_, ContinuousLinearMap.ext fun x ↦ ?_⟩
  · rw [adjoint_comp, adjoint_comp, hΦs_adj, hΦ_adj, comp_apply, comp_apply, comp_apply,
      comp_apply]
    change Φ.symm (A.adjoint (Φ (Φ.symm (A (Φ x))))) = x
    rw [Φ.apply_symm_apply, show A.adjoint (A (Φ x)) = (A.adjoint ∘L A) (Φ x) from rfl,
      hA.1, one_apply_eq_self, Φ.symm_apply_apply]
  · rw [adjoint_comp, adjoint_comp, hΦs_adj, hΦ_adj, comp_apply, comp_apply, comp_apply,
      comp_apply]
    change Φ.symm (A (Φ (Φ.symm (A.adjoint (Φ x))))) = x
    rw [Φ.apply_symm_apply, show A (A.adjoint (Φ x)) = (A ∘L A.adjoint) (Φ x) from rfl,
      hA.2, one_apply_eq_self, Φ.symm_apply_apply]

private lemma inner_coe_eq_inner_orthProj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (K : Submodule ℝ H) [CompleteSpace K]
    (u : K) (y : H) : ⟪(u : H), y⟫_ℝ = ⟪u, K.orthogonalProjectionOnto y⟫_ℝ := by
  have hy : y = (K.starProjection y : H) + (y - K.starProjection y) := by abel
  have horth : ⟪(u : H), y - K.starProjection y⟫_ℝ = 0 :=
    Submodule.sub_starProjection_mem_orthogonal y (u : H) u.2
  calc ⟪(u : H), y⟫_ℝ = ⟪(u : H), (K.starProjection y : H) + (y - K.starProjection y)⟫_ℝ := by
        nth_rw 1 [hy]
    _ = ⟪(u : H), (K.starProjection y : H)⟫_ℝ := by rw [inner_add_right, horth, add_zero]
    _ = ⟪u, K.orthogonalProjectionOnto y⟫_ℝ := by
        rw [Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply]

/-- Unitary planar rotation by angle `θ` rotating an orthogonal pair of closed subspaces `(M, N)`
along a linear isometry `J : M ≃ₗᵢ[ℝ] N` while fixing `(M ⊔ N)ᗮ`. -/
def rotSub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M N : Submodule ℝ H) [CompleteSpace M] [CompleteSpace N] (J : M ≃ₗᵢ[ℝ] N) (θ : ℝ) :
    H →L[ℝ] H :=
  let P_M : H →L[ℝ] H := M.starProjection
  let P_N : H →L[ℝ] H := N.starProjection
  let P_R : H →L[ℝ] H := 1 - P_M - P_N
  let J_MN : H →L[ℝ] H :=
    N.subtypeL ∘L (J : M →L[ℝ] N) ∘L M.orthogonalProjectionOnto
  let J_NM : H →L[ℝ] H :=
    M.subtypeL ∘L (J.symm : N →L[ℝ] M) ∘L N.orthogonalProjectionOnto
  P_R + Real.cos θ • (P_M + P_N) + Real.sin θ • (J_MN - J_NM)

lemma rotSub_properties {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {M N : Submodule ℝ H} [CompleteSpace M] [CompleteSpace N]
    (hMN : ∀ m ∈ M, ∀ n ∈ N, ⟪m, n⟫_ℝ = 0) (J : M ≃ₗᵢ[ℝ] N) :
    rotSub M N J 0 = 1 ∧
      (∀ θ : ℝ, rotSub M N J θ ∈ UnitarySet H) ∧
      Continuous (rotSub M N J) ∧
      (∀ m : M, rotSub M N J (Real.pi / 2) (m : H) = (J m : H)) ∧
      (∀ n : N, rotSub M N J (Real.pi / 2) (n : H) = -(J.symm n : H)) := by
  let P_M : H →L[ℝ] H := M.starProjection
  let P_N : H →L[ℝ] H := N.starProjection
  let P_R : H →L[ℝ] H := 1 - P_M - P_N
  let J_MN : H →L[ℝ] H :=
    N.subtypeL ∘L (J : M →L[ℝ] N) ∘L M.orthogonalProjectionOnto
  let J_NM : H →L[ℝ] H :=
    M.subtypeL ∘L (J.symm : N →L[ℝ] M) ∘L N.orthogonalProjectionOnto
  have hM_N (m : M) : N.orthogonalProjectionOnto (m : H) = 0 :=
    (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := N)).mpr fun n hn ↦ by
      rw [real_inner_comm]; exact hMN _ m.2 _ hn
  have hN_M (n : N) : M.orthogonalProjectionOnto (n : H) = 0 :=
    (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := M)).mpr fun m hm ↦ hMN _ hm _ n.2
  have hPM_adj : P_M.adjoint = P_M := (isSelfAdjoint_starProjection M).adjoint_eq
  have hPN_adj : P_N.adjoint = P_N := (isSelfAdjoint_starProjection N).adjoint_eq
  have hPM_idem : P_M * P_M = P_M := ContinuousLinearMap.ext fun x ↦ by
    change M.starProjection (M.starProjection x) = M.starProjection x
    exact Submodule.starProjection_eq_self_iff.mpr (M.starProjection_apply_mem x)
  have hPN_idem : P_N * P_N = P_N := ContinuousLinearMap.ext fun x ↦ by
    change N.starProjection (N.starProjection x) = N.starProjection x
    exact Submodule.starProjection_eq_self_iff.mpr (N.starProjection_apply_mem x)
  have hP_MN : P_M * P_N = 0 := ContinuousLinearMap.ext fun x ↦ by
    change M.starProjection (N.starProjection x) = 0
    exact (Submodule.starProjection_apply_eq_zero_iff M).mpr fun m hm ↦
      hMN _ hm _ (N.starProjection_apply_mem x)
  have hP_NM : P_N * P_M = 0 := ContinuousLinearMap.ext fun x ↦ by
    change N.starProjection (M.starProjection x) = 0
    exact (Submodule.starProjection_apply_eq_zero_iff N).mpr fun n hn ↦ by
      rw [real_inner_comm]; exact hMN _ (M.starProjection_apply_mem x) _ hn
  have hJ_adj : J_MN.adjoint = J_NM := ContinuousLinearMap.ext fun y ↦ ext_inner_right ℝ fun x ↦ by
    rw [adjoint_inner_left, real_inner_comm (J_MN x) y]
    change ⟪(J (M.orthogonalProjectionOnto x) : H), y⟫_ℝ =
      ⟪(J.symm (N.orthogonalProjectionOnto y) : H), x⟫_ℝ
    rw [inner_coe_eq_inner_orthProj N, inner_coe_eq_inner_orthProj M]
    calc ⟪J (M.orthogonalProjectionOnto x), N.orthogonalProjectionOnto y⟫_ℝ =
          ⟪J (M.orthogonalProjectionOnto x), J (J.symm (N.orthogonalProjectionOnto y))⟫_ℝ := by
            rw [J.apply_symm_apply]
      _ = ⟪M.orthogonalProjectionOnto x, J.symm (N.orthogonalProjectionOnto y)⟫_ℝ :=
            J.inner_map_map _ _
      _ = ⟪J.symm (N.orthogonalProjectionOnto y), M.orthogonalProjectionOnto x⟫_ℝ :=
            real_inner_comm _ _
  have hJ_adj' : J_NM.adjoint = J_MN := by rw [← hJ_adj, adjoint_adjoint]
  have hJMN_JMN : J_MN * J_MN = 0 := ContinuousLinearMap.ext fun x ↦ by
    change (J (M.orthogonalProjectionOnto (J (M.orthogonalProjectionOnto x) : H)) : H) = 0
    rw [hN_M, map_zero, ZeroMemClass.coe_zero]
  have hJNM_JNM : J_NM * J_NM = 0 := ContinuousLinearMap.ext fun x ↦ by
    change (J.symm (N.orthogonalProjectionOnto
      (J.symm (N.orthogonalProjectionOnto x) : H)) : H) = 0
    rw [hM_N, map_zero, ZeroMemClass.coe_zero]
  have hJNM_JMN : J_NM * J_MN = P_M := ContinuousLinearMap.ext fun x ↦ by
    have hN_id (n : N) : N.orthogonalProjectionOnto (n : H) = n := Subtype.ext <| by
      rw [Submodule.coe_orthogonalProjectionOnto_apply]
      exact Submodule.starProjection_eq_self_iff.mpr n.2
    change (J.symm (N.orthogonalProjectionOnto (J (M.orthogonalProjectionOnto x) : H)) : H) =
      P_M x
    rw [hN_id, J.symm_apply_apply]
    exact Submodule.coe_orthogonalProjectionOnto_apply M x
  have hJMN_JNM : J_MN * J_NM = P_N := ContinuousLinearMap.ext fun x ↦ by
    have hM_id (m : M) : M.orthogonalProjectionOnto (m : H) = m := Subtype.ext <| by
      rw [Submodule.coe_orthogonalProjectionOnto_apply]
      exact Submodule.starProjection_eq_self_iff.mpr m.2
    change (J (M.orthogonalProjectionOnto (J.symm (N.orthogonalProjectionOnto x) : H)) : H) =
      P_N x
    rw [hM_id, J.apply_symm_apply]
    exact Submodule.coe_orthogonalProjectionOnto_apply N x
  have hPM_JMN : P_M * J_MN = 0 := ContinuousLinearMap.ext fun x ↦ by
    change M.starProjection (J (M.orthogonalProjectionOnto x) : H) = 0
    exact (Submodule.starProjection_apply_eq_zero_iff M).mpr fun m hm ↦
      hMN _ hm _ (J (M.orthogonalProjectionOnto x)).2
  have hPN_JMN : P_N * J_MN = J_MN := ContinuousLinearMap.ext fun x ↦ by
    change N.starProjection (J (M.orthogonalProjectionOnto x) : H) = _
    exact Submodule.starProjection_eq_self_iff.mpr (J (M.orthogonalProjectionOnto x)).2
  have hPM_JNM : P_M * J_NM = J_NM := ContinuousLinearMap.ext fun x ↦ by
    change M.starProjection (J.symm (N.orthogonalProjectionOnto x) : H) = _
    exact Submodule.starProjection_eq_self_iff.mpr (J.symm (N.orthogonalProjectionOnto x)).2
  have hPN_JNM : P_N * J_NM = 0 := ContinuousLinearMap.ext fun x ↦ by
    change N.starProjection (J.symm (N.orthogonalProjectionOnto x) : H) = 0
    exact (Submodule.starProjection_apply_eq_zero_iff N).mpr fun n hn ↦ by
      rw [real_inner_comm]; exact hMN _ (J.symm (N.orthogonalProjectionOnto x)).2 _ hn
  have hJMN_PM : J_MN * P_M = J_MN := by
    rw [← adjoint_adjoint (J_MN * P_M), ContinuousLinearMap.mul_def, adjoint_comp, hPM_adj,
      hJ_adj, ← ContinuousLinearMap.mul_def, hPM_JNM, hJ_adj']
  have hJMN_PN : J_MN * P_N = 0 := by
    rw [← adjoint_adjoint (J_MN * P_N), ContinuousLinearMap.mul_def, adjoint_comp, hPN_adj,
      hJ_adj, ← ContinuousLinearMap.mul_def, hPN_JNM, map_zero]
  have hJNM_PM : J_NM * P_M = 0 := by
    rw [← adjoint_adjoint (J_NM * P_M), ContinuousLinearMap.mul_def, adjoint_comp, hPM_adj,
      hJ_adj', ← ContinuousLinearMap.mul_def, hPM_JMN, map_zero]
  have hJNM_PN : J_NM * P_N = J_NM := by
    rw [← adjoint_adjoint (J_NM * P_N), ContinuousLinearMap.mul_def, adjoint_comp, hPN_adj,
      hJ_adj', ← ContinuousLinearMap.mul_def, hPN_JMN, hJ_adj]
  have hPR_adj : P_R.adjoint = P_R := by
    dsimp only [P_R]
    rw [map_sub, map_sub, (IsSelfAdjoint.one (H →L[ℝ] H)).adjoint_eq, hPM_adj, hPN_adj]
  have hrot_adj (θ : ℝ) : (rotSub M N J θ).adjoint = rotSub M N J (-θ) := by
    dsimp only [rotSub]
    change (P_R + Real.cos θ • (P_M + P_N) + Real.sin θ • (J_MN - J_NM)).adjoint = _
    rw [map_add, map_add, hPR_adj, map_smul, map_smul, map_add, hPM_adj, hPN_adj, map_sub,
      hJ_adj, hJ_adj', Real.cos_neg, Real.sin_neg, neg_smul, ← smul_neg, neg_sub]
  have hrot_mul (θ φ : ℝ) : rotSub M N J θ ∘L rotSub M N J φ = rotSub M N J (θ + φ) := by
    let P_MN : H →L[ℝ] H := P_M + P_N
    let J_op : H →L[ℝ] H := J_MN - J_NM
    have hPR_M : P_R * P_M = 0 := by
      dsimp only [P_R]; rw [sub_mul, sub_mul, one_mul, hPM_idem, hP_NM]; simp
    have hPR_N : P_R * P_N = 0 := by
      dsimp only [P_R]; rw [sub_mul, sub_mul, one_mul, hP_MN, hPN_idem]; simp
    have hM_PR : P_M * P_R = 0 := by
      dsimp only [P_R]; rw [mul_sub, mul_sub, mul_one, hPM_idem, hP_MN]; simp
    have hN_PR : P_N * P_R = 0 := by
      dsimp only [P_R]; rw [mul_sub, mul_sub, mul_one, hP_NM, hPN_idem]; simp
    have hPR_PR : P_R * P_R = P_R := by
      dsimp only [P_R]; rw [mul_sub, mul_sub, mul_one, hPR_M, hPR_N, sub_zero, sub_zero]
    have hPR_MN : P_R * P_MN = 0 := by dsimp only [P_MN]; rw [mul_add, hPR_M, hPR_N, add_zero]
    have hMN_PR : P_MN * P_R = 0 := by dsimp only [P_MN]; rw [add_mul, hM_PR, hN_PR, add_zero]
    have hPR_J : P_R * J_op = 0 := by
      simp only [P_R, J_op, sub_mul, mul_sub, one_mul, hPM_JMN, hPM_JNM, hPN_JMN, hPN_JNM]; abel
    have hJ_PR : J_op * P_R = 0 := by
      simp only [P_R, J_op, mul_sub, sub_mul, mul_one, hJMN_PM, hJNM_PM, hJMN_PN, hJNM_PN]; abel
    have hPMN_sq : P_MN * P_MN = P_MN := by
      simp only [P_MN, add_mul, mul_add, hPM_idem, hP_MN, hP_NM, hPN_idem]; abel
    have hPMN_J : P_MN * J_op = J_op := by
      simp only [P_MN, J_op, add_mul, mul_sub, hPM_JMN, hPM_JNM, hPN_JMN, hPN_JNM]; abel
    have hJ_PMN : J_op * P_MN = J_op := by
      simp only [P_MN, J_op, mul_add, sub_mul, hJMN_PM, hJMN_PN, hJNM_PM, hJNM_PN]; abel
    have hJ_sq : J_op * J_op = -P_MN := by
      simp only [P_MN, J_op, sub_mul, mul_sub, hJMN_JMN, hJMN_JNM, hJNM_JMN, hJNM_JNM]; abel
    dsimp only [rotSub]
    change (P_R + Real.cos θ • P_MN + Real.sin θ • J_op) *
        (P_R + Real.cos φ • P_MN + Real.sin φ • J_op) =
      P_R + Real.cos (θ + φ) • P_MN + Real.sin (θ + φ) • J_op
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
      hPR_PR, hPR_MN, hMN_PR, hPR_J, hJ_PR, hPMN_sq, hPMN_J, hJ_PMN, hJ_sq,
      smul_zero, add_zero, zero_add, smul_neg, Real.cos_add, Real.sin_add, sub_smul, add_smul]
    module
  have hrot0 : rotSub M N J 0 = 1 := by
    dsimp only [rotSub]
    change P_R + Real.cos 0 • (P_M + P_N) + Real.sin 0 • (J_MN - J_NM) = 1
    rw [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
    dsimp only [P_R]; abel
  refine ⟨hrot0, fun θ ↦ ⟨?_, ?_⟩, ?_, fun m ↦ ?_, fun n ↦ ?_⟩
  · rw [hrot_adj, hrot_mul, neg_add_cancel, hrot0]
  · rw [hrot_adj, hrot_mul, add_neg_cancel, hrot0]
  · exact (continuous_const.add (Real.continuous_cos.smul continuous_const)).add
      (Real.continuous_sin.smul continuous_const)
  · have hM_id : M.orthogonalProjectionOnto (m : H) = m := Subtype.ext <| by
      rw [Submodule.coe_orthogonalProjectionOnto_apply]
      exact Submodule.starProjection_eq_self_iff.mpr m.2
    have hPMm : P_M (m : H) = (m : H) := Submodule.starProjection_eq_self_iff.mpr m.2
    have hPNm : P_N (m : H) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff N).mpr fun n hn ↦ by
        rw [real_inner_comm]; exact hMN _ m.2 _ hn
    dsimp only [rotSub]
    change P_R (m : H) + Real.cos (Real.pi / 2) • (P_M (m : H) + P_N (m : H)) +
      Real.sin (Real.pi / 2) • (J_MN (m : H) - J_NM (m : H)) = (J m : H)
    have hPRm : P_R (m : H) = 0 := by dsimp only [P_R]; simp [hPMm, hPNm]
    have hJMNm : J_MN (m : H) = (J m : H) := by simp [J_MN, hM_id]
    have hJNMm : J_NM (m : H) = 0 := by simp [J_NM, hM_N m]
    rw [hPRm, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, hJMNm, hJNMm,
      zero_add, zero_add, sub_zero]
  · have hN_id : N.orthogonalProjectionOnto (n : H) = n := Subtype.ext <| by
      rw [Submodule.coe_orthogonalProjectionOnto_apply]
      exact Submodule.starProjection_eq_self_iff.mpr n.2
    have hPNn : P_N (n : H) = (n : H) := Submodule.starProjection_eq_self_iff.mpr n.2
    have hPMn : P_M (n : H) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff M).mpr fun m hm ↦ hMN _ hm _ n.2
    dsimp only [rotSub]
    change P_R (n : H) + Real.cos (Real.pi / 2) • (P_M (n : H) + P_N (n : H)) +
      Real.sin (Real.pi / 2) • (J_MN (n : H) - J_NM (n : H)) = -(J.symm n : H)
    have hPRn : P_R (n : H) = 0 := by dsimp only [P_R]; simp [hPMn, hPNn]
    have hJMNn : J_MN (n : H) = 0 := by simp [J_MN, hN_M n]
    have hJNMn : J_NM (n : H) = (J.symm n : H) := by simp [J_NM, hN_id]
    rw [hPRn, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, hJMNn, hJNMn,
      zero_add, zero_add, zero_sub]

end UnitaryAlgebraAndRotations

end Papers.arxiv_2410_06930
end
