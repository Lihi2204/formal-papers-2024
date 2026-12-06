module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, Michael T. Goodrich,
   Abraham M. Illickan, "Drawing Planar Graphs and 1-Planar Graphs Using Cubic Bézier Curves
   with Bounded Curvature", arXiv:2410.12083, https://arxiv.org/abs/2410.12083. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12083.TutteNoDegeneracy

import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSubdivision

/-!
# Strict Convexity of All Interior Faces in a Tutte Harmonic Embedding

Proves that every face of a Tutte harmonic embedding of a `3`-connected planar map is
non-collinear (`tuttePos_no_collinear_face`), has no `0°` fold-back corners
(`tuttePos_corner_cross2D_ne_zero`), is strictly convex (`tuttePos_face_isStrictConvex_or_cw`),
and that every interior face `F ∈ interiorFaces M d_out` is counterclockwise strictly convex
(`tuttePos_interiorFaces_convex`).
-/

public section

open SimpleGraph Equiv Equiv.Perm Finset Set

namespace Papers.arxiv_2410_12083

section TutteFaceConvexity

variable {V : Type*}

/-! ### 3. Excluding Collinear Faces, `0°` Corners, and Non-Convexity -/

/-- Helper: on any face orbit of `d₀`, if `x` has `x d₁.fst < x d₁.snd`, `x d₂.snd < x d₂.fst`,
`x d₃.fst < x d₃.snd`, `x d₄.snd < x d₄.fst` for darts at strictly increasing powers
`0 ≤ i₁ < i₂ < i₃ < i₄ < faceLen M d₀`, then `4 ≤ faceExtrema M x d₀`. -/
lemma four_le_faceExtrema_of_indices [Fintype V] {H : SimpleGraph V}
    (M : PlanarMap H) (x : V → ℝ) (d₀ : H.Dart)
    {i₁ i₂ i₃ i₄ : ℕ} (h12 : i₁ < i₂) (h23 : i₂ < i₃) (h34 : i₃ < i₄) (h4L : i₄ < faceLen M d₀)
    (hx₁ : x ((M.facePerm ^ i₁) d₀).fst < x ((M.facePerm ^ i₁) d₀).snd)
    (hx₂ : x ((M.facePerm ^ i₂) d₀).snd < x ((M.facePerm ^ i₂) d₀).fst)
    (hx₃ : x ((M.facePerm ^ i₃) d₀).fst < x ((M.facePerm ^ i₃) d₀).snd)
    (hx₄ : x ((M.facePerm ^ i₄) d₀).snd < x ((M.facePerm ^ i₄) d₀).fst) :
    4 ≤ faceExtrema M x d₀ := by
  let d₁ := (M.facePerm ^ i₁) d₀
  have hsf : M.SameFace d₁ d₀ := M.sameFace_symm ⟨(i₁ : ℤ), by simp [d₁]⟩
  have hlen_eq : faceLen M d₁ = faceLen M d₀ := hsf.minimalPeriod_eq
  have hpow : ∀ m : ℕ, (M.facePerm ^ m) d₁ = (M.facePerm ^ (i₁ + m)) d₀ := by
    intro m; simp [d₁, ← Perm.mul_apply, ← pow_add, add_comm]
  have h4 := four_le_faceExtrema_of_alt4 M x d₁
    (k₁ := i₂ - i₁) (k₂ := i₃ - i₁) (k₃ := i₄ - i₁)
    (by omega) (by omega) (by omega) (by rw [hlen_eq]; omega)
    (by rw [hpow, Nat.add_sub_cancel' (le_of_lt (h12.trans h23))]; simp [d₁, hx₁, hx₃])
    (by rw [hpow, Nat.add_sub_cancel' (le_of_lt h12),
            hpow, Nat.add_sub_cancel' (le_of_lt (h12.trans (h23.trans h34)))]
        simp [not_lt_of_gt hx₂, not_lt_of_gt hx₄])
    (by rw [hpow, Nat.add_sub_cancel' (le_of_lt h12)]; simp [d₁, hx₁, not_lt_of_gt hx₂])
  have hsame : faceExtrema M x d₁ = faceExtrema M x d₀ := faceExtrema_of_sameFace M x hsf
  rwa [hsame] at h4

/-- Helper: discrete IVT along a face orbit from index `a` to `b` (`a < b`):
if `x ((M.facePerm ^ a) d₀).fst < x ((M.facePerm ^ b) d₀).fst`, there exists `k ∈ [a, b)`
with `x ((M.facePerm ^ k) d₀).fst < x ((M.facePerm ^ k) d₀).snd`. -/
lemma exists_up_dart_Ico {H : SimpleGraph V} (M : PlanarMap H) (x : V → ℝ) (d₀ : H.Dart)
    {a b : ℕ} (hab : a < b)
    (hlt : x ((M.facePerm ^ a) d₀).fst < x ((M.facePerm ^ b) d₀).fst) :
    ∃ k : ℕ, a ≤ k ∧ k < b ∧ x ((M.facePerm ^ k) d₀).fst < x ((M.facePerm ^ k) d₀).snd := by
  by_contra hnone
  push Not at hnone
  have hmono : ∀ m : ℕ, a ≤ m → m ≤ b →
      x ((M.facePerm ^ m) d₀).fst ≤ x ((M.facePerm ^ a) d₀).fst := by
    intro m ham hmb
    induction m with
    | zero =>
      have ha0 : a = 0 := by omega
      rw [ha0]
    | succ m ih =>
      by_cases ha : a = m + 1
      · rw [ha]
      · have hprev := ih (by omega) (by omega)
        have hstep := hnone m (by omega) (by omega)
        rw [facePerm_pow_fst_succ]
        exact hstep.trans hprev
  linarith [hmono b (le_of_lt hab) le_rfl]

/-- Symmetric discrete IVT for a downhill dart along `[a, b)`. -/
lemma exists_down_dart_Ico {H : SimpleGraph V} (M : PlanarMap H) (x : V → ℝ) (d₀ : H.Dart)
    {a b : ℕ} (hab : a < b)
    (hlt : x ((M.facePerm ^ b) d₀).fst < x ((M.facePerm ^ a) d₀).fst) :
    ∃ k : ℕ, a ≤ k ∧ k < b ∧ x ((M.facePerm ^ k) d₀).snd < x ((M.facePerm ^ k) d₀).fst := by
  have h := exists_up_dart_Ico M (fun v ↦ -x v) d₀ hab (by linarith)
  rcases h with ⟨k, hk1, hk2, hk3⟩
  exact ⟨k, hk1, hk2, by linarith⟩

/-- **Four-Vertex Face Alternation Lemma**: if along a face orbit of `d₀` we have indices
`0 ≤ a < b < c < d < faceLen M d₀` with `x v_a < x v_b`, `x v_c < x v_b`, `x v_c < x v_d`,
and `x v_a < x v_d` (or `x v_b > x v_a`, `x v_b > x v_c`, `x v_d > x v_c`, `x v_d > x v_a`),
then `4 ≤ faceExtrema M x d₀`! -/
lemma four_le_faceExtrema_of_valleys [Fintype V] {H : SimpleGraph V}
    (M : PlanarMap H) (x : V → ℝ) (d₀ : H.Dart)
    {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hdL : d < faceLen M d₀)
    (h1 : x ((M.facePerm ^ a) d₀).fst < x ((M.facePerm ^ b) d₀).fst)
    (h2 : x ((M.facePerm ^ c) d₀).fst < x ((M.facePerm ^ b) d₀).fst)
    (h3 : x ((M.facePerm ^ c) d₀).fst < x ((M.facePerm ^ d) d₀).fst)
    (h4 : x ((M.facePerm ^ a) d₀).fst < x ((M.facePerm ^ d) d₀).fst) :
    4 ≤ faceExtrema M x d₀ := by
  let L := faceLen M d₀
  obtain ⟨i₁, hi₁_lo, hi₁_hi, hx₁⟩ := exists_up_dart_Ico M x d₀ hab h1
  obtain ⟨i₂, hi₂_lo, hi₂_hi, hx₂⟩ := exists_down_dart_Ico M x d₀ hbc h2
  obtain ⟨i₃, hi₃_lo, hi₃_hi, hx₃⟩ := exists_up_dart_Ico M x d₀ hcd h3
  have h4' : x ((M.facePerm ^ (a + L)) d₀).fst < x ((M.facePerm ^ d) d₀).fst := by
    rwa [show (M.facePerm ^ (a + L)) d₀ = (M.facePerm ^ a) d₀ by
      rw [pow_add, Perm.mul_apply, facePerm_pow_faceLen]]
  obtain ⟨i₄, hi₄_lo, hi₄_hi, hx₄⟩ := exists_down_dart_Ico M x d₀ (by omega : d < a + L) h4'
  -- Shift by -a? Easier: if i₄ < L then i₁ < i₂ < i₃ < i₄ < L directly; if L ≤ i₄ < a + L
  -- then i₄' = i₄ - L < a ≤ i₁ < i₂ < i₃ < L, and rotate to start at i₄' (down, up, down, up)!
  by_cases hltL : i₄ < L
  · exact four_le_faceExtrema_of_indices M x d₀ (by omega) (by omega) (by omega) hltL
      hx₁ hx₂ hx₃ hx₄
  · let i₄' := i₄ - L
    have heq4 : (M.facePerm ^ i₄') d₀ = (M.facePerm ^ i₄) d₀ := by
      have : i₄ = i₄' + L := by omega
      rw [this, pow_add, Perm.mul_apply, facePerm_pow_faceLen]
    have hx₄' : x ((M.facePerm ^ i₄') d₀).snd < x ((M.facePerm ^ i₄') d₀).fst := by
      rwa [heq4]
    -- Apply four_le_faceExtrema_of_indices to (-x) on i₄' < i₁ < i₂ < i₃ < L!
    have h4neg := four_le_faceExtrema_of_indices M (fun v ↦ -x v) d₀
      (i₁ := i₄') (i₂ := i₁) (i₃ := i₂) (i₄ := i₃) (by omega) (by omega) (by omega) (by omega)
      (by linarith) (by linarith) (by linarith) (by linarith)
    -- faceExtrema M (-x) d₀ = faceExtrema M x d₀ since x is distinct on endpoints of every dart
    -- Wait: check if x could be equal on some dart! Here we only need faceExtrema M x d₀ directly
    -- by starting at d₁ = (M.facePerm ^ i₁) d₀ with offsets (i₂-i₁), (i₃-i₁), (i₄'+L-i₁) = i₄ - i₁!
    let d₁ := (M.facePerm ^ i₁) d₀
    have hsf : M.SameFace d₁ d₀ := M.sameFace_symm ⟨(i₁ : ℤ), by simp [d₁]⟩
    have hlen_eq : faceLen M d₁ = L := hsf.minimalPeriod_eq
    have hpow : ∀ m : ℕ, (M.facePerm ^ m) d₁ = (M.facePerm ^ (i₁ + m)) d₀ := by
      intro m; simp [d₁, ← Perm.mul_apply, ← pow_add, add_comm]
    have h4' := four_le_faceExtrema_of_alt4 M x d₁
      (k₁ := i₂ - i₁) (k₂ := i₃ - i₁) (k₃ := i₄ - i₁)
      (by omega) (by omega) (by omega) (by rw [hlen_eq]; omega)
      (by rw [hpow, Nat.add_sub_cancel' (by omega)]; simp [d₁, hx₁, hx₃])
      (by rw [hpow, Nat.add_sub_cancel' (by omega), hpow, Nat.add_sub_cancel' (by omega)]
          simp [not_lt_of_gt hx₂, not_lt_of_gt hx₄])
      (by rw [hpow, Nat.add_sub_cancel' (by omega)]; simp [d₁, hx₁, not_lt_of_gt hx₂])
    have hsame : faceExtrema M x d₁ = faceExtrema M x d₀ := faceExtrema_of_sameFace M x hsf
    rwa [hsame] at h4'

/-- **No Collinear Faces**: no face of `M` maps all its vertices onto a single line. -/
theorem tuttePos_no_collinear_face [Fintype V] {H : SimpleGraph V}
    (h3 : H.IsVertexConnected 3) (M : PlanarMap H) {outer : List V}
    (hout_cyc : H.IsCycleList outer) {ν₀ : V → ℂ} (hout_conv : IsStrictConvexPoly ν₀ outer)
    (d₀ : H.Dart) {ξ₀ : ℂ} (hξ₀ : ξ₀ ≠ 0) :
    let hconn := h3.connected (by decide)
    have hout_ne : outer ≠ [] := fun h ↦ by have := hout_conv.1; simp [h] at this
    let ν := tuttePos H hconn outer hout_ne ν₀
    ∃ d : H.Dart, M.SameFace d d₀ ∧ cross2D ξ₀ (ν d.fst - ν d₀.fst) ≠ 0 := by
  classical
  dsimp only
  have hconn := h3.connected (by decide)
  have hout_ne : outer ≠ [] := fun h ↦ by have := hout_conv.1; simp [h] at this
  set ν := tuttePos H hconn outer hout_ne ν₀
  by_contra hnone
  push Not at hnone
  -- All vertices of the face lie on line {z | cross2D ξ₀ (z - ν d₀.fst) = 0}.
  -- Parameterize along the line using η = -(I * ξ₀)!
  let η : ℂ := -(Complex.I * ξ₀)
  have hindep : cross2D η ξ₀ ≠ 0 := by
    rw [cross2D_skew, cross2D_neg_right, neg_neg]
    exact ne_of_gt (cross2D_I_mul_pos hξ₀)
  have h2 : H.IsVertexConnected 2 := by
    rw [isVertexConnected_iff] at h3 ⊢
    exact ⟨le_trans (by decide) h3.1, fun _ hs ↦ h3.2 (lt_trans hs (by decide))⟩
  let L := faceLen M d₀
  have hL3 : 3 ≤ L := three_le_faceLen h2 M d₀
  -- Perturb `η` slightly to be generic on `outer` while preserving strict inequalities on the line.
  let coords : Finset ℂ :=
    ((Finset.range L ×ˢ Finset.range L).filter fun p ↦
      0 < cross2D η (ν ((M.facePerm ^ p.2) d₀).fst - ν ((M.facePerm ^ p.1) d₀).fst)).image
      fun p ↦ ν ((M.facePerm ^ p.2) d₀).fst - ν ((M.facePerm ^ p.1) d₀).fst
  have hcoords : ∀ z ∈ coords, 0 < cross2D η z := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp hp).2
  obtain ⟨t, -, hξ_ne, hξ_S, hξ_out⟩ :=
    exists_pos_perturb_generic_outer hout_conv hindep coords hcoords
  let ξ := η + t • ξ₀
  obtain ⟨tie, htie_inj⟩ := exists_injective_real (V := V)
  obtain ⟨x, -, -, -, -, -, -, hx_lt, -, -, -, -, hext⟩ :=
    exists_perturbed_height h3 M hout_cyc hout_conv hξ_ne hξ_out htie_inj
  -- For every `i < L`, the edge is parallel to `ξ₀` and nonzero, so `cross2D η ≠ 0`.
  have hcoord_ne : ∀ i : ℕ,
      cross2D η (ν ((M.facePerm ^ i) d₀).snd - ν ((M.facePerm ^ i) d₀).fst) ≠ 0 := by
    intro i h0
    let d := (M.facePerm ^ i) d₀
    have hsf1 : M.SameFace d d₀ := M.sameFace_symm ⟨(i : ℤ), by simp [d]⟩
    have hsf2 : M.SameFace (M.facePerm d) d₀ :=
      M.sameFace_trans (M.sameFace_symm ⟨1, by simp⟩) hsf1
    have hline : cross2D ξ₀ (ν d.snd - ν d.fst) = 0 := by
      have h1 := hnone d hsf1
      have h2' := hnone (M.facePerm d) hsf2
      rw [M.facePerm_fst] at h2'
      have : ν d.snd - ν d.fst = (ν d.snd - ν d₀.fst) - (ν d.fst - ν d₀.fst) := by ring
      rw [this, cross2D_sub_right, h2', h1, sub_self]
    have hlin := cross2D_linear_comb (u := η) (v := ξ₀) (w := ν d.snd - ν d.fst) hindep
    rw [show cross2D (ν d.snd - ν d.fst) ξ₀ = 0 by rw [cross2D_skew, hline, neg_zero],
      h0, zero_div, zero_smul, zero_add, zero_smul] at hlin
    exact tuttePos_adj_ne h3 M hout_cyc hout_conv d.adj (sub_eq_zero.mp hlin).symm
  -- No vertex on the face can be strictly monotonic under cross2D η (that would be a 180° corner)!
  have hno_mono : ∀ i : ℕ,
      ¬ (cross2D η (ν ((M.facePerm ^ i) d₀).fst) < cross2D η (ν ((M.facePerm ^ i) d₀).snd) ∧
         cross2D η (ν ((M.facePerm ^ (i + 1)) d₀).fst) <
           cross2D η (ν ((M.facePerm ^ (i + 1)) d₀).snd)) ∧
      ¬ (cross2D η (ν ((M.facePerm ^ i) d₀).snd) < cross2D η (ν ((M.facePerm ^ i) d₀).fst) ∧
         cross2D η (ν ((M.facePerm ^ (i + 1)) d₀).snd) <
           cross2D η (ν ((M.facePerm ^ (i + 1)) d₀).fst)) := by
    intro i
    let d := (M.facePerm ^ i) d₀
    let d_next := M.facePerm d
    have hnext_eq : (M.facePerm ^ (i + 1)) d₀ = d_next := by
      simp [d, d_next, pow_succ', Perm.mul_apply]
    have hsf1 : M.SameFace d d₀ := M.sameFace_symm ⟨(i : ℤ), by simp [d]⟩
    have hsf2 : M.SameFace d_next d₀ :=
      M.sameFace_trans (M.sameFace_symm ⟨1, by simp [d_next]⟩) hsf1
    have hsf3 : M.SameFace (M.facePerm d_next) d₀ :=
      M.sameFace_trans (M.sameFace_symm ⟨1, by simp⟩) hsf2
    have hv1 : cross2D ξ₀ (ν d.fst - ν d.snd) = 0 := by
      have h1 := hnone d hsf1; have h2' := hnone d_next hsf2; rw [M.facePerm_fst] at h2'
      rw [show ν d.fst - ν d.snd = (ν d.fst - ν d₀.fst) - (ν d.snd - ν d₀.fst) by ring,
        cross2D_sub_right, h1, h2', sub_self]
    have hv2 : cross2D ξ₀ (ν d_next.snd - ν d.snd) = 0 := by
      have h2' := hnone d_next hsf2; have h3' := hnone (M.facePerm d_next) hsf3
      rw [M.facePerm_fst] at h2' h3'
      rw [show ν d_next.snd - ν d.snd = (ν d_next.snd - ν d₀.fst) - (ν d.snd - ν d₀.fst) by ring,
        cross2D_sub_right, h3', h2', sub_self]
    obtain ⟨t₁, ht₁⟩ := (cross2D_eq_zero_iff_exists_smul hξ₀).mp hv1
    obtain ⟨t₂, ht₂⟩ := (cross2D_eq_zero_iff_exists_smul hξ₀).mp hv2
    have hno180 := tuttePos_no_antipodal_corner h3 M hout_cyc hout_conv d.symm
    have hrot_eq : M.rot d.symm = d_next := (M.facePerm_apply d).symm
    have hηξ : 0 < cross2D η ξ₀ := by
      dsimp only [η]; rw [cross2D_neg_left, cross2D_skew, neg_neg]
      exact cross2D_I_mul_pos hξ₀
    have hc1 : cross2D η (ν d.fst - ν d.snd) = t₁ * cross2D η ξ₀ := by
      rw [ht₁, cross2D_smul_right]
    have hc2 : cross2D η (ν d_next.snd - ν d.snd) = t₂ * cross2D η ξ₀ := by
      rw [ht₂, cross2D_smul_right]
    constructor
    · rintro ⟨hlt1, hlt2⟩
      rw [hnext_eq, M.facePerm_fst] at hlt2
      have ht₁_neg : t₁ < 0 := by
        have : cross2D η (ν d.fst - ν d.snd) < 0 := by rw [cross2D_sub_right]; linarith
        nlinarith
      have ht₂_pos : 0 < t₂ := by
        have : 0 < cross2D η (ν d_next.snd - ν d.snd) := by rw [cross2D_sub_right]; linarith
        nlinarith
      refine hno180 ⟨-t₂ / t₁, div_pos_of_neg_of_neg (by linarith) ht₁_neg, ?_⟩
      rw [hrot_eq]; change ν d_next.snd - ν d.snd = (-(-t₂ / t₁)) • (ν d.fst - ν d.snd)
      have ht₁_ne : t₁ ≠ 0 := ne_of_lt ht₁_neg
      rw [ht₁, ht₂, smul_smul]; congr 1; field_simp [ht₁_ne]
    · rintro ⟨hlt1, hlt2⟩
      rw [hnext_eq, M.facePerm_fst] at hlt2
      have ht₁_pos : 0 < t₁ := by
        have : 0 < cross2D η (ν d.fst - ν d.snd) := by rw [cross2D_sub_right]; linarith
        nlinarith
      have ht₂_neg : t₂ < 0 := by
        have : cross2D η (ν d_next.snd - ν d.snd) < 0 := by rw [cross2D_sub_right]; linarith
        nlinarith
      refine hno180 ⟨-t₂ / t₁, div_pos (by linarith) ht₁_pos, ?_⟩
      rw [hrot_eq]; change ν d_next.snd - ν d.snd = (-(-t₂ / t₁)) • (ν d.fst - ν d.snd)
      have ht₁_ne : t₁ ≠ 0 := ne_of_gt ht₁_pos
      rw [ht₁, ht₂, smul_smul]; congr 1; field_simp [ht₁_ne]
  -- Every dart `i < L` is a face extremum of `x`, so `L ≤ faceExtrema M x d₀ = 2`, impossible!
  have hall_ext : ∀ i : ℕ, i < L →
      decide (x ((M.facePerm ^ i) d₀).fst < x ((M.facePerm ^ i) d₀).snd) ≠
      decide (x ((M.facePerm ^ (i + 1)) d₀).fst < x ((M.facePerm ^ (i + 1)) d₀).snd) := by
    intro i hi
    have hne1 := hcoord_ne i
    have hne2 := hcoord_ne (i + 1)
    rw [cross2D_sub_right, sub_ne_zero] at hne1 hne2
    have hlt_x : ∀ j : ℕ, j < L →
        (cross2D η (ν ((M.facePerm ^ j) d₀).fst) < cross2D η (ν ((M.facePerm ^ j) d₀).snd) →
          x ((M.facePerm ^ j) d₀).fst < x ((M.facePerm ^ j) d₀).snd) ∧
        (cross2D η (ν ((M.facePerm ^ j) d₀).snd) < cross2D η (ν ((M.facePerm ^ j) d₀).fst) →
          x ((M.facePerm ^ j) d₀).snd < x ((M.facePerm ^ j) d₀).fst) := by
      intro j hj
      let j1 := (j + 1) % L
      have hj1 : ((M.facePerm ^ j) d₀).snd = ((M.facePerm ^ j1) d₀).fst := by
        rw [← facePerm_pow_fst_succ, facePerm_pow_mod_faceLen]
      constructor
      · intro hlt
        apply hx_lt
        have hmem : ν ((M.facePerm ^ j1) d₀).fst - ν ((M.facePerm ^ j) d₀).fst ∈ coords := by
          refine Finset.mem_image.mpr ⟨(j, j1), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr (Nat.mod_lt _ (by omega))⟩,
              ?_⟩, rfl⟩
          rw [cross2D_sub_right, ← hj1]; linarith
        have hpos := hξ_S _ hmem
        rw [cross2D_sub_right, ← hj1] at hpos; linarith
      · intro hlt
        apply hx_lt
        have hmem : ν ((M.facePerm ^ j) d₀).fst - ν ((M.facePerm ^ j1) d₀).fst ∈ coords := by
          refine Finset.mem_image.mpr ⟨(j1, j), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), Finset.mem_range.mpr hj⟩,
              ?_⟩, rfl⟩
          rw [cross2D_sub_right, ← hj1]; linarith
        have hpos := hξ_S _ hmem
        rw [cross2D_sub_right, ← hj1] at hpos; linarith
    have hi1_mod : (M.facePerm ^ (i + 1)) d₀ = (M.facePerm ^ ((i + 1) % L)) d₀ :=
      (facePerm_pow_mod_faceLen M d₀ (i + 1)).symm
    rcases lt_or_gt_of_ne hne1 with h1 | h1 <;> rcases lt_or_gt_of_ne hne2 with h2' | h2'
    · exact ((hno_mono i).2 ⟨h1, h2'⟩).elim
    · have ha := (hlt_x i hi).2 h1
      have hb := (hlt_x ((i + 1) % L) (Nat.mod_lt _ (by omega))).1 (by rwa [← hi1_mod])
      rw [← hi1_mod] at hb
      simp [not_lt_of_gt ha, hb]
    · have ha := (hlt_x i hi).1 h1
      have hb := (hlt_x ((i + 1) % L) (Nat.mod_lt _ (by omega))).2 (by rwa [← hi1_mod])
      rw [← hi1_mod] at hb
      simp [ha, not_lt_of_gt hb]
    · exact ((hno_mono i).1 ⟨h1, h2'⟩).elim
  -- Every dart `(M.facePerm ^ i) d₀` for `i ∈ range L` lies in the `faceExtrema` filter.
  let S_ext : Finset H.Dart := (Finset.range L).image fun i ↦ (M.facePerm ^ i) d₀
  have hS_card : S_ext.card = L := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range L
    · intro a ha b hb heq
      exact facePerm_pow_injOn M d₀ (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) heq
  have hle : L ≤ faceExtrema M x d₀ := by
    rw [← hS_card]
    refine card_le_faceExtrema M x d₀ S_ext fun d hd ↦ ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
    refine ⟨M.sameFace_symm ⟨(i : ℤ), by simp⟩, ?_⟩
    have hstep : M.facePerm ((M.facePerm ^ i) d₀) = (M.facePerm ^ (i + 1)) d₀ := by
      rw [pow_succ', Perm.mul_apply]
    rw [hstep]
    simpa only [ne_eq, decide_eq_decide] using hall_ext i (Finset.mem_range.mp hi)
  have heq2 := hext d₀
  omega

/-- **No `0°` Fold-Back Corners**: at every corner `(d, M.facePerm d)` of a face `F`, the vectors
`ν d.snd - ν d.fst` and `ν (M.facePerm d).snd - ν d.snd` are linearly independent
(`cross2D ≠ 0`). -/
theorem tuttePos_corner_cross2D_ne_zero [Fintype V] {H : SimpleGraph V}
    (h3 : H.IsVertexConnected 3) (M : PlanarMap H) {outer : List V}
    (hout_cyc : H.IsCycleList outer) {ν₀ : V → ℂ} (hout_conv : IsStrictConvexPoly ν₀ outer)
    (d : H.Dart) :
    let hconn := h3.connected (by decide)
    have hout_ne : outer ≠ [] := fun h ↦ by have := hout_conv.1; simp [h] at this
    let ν := tuttePos H hconn outer hout_ne ν₀
    cross2D (ν d.snd - ν d.fst) (ν (M.facePerm d).snd - ν d.snd) ≠ 0 := by
  classical
  dsimp only
  have hconn := h3.connected (by decide)
  have hout_ne : outer ≠ [] := fun h ↦ by have := hout_conv.1; simp [h] at this
  set ν := tuttePos H hconn outer hout_ne ν₀
  intro hcr0
  let e₁ := ν d.snd - ν d.fst
  have he₁_ne : e₁ ≠ 0 := sub_ne_zero.mpr (tuttePos_adj_ne h3 M hout_cyc hout_conv d.adj).symm
  obtain ⟨lam, hlam⟩ := (cross2D_eq_zero_iff_exists_smul he₁_ne).mp hcr0
  have he₂_ne : ν (M.facePerm d).snd - ν d.snd ≠ 0 := by
    have hne := (tuttePos_adj_ne h3 M hout_cyc hout_conv (M.facePerm d).adj).symm
    rw [M.facePerm_fst] at hne
    exact sub_ne_zero.mpr hne
  have hlam_ne : lam ≠ 0 := fun h0 ↦ by rw [h0, zero_smul] at hlam; exact he₂_ne hlam
  rcases lt_or_gt_of_ne hlam_ne with hneg | hpos
  · -- 0° fold-back: lam < 0, so (ν d.fst - ν d.snd) and (ν (M.facePerm d).snd - ν d.snd) point in
    -- the SAME direction (-e₁)! By no_collinear_face, pick a vertex w on F strictly off line e₁!
    obtain ⟨dw, hdw_sf, hdw_off⟩ :=
      tuttePos_no_collinear_face h3 M hout_cyc hout_conv d he₁_ne
    -- Replace ξ₀ by ±e₁ so cross2D ξ₀ (ν dw.fst - ν d.fst) > 0!
    have hne_or : 0 < cross2D e₁ (ν dw.fst - ν d.fst) ∨ 0 < cross2D (-e₁) (ν dw.fst - ν d.fst) := by
      rcases lt_or_gt_of_ne hdw_off with hlt | hgt
      · exact Or.inr (by rw [cross2D_neg_left]; linarith)
      · exact Or.inl hgt
    obtain ⟨ξ₀, hξ₀_ne, hdw_pos, hξ₀_e₁⟩ : ∃ ξ₀ : ℂ, ξ₀ ≠ 0 ∧
        0 < cross2D ξ₀ (ν dw.fst - ν d.fst) ∧ cross2D ξ₀ e₁ = 0 := by
      rcases hne_or with h | h
      · exact ⟨e₁, he₁_ne, h, cross2D_self e₁⟩
      · exact ⟨-e₁, neg_ne_zero.mpr he₁_ne, h, by rw [cross2D_neg_left, cross2D_self, neg_zero]⟩
    -- Perturb `ξ₀` by `η = -(I * e₁)` so `cross2D η e₁ > 0`, making `d.fst` and
    -- `(M.facePerm d).snd` both strictly below `d.snd`, while `dw.fst` stays strictly above.
    let η : ℂ := -(Complex.I * e₁)
    have hηe₁ : 0 < cross2D η e₁ := by
      dsimp only [η]; rw [cross2D_neg_left, cross2D_skew, neg_neg]; exact cross2D_I_mul_pos he₁_ne
    have hindep : cross2D ξ₀ η ≠ 0 := by
      obtain ⟨s, hs⟩ :=
        (cross2D_eq_zero_iff_exists_smul he₁_ne).mp (by rw [cross2D_skew, hξ₀_e₁, neg_zero])
      have hs_ne : s ≠ 0 := fun h0 ↦ hξ₀_ne (by rw [hs, h0, zero_smul])
      rw [hs, cross2D_smul_left, cross2D_skew, mul_neg, neg_ne_zero]
      exact mul_ne_zero hs_ne (ne_of_gt hηe₁)
    have hξ₀_snd : cross2D ξ₀ (ν d.snd) = cross2D ξ₀ (ν d.fst) := by
      rw [← sub_eq_zero, ← cross2D_sub_right]; exact hξ₀_e₁
    have hξ₀_next : cross2D ξ₀ (ν (M.facePerm d).snd) = cross2D ξ₀ (ν d.snd) := by
      rw [← sub_eq_zero, ← cross2D_sub_right, hlam, cross2D_smul_right, hξ₀_e₁, mul_zero]
    let S : Finset ℂ := {ν dw.fst - ν d.snd}
    have hS : ∀ z ∈ S, 0 < cross2D ξ₀ z := by
      intro z hz; rw [Finset.mem_singleton.mp hz, cross2D_sub_right, hξ₀_snd, ← cross2D_sub_right]
      exact hdw_pos
    obtain ⟨t, ht_pos, hξ_ne, hξ_S, hξ_out⟩ :=
      exists_pos_perturb_generic_outer hout_conv hindep S hS
    let ξ := ξ₀ + t • η
    obtain ⟨tie, htie_inj⟩ := exists_injective_real (V := V)
    obtain ⟨x, -, -, -, -, -, -, hx_lt, -, -, -, -, hext⟩ :=
      exists_perturbed_height h3 M hout_cyc hout_conv hξ_ne hξ_out htie_inj
    have hx_01 : x d.fst < x d.snd := by
      apply hx_lt
      have hpos : 0 < cross2D ξ e₁ := by
        dsimp only [ξ]; rw [cross2D_add_left, hξ₀_e₁, zero_add, cross2D_smul_left]
        exact mul_pos ht_pos hηe₁
      rw [cross2D_sub_right] at hpos; linarith
    have hx_21 : x (M.facePerm d).snd < x d.snd := by
      apply hx_lt
      have hneg : cross2D ξ (ν (M.facePerm d).snd - ν d.snd) < 0 := by
        rw [hlam, cross2D_smul_right]
        have hpos : 0 < cross2D ξ e₁ := by
          dsimp only [ξ]; rw [cross2D_add_left, hξ₀_e₁, zero_add, cross2D_smul_left]
          exact mul_pos ht_pos hηe₁
        nlinarith
      rw [cross2D_sub_right] at hneg; linarith
    have hx_w1 : x d.snd < x dw.fst := by
      apply hx_lt
      have hpos := hξ_S (ν dw.fst - ν d.snd) (by simp [S])
      rw [cross2D_sub_right] at hpos; linarith
    obtain ⟨kw, hkwL, hkw_eq⟩ := (sameFace_iff_exists_pow_lt M).mp (M.sameFace_symm hdw_sf)
    have hkw_ge3 : 3 ≤ kw := by
      by_contra hlt; have : kw = 0 ∨ kw = 1 ∨ kw = 2 := by omega
      rcases this with rfl | rfl | rfl
      · simp only [pow_zero, Perm.one_apply] at hkw_eq; rw [← hkw_eq] at hx_w1; linarith
      · simp only [pow_one] at hkw_eq
        rw [← hkw_eq, M.facePerm_fst] at hx_w1; exact lt_irrefl _ hx_w1
      · have hfst2 : ((M.facePerm ^ 2) d).fst = (M.facePerm d).snd := by
          rw [pow_two, Perm.mul_apply, M.facePerm_fst]
        rw [← hkw_eq, hfst2] at hx_w1; linarith
    -- Valleys at `(0, 1, 2, kw)`: `v_0 < v_1`, `v_2 < v_1`, `v_2 < v_kw`, `v_0 < v_kw`.
    have h4 := four_le_faceExtrema_of_valleys M x d (a := 0) (b := 1) (c := 2) (d := kw)
      zero_lt_one (by decide) (by omega) hkwL
      (by rw [pow_zero, Perm.one_apply, pow_one, M.facePerm_fst]; exact hx_01)
      (by rw [pow_one, pow_two, Perm.mul_apply, M.facePerm_fst, M.facePerm_fst]; exact hx_21)
      (by rw [pow_two, Perm.mul_apply, M.facePerm_fst, hkw_eq]; linarith)
      (by rw [pow_zero, Perm.one_apply, hkw_eq]; linarith)
    have h2 := hext d
    omega
  · -- 180° corner: lam > 0, so (ν (M.facePerm d).snd - ν d.snd) = (-lam) • (ν d.fst - ν d.snd)!
    have hno180 := tuttePos_no_antipodal_corner h3 M hout_cyc hout_conv d.symm
    refine hno180 ⟨lam, hpos, ?_⟩
    rw [(M.facePerm_apply d).symm]
    change ν (M.facePerm d).snd - ν d.snd = (-lam) • (ν d.fst - ν d.snd)
    rw [hlam, show ν d.fst - ν d.snd = -e₁ by simp [e₁], smul_neg, neg_smul, neg_neg]

/-- **Every Face is Strictly Convex (CCW or CW)**: for every dart `d₀` of `M`, every vertex of
`faceCycle M d₀` outside `{d₀.fst, d₀.snd}` lies strictly on the SAME side of the directed edge
`ν d₀.fst → ν d₀.snd`. -/
theorem tuttePos_face_same_side [Fintype V] {H : SimpleGraph V}
    (h3 : H.IsVertexConnected 3) (M : PlanarMap H) {outer : List V}
    (hout_cyc : H.IsCycleList outer) {ν₀ : V → ℂ} (hout_conv : IsStrictConvexPoly ν₀ outer)
    (d₀ : H.Dart) :
    let hconn := h3.connected (by decide)
    have hout_ne : outer ≠ [] := fun h ↦ by have := hout_conv.1; simp [h] at this
    let ν := tuttePos H hconn outer hout_ne ν₀
    (∀ k : ℕ, 2 ≤ k → k < faceLen M d₀ →
      0 < cross2D (ν d₀.snd - ν d₀.fst) (ν ((M.facePerm ^ k) d₀).fst - ν d₀.fst)) ∨
    (∀ k : ℕ, 2 ≤ k → k < faceLen M d₀ →
      cross2D (ν d₀.snd - ν d₀.fst) (ν ((M.facePerm ^ k) d₀).fst - ν d₀.fst) < 0) := by
  classical
  dsimp only
  have hconn := h3.connected (by decide)
  have hout_ne : outer ≠ [] := fun h ↦ by have := hout_conv.1; simp [h] at this
  set ν := tuttePos H hconn outer hout_ne ν₀
  have h2 : H.IsVertexConnected 2 := by
    rw [isVertexConnected_iff] at h3 ⊢
    exact ⟨le_trans (by decide) h3.1, fun _ hs ↦ h3.2 (lt_trans hs (by decide))⟩
  let L := faceLen M d₀
  have hL3 : 3 ≤ L := three_le_faceLen h2 M d₀
  let e := ν d₀.snd - ν d₀.fst
  have he_ne : e ≠ 0 := sub_ne_zero.mpr (tuttePos_adj_ne h3 M hout_cyc hout_conv d₀.adj).symm
  -- Corner at d₀.snd (index 2) and corner at d₀.fst (index L - 1) both have nonzero cross2D!
  have hcr2_ne : cross2D e (ν ((M.facePerm ^ 2) d₀).fst - ν d₀.fst) ≠ 0 := by
    have h1 := tuttePos_corner_cross2D_ne_zero h3 M hout_cyc hout_conv d₀
    have hfst : ((M.facePerm ^ 2) d₀).fst = (M.facePerm d₀).snd := by
      rw [pow_two, Perm.mul_apply, M.facePerm_fst]
    have hshift : cross2D e (ν (M.facePerm d₀).snd - ν d₀.fst) =
        cross2D e (ν (M.facePerm d₀).snd - ν d₀.snd) := by
      rw [show ν (M.facePerm d₀).snd - ν d₀.fst = (ν (M.facePerm d₀).snd - ν d₀.snd) + e by
        simp [e], cross2D_add_right, cross2D_self, add_zero]
    rw [hfst, hshift]; exact h1
  have hcr_prev_ne : cross2D e (ν ((M.facePerm ^ (L - 1)) d₀).fst - ν d₀.fst) ≠ 0 := by
    let d_prev := (M.facePerm ^ (L - 1)) d₀
    have hstep : M.facePerm d_prev = d₀ := by
      change (M.facePerm ^ 1) ((M.facePerm ^ (L - 1)) d₀) = d₀
      rw [← Perm.mul_apply, ← pow_add, show 1 + (L - 1) = L by omega, facePerm_pow_faceLen]
    have h1 := tuttePos_corner_cross2D_ne_zero h3 M hout_cyc hout_conv d_prev
    rw [hstep] at h1
    have hsnd : d_prev.snd = d₀.fst := by rw [← M.facePerm_fst, hstep]
    rw [hsnd] at h1
    have hskew : cross2D e (ν d_prev.fst - ν d₀.fst) =
        cross2D (ν d₀.fst - ν d_prev.fst) e := by
      rw [cross2D_skew, show ν d₀.fst - ν d_prev.fst = -(ν d_prev.fst - ν d₀.fst) by ring,
        cross2D_neg_left]
    rw [hskew]; exact h1
  -- Show `v_2` and `v_{L-1}` have the same strict sign, and all other `v_k` share it.
  have hcheck : ∀ ξ₀ : ℂ, ξ₀ = e ∨ ξ₀ = -e →
      0 < cross2D ξ₀ (ν ((M.facePerm ^ 2) d₀).fst - ν d₀.fst) →
      ∀ k : ℕ, 2 ≤ k → k < L → 0 < cross2D ξ₀ (ν ((M.facePerm ^ k) d₀).fst - ν d₀.fst) := by
    intro ξ₀ hξ₀_eq h2_pos
    have hξ₀_e : cross2D ξ₀ e = 0 := by
      rcases hξ₀_eq with rfl | rfl
      · exact cross2D_self e
      · rw [cross2D_neg_left, cross2D_self, neg_zero]
    have hξ₀_ne : ξ₀ ≠ 0 := by
      rcases hξ₀_eq with rfl | rfl
      · exact he_ne
      · exact neg_ne_zero.mpr he_ne
    have hξ₀_snd : cross2D ξ₀ (ν d₀.snd) = cross2D ξ₀ (ν d₀.fst) := by
      rw [← sub_eq_zero, ← cross2D_sub_right]; exact hξ₀_e
    have hprev_ne : cross2D ξ₀ (ν ((M.facePerm ^ (L - 1)) d₀).fst - ν d₀.fst) ≠ 0 := by
      rcases hξ₀_eq with rfl | rfl
      · exact hcr_prev_ne
      · rw [cross2D_neg_left, neg_ne_zero]; exact hcr_prev_ne
    -- First rule out cross2D ξ₀ (v_{L-1} - v_0) < 0!
    have hprev_pos : 0 < cross2D ξ₀ (ν ((M.facePerm ^ (L - 1)) d₀).fst - ν d₀.fst) := by
      by_contra hle
      have hprev_neg : cross2D ξ₀ (ν ((M.facePerm ^ (L - 1)) d₀).fst - ν d₀.fst) < 0 :=
        lt_of_le_of_ne (not_lt.mp hle) hprev_ne
      -- Perturb ξ₀ by η = I * e so cross2D η e < 0 (making x v_1 < x v_0)!
      -- Wait: v_{L-1} (< v_1), v_0 (> v_1), v_1 (< v_0), v_2 (> v_0):
      -- Along the face, `v_0 → v_1` (down), `v_1 → v_2` (up), `v_2 → … → v_{L-1}` (down),
      -- `v_{L-1} → v_0` (up) give four alternating darts (`4 ≤ faceExtrema = 2`).
      let η : ℂ := Complex.I * e
      have hηe : cross2D η e < 0 := by
        dsimp only [η]; rw [cross2D_skew]; linarith [cross2D_I_mul_pos he_ne]
      have hindep : cross2D ξ₀ η ≠ 0 := by
        rcases hξ₀_eq with rfl | rfl
        · exact ne_of_gt (cross2D_I_mul_pos he_ne)
        · rw [cross2D_neg_left, neg_ne_zero]; exact ne_of_gt (cross2D_I_mul_pos he_ne)
      let S : Finset ℂ := {ν ((M.facePerm ^ 2) d₀).fst - ν d₀.fst,
        ν d₀.fst - ν ((M.facePerm ^ (L - 1)) d₀).fst,
        ν ((M.facePerm ^ 2) d₀).fst - ν d₀.snd,
        ν d₀.snd - ν ((M.facePerm ^ (L - 1)) d₀).fst}
      have hS : ∀ z ∈ S, 0 < cross2D ξ₀ z := by
        intro z hz; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact h2_pos
        · rw [cross2D_sub_right] at hprev_neg ⊢; linarith
        · rw [cross2D_sub_right, hξ₀_snd, ← cross2D_sub_right]; exact h2_pos
        · rw [cross2D_sub_right, hξ₀_snd]; rw [cross2D_sub_right] at hprev_neg; linarith
      obtain ⟨t, ht_pos, hξ_ne, hξ_S, hξ_out⟩ :=
        exists_pos_perturb_generic_outer hout_conv hindep S hS
      let ξ := ξ₀ + t • η
      obtain ⟨tie, htie_inj⟩ := exists_injective_real (V := V)
      obtain ⟨x, -, -, -, -, -, -, hx_lt, -, -, -, -, hext⟩ :=
        exists_perturbed_height h3 M hout_cyc hout_conv hξ_ne hξ_out htie_inj
      have hx_10 : x d₀.snd < x d₀.fst := by
        apply hx_lt
        have hneg : cross2D ξ e < 0 := by
          dsimp only [ξ]; rw [cross2D_add_left, hξ₀_e, zero_add, cross2D_smul_left]
          nlinarith
        rw [cross2D_sub_right] at hneg; linarith
      have hx_12 : x d₀.snd < x ((M.facePerm ^ 2) d₀).fst := by
        apply hx_lt
        have h := hξ_S (ν ((M.facePerm ^ 2) d₀).fst - ν d₀.snd) (by simp [S])
        rw [cross2D_sub_right] at h; linarith
      have hx_p1 : x ((M.facePerm ^ (L - 1)) d₀).fst < x d₀.snd := by
        apply hx_lt
        have h := hξ_S (ν d₀.snd - ν ((M.facePerm ^ (L - 1)) d₀).fst) (by simp [S])
        rw [cross2D_sub_right] at h; linarith
      have hx_p0 : x ((M.facePerm ^ (L - 1)) d₀).fst < x d₀.fst := by
        apply hx_lt
        have h := hξ_S (ν d₀.fst - ν ((M.facePerm ^ (L - 1)) d₀).fst) (by simp [S])
        rw [cross2D_sub_right] at h; linarith
      have hL4 : 4 ≤ L := by
        by_contra hlt; have hL3' : L = 3 := by omega
        have : L - 1 = 2 := by omega
        rw [this] at hx_p1; linarith
      -- Shift `d₀` to `d₁ = M.facePerm d₀` so the valleys lie at indices `0 < 1 < L-2 < L-1`.
      let d₁ := M.facePerm d₀
      have hsf1 : M.SameFace d₁ d₀ := M.sameFace_symm ⟨1, by simp [d₁]⟩
      have hlen1 : faceLen M d₁ = L := hsf1.minimalPeriod_eq
      have hpow1 : ∀ m : ℕ, (M.facePerm ^ m) d₁ = (M.facePerm ^ (m + 1)) d₀ := by
        intro m; dsimp only [d₁]; rw [← Perm.mul_apply, ← pow_succ]
      have h4 := four_le_faceExtrema_of_valleys M x d₁ (a := 0) (b := 1) (c := L - 2) (d := L - 1)
        zero_lt_one (by omega) (by omega) (by rw [hlen1]; omega)
        (by rw [pow_zero, Perm.one_apply, M.facePerm_fst, hpow1]; exact hx_12)
        (by rw [hpow1, hpow1, show L - 2 + 1 = L - 1 by omega]; linarith)
        (by rw [hpow1, hpow1, show L - 2 + 1 = L - 1 by omega, show L - 1 + 1 = L by omega,
              facePerm_pow_faceLen]; exact hx_p0)
        (by rw [pow_zero, Perm.one_apply, M.facePerm_fst, hpow1, show L - 1 + 1 = L by omega,
              facePerm_pow_faceLen]; exact hx_10)
      have hsame : faceExtrema M x d₁ = faceExtrema M x d₀ := faceExtrema_of_sameFace M x hsf1
      rw [hsame, hext d₀] at h4
      omega
    -- Now both v_2 and v_{L-1} have cross2D ξ₀ > cross2D ξ₀ (ν d₀.fst)!
    -- Suppose some k ∈ [2, L) has cross2D ξ₀ (v_k - v_0) ≤ 0!
    intro k hk2 hkL
    by_contra hle
    push Not at hle
    have hk_gt2 : 2 < k := lt_of_le_of_ne hk2 fun hEq ↦ by rw [← hEq] at hle; linarith
    have hk_lt_prev : k < L - 1 := lt_of_le_of_ne (by omega) fun hEq ↦ by rw [hEq] at hle; linarith
    -- Perturb ξ₀ slightly (keeping v_2 and v_{L-1} strictly above BOTH v_0 and v_k)!
    let η : ℂ := Complex.I * e
    have hindep : cross2D ξ₀ η ≠ 0 := by
      rcases hξ₀_eq with rfl | rfl
      · exact ne_of_gt (cross2D_I_mul_pos he_ne)
      · rw [cross2D_neg_left, neg_ne_zero]; exact ne_of_gt (cross2D_I_mul_pos he_ne)
    let S : Finset ℂ :=
      {ν ((M.facePerm ^ 2) d₀).fst - ν d₀.fst,
       ν ((M.facePerm ^ (L - 1)) d₀).fst - ν d₀.fst,
       ν ((M.facePerm ^ 2) d₀).fst - ν ((M.facePerm ^ k) d₀).fst,
       ν ((M.facePerm ^ (L - 1)) d₀).fst - ν ((M.facePerm ^ k) d₀).fst}
    have hS : ∀ z ∈ S, 0 < cross2D ξ₀ z := by
      intro z hz; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact h2_pos
      · exact hprev_pos
      · rw [cross2D_sub_right] at h2_pos hle ⊢; linarith
      · rw [cross2D_sub_right] at hprev_pos hle ⊢; linarith
    obtain ⟨t, -, hξ_ne, hξ_S, hξ_out⟩ :=
      exists_pos_perturb_generic_outer hout_conv hindep S hS
    let ξ := ξ₀ + t • η
    obtain ⟨tie, htie_inj⟩ := exists_injective_real (V := V)
    obtain ⟨x, -, -, -, -, -, -, hx_lt, -, -, -, -, hext⟩ :=
      exists_perturbed_height h3 M hout_cyc hout_conv hξ_ne hξ_out htie_inj
    have h02 : x d₀.fst < x ((M.facePerm ^ 2) d₀).fst := by
      apply hx_lt
      have h := hξ_S (ν ((M.facePerm ^ 2) d₀).fst - ν d₀.fst) (by simp [S])
      rw [cross2D_sub_right] at h; linarith
    have hk2' : x ((M.facePerm ^ k) d₀).fst < x ((M.facePerm ^ 2) d₀).fst := by
      apply hx_lt
      have h := hξ_S (ν ((M.facePerm ^ 2) d₀).fst - ν ((M.facePerm ^ k) d₀).fst) (by simp [S])
      rw [cross2D_sub_right] at h; linarith
    have hkp : x ((M.facePerm ^ k) d₀).fst < x ((M.facePerm ^ (L - 1)) d₀).fst := by
      apply hx_lt
      have h := hξ_S (ν ((M.facePerm ^ (L - 1)) d₀).fst - ν ((M.facePerm ^ k) d₀).fst)
        (by simp [S])
      rw [cross2D_sub_right] at h; linarith
    have h0p : x d₀.fst < x ((M.facePerm ^ (L - 1)) d₀).fst := by
      apply hx_lt
      have h := hξ_S (ν ((M.facePerm ^ (L - 1)) d₀).fst - ν d₀.fst) (by simp [S])
      rw [cross2D_sub_right] at h; linarith
    have h4 := four_le_faceExtrema_of_valleys M x d₀ (a := 0) (b := 2) (c := k) (d := L - 1)
      (by decide) hk_gt2 hk_lt_prev (by omega)
      (by simpa using h02) hk2' hkp (by simpa using h0p)
    rw [hext d₀] at h4
    omega
  rcases lt_or_gt_of_ne hcr2_ne with hneg | hpos
  · right
    have h := hcheck (-e) (Or.inr rfl) (by rw [cross2D_neg_left]; linarith)
    intro k hk2 hkL
    have hk := h k hk2 hkL
    rw [cross2D_neg_left] at hk; linarith
  · left
    exact hcheck e (Or.inl rfl) hpos

/-- Every face cycle `faceCycle M d₀` is strictly convex either CCW (`IsStrictConvexPoly ν F`)
or CW (`∀ i j, ... < 0`). -/
theorem tuttePos_face_isStrictConvex_or_cw [Fintype V] {H : SimpleGraph V}
    (h3 : H.IsVertexConnected 3) (M : PlanarMap H) {outer : List V}
    (hout_cyc : H.IsCycleList outer) {ν₀ : V → ℂ} (hout_conv : IsStrictConvexPoly ν₀ outer)
    (d₀ : H.Dart) :
    let hconn := h3.connected (by decide)
    have hout_ne : outer ≠ [] := fun h ↦ by have := hout_conv.1; simp [h] at this
    let ν := tuttePos H hconn outer hout_ne ν₀
    IsStrictConvexPoly ν (faceCycle M d₀) ∨
      (∀ d : H.Dart, M.SameFace d d₀ →
        cross2D (ν d.snd - ν d.fst) (ν (M.facePerm d).snd - ν d.fst) < 0) := by
  classical
  dsimp only
  have hconn := h3.connected (by decide)
  have hout_ne : outer ≠ [] := fun h ↦ by have := hout_conv.1; simp [h] at this
  set ν := tuttePos H hconn outer hout_ne ν₀
  have h2 : H.IsVertexConnected 2 := by
    rw [isVertexConnected_iff] at h3 ⊢
    exact ⟨le_trans (by decide) h3.1, fun _ hs ↦ h3.2 (lt_trans hs (by decide))⟩
  have hcyc := isCycleList_faceCycle h2 M d₀
  -- Define corner sign at dart d: cross2D (ν d.snd - ν d.fst) (ν (M.facePerm d).snd - ν d.fst).
  -- By cross2D_sub_cycle, this equals the corner sign at M.facePerm d if we check edge-to-edge:
  -- Wait: for d, the triangle (d.fst, d.snd, (M.facePerm d).snd) has the SAME signed area whether
  -- measured from edge d or from edge M.facePerm d!
  -- So edge d and edge M.facePerm d have the SAME strict side (both > 0 or both < 0)!
  have hside_step : ∀ d : H.Dart,
      (∀ k : ℕ, 2 ≤ k → k < faceLen M d →
        0 < cross2D (ν d.snd - ν d.fst) (ν ((M.facePerm ^ k) d).fst - ν d.fst)) →
      (∀ k : ℕ, 2 ≤ k → k < faceLen M (M.facePerm d) →
        0 < cross2D (ν (M.facePerm d).snd - ν (M.facePerm d).fst)
          (ν ((M.facePerm ^ k) (M.facePerm d)).fst - ν (M.facePerm d).fst)) := by
    intro d hd_pos
    rcases tuttePos_face_same_side h3 M hout_cyc hout_conv (M.facePerm d) with hpos | hneg
    · exact hpos
    · exfalso
      let L := faceLen M d
      have hL3 : 3 ≤ L := three_le_faceLen h2 M d
      have hL_eq : faceLen M (M.facePerm d) = L := (M.sameFace_symm ⟨1, by simp⟩).minimalPeriod_eq
      -- Evaluate hd_pos at k = 2 (vertex (M.facePerm d).snd) and hneg at k = L - 1 (vertex d.fst)!
      have h1 := hd_pos 2 (by decide) (by omega)
      have h2' := hneg (L - 1) (by omega) (by rw [hL_eq]; omega)
      have hfst2 : ((M.facePerm ^ 2) d).fst = (M.facePerm d).snd := by
        rw [pow_two, Perm.mul_apply, M.facePerm_fst]
      have hfst_prev : ((M.facePerm ^ (L - 1)) (M.facePerm d)).fst = d.fst := by
        rw [← Perm.mul_apply, ← pow_succ, show L - 1 + 1 = L by omega, facePerm_pow_faceLen]
      rw [hfst2] at h1
      rw [hfst_prev, M.facePerm_fst] at h2'
      rw [cross2D_sub_cycle (ν d.fst) (ν d.snd) (ν (M.facePerm d).snd)] at h1
      linarith
  have hside_pow : ∀ (n : ℕ),
      (∀ k : ℕ, 2 ≤ k → k < faceLen M d₀ →
        0 < cross2D (ν d₀.snd - ν d₀.fst) (ν ((M.facePerm ^ k) d₀).fst - ν d₀.fst)) →
      ∀ k : ℕ, 2 ≤ k → k < faceLen M ((M.facePerm ^ n) d₀) →
        0 < cross2D (ν ((M.facePerm ^ n) d₀).snd - ν ((M.facePerm ^ n) d₀).fst)
          (ν ((M.facePerm ^ k) ((M.facePerm ^ n) d₀)).fst - ν ((M.facePerm ^ n) d₀).fst) := by
    intro n h0
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact hside_step ((M.facePerm ^ n) d₀) ih
  have hside_step_neg : ∀ d : H.Dart,
      (∀ k : ℕ, 2 ≤ k → k < faceLen M d →
        cross2D (ν d.snd - ν d.fst) (ν ((M.facePerm ^ k) d).fst - ν d.fst) < 0) →
      (∀ k : ℕ, 2 ≤ k → k < faceLen M (M.facePerm d) →
        cross2D (ν (M.facePerm d).snd - ν (M.facePerm d).fst)
          (ν ((M.facePerm ^ k) (M.facePerm d)).fst - ν (M.facePerm d).fst) < 0) := by
    intro d hd_neg
    rcases tuttePos_face_same_side h3 M hout_cyc hout_conv (M.facePerm d) with hpos | hneg
    · exfalso
      let L := faceLen M d
      have hL3 : 3 ≤ L := three_le_faceLen h2 M d
      have hL_eq : faceLen M (M.facePerm d) = L := (M.sameFace_symm ⟨1, by simp⟩).minimalPeriod_eq
      have h1 := hd_neg 2 (by decide) (by omega)
      have h2' := hpos (L - 1) (by omega) (by rw [hL_eq]; omega)
      have hfst2 : ((M.facePerm ^ 2) d).fst = (M.facePerm d).snd := by
        rw [pow_two, Perm.mul_apply, M.facePerm_fst]
      have hfst_prev : ((M.facePerm ^ (L - 1)) (M.facePerm d)).fst = d.fst := by
        rw [← Perm.mul_apply, ← pow_succ, show L - 1 + 1 = L by omega, facePerm_pow_faceLen]
      rw [hfst2] at h1
      rw [hfst_prev, M.facePerm_fst] at h2'
      rw [cross2D_sub_cycle (ν d.fst) (ν d.snd) (ν (M.facePerm d).snd)] at h1
      linarith
    · exact hneg
  have hside_pow_neg : ∀ (n : ℕ),
      (∀ k : ℕ, 2 ≤ k → k < faceLen M d₀ →
        cross2D (ν d₀.snd - ν d₀.fst) (ν ((M.facePerm ^ k) d₀).fst - ν d₀.fst) < 0) →
      ∀ k : ℕ, 2 ≤ k → k < faceLen M ((M.facePerm ^ n) d₀) →
        cross2D (ν ((M.facePerm ^ n) d₀).snd - ν ((M.facePerm ^ n) d₀).fst)
          (ν ((M.facePerm ^ k) ((M.facePerm ^ n) d₀)).fst - ν ((M.facePerm ^ n) d₀).fst) < 0 := by
    intro n h0
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact hside_step_neg ((M.facePerm ^ n) d₀) ih
  rcases tuttePos_face_same_side h3 M hout_cyc hout_conv d₀ with hpos | hneg
  · left
    refine ⟨(isCycleList_iff.mp hcyc).1, (isCycleList_iff.mp hcyc).2.1, fun i j hji hjn ↦ ?_⟩
    have hi : i.val < faceLen M d₀ := by simpa [faceCycle_length] using i.isLt
    have hj : j.val < faceLen M d₀ := by simpa [faceCycle_length] using j.isLt
    let L := faceLen M d₀
    let k := (j.val + L - i.val) % L
    have hk_lt : k < L := Nat.mod_lt _ (faceLen_pos M d₀)
    have hlen_eq : faceLen M ((M.facePerm ^ i.val) d₀) = L :=
      (M.sameFace_symm ⟨(i.val : ℤ), by simp⟩).minimalPeriod_eq
    have hik : (i.val + k) % L = j.val := by
      dsimp only [k]
      rw [Nat.add_mod_mod, show i.val + (j.val + L - i.val) = j.val + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have hk2 : 2 ≤ k := by
      by_contra hlt; have : k = 0 ∨ k = 1 := by omega
      rcases this with hk0 | hk1
      · rw [hk0, Nat.add_zero, Nat.mod_eq_of_lt hi] at hik
        exact hji (Fin.ext hik.symm)
      · rw [hk1] at hik
        exact hjn (by simpa [faceCycle_length] using hik.symm)
    have hmain := hside_pow i.val hpos k hk2 (by rw [hlen_eq]; exact hk_lt)
    have hstep1 : ((M.facePerm ^ ((i.val + 1) % L)) d₀).fst = ((M.facePerm ^ i.val) d₀).snd := by
      rw [facePerm_pow_mod_faceLen, facePerm_pow_fst_succ]
    have hstep2 :
        ((M.facePerm ^ k) ((M.facePerm ^ i.val) d₀)).fst = ((M.facePerm ^ j.val) d₀).fst := by
      rw [← Perm.mul_apply, ← pow_add, add_comm k i.val, ← facePerm_pow_mod_faceLen, hik]
    simp only [faceCycle_getElem, faceCycle_length]
    rw [hstep1, ← hstep2]
    exact hmain
  · right
    intro d hsf
    obtain ⟨n, hn, rfl⟩ := (sameFace_iff_exists_pow_lt M).mp (M.sameFace_symm hsf)
    have hL3 : 3 ≤ faceLen M ((M.facePerm ^ n) d₀) := three_le_faceLen h2 M _
    have h := hside_pow_neg n hneg 2 (by decide) (by omega)
    have hfst2 : ((M.facePerm ^ 2) ((M.facePerm ^ n) d₀)).fst =
        (M.facePerm ((M.facePerm ^ n) d₀)).snd := by
      rw [pow_two, Perm.mul_apply, M.facePerm_fst]
    rwa [hfst2] at h

/-! ### 4. Orientation Propagation: Every Interior Face is CCW Strictly Convex -/

/-- **All Interior Faces Are CCW Strictly Convex**: in a Tutte harmonic embedding of a
`3`-connected planar map `M` with outer-face dart `d_out` and strictly convex CCW outer polygon
`outer = outerCycle M d_out`, every interior face `F ∈ interiorFaces M d_out` satisfies
`IsStrictConvexPoly ν F`. -/
theorem tuttePos_interiorFaces_convex [Fintype V] {H : SimpleGraph V}
    (h3 : H.IsVertexConnected 3) (M : PlanarMap H) (d_out : H.Dart)
    {ν₀ : V → ℂ} (hout_conv : IsStrictConvexPoly ν₀ (outerCycle M d_out)) :
    let hconn := h3.connected (by decide)
    have hout_ne : outerCycle M d_out ≠ [] := fun h ↦ by have := hout_conv.1; simp [h] at this
    let ν := tuttePos H hconn (outerCycle M d_out) hout_ne ν₀
    ∀ F ∈ interiorFaces M d_out, IsStrictConvexPoly ν F := by
  classical
  dsimp only
  have hconn := h3.connected (by decide)
  have h2 : H.IsVertexConnected 2 := by
    rw [isVertexConnected_iff] at h3 ⊢
    exact ⟨le_trans (by decide) h3.1, fun _ hs ↦ h3.2 (lt_trans hs (by decide))⟩
  let outer := outerCycle M d_out
  have hout_cyc : H.IsCycleList outer := isCycleList_outerCycle h2 M d_out
  have hout_ne : outer ≠ [] := fun h ↦ by
    have := hout_conv.1; rw [show outerCycle M d_out = [] from h] at this; simp at this
  set ν := tuttePos H hconn outer hout_ne ν₀
  have hν_eq : ∀ w ∈ outer, ν w = ν₀ w := fun w hw ↦ tuttePos_eq_of_mem H hconn outer hout_ne ν₀ hw
  have hconv_ν : IsStrictConvexPoly ν outer := by
    refine ⟨hout_conv.1, hout_conv.2.1, fun i j h1 h2' ↦ ?_⟩
    rw [hν_eq _ (List.getElem_mem _), hν_eq _ (List.getElem_mem _), hν_eq _ (List.getElem_mem _)]
    exact hout_conv.2.2 i j h1 h2'
  -- Define `CW := {d : H.Dart | ¬ M.SameFace d d_out ∧ ¬ IsStrictConvexPoly ν (faceCycle M d)}`.
  -- Show `CW` is closed under `M.facePerm` and `H.dartSymmPerm`, hence empty by transitivity.
  let CW : Set H.Dart := {d | ¬ M.SameFace d d_out ∧ ¬ IsStrictConvexPoly ν (faceCycle M d)}
  -- 1. If `M.SameFace d₁ d₂`, then `faceCycle M d₂` is a rotation of `faceCycle M d₁`.
  have hrot_cycle : ∀ {d₁ d₂ : H.Dart}, M.SameFace d₁ d₂ →
      (IsStrictConvexPoly ν (faceCycle M d₁) ↔ IsStrictConvexPoly ν (faceCycle M d₂)) := by
    intro d₁ d₂ hsf
    obtain ⟨k, -, rfl⟩ := (sameFace_iff_exists_pow_lt M).mp hsf
    have hlen_eq : faceLen M ((M.facePerm ^ k) d₁) = faceLen M d₁ :=
      (M.sameFace_symm ⟨(k : ℤ), by simp⟩).minimalPeriod_eq
    have heq_rot : faceCycle M ((M.facePerm ^ k) d₁) = (faceCycle M d₁).rotate k := by
      apply List.ext_getElem
      · simp [faceCycle_length, hlen_eq]
      · intro i hi1 hi2
        rw [List.getElem_rotate, faceCycle_getElem, faceCycle_getElem, faceCycle_length]
        rw [← Perm.mul_apply, ← pow_add, ← facePerm_pow_mod_faceLen, add_comm]
    rw [heq_rot, isStrictConvexPoly_rotate_iff]
  -- 2. Base: if `M.SameFace d.symm d_out`, then `d ∉ CW` (`faceCycle M d` is CCW).
  have hnot_CW_outer_adj : ∀ d : H.Dart, M.SameFace d.symm d_out → d ∉ CW := by
    intro d hsf_symm ⟨_, hnot_ccw⟩
    rcases tuttePos_face_isStrictConvex_or_cw h3 M hout_cyc hout_conv d with hccw | hcw
    · exact hnot_ccw hccw
    · have hneg := hcw d (M.sameFace_refl d)
      have hdir : hasDirEdge outer d.fst d.snd :=
        (hasDirEdge_outerCycle_iff h2 M d_out d.fst d.snd).mpr ⟨d, hsf_symm, rfl, rfl⟩
      obtain ⟨i, hi, h1, h2'⟩ := hdir
      let w := (M.facePerm d).snd
      have hw_ne1 : w ≠ d.fst := by
        have hcyc := isCycleList_faceCycle h2 M d
        have hL3 : 3 ≤ faceLen M d := three_le_faceLen h2 M d
        have hinj := List.nodup_iff_injective_getElem.mp (isCycleList_iff.mp hcyc).2.1
        intro heq
        have hidx : (2 : ℕ) = 0 := congrArg Fin.val (hinj
          (a₁ := ⟨2, by rw [faceCycle_length]; omega⟩)
          (a₂ := ⟨0, by rw [faceCycle_length]; omega⟩)
          (by simp only [faceCycle_getElem, pow_two, Perm.mul_apply, M.facePerm_fst, pow_zero,
                Perm.one_apply]; exact heq))
        omega
      have hw_ne2 : w ≠ d.snd := by
        have h := (M.facePerm d).adj.ne.symm
        rwa [M.facePerm_fst] at h
      have hpos : 0 < cross2D (ν d.snd - ν d.fst) (ν w - ν d.fst) := by
        by_cases hw_out : w ∈ outer
        · obtain ⟨j, hj, hwj⟩ := List.getElem_of_mem hw_out
          have hji : (⟨j, hj⟩ : Fin outer.length) ≠ ⟨i, hi⟩ := fun h ↦ by
            have hEq : j = i := congrArg Fin.val h
            exact hw_ne1 (hwj.symm.trans (by simp only [hEq]; exact h1))
          have hjn : j ≠ (i + 1) % outer.length := fun h ↦
            hw_ne2 (hwj.symm.trans (by simp only [h]; exact h2'))
          have hcr := hconv_ν.2.2 ⟨i, hi⟩ ⟨j, hj⟩ hji hjn
          simpa only [h1, h2', hwj] using hcr
        · have hopen := tuttePos_mem_polyOpen h3 hout_cyc hout_conv hw_out
          have hcr := hopen ⟨i, hi⟩
          simpa only [h1, h2'] using hcr
      linarith
  -- 3. Step: `CW` is closed under `d ↦ d.symm`.
  have hCW_symm : ∀ d : H.Dart, d ∈ CW → d.symm ∈ CW := by
    intro d hdCW
    have hnot_out_symm : ¬ M.SameFace d.symm d_out := fun h ↦ hnot_CW_outer_adj d h hdCW
    refine ⟨hnot_out_symm, fun hsymm_ccw ↦ ?_⟩
    -- At `u = d.fst`, `d` is CW and `d.symm` is CCW, so both `d_prev = M.rot⁻¹ d` and
    -- `d_next = M.rot d` satisfy `cross2D (ν d.snd - ν u) (ν ·.snd - ν u) < 0`.
    set u := d.fst
    set e := ν d.snd - ν u
    have he_ne : e ≠ 0 := sub_ne_zero.mpr (tuttePos_adj_ne h3 M hout_cyc hout_conv d.adj).symm
    let d_prev := M.rot⁻¹ d
    let d_next := M.rot d
    have hd_cw : cross2D e (ν d_prev.snd - ν u) < 0 := by
      rcases tuttePos_face_isStrictConvex_or_cw h3 M hout_cyc hout_conv d with hccw | hcw
      · exact (hdCW.2 hccw).elim
      · have hstep : M.facePerm d_prev.symm = d := by
          rw [M.facePerm_apply, SimpleGraph.Dart.symm_symm]; simp [d_prev]
        have hsf_p : M.SameFace d_prev.symm d := ⟨1, by rw [zpow_one, hstep]⟩
        have hneg := hcw d_prev.symm hsf_p
        rw [hstep] at hneg
        have hpfst : d_prev.fst = u := by
          have := M.rot_fst d_prev; simp [d_prev] at this; exact this.symm
        change cross2D (ν d_prev.fst - ν d_prev.snd) (ν d.snd - ν d_prev.snd) < 0 at hneg
        rw [hpfst, cross2D_sub_cycle (ν d_prev.snd) (ν u) (ν d.snd)] at hneg
        exact hneg
    have hd_next_neg : cross2D e (ν d_next.snd - ν u) < 0 := by
      have hL3 : 3 ≤ faceLen M d.symm := three_le_faceLen h2 M d.symm
      have hcr := hsymm_ccw.2.2 ⟨0, by rw [faceCycle_length]; omega⟩
        ⟨2, by rw [faceCycle_length]; omega⟩
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
        (by
          change 2 ≠ (0 + 1) % (faceCycle M d.symm).length
          rw [faceCycle_length, Nat.mod_eq_of_lt (by omega)]
          omega)
      simp only [faceCycle_getElem, faceCycle_length, zero_add,
        Nat.mod_eq_of_lt (by omega : 1 < faceLen M d.symm),
        pow_zero, Perm.one_apply, pow_one, pow_two, Perm.mul_apply, M.facePerm_fst] at hcr
      have hstep : M.facePerm d.symm = d_next := by
        rw [M.facePerm_apply, SimpleGraph.Dart.symm_symm]
      rw [hstep] at hcr
      change 0 < cross2D (ν u - ν d.snd) (ν d_next.snd - ν d.snd) at hcr
      have heq : cross2D (ν u - ν d.snd) (ν d_next.snd - ν d.snd) =
          -cross2D e (ν d_next.snd - ν u) := by
        rw [show ν u - ν d.snd = -e by simp [e],
          show ν d_next.snd - ν d.snd = (ν d_next.snd - ν u) - e by simp [e],
          cross2D_neg_left, cross2D_sub_right, cross2D_self, sub_zero]
      linarith
    -- Show `u` has some neighbor `w_pos` with `cross2D e (ν w_pos - ν u) > 0`.
    have hex_pos : ∃ w_pos : V, H.Adj u w_pos ∧ 0 < cross2D e (ν w_pos - ν u) := by
      by_cases hu_out : u ∈ outer
      · obtain ⟨i, hi, hui⟩ := List.getElem_of_mem hu_out
        have hlen : 3 ≤ outer.length := hconv_ν.1
        let i_next : Fin outer.length := ⟨(i + 1) % outer.length, Nat.mod_lt _ (by omega)⟩
        let i_prev : Fin outer.length :=
          ⟨(i + outer.length - 1) % outer.length, Nat.mod_lt _ (by omega)⟩
        have hprev_succ : (i_prev.val + 1) % outer.length = i := by
          change ((i + outer.length - 1) % outer.length + 1) % outer.length = i
          rw [Nat.mod_add_mod, show i + outer.length - 1 + 1 = i + outer.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        have hadj_next : H.Adj u outer[i_next.val] := by
          rw [← hui]; exact (isCycleList_iff.mp hout_cyc).2.2 ⟨i, hi⟩
        have hadj_prev : H.Adj u outer[i_prev.val] := by
          rw [← hui]
          have h := (isCycleList_iff.mp hout_cyc).2.2 i_prev
          simpa only [hprev_succ] using h.symm
        have hne_next : d.snd ≠ outer[i_next.val] := by
          intro hEq
          have hdir : hasDirEdge outer u d.snd := ⟨i, hi, hui, hEq.symm⟩
          obtain ⟨e', hsf', hf', hs'⟩ := (hasDirEdge_outerCycle_iff h2 M d_out u d.snd).mp hdir
          have : e' = d := by ext <;> assumption
          exact hnot_out_symm (this ▸ hsf')
        have hne_prev : d.snd ≠ outer[i_prev.val] := by
          intro hEq
          have hdir : hasDirEdge outer d.snd u :=
            ⟨i_prev.val, i_prev.isLt, hEq.symm, by simp [hprev_succ, hui]⟩
          obtain ⟨e', hsf', hf', hs'⟩ := (hasDirEdge_outerCycle_iff h2 M d_out d.snd u).mp hdir
          have : e' = d.symm := by ext <;> assumption
          exact hdCW.1 (by simpa [this] using hsf')
        have hpos_prev : 0 < cross2D e (ν outer[i_prev.val] - ν u) := by
          by_cases hv_out : d.snd ∈ outer
          · obtain ⟨j, hj, hvj⟩ := List.getElem_of_mem hv_out
            have hne1 : (⟨j, hj⟩ : Fin outer.length) ≠ i_prev := fun h ↦ by
              have hEq : j = i_prev.val := congrArg Fin.val h
              exact hne_prev (hvj.symm.trans (by simp only [hEq]))
            have hne2 : j ≠ (i_prev.val + 1) % outer.length := fun h ↦
              d.adj.ne.symm (hvj.symm.trans (by simp only [h, hprev_succ, hui]; rfl))
            have hcr := hconv_ν.2.2 i_prev ⟨j, hj⟩ hne1 hne2
            simp only [hprev_succ, hui, hvj] at hcr
            have heq' : cross2D (ν u - ν outer[i_prev.val]) (ν d.snd - ν outer[i_prev.val]) =
                cross2D e (ν outer[i_prev.val] - ν u) := by
              simp only [e, cross2D_def, Complex.sub_re, Complex.sub_im]; ring
            rwa [heq'] at hcr
          · have hopen := tuttePos_mem_polyOpen h3 hout_cyc hout_conv hv_out
            have hcr := hopen i_prev
            simp only [hprev_succ, hui] at hcr
            have heq' : cross2D (ν u - ν outer[i_prev.val]) (ν d.snd - ν outer[i_prev.val]) =
                cross2D e (ν outer[i_prev.val] - ν u) := by
              simp only [e, cross2D_def, Complex.sub_re, Complex.sub_im]; ring
            rwa [heq'] at hcr
        exact ⟨outer[i_prev.val], hadj_prev, hpos_prev⟩
      · obtain ⟨⟨w_pos, huw_pos, hgt⟩, -⟩ :=
          tuttePos_exists_neighbors_both_sides h3 M hout_cyc hout_conv he_ne hu_out
        exact ⟨w_pos, huw_pos, by rw [cross2D_sub_right]; linarith⟩
    obtain ⟨w_pos, huw_pos, hw_pos_pos⟩ := hex_pos
    -- Perturb `ξ₀ = e` by `η = -(I * e)` so `cross2D η e > 0`, giving `4 ≤ vertexSignChanges`.
    let η : ℂ := -(Complex.I * e)
    have hηe : 0 < cross2D η e := by
      dsimp only [η]; rw [cross2D_neg_left, cross2D_skew, neg_neg]; exact cross2D_I_mul_pos he_ne
    have hindep : cross2D e η ≠ 0 := by
      rw [cross2D_skew, neg_ne_zero]; exact ne_of_gt hηe
    let S : Finset ℂ := {ν u - ν d_prev.snd, ν u - ν d_next.snd, ν w_pos - ν u}
    have hS : ∀ z ∈ S, 0 < cross2D e z := by
      intro z hz; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · rw [cross2D_sub_right] at hd_cw ⊢; linarith
      · rw [cross2D_sub_right] at hd_next_neg ⊢; linarith
      · exact hw_pos_pos
    obtain ⟨t, ht_pos, hξ_ne, hξ_S, hξ_out⟩ :=
      exists_pos_perturb_generic_outer hout_conv hindep S hS
    let ξ := e + t • η
    obtain ⟨tie, htie_inj⟩ := exists_injective_real (V := V)
    obtain ⟨x, v_min, v_max, -, -, -, -, hx_lt, -, hsc, h0min, h0max, -⟩ :=
      exists_perturbed_height h3 M hout_cyc hout_conv hξ_ne hξ_out htie_inj
    have hx_d : x u < x d.snd := by
      apply hx_lt
      have hpos : 0 < cross2D ξ e := by
        dsimp only [ξ]; rw [cross2D_add_left, cross2D_self, zero_add, cross2D_smul_left]
        exact mul_pos ht_pos hηe
      rw [cross2D_sub_right] at hpos; linarith
    have hx_prev : x d_prev.snd < x u := by
      apply hx_lt; have h := hξ_S (ν u - ν d_prev.snd) (by simp [S])
      rw [cross2D_sub_right] at h; linarith
    have hx_next : x d_next.snd < x u := by
      apply hx_lt; have h := hξ_S (ν u - ν d_next.snd) (by simp [S])
      rw [cross2D_sub_right] at h; linarith
    have hx_w_pos : x u < x w_pos := by
      apply hx_lt; have h := hξ_S (ν w_pos - ν u) (by simp [S])
      rw [cross2D_sub_right] at h; linarith
    -- Starting at `d_prev`: `M.rot d_prev = d`, `(M.rot ^ 2) d_prev = d_next`.
    have hpfst : d_prev.fst = u := by
      have := M.rot_fst d_prev; simp [d_prev] at this; exact this.symm
    obtain ⟨kw, hkwL, hkw_eq⟩ :=
      exists_rot_pow_lt M (d₀ := d_prev) (d := ⟨(u, w_pos), huw_pos⟩) hpfst.symm
    have hkw_ge3 : 3 ≤ kw := by
      by_contra hlt; have : kw = 0 ∨ kw = 1 ∨ kw = 2 := by omega
      rcases this with rfl | rfl | rfl
      · simp only [pow_zero, Perm.one_apply] at hkw_eq
        have : d_prev.snd = w_pos := congrArg (fun e : H.Dart ↦ e.snd) hkw_eq
        rw [this] at hx_prev; linarith
      · rw [pow_one, show M.rot d_prev = d by simp [d_prev]] at hkw_eq
        have hcross : cross2D e (ν w_pos - ν u) = 0 := by
          have : d.snd = w_pos := congrArg (fun e : H.Dart ↦ e.snd) hkw_eq
          rw [← this]; exact cross2D_self e
        linarith
      · have h2eq : (M.rot ^ 2) d_prev = d_next := by
          rw [pow_two, Perm.mul_apply]; simp [d_prev, d_next]
        rw [h2eq] at hkw_eq
        have : d_next.snd = w_pos := congrArg (fun e : H.Dart ↦ e.snd) hkw_eq
        rw [this] at hx_next; linarith
    have h4 := four_le_vertexSignChanges_of_alt4 M x d_prev (k₁ := 1) (k₂ := 2) (k₃ := kw)
      zero_lt_one (by decide) (by omega) hkwL
      (by
        have h2eq : (M.rot ^ 2) d_prev = d_next := by
          rw [pow_two, Perm.mul_apply]; simp [d_prev, d_next]
        rw [h2eq, hpfst, show d_next.fst = u from M.rot_fst d]
        simp [not_lt_of_gt hx_prev, not_lt_of_gt hx_next])
      (by
        rw [pow_one, show M.rot d_prev = d by simp [d_prev], hkw_eq]
        simp [u, hx_d, hx_w_pos])
      (by
        rw [pow_one, show M.rot d_prev = d by simp [d_prev], hpfst]
        simp [u, not_lt_of_gt hx_prev, hx_d])
    rw [hpfst] at h4
    by_cases hmin : u = v_min
    · rw [hmin, h0min] at h4; omega
    · by_cases hmax : u = v_max
      · rw [hmax, h0max] at h4; omega
      · rw [hsc u hmin hmax] at h4; omega
  -- 4. CW is also closed under M.facePerm, hence under M.rot = M.facePerm * dartSymmPerm!
  have hCW_face : ∀ d : H.Dart, d ∈ CW → M.facePerm d ∈ CW := by
    intro d hdCW
    have hsf : M.SameFace (M.facePerm d) d := M.sameFace_symm ⟨1, by simp⟩
    refine ⟨fun h ↦ hdCW.1 (M.sameFace_trans (M.sameFace_symm hsf) h), fun hccw ↦ ?_⟩
    exact hdCW.2 ((hrot_cycle hsf).mp hccw)
  have hCW_rot : ∀ d : H.Dart, d ∈ CW → M.rot d ∈ CW := by
    intro d hdCW
    have h1 := hCW_symm d hdCW
    have h2 := hCW_face d.symm h1
    rwa [M.facePerm_apply, SimpleGraph.Dart.symm_symm] at h2
  -- Show CW = ∅ using transitivity of Subgroup.closure {M.rot, dartRev H} on H.Dart!
  have hCW_empty : ∀ d : H.Dart, d ∉ CW := by
    intro d hdCW
    have hpre := M.toPlanarRotation.isPretransitive hconn
    -- Wait: check if hpre uses M.rot and dartRev H!
    obtain ⟨⟨g, hg⟩, hgd⟩ := hpre.exists_smul_eq d d_out
    have hclosed : ∀ f ∈ Subgroup.closure ({M.rot, dartRev H} : Set (Perm H.Dart)),
        ∀ e : H.Dart, e ∈ CW → f e ∈ CW := by
      intro f hf
      refine Subgroup.closure_induction
        (p := fun f _ ↦ ∀ e : H.Dart, e ∈ CW → f e ∈ CW) ?_ ?_ ?_ ?_ hf
      · intro x hx e he
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact hCW_rot e he
        · exact hCW_symm e he
      · intro e he; exact he
      · intro x y _ _ ihx ihy e he; exact ihx _ (ihy e he)
      · intro x hx ihx e he
        -- Since H.Dart is finite, x⁻¹ = x ^ (orderOf x - 1)!
        have : Finite H.Dart := M.finite_dart
        have hpos : 0 < orderOf x := orderOf_pos x
        have hinv : x⁻¹ = x ^ (orderOf x - 1) := by
          apply mul_left_cancel (a := x)
          rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
        rw [hinv]
        have hpow : ∀ n : ℕ, ∀ y ∈ CW, (x ^ n) y ∈ CW := by
          intro n; induction n with
          | zero => intro y hy; exact hy
          | succ n ihn => intro y hy; rw [pow_succ', Perm.mul_apply]; exact ihx _ (ihn y hy)
        exact hpow (orderOf x - 1) e he
    have hout_CW : d_out ∈ CW := hgd ▸ hclosed g hg d hdCW
    exact hout_CW.1 (M.sameFace_refl d_out)
  intro F hF
  rcases (mem_interiorFaces_iff M d_out F).mp hF with ⟨q, hqne, rfl⟩
  have hnot_out : ¬ M.SameFace q.out d_out := fun h ↦
    hqne ((Quotient.out_eq q).symm.trans (Quotient.sound h))
  by_contra hnot
  exact hCW_empty q.out ⟨hnot_out, hnot⟩

end TutteFaceConvexity

end Papers.arxiv_2410_12083
