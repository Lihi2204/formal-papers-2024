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

public import Papers.arxiv_2410_12083.PlanarMapFaces

import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSubdivision
import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Harmonic Tutte Barycentric Embedding and Non-Collinearity

Develops Tutte's discrete harmonic extension (`tuttePos`) on a `3`-vertex-connected planar map
with prescribed strictly convex outer face polygon, proving strict interiority
(`tuttePos_mem_polyOpen`), half-plane connectivity (`preconnected_induce_cross2D_gt/lt`),
non-collinearity of interior neighborhoods via $K_{3,3}$-minor exclusion
(`tuttePos_exists_neighbors_both_sides`), and perturbed injective height functions
(`exists_perturbed_height`).
-/

public section

open SimpleGraph Equiv Equiv.Perm Finset Set

namespace Papers.arxiv_2410_12083

/-! ### 2. Harmonic Tutte Extension and Discrete Maximum Principle -/

section TutteHarmonic

variable {V : Type*}

/-- The discrete Laplacian linear operator on real-valued functions supported on `Sᶜ`. -/
private noncomputable def interiorLaplacian [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Set V) [DecidablePred (· ∈ S)] :
    ({v : V // v ∉ S} → ℝ) →ₗ[ℝ] ({v : V // v ∉ S} → ℝ) where
  toFun f w :=
    (H.degree w.1 : ℝ) * f w -
      ∑ u ∈ (H.neighborFinset w.1).attach, if h : u.1 ∈ S then 0 else f ⟨u.1, h⟩
  map_add' f g := by
    ext w
    simp only [Pi.add_apply, mul_add]
    have hsum :
        ∑ u ∈ (H.neighborFinset w.1).attach,
          ((if h : u.1 ∈ S then (0 : ℝ) else f ⟨u.1, h⟩) +
            (if h : u.1 ∈ S then (0 : ℝ) else g ⟨u.1, h⟩)) =
        ∑ u ∈ (H.neighborFinset w.1).attach,
          (if h : u.1 ∈ S then (0 : ℝ) else f ⟨u.1, h⟩ + g ⟨u.1, h⟩) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs <;> ring
    rw [← hsum, Finset.sum_add_distrib]; ring
  map_smul' c f := by
    ext w
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsum :
        ∑ u ∈ (H.neighborFinset w.1).attach,
          c * (if h : u.1 ∈ S then (0 : ℝ) else f ⟨u.1, h⟩) =
        ∑ u ∈ (H.neighborFinset w.1).attach,
          (if h : u.1 ∈ S then (0 : ℝ) else c * f ⟨u.1, h⟩) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs <;> ring
    rw [← hsum, ← Finset.mul_sum]; ring

private lemma interiorLaplacian_injective [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hconn : H.Connected)
    (S : Set V) [DecidablePred (· ∈ S)] (hSne : S.Nonempty) :
    Function.Injective (interiorLaplacian H S) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  ext w₀
  by_contra hne
  let g : V → ℝ := fun v ↦ if hv : v ∈ S then 0 else f ⟨v, hv⟩
  have hharm : ∀ v ∉ S, ∑ u ∈ H.neighborFinset v, (g v - g u) = 0 := by
    intro v hv
    have hfw := congr_fun hf ⟨v, hv⟩
    simp only [interiorLaplacian, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hfw
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      SimpleGraph.card_neighborFinset_eq_degree]
    have hgv : g v = f ⟨v, hv⟩ := dite_eq_right hv
    have hsum : ∑ u ∈ H.neighborFinset v, g u =
        ∑ u ∈ (H.neighborFinset v).attach, if h : u.1 ∈ S then 0 else f ⟨u.1, h⟩ := by
      rw [← Finset.sum_attach (H.neighborFinset v) g]
    rw [hgv, hsum, hfw]
  have hmax_pos :
      (∃ M : ℝ, 0 < M ∧ (∀ v, g v ≤ M) ∧ (∃ v, g v = M)) ∨
      (∃ M : ℝ, 0 < M ∧ (∀ v, -g v ≤ M) ∧ (∃ v, -g v = M)) := by
    have hneV : (Finset.univ : Finset V).Nonempty := ⟨w₀.1, Finset.mem_univ _⟩
    obtain ⟨v_max, -, hv_max⟩ := Finset.exists_max_image Finset.univ g hneV
    obtain ⟨v_min, -, hv_min⟩ := Finset.exists_min_image Finset.univ g hneV
    have hgw₀ : g w₀.1 ≠ 0 := by simpa [g, w₀.2] using hne
    rcases lt_or_gt_of_ne hgw₀ with hlt | hgt
    · refine Or.inr ⟨-g v_min, ?_, fun v ↦ neg_le_neg (hv_min v (Finset.mem_univ v)), ⟨v_min, rfl⟩⟩
      have := hv_min w₀.1 (Finset.mem_univ _); linarith
    · refine Or.inl ⟨g v_max, ?_, fun v ↦ hv_max v (Finset.mem_univ v), ⟨v_max, rfl⟩⟩
      have := hv_max w₀.1 (Finset.mem_univ _); linarith
  have hcontra : ∀ (h : V → ℝ),
      (∀ v ∈ S, h v = 0) →
      (∀ v ∉ S, ∑ u ∈ H.neighborFinset v, (h v - h u) = 0) →
      ∀ M > 0, (∀ v, h v ≤ M) → (∃ v, h v = M) → False := by
    intro h hS hh M hM hle ⟨v₀, hv₀⟩
    obtain ⟨s₀, hs₀⟩ := hSne
    obtain ⟨p⟩ := hconn v₀ s₀
    have hreach : ∀ {a b : V} (q : H.Walk a b), h a = M → h b = M := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons a c b hac q ih =>
        intro ha
        have haS : a ∉ S := fun hmem ↦ by linarith [hS a hmem]
        have hsum0 := hh a haS
        have hnonneg : ∀ u ∈ H.neighborFinset a, 0 ≤ h a - h u := fun u _ ↦ by
          linarith [hle u]
        have hc_mem : c ∈ H.neighborFinset a := (SimpleGraph.mem_neighborFinset H a c).mpr hac
        have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 c hc_mem
        exact ih (by linarith)
    linarith [hreach p hv₀, hS s₀ hs₀]
  rcases hmax_pos with ⟨M, hM, hle, hex⟩ | ⟨M, hM, hle, hex⟩
  · exact hcontra g (fun v hv ↦ dite_eq_left hv) hharm M hM hle hex
  · refine hcontra (fun v ↦ -g v) (fun v hv ↦ by simp [g, hv]) (fun v hv ↦ ?_) M hM hle hex
    have h1 := hharm v hv
    have : ∑ u ∈ H.neighborFinset v, (-g v - -g u) = -∑ u ∈ H.neighborFinset v, (g v - g u) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ by ring
    rw [this, h1, neg_zero]

/-- Real-valued discrete harmonic extension of `φ₀ : V → ℝ` from boundary `S` to all of `V`. -/
private noncomputable def harmonicExtReal [Fintype V]
    (H : SimpleGraph V) (hconn : H.Connected)
    (S : Set V) (hSne : S.Nonempty) (φ₀ : V → ℝ) : V → ℝ := by
  classical
  let L := interiorLaplacian H S
  let rhs : {v : V // v ∉ S} → ℝ := fun w ↦
    ∑ u ∈ (H.neighborFinset w.1).attach, if u.1 ∈ S then φ₀ u.1 else 0
  have hsurj : Function.Surjective L :=
    LinearMap.injective_iff_surjective.mp (interiorLaplacian_injective H hconn S hSne)
  let sol := Classical.choose (hsurj rhs)
  exact fun v ↦ if hv : v ∈ S then φ₀ v else sol ⟨v, hv⟩

private lemma harmonicExtReal_eq_of_mem [Fintype V]
    (H : SimpleGraph V) (hconn : H.Connected)
    (S : Set V) (hSne : S.Nonempty) (φ₀ : V → ℝ)
    {v : V} (hv : v ∈ S) : harmonicExtReal H hconn S hSne φ₀ v = φ₀ v := by
  classical
  simp [harmonicExtReal, hv]

private lemma harmonicExtReal_sum_eq_zero_aux [Fintype V]
    (H : SimpleGraph V) (hconn : H.Connected)
    (S : Set V) (hSne : S.Nonempty) (φ₀ : V → ℝ)
    {v : V} (hv : v ∉ S) :
    let _ := Classical.decEq V
    let _ := Classical.decRel H.Adj
    ∑ u ∈ H.neighborFinset v,
      (harmonicExtReal H hconn S hSne φ₀ u - harmonicExtReal H hconn S hSne φ₀ v) = 0 := by
  classical
  let L := interiorLaplacian H S
  let rhs : {v : V // v ∉ S} → ℝ := fun w ↦
    ∑ u ∈ (H.neighborFinset w.1).attach, if u.1 ∈ S then φ₀ u.1 else 0
  have hsurj : Function.Surjective L :=
    LinearMap.injective_iff_surjective.mp (interiorLaplacian_injective H hconn S hSne)
  have hspec := Classical.choose_spec (hsurj rhs)
  have hrow := congr_fun hspec ⟨v, hv⟩
  change (H.degree v : ℝ) * (Classical.choose (hsurj rhs) ⟨v, hv⟩) -
      ∑ u ∈ (H.neighborFinset v).attach,
        (if h : u.1 ∈ S then 0 else Classical.choose (hsurj rhs) ⟨u.1, h⟩) =
      ∑ u ∈ (H.neighborFinset v).attach, (if u.1 ∈ S then φ₀ u.1 else 0) at hrow
  have hfv : harmonicExtReal H hconn S hSne φ₀ v = Classical.choose (hsurj rhs) ⟨v, hv⟩ := by
    simp only [harmonicExtReal, dite_eq_right hv]
  have hfu : ∀ u : V, harmonicExtReal H hconn S hSne φ₀ u =
      (if u ∈ S then φ₀ u else 0) +
        (if h : u ∈ S then 0 else Classical.choose (hsurj rhs) ⟨u, h⟩) := by
    intro u
    simp only [harmonicExtReal]
    split_ifs <;> ring
  dsimp only
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    SimpleGraph.card_neighborFinset_eq_degree, hfv]
  have hsum : ∑ u ∈ H.neighborFinset v, harmonicExtReal H hconn S hSne φ₀ u =
      (∑ u ∈ (H.neighborFinset v).attach, if u.1 ∈ S then φ₀ u.1 else 0) +
      (∑ u ∈ (H.neighborFinset v).attach,
        if h : u.1 ∈ S then 0 else Classical.choose (hsurj rhs) ⟨u.1, h⟩) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_attach (H.neighborFinset v)]
    exact Finset.sum_congr rfl fun u _ ↦ hfu u.1
  rw [hsum]; linarith

private lemma harmonicExtReal_sum_eq_zero [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hconn : H.Connected)
    (S : Set V) (hSne : S.Nonempty) (φ₀ : V → ℝ)
    {v : V} (hv : v ∉ S) :
    ∑ u ∈ H.neighborFinset v,
      (harmonicExtReal H hconn S hSne φ₀ u - harmonicExtReal H hconn S hSne φ₀ v) = 0 := by
  have h0 := harmonicExtReal_sum_eq_zero_aux H hconn S hSne φ₀ hv
  refine (Finset.sum_congr ?_ fun _ _ ↦ rfl).trans h0
  ext u; simp [SimpleGraph.mem_neighborFinset]

/-- **Tutte harmonic (barycentric) placement** `ν : V → ℂ` matching `ν₀` on the outer cycle `outer`
and placing every interior vertex `v ∉ outer` at the average of its neighbors. -/
noncomputable def tuttePos [Fintype V] (H : SimpleGraph V) (hconn : H.Connected)
    (outer : List V) (hout_ne : outer ≠ []) (ν₀ : V → ℂ) : V → ℂ :=
  have hSne : ({v : V | v ∈ outer} : Set V).Nonempty := by
    cases outer with
    | nil => exact absurd rfl hout_ne
    | cons a _ => exact ⟨a, by simp⟩
  let reF := harmonicExtReal H hconn {v : V | v ∈ outer} hSne (fun v ↦ (ν₀ v).re)
  let imF := harmonicExtReal H hconn {v : V | v ∈ outer} hSne (fun v ↦ (ν₀ v).im)
  fun v ↦ ⟨reF v, imF v⟩

theorem tuttePos_eq_of_mem [Fintype V] (H : SimpleGraph V) (hconn : H.Connected)
    (outer : List V) (hout_ne : outer ≠ []) (ν₀ : V → ℂ) {v : V} (hv : v ∈ outer) :
    tuttePos H hconn outer hout_ne ν₀ v = ν₀ v := by
  apply Complex.ext <;> simp [tuttePos, harmonicExtReal_eq_of_mem, hv]

theorem tuttePos_harmonic_cross2D [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hconn : H.Connected)
    (outer : List V) (hout_ne : outer ≠ []) (ν₀ : V → ℂ) (ξ : ℂ) {v : V} (hv : v ∉ outer) :
    ∑ u ∈ H.neighborFinset v,
      (cross2D ξ (tuttePos H hconn outer hout_ne ν₀ u) -
        cross2D ξ (tuttePos H hconn outer hout_ne ν₀ v)) = 0 := by
  have hSne : ({v : V | v ∈ outer} : Set V).Nonempty := by
    cases outer with
    | nil => exact absurd rfl hout_ne
    | cons a _ => exact ⟨a, by simp⟩
  have hre : ∑ u ∈ H.neighborFinset v,
      ((tuttePos H hconn outer hout_ne ν₀ u).re -
        (tuttePos H hconn outer hout_ne ν₀ v).re) = 0 :=
    harmonicExtReal_sum_eq_zero H hconn {v : V | v ∈ outer} hSne (fun w ↦ (ν₀ w).re) hv
  have him : ∑ u ∈ H.neighborFinset v,
      ((tuttePos H hconn outer hout_ne ν₀ u).im -
        (tuttePos H hconn outer hout_ne ν₀ v).im) = 0 :=
    harmonicExtReal_sum_eq_zero H hconn {v : V | v ∈ outer} hSne (fun w ↦ (ν₀ w).im) hv
  have hexp : ∀ u : V,
      cross2D ξ (tuttePos H hconn outer hout_ne ν₀ u) -
        cross2D ξ (tuttePos H hconn outer hout_ne ν₀ v) =
      ξ.re * ((tuttePos H hconn outer hout_ne ν₀ u).im -
        (tuttePos H hconn outer hout_ne ν₀ v).im) -
      ξ.im * ((tuttePos H hconn outer hout_ne ν₀ u).re -
        (tuttePos H hconn outer hout_ne ν₀ v).re) := by
    intro u; simp only [cross2D_def]; ring
  simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, hre, him, mul_zero, sub_zero]

/-- If a real function `φ` is harmonic on `outerᶜ` (weighted sum of neighbor differences is `0`),
then every vertex with `φ v > c` connects inside `{w | φ w > c}` to a vertex of `outer` with
`φ w > c`. -/
lemma exists_path_to_outer_of_harmonic_gt [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hconn : H.Connected) (outer : List V)
    (hout_ne : outer ≠ [])
    (φ : V → ℝ) (hharm : ∀ v ∉ outer, ∑ u ∈ H.neighborFinset v, (φ u - φ v) = 0)
    (c : ℝ) {v : V} (hv : c < φ v) :
    ∃ (w : V) (_hw : w ∈ outer) (_hwc : c < φ w) (p : H.Walk v w),
      ∀ z ∈ p.support, c < φ z := by
  classical
  let U : Set V := {z | c < φ z}
  let K : Set V := {z | ∃ hzv : z ∈ U, (H.induce U).Reachable ⟨v, hv⟩ ⟨z, hzv⟩}
  have hvK : v ∈ K := ⟨hv, Reachable.refl _⟩
  let Kfin : Finset V := Finset.univ.filter (· ∈ K)
  have hKne : Kfin.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvK⟩⟩
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := Finset.exists_max_image Kfin φ hKne
  have hu₀K : u₀ ∈ K := (Finset.mem_filter.mp hu₀_mem).2
  set M := φ u₀
  have hMc : c < M := hu₀K.1
  let S : Set V := {z | z ∈ K ∧ φ z = M}
  have hu₀S : u₀ ∈ S := ⟨hu₀K, rfl⟩
  have hstep : ∀ z ∈ S, z ∉ outer → ∀ y, H.Adj z y → y ∈ S := by
    intro z ⟨hzK, hzM⟩ hz_out y hzy
    have hle_nbr : ∀ u ∈ H.neighborFinset z, φ u ≤ M := by
      intro u hu
      have hzu : H.Adj z u := (SimpleGraph.mem_neighborFinset H z u).mp hu
      by_cases huc : c < φ u
      · have huK : u ∈ K := ⟨huc, hzK.2.trans (Adj.reachable (G := H.induce U) hzu)⟩
        exact hu₀_max u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huK⟩)
      · linarith
    have hnonneg : ∀ u ∈ H.neighborFinset z, 0 ≤ M - φ u := fun u hu ↦ by linarith [hle_nbr u hu]
    have hsum0 : ∑ u ∈ H.neighborFinset z, (M - φ u) = 0 := by
      have h1 := hharm z hz_out
      rw [hzM] at h1
      have : ∑ u ∈ H.neighborFinset z, (M - φ u) = -∑ u ∈ H.neighborFinset z, (φ u - M) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ by ring
      rw [this, h1, neg_zero]
    have hy_mem : y ∈ H.neighborFinset z := (SimpleGraph.mem_neighborFinset H z y).mpr hzy
    have hyM : φ y = M := by
      have := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 y hy_mem
      linarith
    have hyc : c < φ y := by linarith
    exact ⟨⟨hyc, hzK.2.trans (Adj.reachable (G := H.induce U) hzy)⟩, hyM⟩
  by_cases hinter : ∃ w ∈ S, w ∈ outer
  · obtain ⟨w, ⟨hwK, _⟩, hw_out⟩ := hinter
    obtain ⟨q⟩ := hwK.2
    have hsupp : ∀ {x y : U} (p : (H.induce U).Walk x y) (z : V),
        z ∈ (p.map (Embedding.induce U).toHom).support → c < φ z := by
      intro x y p
      induction p with
      | @nil x =>
        intro z hz
        simp only [Walk.map_nil, Walk.support_nil, List.mem_singleton] at hz
        subst hz; exact x.2
      | @cons x d y hxd p ih =>
        intro z hz
        simp only [Walk.map_cons, Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact x.2
        · exact ih z hz'
    exact ⟨w, hw_out, hwK.1, q.map (Embedding.induce U).toHom, hsupp q⟩
  · exfalso
    push Not at hinter
    have ⟨w₀, hw₀⟩ : ∃ w₀ : V, w₀ ∈ outer := by
      cases outer with
      | nil => exact absurd rfl hout_ne
      | cons a _ => exact ⟨a, by simp⟩
    obtain ⟨p⟩ := hconn u₀ w₀
    have hwalk : ∀ {a b : V} (q : H.Walk a b), a ∈ S → b ∈ S := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons a d b had q ih =>
        intro haS
        exact ih (hstep a haS (hinter a haS) d had)
    exact hinter w₀ (hwalk p hu₀S) hw₀

/-- Symmetric version for `φ v < c`: connects inside `{w | φ w < c}` to `outer`. -/
lemma exists_path_to_outer_of_harmonic_lt [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hconn : H.Connected) (outer : List V)
    (hout_ne : outer ≠ [])
    (φ : V → ℝ) (hharm : ∀ v ∉ outer, ∑ u ∈ H.neighborFinset v, (φ u - φ v) = 0)
    (c : ℝ) {v : V} (hv : φ v < c) :
    ∃ (w : V) (_hw : w ∈ outer) (_hwc : φ w < c) (p : H.Walk v w),
      ∀ z ∈ p.support, φ z < c := by
  have hharm' : ∀ u ∉ outer, ∑ y ∈ H.neighborFinset u, (-φ y - -φ u) = 0 := by
    intro u hu
    have h1 := hharm u hu
    have : ∑ y ∈ H.neighborFinset u, (-φ y - -φ u) = -∑ y ∈ H.neighborFinset u, (φ y - φ u) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    rw [this, h1, neg_zero]
  obtain ⟨w, hw, hwc, p, hp⟩ :=
    exists_path_to_outer_of_harmonic_gt H hconn outer hout_ne (fun z ↦ -φ z) hharm' (-c)
      (by linarith)
  exact ⟨w, hw, by linarith, p, fun z hz ↦ by linarith [hp z hz]⟩

/-! ### 3. Unimodality on Strictly Convex Polygons and Strict Interiority -/

lemma cross2D_eq_zero_of_basis {u v ξ : ℂ} (huv : 0 < cross2D u v)
    (hu : cross2D ξ u = 0) (hv : cross2D ξ v = 0) : ξ = 0 := by
  have h1 := cross2D_linear_comb (u := u) (v := v) (w := ξ) (ne_of_gt huv)
  rw [show cross2D ξ v = 0 from hv, show cross2D u ξ = 0 by rw [cross2D_skew, hu, neg_zero]] at h1
  simpa using h1

/-- **Strict Convex Polygon Local-Minimum Theorem**: if a linear functional `z ↦ cross2D ξ z`
(`ξ ≠ 0`) attains a weak local minimum at vertex `i` of a strictly convex CCW polygon `L`,
then `cross2D ξ p > cross2D ξ (ν L[i])` for every interior point `p ∈ polyOpen ν L` and every
non-adjacent vertex `L[j]` (`j ∉ {i - 1, i, i + 1}`), and `≥` holds on all of `polyClosed ν L`. -/
theorem strictConvexPoly_local_min_strict {ν : V → ℂ} {L : List V}
    (hL : IsStrictConvexPoly ν L) {ξ : ℂ} (hξ : ξ ≠ 0) (i : Fin L.length)
    (hnext : cross2D ξ (ν L[i.val]) ≤
      cross2D ξ (ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by have := hL.1; omega)))))
    (hprev : cross2D ξ (ν L[i.val]) ≤
      cross2D ξ (ν (L[(i.val + L.length - 1) % L.length]'(Nat.mod_lt _ (by
        have := hL.1; omega))))) :
    (∀ p ∈ polyOpen ν L, cross2D ξ (ν L[i.val]) < cross2D ξ p) ∧
    (∀ j : Fin L.length, cross2D ξ (ν L[i.val]) ≤ cross2D ξ (ν L[j.val])) ∧
    (∀ j : Fin L.length, j ≠ i → j.val ≠ (i.val + 1) % L.length →
      j.val ≠ (i.val + L.length - 1) % L.length →
      cross2D ξ (ν L[i.val]) < cross2D ξ (ν L[j.val])) := by
  have hlen : 3 ≤ L.length := hL.1
  let i_next : Fin L.length := ⟨(i.val + 1) % L.length, Nat.mod_lt _ (by omega)⟩
  let i_prev : Fin L.length := ⟨(i.val + L.length - 1) % L.length, Nat.mod_lt _ (by omega)⟩
  have hprev_succ : (i_prev.val + 1) % L.length = i.val := by
    change ((i.val + L.length - 1) % L.length + 1) % L.length = i.val
    rw [Nat.mod_add_mod, show i.val + L.length - 1 + 1 = i.val + L.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hprev_ne_i : i_prev ≠ i := by
    intro h
    have hv : i_prev.val = i.val := congrArg Fin.val h
    have h1 : (i_prev.val + 1) % L.length = (i.val + 1) % L.length := by rw [hv]
    rw [hprev_succ] at h1
    by_cases hi : i.val + 1 < L.length
    · rw [Nat.mod_eq_of_lt hi] at h1; omega
    · have : i.val + 1 = L.length := by omega
      rw [this, Nat.mod_self] at h1; omega
  have hprev_ne_next : i_prev.val ≠ (i.val + 1) % L.length := by
    intro h
    have h1 : (i_prev.val + 1) % L.length = ((i.val + 1) % L.length + 1) % L.length := by rw [h]
    rw [hprev_succ, Nat.mod_add_mod] at h1
    by_cases hi2 : i.val + 2 < L.length
    · rw [Nat.mod_eq_of_lt hi2] at h1; omega
    · have hmod : (i.val + 2) % L.length = i.val + 2 - L.length := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at h1; omega
  set u := ν L[i_next.val] - ν L[i.val]
  set v := ν L[i_prev.val] - ν L[i.val]
  have huv : 0 < cross2D u v := hL.2.2 i i_prev hprev_ne_i hprev_ne_next
  have hnot_both : 0 < cross2D ξ u ∨ 0 < cross2D ξ v := by
    have hu0 : 0 ≤ cross2D ξ u := by rw [cross2D_sub_right]; linarith
    have hv0 : 0 ≤ cross2D ξ v := by rw [cross2D_sub_right]; linarith
    rcases eq_or_lt_of_le hu0 with hue | hup
    · rcases eq_or_lt_of_le hv0 with hve | hvp
      · exact (hξ (cross2D_eq_zero_of_basis huv hue.symm hve.symm)).elim
      · exact Or.inr hvp
    · exact Or.inl hup
  have hstrict_of_cone : ∀ z : ℂ, 0 < cross2D u (z - ν L[i.val]) →
      0 < cross2D (z - ν L[i.val]) v → cross2D ξ (ν L[i.val]) < cross2D ξ z := by
    intro z huz hzv
    obtain ⟨α, β, hα, hβ, hcomb⟩ := exists_pos_comb_of_cross2D_pos huv huz hzv
    have hdiff : cross2D ξ z - cross2D ξ (ν L[i.val]) = α * cross2D ξ u + β * cross2D ξ v := by
      rw [← cross2D_sub_right, hcomb, cross2D_add_right, cross2D_smul_right, cross2D_smul_right]
    have hu0 : 0 ≤ cross2D ξ u := by rw [cross2D_sub_right]; linarith
    have hv0 : 0 ≤ cross2D ξ v := by rw [cross2D_sub_right]; linarith
    rcases hnot_both with hup | hvp <;> nlinarith
  have h_prev_edge : ∀ z : ℂ,
      cross2D (ν L[i.val] - ν L[i_prev.val]) (z - ν L[i_prev.val]) =
        cross2D (z - ν L[i.val]) v := by
    intro z
    have heq1 : ν L[i.val] - ν L[i_prev.val] = -v := by simp [v]
    have heq2 : z - ν L[i_prev.val] = (z - ν L[i.val]) - v := by simp [v]
    rw [heq1, heq2, cross2D_sub_right, cross2D_neg_left, cross2D_neg_left, cross2D_self,
      neg_zero, sub_zero, cross2D_skew, neg_neg]
  have hstrict_j : ∀ j : Fin L.length, j ≠ i → j.val ≠ (i.val + 1) % L.length →
      j.val ≠ (i.val + L.length - 1) % L.length →
      cross2D ξ (ν L[i.val]) < cross2D ξ (ν L[j.val]) := by
    intro j hji hjn hjp
    have huz : 0 < cross2D u (ν L[j.val] - ν L[i.val]) := hL.2.2 i j hji hjn
    have hzv : 0 < cross2D (ν L[j.val] - ν L[i.val]) v := by
      rw [← h_prev_edge]
      have hne1 : j ≠ i_prev := fun h ↦ hjp (congrArg Fin.val h)
      have hne2 : j.val ≠ (i_prev.val + 1) % L.length := by
        rw [hprev_succ]; exact fun h ↦ hji (Fin.ext h)
      have h2 := hL.2.2 i_prev j hne1 hne2
      simpa only [hprev_succ] using h2
    exact hstrict_of_cone (ν L[j.val]) huz hzv
  refine ⟨fun p hp ↦ ?_, fun j ↦ ?_, hstrict_j⟩
  · have huz : 0 < cross2D u (p - ν L[i.val]) := hp i
    have hzv : 0 < cross2D (p - ν L[i.val]) v := by
      rw [← h_prev_edge]
      have hp2 := hp i_prev
      simpa only [hprev_succ] using hp2
    exact hstrict_of_cone p huz hzv
  · by_cases h1 : j = i
    · rw [h1]
    · by_cases h2 : j.val = (i.val + 1) % L.length
      · simpa only [← h2] using hnext
      · by_cases h3 : j.val = (i.val + L.length - 1) % L.length
        · simpa only [← h3] using hprev
        · exact le_of_lt (hstrict_j j h1 h2 h3)

/-- Negated dual of `strictConvexPoly_local_min_strict` for weak local maxima. -/
theorem strictConvexPoly_local_max_strict {ν : V → ℂ} {L : List V}
    (hL : IsStrictConvexPoly ν L) {ξ : ℂ} (hξ : ξ ≠ 0) (i : Fin L.length)
    (hnext : cross2D ξ (ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by have := hL.1; omega)))) ≤
      cross2D ξ (ν L[i.val]))
    (hprev : cross2D ξ (ν (L[(i.val + L.length - 1) % L.length]'(Nat.mod_lt _ (by
      have := hL.1; omega)))) ≤
      cross2D ξ (ν L[i.val])) :
    (∀ p ∈ polyOpen ν L, cross2D ξ p < cross2D ξ (ν L[i.val])) ∧
    (∀ j : Fin L.length, cross2D ξ (ν L[j.val]) ≤ cross2D ξ (ν L[i.val])) ∧
    (∀ j : Fin L.length, j ≠ i → j.val ≠ (i.val + 1) % L.length →
      j.val ≠ (i.val + L.length - 1) % L.length →
      cross2D ξ (ν L[j.val]) < cross2D ξ (ν L[i.val])) := by
  have h := strictConvexPoly_local_min_strict hL (neg_ne_zero.mpr hξ) i
    (by simp only [cross2D_neg_left]; linarith)
    (by simp only [cross2D_neg_left]; linarith)
  refine ⟨fun p hp ↦ ?_, fun j ↦ ?_, fun j h1 h2 h3 ↦ ?_⟩
  · have := h.1 p hp; simp only [cross2D_neg_left] at this; linarith
  · have := h.2.1 j; simp only [cross2D_neg_left] at this; linarith
  · have := h.2.2 j h1 h2 h3; simp only [cross2D_neg_left] at this; linarith

/-- Every interior vertex `v ∉ outer` of a `3`-connected Tutte embedding lies strictly inside
`polyOpen ν outer`. -/
theorem tuttePos_mem_polyOpen [Fintype V] {H : SimpleGraph V}
    (h3 : H.IsVertexConnected 3) {outer : List V}
    (_hout_cyc : H.IsCycleList outer) {ν₀ : V → ℂ} (hout_conv : IsStrictConvexPoly ν₀ outer)
    {v : V} (hv : v ∉ outer) :
    let hconn := h3.connected (by decide)
    have hout_ne : outer ≠ [] := fun h ↦ by have := hout_conv.1; simp [h] at this
    let ν := tuttePos H hconn outer hout_ne ν₀
    ν v ∈ polyOpen ν outer := by
  classical
  have hconn := h3.connected (by decide)
  have hout_ne : outer ≠ [] := fun h ↦ by have := hout_conv.1; simp [h] at this
  set ν := tuttePos H hconn outer hout_ne ν₀
  have hν_eq : ∀ w ∈ outer, ν w = ν₀ w := fun w hw ↦ tuttePos_eq_of_mem H hconn outer hout_ne ν₀ hw
  have hconv_ν : IsStrictConvexPoly ν outer := by
    refine ⟨hout_conv.1, hout_conv.2.1, fun i j h1 h2 ↦ ?_⟩
    rw [hν_eq _ (List.getElem_mem _), hν_eq _ (List.getElem_mem _), hν_eq _ (List.getElem_mem _)]
    exact hout_conv.2.2 i j h1 h2
  rw [mem_polyOpen_iff]
  intro i
  have hlen : 3 ≤ outer.length := hout_conv.1
  let a := outer[i.val]
  let b := outer[(i.val + 1) % outer.length]'(Nat.mod_lt _ (by omega))
  let φ : V → ℝ := fun w ↦ cross2D (ν b - ν a) (ν w - ν a)
  have hharm : ∀ w ∉ outer, ∑ u ∈ H.neighborFinset w, (φ u - φ w) = 0 := by
    intro w hw
    have h1 := tuttePos_harmonic_cross2D H hconn outer hout_ne ν₀ (ν b - ν a) hw
    have hsub : ∀ u : V, φ u - φ w = cross2D (ν b - ν a) (ν u) - cross2D (ν b - ν a) (ν w) := by
      intro u; simp only [φ, cross2D_sub_right]; ring
    simp_rw [hsub]; exact h1
  have hnonneg_out : ∀ w ∈ outer, 0 ≤ φ w := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    by_cases h1 : (⟨j, hj⟩ : Fin outer.length) = i
    · have : outer[j] = a := by simp [a, ← h1]
      simp [φ, this]
    · by_cases h2 : j = (i.val + 1) % outer.length
      · have : outer[j] = b := by simp [b, h2]
        simp only [φ, this, cross2D_self, le_refl]
      · exact le_of_lt (hconv_ν.2.2 i ⟨j, hj⟩ h1 h2)
  have hnonneg_all : ∀ w : V, 0 ≤ φ w := by
    intro w
    by_contra hlt
    push Not at hlt
    obtain ⟨u, hu_out, hu_lt, -, -⟩ :=
      exists_path_to_outer_of_harmonic_lt H hconn outer hout_ne φ hharm 0 hlt
    linarith [hnonneg_out u hu_out]
  -- If φ v = 0, then the component K of v in H.induce {w | φ w = 0 ∧ w ∉ outer} has all its
  -- neighbors in {a, b} (the only vertices of outer where φ = 0), contradicting 3-connectivity!
  by_contra hle
  have hφv0 : φ v = 0 := le_antisymm (not_lt.mp hle) (hnonneg_all v)
  let Z : Set V := {w | w ∉ outer ∧ φ w = 0}
  let K : Set V := {w | ∃ hw : w ∈ Z, (H.induce Z).Reachable ⟨v, ⟨hv, hφv0⟩⟩ ⟨w, hw⟩}
  have hvK : v ∈ K := ⟨⟨hv, hφv0⟩, Reachable.refl _⟩
  -- Every H-neighbor of w ∈ K either lies in K or lies in {a, b}.
  have hnbr_K : ∀ w ∈ K, ∀ u : V, H.Adj w u → u ∈ K ∨ u = a ∨ u = b := by
    intro w ⟨hwZ, hreach⟩ u hwu
    have hsum0 := hharm w hwZ.1
    have hnonneg : ∀ y ∈ H.neighborFinset w, 0 ≤ φ y - φ w := fun y _ ↦ by
      rw [hwZ.2, sub_zero]; exact hnonneg_all y
    have hu_mem : u ∈ H.neighborFinset w := (SimpleGraph.mem_neighborFinset H w u).mpr hwu
    have hφu0 : φ u = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 u hu_mem
      linarith [hwZ.2]
    by_cases hu_out : u ∈ outer
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu_out
      by_cases h1 : (⟨j, hj⟩ : Fin outer.length) = i
      · exact Or.inr (Or.inl (by simp [a, ← h1]))
      · by_cases h2 : j = (i.val + 1) % outer.length
        · exact Or.inr (Or.inr (by simp [b, h2]))
        · exfalso; linarith [hconv_ν.2.2 i ⟨j, hj⟩ h1 h2]
    · exact Or.inl ⟨⟨hu_out, hφu0⟩, hreach.trans (Adj.reachable (G := H.induce Z) hwu)⟩
  -- Pick a third vertex c = outer[(i + 2) % len] ∉ {a, b}, hence c ∉ K (since c ∈ outer).
  let c := outer[(i.val + 2) % outer.length]'(Nat.mod_lt _ (by omega))
  have hc_mem : c ∈ outer := List.getElem_mem _
  have hc_ne_a : c ≠ a := by
    intro heq
    have hinj := List.nodup_iff_injective_getElem.mp hout_conv.2.1
    have hidx : (i.val + 2) % outer.length = i.val :=
      congrArg Fin.val (hinj (a₁ := ⟨(i.val + 2) % outer.length, Nat.mod_lt _ (by omega)⟩)
        (a₂ := i) heq)
    by_cases h2 : i.val + 2 < outer.length
    · rw [Nat.mod_eq_of_lt h2] at hidx; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hidx; omega
  have hc_ne_b : c ≠ b := by
    intro heq
    have hinj := List.nodup_iff_injective_getElem.mp hout_conv.2.1
    have hidx : (i.val + 2) % outer.length = (i.val + 1) % outer.length :=
      congrArg Fin.val (hinj (a₁ := ⟨(i.val + 2) % outer.length, Nat.mod_lt _ (by omega)⟩)
        (a₂ := ⟨(i.val + 1) % outer.length, Nat.mod_lt _ (by omega)⟩) heq)
    by_cases h1 : i.val + 1 < outer.length
    · rw [Nat.mod_eq_of_lt h1] at hidx
      by_cases h2 : i.val + 2 < outer.length
      · rw [Nat.mod_eq_of_lt h2] at hidx; omega
      · have : i.val + 2 = outer.length := by omega
        rw [this, Nat.mod_self] at hidx; omega
    · have : i.val + 1 = outer.length := by omega
      rw [this, Nat.mod_self, show i.val + 2 = outer.length + 1 by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hidx
      omega
  -- By 3-connectivity, H - {a, b} is connected, so there is a walk from v to c avoiding {a, b}.
  have hconn_ab : (H.induce ({a, b}ᶜ : Set V)).Connected :=
    (isVertexConnected_three_iff_pair H).mp h3 |>.2 a b
  have hv_ab : v ∈ ({a, b}ᶜ : Set V) := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl) <;> exact hv (List.getElem_mem _)
  have hc_ab : c ∈ ({a, b}ᶜ : Set V) := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h)
    · exact hc_ne_a h
    · exact hc_ne_b h
  obtain ⟨p⟩ := hconn_ab ⟨v, hv_ab⟩ ⟨c, hc_ab⟩
  have hwalk_K : ∀ {x y : ({a, b}ᶜ : Set V)} (q : (H.induce ({a, b}ᶜ : Set V)).Walk x y),
      x.1 ∈ K → y.1 ∈ K := by
    intro x y q
    induction q with
    | nil => exact id
    | @cons x z y hxz q ih =>
      intro hxK
      rcases hnbr_K x.1 hxK z.1 hxz with hzK | hza | hzb
      · exact ih hzK
      · exact (z.2 (by simp [hza])).elim
      · exact (z.2 (by simp [hzb])).elim
  have hcK : c ∈ K := hwalk_K p hvK
  exact hcK.1.1 hc_mem

/-- The Tutte harmonic extension preserves strict convexity on the outer boundary polygon. -/
private lemma tuttePos_isStrictConvexPoly [Fintype V] {H : SimpleGraph V}
    (hconn : H.Connected) {outer : List V} (hout_ne : outer ≠ []) {ν₀ : V → ℂ}
    (hout_conv : IsStrictConvexPoly ν₀ outer) :
    IsStrictConvexPoly (tuttePos H hconn outer hout_ne ν₀) outer := by
  refine ⟨hout_conv.1, hout_conv.2.1, fun i j h1 h2 ↦ ?_⟩
  rw [tuttePos_eq_of_mem _ _ _ _ _ (List.getElem_mem _),
    tuttePos_eq_of_mem _ _ _ _ _ (List.getElem_mem _),
    tuttePos_eq_of_mem _ _ _ _ _ (List.getElem_mem _)]
  exact hout_conv.2.2 i j h1 h2

/-- Every vertex of a `3`-connected Tutte embedding lies in `polyClosed ν outer`. -/
theorem tuttePos_mem_polyClosed [Fintype V] {H : SimpleGraph V}
    (h3 : H.IsVertexConnected 3) {outer : List V}
    (hout_cyc : H.IsCycleList outer) {ν₀ : V → ℂ} (hout_conv : IsStrictConvexPoly ν₀ outer)
    (v : V) :
    let hconn := h3.connected (by decide)
    have hout_ne : outer ≠ [] := fun h ↦ by have := hout_conv.1; simp [h] at this
    let ν := tuttePos H hconn outer hout_ne ν₀
    ν v ∈ polyClosed ν outer := by
  have hconn := h3.connected (by decide)
  have hout_ne : outer ≠ [] := fun h ↦ by have := hout_conv.1; simp [h] at this
  set ν := tuttePos H hconn outer hout_ne ν₀
  have hconv_ν : IsStrictConvexPoly ν outer := tuttePos_isStrictConvexPoly hconn hout_ne hout_conv
  by_cases hv : v ∈ outer
  · exact hconv_ν.mem_polyClosed_of_mem hv
  · exact polyOpen_subset_polyClosed ν outer (tuttePos_mem_polyOpen h3 hout_cyc hout_conv hv)

/-! ### 4. Half-Plane Connectivity and Non-Collinearity via $K_{3,3}$-Minor Exclusion -/

/-- Any two vertices on a strictly convex polygon `L` with `c < cross2D ξ (ν ·)` are connected
along one of the two cyclic arcs of `L` staying strictly inside `{v | c < cross2D ξ (ν v)}`. -/
lemma outer_halfplane_preconnected {H : SimpleGraph V} {outer : List V}
    (hout_cyc : H.IsCycleList outer) {ν : V → ℂ} (hout_conv : IsStrictConvexPoly ν outer)
    {ξ : ℂ} (hξ : ξ ≠ 0) (c : ℝ) {i j : Fin outer.length}
    (hi : c < cross2D ξ (ν outer[i.val])) (hj : c < cross2D ξ (ν outer[j.val])) :
    (H.induce {v : V | c < cross2D ξ (ν v)}).Reachable
      ⟨outer[i.val], hi⟩ ⟨outer[j.val], hj⟩ := by
  classical
  have hlen : 3 ≤ outer.length := hout_conv.1
  let U : Set V := {v : V | c < cross2D ξ (ν v)}
  let f : Fin outer.length → ℝ := fun k ↦ cross2D ξ (ν outer[k.val])
  -- Helper: step along cyclic arc i, i+1, ..., i+d staying in U.
  have hwalk_fwd : ∀ (a : Fin outer.length) (d : ℕ) (ha : c < f a)
      (hgood : ∀ t : ℕ, t ≤ d →
        c < f ⟨(a.val + t) % outer.length, Nat.mod_lt _ (by omega)⟩),
      (H.induce U).Reachable ⟨outer[a.val], ha⟩
        ⟨outer[(a.val + d) % outer.length]'(Nat.mod_lt _ (by omega)), hgood d le_rfl⟩ := by
    intro a d ha hgood
    induction d with
    | zero =>
      have hsub : (⟨outer[a.val], ha⟩ : U) =
          ⟨outer[(a.val + 0) % outer.length]'(Nat.mod_lt _ (by omega)), hgood 0 le_rfl⟩ :=
        Subtype.ext (by simp [Nat.mod_eq_of_lt a.isLt])
      rw [hsub]
    | succ d ih =>
      have hreach1 := ih (fun t ht ↦ hgood t (Nat.le_succ_of_le ht))
      let k : Fin outer.length := ⟨(a.val + d) % outer.length, Nat.mod_lt _ (by omega)⟩
      have hsucc : (k.val + 1) % outer.length = (a.val + (d + 1)) % outer.length := by
        change ((a.val + d) % outer.length + 1) % outer.length = (a.val + (d + 1)) % outer.length
        rw [Nat.mod_add_mod, Nat.add_assoc]
      have hadj : H.Adj outer[k.val]
          (outer[(a.val + (d + 1)) % outer.length]'(Nat.mod_lt _ (by omega))) := by
        have h := (isCycleList_iff.mp hout_cyc).2.2 k
        simpa only [hsucc] using h
      exact hreach1.trans (Adj.reachable (G := H.induce U) hadj)
  by_cases hij : i = j
  · subst hij; exact Reachable.refl _
  -- Distance d₁ forward from i to j, and d₂ forward from j to i; d₁ + d₂ = outer.length.
  let d₁ : ℕ := (j.val + outer.length - i.val) % outer.length
  let d₂ : ℕ := (i.val + outer.length - j.val) % outer.length
  have hd₁_pos : 0 < d₁ := by
    by_contra h0
    have h0' : d₁ = 0 := by omega
    have : i.val = j.val := by
      dsimp [d₁] at h0'
      by_cases hle : i.val ≤ j.val
      · rw [show j.val + outer.length - i.val = (j.val - i.val) + outer.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0'; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h0'; omega
    exact hij (Fin.ext this)
  have hd₂_pos : 0 < d₂ := by
    by_contra h0
    have h0' : d₂ = 0 := by omega
    have : j.val = i.val := by
      dsimp [d₂] at h0'
      by_cases hle : j.val ≤ i.val
      · rw [show i.val + outer.length - j.val = (i.val - j.val) + outer.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0'; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h0'; omega
    exact hij (Fin.ext this.symm)
  have hd₁_lt : d₁ < outer.length := Nat.mod_lt _ (by omega)
  have hd₂_lt : d₂ < outer.length := Nat.mod_lt _ (by omega)
  have hsum_d : d₁ + d₂ = outer.length := by
    dsimp [d₁, d₂]
    by_cases hle : i.val ≤ j.val
    · have h1 : (j.val + outer.length - i.val) % outer.length = j.val - i.val := by
        rw [show j.val + outer.length - i.val = (j.val - i.val) + outer.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (i.val + outer.length - j.val) % outer.length = outer.length - (j.val - i.val) := by
        rw [show i.val + outer.length - j.val = outer.length - (j.val - i.val) by omega,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2]; omega
    · have h1 : (j.val + outer.length - i.val) % outer.length = outer.length - (i.val - j.val) := by
        rw [show j.val + outer.length - i.val = outer.length - (i.val - j.val) by omega,
          Nat.mod_eq_of_lt (by omega)]
      have h2 : (i.val + outer.length - j.val) % outer.length = i.val - j.val := by
        rw [show i.val + outer.length - j.val = (i.val - j.val) + outer.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2]; omega
  have hi_add_d₁ : (i.val + d₁) % outer.length = j.val := by
    dsimp [d₁]
    rw [Nat.add_mod_mod, show i.val + (j.val + outer.length - i.val) =
      j.val + outer.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have hj_add_d₂ : (j.val + d₂) % outer.length = i.val := by
    dsimp [d₂]
    rw [Nat.add_mod_mod, show j.val + (i.val + outer.length - j.val) =
      i.val + outer.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  by_cases harc1 : ∀ t : ℕ, t ≤ d₁ → c < f ⟨(i.val + t) % outer.length, Nat.mod_lt _ (by omega)⟩
  · have hr := hwalk_fwd i d₁ hi harc1
    have hsub : (⟨outer[(i.val + d₁) % outer.length]'(Nat.mod_lt _ (by omega)),
        harc1 d₁ le_rfl⟩ : U) = ⟨outer[j.val], hj⟩ :=
      Subtype.ext (by simp [hi_add_d₁])
    exact hsub ▸ hr
  · by_cases harc2 : ∀ t : ℕ, t ≤ d₂ → c < f ⟨(j.val + t) % outer.length, Nat.mod_lt _ (by omega)⟩
    · have hr := hwalk_fwd j d₂ hj harc2
      have hsub : (⟨outer[(j.val + d₂) % outer.length]'(Nat.mod_lt _ (by omega)),
          harc2 d₂ le_rfl⟩ : U) = ⟨outer[i.val], hi⟩ :=
        Subtype.ext (by simp [hj_add_d₂])
      exact (hsub ▸ hr).symm
    · -- Both open arcs contain a vertex with f ≤ c; take the minimum on each arc to get two
      -- separated weak local minima, contradicting strictConvexPoly_local_min_strict!
      exfalso
      push Not at harc1 harc2
      obtain ⟨t₁_bad, ht₁_le, ht₁_val⟩ := harc1
      obtain ⟨t₂_bad, ht₂_le, ht₂_val⟩ := harc2
      have ht₁_pos : 0 < t₁_bad := by
        by_contra h0; have : t₁_bad = 0 := by omega
        subst this; simp [f, Nat.mod_eq_of_lt i.isLt] at ht₁_val; linarith
      have ht₁_lt : t₁_bad < d₁ := by
        by_contra hge; have : t₁_bad = d₁ := by omega
        subst this; simp [f, hi_add_d₁] at ht₁_val; linarith
      have ht₂_pos : 0 < t₂_bad := by
        by_contra h0; have : t₂_bad = 0 := by omega
        subst this; simp [f, Nat.mod_eq_of_lt j.isLt] at ht₂_val; linarith
      have ht₂_lt : t₂_bad < d₂ := by
        by_contra hge; have : t₂_bad = d₂ := by omega
        subst this; simp [f, hj_add_d₂] at ht₂_val; linarith
      let S₁ : Finset ℕ := (Finset.Ioo 0 d₁)
      let S₂ : Finset ℕ := (Finset.Ioo 0 d₂)
      have hS₁_ne : S₁.Nonempty := ⟨t₁_bad, Finset.mem_Ioo.mpr ⟨ht₁_pos, ht₁_lt⟩⟩
      have hS₂_ne : S₂.Nonempty := ⟨t₂_bad, Finset.mem_Ioo.mpr ⟨ht₂_pos, ht₂_lt⟩⟩
      let g₁ : ℕ → ℝ := fun t ↦ f ⟨(i.val + t) % outer.length, Nat.mod_lt _ (by omega)⟩
      let g₂ : ℕ → ℝ := fun t ↦ f ⟨(j.val + t) % outer.length, Nat.mod_lt _ (by omega)⟩
      obtain ⟨t₁, ht₁_mem, ht₁_min⟩ := Finset.exists_min_image S₁ g₁ hS₁_ne
      obtain ⟨t₂, ht₂_mem, ht₂_min⟩ := Finset.exists_min_image S₂ g₂ hS₂_ne
      have ht₁_bounds := Finset.mem_Ioo.mp ht₁_mem
      have ht₂_bounds := Finset.mem_Ioo.mp ht₂_mem
      have hg₁_le_c : g₁ t₁ ≤ c :=
        (ht₁_min t₁_bad (Finset.mem_Ioo.mpr ⟨ht₁_pos, ht₁_lt⟩)).trans ht₁_val
      have hg₂_le_c : g₂ t₂ ≤ c :=
        (ht₂_min t₂_bad (Finset.mem_Ioo.mpr ⟨ht₂_pos, ht₂_lt⟩)).trans ht₂_val
      let m₁ : Fin outer.length := ⟨(i.val + t₁) % outer.length, Nat.mod_lt _ (by omega)⟩
      let m₂ : Fin outer.length := ⟨(j.val + t₂) % outer.length, Nat.mod_lt _ (by omega)⟩
      have hm₁_next : f m₁ ≤ f ⟨(m₁.val + 1) % outer.length, Nat.mod_lt _ (by omega)⟩ := by
        have hidx : (m₁.val + 1) % outer.length = (i.val + (t₁ + 1)) % outer.length := by
          change ((i.val + t₁) % outer.length + 1) % outer.length = _
          rw [Nat.mod_add_mod, Nat.add_assoc]
        by_cases hlast : t₁ + 1 = d₁
        · have : (m₁.val + 1) % outer.length = j.val := by rw [hidx, hlast, hi_add_d₁]
          have : f ⟨(m₁.val + 1) % outer.length, Nat.mod_lt _ (by omega)⟩ = f j := by simp [f, this]
          rw [this]; linarith [hg₁_le_c, hj]
        · have hmem : t₁ + 1 ∈ S₁ := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
          have h := ht₁_min (t₁ + 1) hmem
          simpa [g₁, m₁, hidx] using h
      have hm₁_prev : f m₁ ≤
          f ⟨(m₁.val + outer.length - 1) % outer.length, Nat.mod_lt _ (by omega)⟩ := by
        have hidx : (m₁.val + outer.length - 1) % outer.length =
            (i.val + (t₁ - 1)) % outer.length := by
          change ((i.val + t₁) % outer.length + outer.length - 1) % outer.length = _
          have hstep1 : ((i.val + t₁) % outer.length + outer.length - 1) % outer.length =
              ((i.val + (t₁ - 1)) % outer.length + outer.length) % outer.length := by
            have hmod1 : (i.val + t₁) % outer.length =
                ((i.val + (t₁ - 1)) % outer.length + 1) % outer.length := by
              rw [Nat.mod_add_mod, show i.val + (t₁ - 1) + 1 = i.val + t₁ by omega]
            rw [hmod1]
            by_cases hwrap : (i.val + (t₁ - 1)) % outer.length + 1 < outer.length
            · rw [Nat.mod_eq_of_lt hwrap]
              congr 1; omega
            · have hlast : (i.val + (t₁ - 1)) % outer.length + 1 = outer.length := by
                have := Nat.mod_lt (i.val + (t₁ - 1)) (by omega : 0 < outer.length); omega
              rw [hlast, Nat.mod_self, Nat.zero_add,
                show (i.val + (t₁ - 1)) % outer.length = outer.length - 1 by omega]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hstep1, Nat.add_mod_right, Nat.mod_mod]
        by_cases hfirst : t₁ = 1
        · have : (m₁.val + outer.length - 1) % outer.length = i.val := by
            rw [hidx, hfirst, Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
          have : f ⟨(m₁.val + outer.length - 1) % outer.length, Nat.mod_lt _ (by omega)⟩ = f i := by
            simp [f, this]
          rw [this]; linarith [hg₁_le_c, hi]
        · have hmem : t₁ - 1 ∈ S₁ := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
          have h := ht₁_min (t₁ - 1) hmem
          simpa [g₁, m₁, hidx] using h
      have hm₂_next : f m₂ ≤ f ⟨(m₂.val + 1) % outer.length, Nat.mod_lt _ (by omega)⟩ := by
        have hidx : (m₂.val + 1) % outer.length = (j.val + (t₂ + 1)) % outer.length := by
          change ((j.val + t₂) % outer.length + 1) % outer.length = _
          rw [Nat.mod_add_mod, Nat.add_assoc]
        by_cases hlast : t₂ + 1 = d₂
        · have : (m₂.val + 1) % outer.length = i.val := by rw [hidx, hlast, hj_add_d₂]
          have : f ⟨(m₂.val + 1) % outer.length, Nat.mod_lt _ (by omega)⟩ = f i := by simp [f, this]
          rw [this]; linarith [hg₂_le_c, hi]
        · have hmem : t₂ + 1 ∈ S₂ := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
          have h := ht₂_min (t₂ + 1) hmem
          simpa [g₂, m₂, hidx] using h
      have hm₂_prev : f m₂ ≤
          f ⟨(m₂.val + outer.length - 1) % outer.length, Nat.mod_lt _ (by omega)⟩ := by
        have hidx : (m₂.val + outer.length - 1) % outer.length =
            (j.val + (t₂ - 1)) % outer.length := by
          change ((j.val + t₂) % outer.length + outer.length - 1) % outer.length = _
          have hstep1 : ((j.val + t₂) % outer.length + outer.length - 1) % outer.length =
              ((j.val + (t₂ - 1)) % outer.length + outer.length) % outer.length := by
            have hmod1 : (j.val + t₂) % outer.length =
                ((j.val + (t₂ - 1)) % outer.length + 1) % outer.length := by
              rw [Nat.mod_add_mod, show j.val + (t₂ - 1) + 1 = j.val + t₂ by omega]
            rw [hmod1]
            by_cases hwrap : (j.val + (t₂ - 1)) % outer.length + 1 < outer.length
            · rw [Nat.mod_eq_of_lt hwrap]; congr 1; omega
            · have hlast : (j.val + (t₂ - 1)) % outer.length + 1 = outer.length := by
                have := Nat.mod_lt (j.val + (t₂ - 1)) (by omega : 0 < outer.length); omega
              rw [hlast, Nat.mod_self, Nat.zero_add,
                show (j.val + (t₂ - 1)) % outer.length = outer.length - 1 by omega]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hstep1, Nat.add_mod_right, Nat.mod_mod]
        by_cases hfirst : t₂ = 1
        · have : (m₂.val + outer.length - 1) % outer.length = j.val := by
            rw [hidx, hfirst, Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt j.isLt]
          have : f ⟨(m₂.val + outer.length - 1) % outer.length, Nat.mod_lt _ (by omega)⟩ = f j := by
            simp [f, this]
          rw [this]; linarith [hg₂_le_c, hj]
        · have hmem : t₂ - 1 ∈ S₂ := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
          have h := ht₂_min (t₂ - 1) hmem
          simpa [g₂, m₂, hidx] using h
      have hloc1 := strictConvexPoly_local_min_strict hout_conv hξ m₁ hm₁_next hm₁_prev
      have hloc2 := strictConvexPoly_local_min_strict hout_conv hξ m₂ hm₂_next hm₂_prev
      have hm12_eq : f m₁ = f m₂ := le_antisymm (hloc1.2.1 m₂) (hloc2.2.1 m₁)
      have hm₂_mod : m₂.val = (i.val + (d₁ + t₂)) % outer.length := by
        change (j.val + t₂) % outer.length = _
        rw [← hi_add_d₁, Nat.mod_add_mod, Nat.add_assoc]
      have hne_self : m₂ ≠ m₁ := by
        intro heq
        have hv : (i.val + (d₁ + t₂)) % outer.length = (i.val + t₁) % outer.length := by
          rw [← hm₂_mod, congrArg Fin.val heq]
        have hdiff : ((i.val + (d₁ + t₂)) - i.val) % outer.length =
            ((i.val + t₁) - i.val) % outer.length := by
          have : (i.val + (d₁ + t₂)) % outer.length = (i.val + t₁) % outer.length := hv
          have hsub1 : d₁ + t₂ < outer.length := by omega
          have hsub2 : t₁ < outer.length := by omega
          by_cases ha : i.val + (d₁ + t₂) < outer.length
          · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega)] at this; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at this
            by_cases hb : i.val + t₁ < outer.length
            · rw [Nat.mod_eq_of_lt hb] at this; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
        simp only [Nat.add_sub_cancel_left] at hdiff
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hdiff; omega
      have hne_next : m₂.val ≠ (m₁.val + 1) % outer.length := by
        intro hv
        have h1 : (i.val + (d₁ + t₂)) % outer.length = (i.val + (t₁ + 1)) % outer.length := by
          rw [← hm₂_mod, hv]; change ((i.val + t₁) % outer.length + 1) % outer.length = _
          rw [Nat.mod_add_mod, Nat.add_assoc]
        have hd2_bnd : d₁ + t₂ < outer.length := by omega
        have ht1_bnd : t₁ + 1 ≤ d₁ := by omega
        by_cases ha : i.val + (d₁ + t₂) < outer.length
        · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega)] at h1; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1
          by_cases hb : i.val + (t₁ + 1) < outer.length
          · rw [Nat.mod_eq_of_lt hb] at h1; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
      have hne_prev : m₂.val ≠ (m₁.val + outer.length - 1) % outer.length := by
        intro hv
        have h1 : (i.val + (d₁ + t₂ + 1)) % outer.length = (i.val + t₁) % outer.length := by
          have : (m₂.val + 1) % outer.length = m₁.val := by
            rw [hv, Nat.mod_add_mod, show m₁.val + outer.length - 1 + 1 =
              m₁.val + outer.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt m₁.isLt]
          rw [hm₂_mod, Nat.mod_add_mod, Nat.add_assoc] at this
          exact this
        have hsum_le : d₁ + t₂ + 1 ≤ outer.length := by omega
        by_cases hwrap : d₁ + t₂ + 1 = outer.length
        · rw [hwrap, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] at h1
          by_cases hb : i.val + t₁ < outer.length
          · rw [Nat.mod_eq_of_lt hb] at h1; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
        · have hlt : d₁ + t₂ + 1 < outer.length := by omega
          by_cases ha : i.val + (d₁ + t₂ + 1) < outer.length
          · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega)] at h1; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1
            by_cases hb : i.val + t₁ < outer.length
            · rw [Nat.mod_eq_of_lt hb] at h1; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
      linarith [hloc1.2.2 m₂ hne_self hne_next hne_prev]

/-- Half-plane induced subgraph `{v | c < cross2D ξ (ν v)}` is preconnected for a Tutte
embedding. -/
theorem preconnected_induce_cross2D_gt [Fintype V] {H : SimpleGraph V}
    (h3 : H.IsVertexConnected 3) {outer : List V}
    (hout_cyc : H.IsCycleList outer) {ν₀ : V → ℂ} (hout_conv : IsStrictConvexPoly ν₀ outer)
    {ξ : ℂ} (hξ : ξ ≠ 0) (c : ℝ) :
    let hconn := h3.connected (by decide)
    have hout_ne : outer ≠ [] := fun h ↦ by have := hout_conv.1; simp [h] at this
    let ν := tuttePos H hconn outer hout_ne ν₀
    (H.induce {v : V | c < cross2D ξ (ν v)}).Preconnected := by
  classical
  have hconn := h3.connected (by decide)
  have hout_ne : outer ≠ [] := fun h ↦ by have := hout_conv.1; simp [h] at this
  set ν := tuttePos H hconn outer hout_ne ν₀
  have hconv_ν : IsStrictConvexPoly ν outer := tuttePos_isStrictConvexPoly hconn hout_ne hout_conv
  dsimp only
  intro ⟨u, hu⟩ ⟨v, hv⟩
  have hharm : ∀ w ∉ outer, ∑ y ∈ H.neighborFinset w,
      (cross2D ξ (ν y) - cross2D ξ (ν w)) = 0 :=
    fun w hw ↦ tuttePos_harmonic_cross2D H hconn outer hout_ne ν₀ ξ hw
  obtain ⟨wu, hwu_out, hwu_c, pu, hpu⟩ :=
    exists_path_to_outer_of_harmonic_gt H hconn outer hout_ne (fun w ↦ cross2D ξ (ν w)) hharm c hu
  obtain ⟨wv, hwv_out, hwv_c, pv, hpv⟩ :=
    exists_path_to_outer_of_harmonic_gt H hconn outer hout_ne (fun w ↦ cross2D ξ (ν w)) hharm c hv
  have hwalk_ind : ∀ {a b : V} (q : H.Walk a b) (ha : c < cross2D ξ (ν a))
      (hb : c < cross2D ξ (ν b)), (∀ z ∈ q.support, c < cross2D ξ (ν z)) →
      (H.induce {z : V | c < cross2D ξ (ν z)}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b q ha hb hq
    induction q with
    | nil => exact Reachable.refl _
    | @cons a d b had q ih =>
      have hd : c < cross2D ξ (ν d) := hq d (by simp)
      have h1 : (H.induce {z : V | c < cross2D ξ (ν z)}).Adj ⟨a, ha⟩ ⟨d, hd⟩ := had
      exact h1.reachable.trans (ih hd hb (fun z hz ↦ hq z (by simp [hz])))
  obtain ⟨iu, hiu, rfl⟩ := List.getElem_of_mem hwu_out
  obtain ⟨iv, hiv, rfl⟩ := List.getElem_of_mem hwv_out
  have hmid := outer_halfplane_preconnected hout_cyc hconv_ν hξ c
    (i := ⟨iu, hiu⟩) (j := ⟨iv, hiv⟩) hwu_c hwv_c
  exact ((hwalk_ind pu hu hwu_c hpu).trans hmid).trans (hwalk_ind pv hv hwv_c hpv).symm

/-- Symmetric half-plane connectivity for `{v | cross2D ξ (ν v) < c}`. -/
theorem preconnected_induce_cross2D_lt [Fintype V] {H : SimpleGraph V}
    (h3 : H.IsVertexConnected 3) {outer : List V}
    (hout_cyc : H.IsCycleList outer) {ν₀ : V → ℂ} (hout_conv : IsStrictConvexPoly ν₀ outer)
    {ξ : ℂ} (hξ : ξ ≠ 0) (c : ℝ) :
    let hconn := h3.connected (by decide)
    have hout_ne : outer ≠ [] := fun h ↦ by have := hout_conv.1; simp [h] at this
    let ν := tuttePos H hconn outer hout_ne ν₀
    (H.induce {v : V | cross2D ξ (ν v) < c}).Preconnected := by
  have h := preconnected_induce_cross2D_gt h3 hout_cyc hout_conv (neg_ne_zero.mpr hξ) (-c)
  dsimp only at h ⊢
  have hset :
      ({v : V | -c < cross2D (-ξ) (tuttePos H (h3.connected (by decide)) outer
        (fun h ↦ by have := hout_conv.1; simp [h] at this) ν₀ v)} : Set V) =
      {v : V | cross2D ξ (tuttePos H (h3.connected (by decide)) outer
        (fun h ↦ by have := hout_conv.1; simp [h] at this) ν₀ v) < c} := by
    ext v; simp only [Set.mem_ofPred_eq, cross2D_neg_left]; constructor <;> intro h' <;> linarith
  rwa [hset] at h

/-- **Non-collinearity Theorem (via $K_{3,3}$-minor exclusion)**: in a Tutte embedding of a
`3`-connected planar map `M`, for every interior vertex `v ∉ outer` and every nonzero direction
`ξ`, `v` has neighbors strictly on BOTH sides of the line `{z | cross2D ξ z = cross2D ξ (ν v)}`. -/
theorem tuttePos_exists_neighbors_both_sides [Fintype V] {H : SimpleGraph V}
    (h3 : H.IsVertexConnected 3) (M : PlanarMap H) {outer : List V}
    (hout_cyc : H.IsCycleList outer) {ν₀ : V → ℂ} (hout_conv : IsStrictConvexPoly ν₀ outer)
    {ξ : ℂ} (hξ : ξ ≠ 0) {v : V} (hv : v ∉ outer) :
    let hconn := h3.connected (by decide)
    have hout_ne : outer ≠ [] := fun h ↦ by have := hout_conv.1; simp [h] at this
    let ν := tuttePos H hconn outer hout_ne ν₀
    (∃ u₁ : V, H.Adj v u₁ ∧ cross2D ξ (ν v) < cross2D ξ (ν u₁)) ∧
    (∃ u₂ : V, H.Adj v u₂ ∧ cross2D ξ (ν u₂) < cross2D ξ (ν v)) := by
  classical
  have hconn := h3.connected (by decide)
  have hout_ne : outer ≠ [] := fun h ↦ by have := hout_conv.1; simp [h] at this
  set ν := tuttePos H hconn outer hout_ne ν₀
  have hconv_ν : IsStrictConvexPoly ν outer := tuttePos_isStrictConvexPoly hconn hout_ne hout_conv
  set c := cross2D ξ (ν v)
  have hharm : ∀ w ∉ outer, ∑ y ∈ H.neighborFinset w, (cross2D ξ (ν y) - cross2D ξ (ν w)) = 0 :=
    fun w hw ↦ tuttePos_harmonic_cross2D H hconn outer hout_ne ν₀ ξ hw
  -- First show that having a neighbor > c is equivalent to having a neighbor < c at any w ∉ outer
  -- with cross2D ξ (ν w) = c.
  have hboth_of_one : ∀ w ∉ outer, cross2D ξ (ν w) = c →
      ((∃ u, H.Adj w u ∧ c < cross2D ξ (ν u)) ↔ (∃ u, H.Adj w u ∧ cross2D ξ (ν u) < c)) := by
    intro w hw hwc
    have hsum0 := hharm w hw
    rw [hwc] at hsum0
    constructor
    · rintro ⟨u, hwu, hgt⟩
      by_contra hnone
      push Not at hnone
      have hnn : ∀ y ∈ H.neighborFinset w, 0 ≤ cross2D ξ (ν y) - c := fun y hy ↦ by
        linarith [hnone y ((SimpleGraph.mem_neighborFinset H w y).mp hy)]
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 u
        ((SimpleGraph.mem_neighborFinset H w u).mpr hwu)
      linarith
    · rintro ⟨u, hwu, hlt⟩
      by_contra hnone
      push Not at hnone
      have hnn : ∀ y ∈ H.neighborFinset w, 0 ≤ c - cross2D ξ (ν y) := fun y hy ↦ by
        linarith [hnone y ((SimpleGraph.mem_neighborFinset H w y).mp hy)]
      have hsum0' : ∑ y ∈ H.neighborFinset w, (c - cross2D ξ (ν y)) = 0 := by
        have : ∑ y ∈ H.neighborFinset w, (c - cross2D ξ (ν y)) =
            -∑ y ∈ H.neighborFinset w, (cross2D ξ (ν y) - c) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [this, hsum0, neg_zero]
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0' u
        ((SimpleGraph.mem_neighborFinset H w u).mpr hwu)
      linarith
  suffices hnot_line : ¬ ∀ u : V, H.Adj v u → cross2D ξ (ν u) = c by
    push Not at hnot_line
    obtain ⟨u, hvu, hne⟩ := hnot_line
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(hboth_of_one v hv rfl).mpr ⟨u, hvu, hlt⟩, ⟨u, hvu, hlt⟩⟩
    · exact ⟨⟨u, hvu, hgt⟩, (hboth_of_one v hv rfl).mp ⟨u, hvu, hgt⟩⟩
  intro hall_line
  -- ν v ∈ polyOpen ν outer, so U_+ and U_- are both nonempty!
  have hv_open : ν v ∈ polyOpen ν outer := tuttePos_mem_polyOpen h3 hout_cyc hout_conv hv
  let Upos : Set V := {w | c < cross2D ξ (ν w)}
  let Uneg : Set V := {w | cross2D ξ (ν w) < c}
  let Lset : Set V := {w | cross2D ξ (ν w) = c}
  have hlen : 3 ≤ outer.length := hconv_ν.1
  have hUpos_ne : Upos.Nonempty := by
    obtain ⟨i_max, -, hi_max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin outer.length))
        (fun i ↦ cross2D ξ (ν outer[i.val]))
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hloc := strictConvexPoly_local_max_strict hconv_ν hξ i_max
      (hi_max ⟨(i_max.val + 1) % outer.length, Nat.mod_lt _ (by omega)⟩ (Finset.mem_univ _))
      (hi_max ⟨(i_max.val + outer.length - 1) % outer.length, Nat.mod_lt _ (by omega)⟩
        (Finset.mem_univ _))
    exact ⟨outer[i_max.val], hloc.1 (ν v) hv_open⟩
  have hUneg_ne : Uneg.Nonempty := by
    obtain ⟨i_min, -, hi_min⟩ :=
      Finset.exists_min_image (Finset.univ : Finset (Fin outer.length))
        (fun i ↦ cross2D ξ (ν outer[i.val]))
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hloc := strictConvexPoly_local_min_strict hconv_ν hξ i_min
      (hi_min ⟨(i_min.val + 1) % outer.length, Nat.mod_lt _ (by omega)⟩ (Finset.mem_univ _))
      (hi_min ⟨(i_min.val + outer.length - 1) % outer.length, Nat.mod_lt _ (by omega)⟩
        (Finset.mem_univ _))
    exact ⟨outer[i_min.val], hloc.1 (ν v) hv_open⟩
  -- Every vertex b ∈ Lset ∩ outer has one outer-neighbor in Upos and one in Uneg!
  have houter_both : ∀ b ∈ outer, cross2D ξ (ν b) = c →
      (∃ u ∈ Upos, H.Adj b u) ∧ (∃ u ∈ Uneg, H.Adj b u) := by
    intro b hb hbc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    let i_fin : Fin outer.length := ⟨i, hi⟩
    let i_next : Fin outer.length := ⟨(i + 1) % outer.length, Nat.mod_lt _ (by omega)⟩
    let i_prev : Fin outer.length :=
      ⟨(i + outer.length - 1) % outer.length, Nat.mod_lt _ (by omega)⟩
    have hadj_next : H.Adj outer[i] outer[i_next.val] := (isCycleList_iff.mp hout_cyc).2.2 i_fin
    have hprev_succ : (i_prev.val + 1) % outer.length = i := by
      change ((i + outer.length - 1) % outer.length + 1) % outer.length = i
      rw [Nat.mod_add_mod, show i + outer.length - 1 + 1 = i + outer.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    have hadj_prev : H.Adj outer[i] outer[i_prev.val] := by
      have h := (isCycleList_iff.mp hout_cyc).2.2 i_prev
      simpa only [hprev_succ] using h.symm
    have hnext_ne : cross2D ξ (ν outer[i_next.val]) ≠ c := by
      intro heq
      have hzero : cross2D ξ (ν outer[i_next.val] - ν outer[i]) = 0 := by
        rw [cross2D_sub_right, heq, hbc, sub_self]
      obtain ⟨t, ht⟩ := (cross2D_eq_zero_iff_exists_smul hξ).mp hzero
      have hv_pos : 0 < cross2D (ν outer[i_next.val] - ν outer[i]) (ν v - ν outer[i]) :=
        hv_open i_fin
      rw [ht, cross2D_smul_left, cross2D_sub_right, hbc, show cross2D ξ (ν v) = c from rfl,
        sub_self, mul_zero] at hv_pos
      exact lt_irrefl 0 hv_pos
    have hprev_ne : cross2D ξ (ν outer[i_prev.val]) ≠ c := by
      intro heq
      have hzero : cross2D ξ (ν outer[i] - ν outer[i_prev.val]) = 0 := by
        rw [cross2D_sub_right, hbc, heq, sub_self]
      obtain ⟨t, ht⟩ := (cross2D_eq_zero_iff_exists_smul hξ).mp hzero
      have hv_pos : 0 < cross2D (ν outer[i] - ν outer[i_prev.val]) (ν v - ν outer[i_prev.val]) := by
        have hp := hv_open i_prev; simpa only [hprev_succ] using hp
      rw [ht, cross2D_smul_left, cross2D_sub_right, heq, show cross2D ξ (ν v) = c from rfl,
        sub_self, mul_zero] at hv_pos
      exact lt_irrefl 0 hv_pos
    rcases lt_or_gt_of_ne hnext_ne with hn_lt | hn_gt <;>
      rcases lt_or_gt_of_ne hprev_ne with hp_lt | hp_gt
    · exfalso
      have hloc := strictConvexPoly_local_max_strict hconv_ν hξ i_fin
        (by rw [hbc]; exact le_of_lt hn_lt) (by rw [hbc]; exact le_of_lt hp_lt)
      linarith [hloc.1 (ν v) hv_open, hbc]
    · exact ⟨⟨outer[i_prev.val], hp_gt, hadj_prev⟩, ⟨outer[i_next.val], hn_lt, hadj_next⟩⟩
    · exact ⟨⟨outer[i_next.val], hn_gt, hadj_next⟩, ⟨outer[i_prev.val], hp_lt, hadj_prev⟩⟩
    · exfalso
      have hloc := strictConvexPoly_local_min_strict hconv_ν hξ i_fin
        (by rw [hbc]; exact le_of_lt hn_gt) (by rw [hbc]; exact le_of_lt hp_gt)
      linarith [hloc.1 (ν v) hv_open, hbc]
  -- Define boundary B ⊆ Lset of vertices on the line with neighbors in BOTH Upos and Uneg.
  let B : Set V := {b | b ∈ Lset ∧ (∃ u ∈ Upos, H.Adj b u) ∧ (∃ u ∈ Uneg, H.Adj b u)}
  have hv_mem : v ∈ Lset \ B := by
    refine ⟨rfl, fun hB ↦ ?_⟩
    obtain ⟨u, hu_pos, hvu⟩ := hB.2.1
    change c < cross2D ξ (ν u) at hu_pos
    linarith [hall_line u hvu, hu_pos]
  let K₀ : Set V := {w | ∃ hw : w ∈ Lset \ B, (H.induce (Lset \ B)).Reachable ⟨v, hv_mem⟩ ⟨w, hw⟩}
  have hvK₀ : v ∈ K₀ := ⟨hv_mem, Reachable.refl _⟩
  have hK₀_conn : (H.induce K₀).Connected := by
    have : Nonempty K₀ := ⟨⟨v, hvK₀⟩⟩
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
    have hreach : (H.induce (Lset \ B)).Reachable ⟨a, ha.1⟩ ⟨b, hb.1⟩ := ha.2.symm.trans hb.2
    obtain ⟨q⟩ := hreach
    have hlift : ∀ {x y : ↥(Lset \ B)} (p : (H.induce (Lset \ B)).Walk x y)
        (hx : (H.induce (Lset \ B)).Reachable ⟨v, hv_mem⟩ x),
        (H.induce K₀).Reachable ⟨x.1, ⟨x.2, hx⟩⟩ ⟨y.1, ⟨y.2, hx.trans p.reachable⟩⟩ := by
      intro x y p
      induction p with
      | nil => intro _; exact Reachable.refl _
      | @cons x z y hxz p ih =>
        intro hx
        have hstep : (H.induce K₀).Adj ⟨x.1, ⟨x.2, hx⟩⟩
            ⟨z.1, ⟨z.2, hx.trans (Adj.reachable (G := H.induce (Lset \ B)) hxz)⟩⟩ := hxz
        exact hstep.reachable.trans (ih (hx.trans (Adj.reachable (G := H.induce (Lset \ B)) hxz)))
    exact hlift q ha.2
  have hnbr_K₀ : ∀ w ∈ K₀, ∀ u : V, H.Adj w u → u ∈ K₀ ∨ u ∈ B := by
    intro w ⟨⟨hwL, hwNotB⟩, hreach⟩ u hwu
    have hw_not_out : w ∉ outer := fun hw_out ↦ hwNotB ⟨hwL, houter_both w hw_out hwL⟩
    have huL : u ∈ Lset := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨u₁, hwu₁, hgt₁⟩ := (hboth_of_one w hw_not_out hwL).mpr ⟨u, hwu, hlt⟩
        exact hwNotB ⟨hwL, ⟨u₁, hgt₁, hwu₁⟩, ⟨u, hlt, hwu⟩⟩
      · obtain ⟨u₂, hwu₂, hlt₂⟩ := (hboth_of_one w hw_not_out hwL).mp ⟨u, hwu, hgt⟩
        exact hwNotB ⟨hwL, ⟨u, hgt, hwu⟩, ⟨u₂, hlt₂, hwu₂⟩⟩
    by_cases huB : u ∈ B
    · exact Or.inr huB
    · exact Or.inl ⟨⟨huL, huB⟩, hreach.trans (Adj.reachable (G := H.induce (Lset \ B)) hwu)⟩
  let NK : Finset V := Finset.univ.filter (fun b ↦ b ∈ B ∧ ∃ w ∈ K₀, H.Adj w b)
  have hNK_card : 3 ≤ NK.card := by
    by_contra hlt
    push Not at hlt
    obtain ⟨u₀, hu₀⟩ := hUpos_ne
    have hcard_lt : ((NK : Set V)).encard < (3 : ENat) := by
      rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hlt
    have hconn_sep : (H.induce ((NK : Set V)ᶜ)).Preconnected :=
      (isVertexConnected_iff.mp h3).2 hcard_lt
    have hv_not_NK : v ∉ (NK : Set V) := fun h ↦ by
      have hB := (Finset.mem_filter.mp h).2.1; exact hv_mem.2 hB
    have hu₀_not_NK : u₀ ∉ (NK : Set V) := fun h ↦ by
      have hL : cross2D ξ (ν u₀) = c := (Finset.mem_filter.mp h).2.1.1
      change c < cross2D ξ (ν u₀) at hu₀
      linarith
    obtain ⟨p⟩ := hconn_sep ⟨v, hv_not_NK⟩ ⟨u₀, hu₀_not_NK⟩
    have hstay : ∀ {x y : ↥((NK : Set V)ᶜ)} (q : (H.induce ((NK : Set V)ᶜ)).Walk x y),
        x.1 ∈ K₀ → y.1 ∈ K₀ := by
      intro x y q
      induction q with
      | nil => exact id
      | @cons x z y hxz q ih =>
        intro hxK
        rcases hnbr_K₀ x.1 hxK z.1 hxz with hzK | hzB
        · exact ih hzK
        · exfalso
          exact z.2 (Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_univ z.1, hzB, x.1, hxK, hxz⟩))
    have hu₀K : u₀ ∈ K₀ := hstay p hvK₀
    have hL : cross2D ξ (ν u₀) = c := hu₀K.1.1
    change c < cross2D ξ (ν u₀) at hu₀
    linarith
  obtain ⟨S3, hS3_sub, hS3_card⟩ := Finset.exists_subset_card_eq hNK_card
  obtain ⟨b₀, b₁, b₂, hb01, hb02, hb12, hS3_eq⟩ := Finset.card_eq_three.mp hS3_card
  have hb_mem : ∀ j : Fin 3, (![b₀, b₁, b₂] j) ∈ NK := by
    intro j
    have hmem : (![b₀, b₁, b₂] j) ∈ S3 := by
      fin_cases j <;> simp [hS3_eq]
    exact hS3_sub hmem
  have hb_inj : Function.Injective ![b₀, b₁, b₂] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  let leftSets : Fin 3 → Set V := ![K₀, Upos, Uneg]
  let model : Fin 3 ⊕ Fin 3 → Set V := Sum.elim leftSets (fun j ↦ {![b₀, b₁, b₂] j})
  have hUpos_conn : (H.induce Upos).Connected := by
    have : Nonempty Upos := ⟨⟨Classical.choose hUpos_ne, Classical.choose_spec hUpos_ne⟩⟩
    exact ⟨preconnected_induce_cross2D_gt h3 hout_cyc hout_conv hξ c⟩
  have hUneg_conn : (H.induce Uneg).Connected := by
    have : Nonempty Uneg := ⟨⟨Classical.choose hUneg_ne, Classical.choose_spec hUneg_ne⟩⟩
    exact ⟨preconnected_induce_cross2D_lt h3 hout_cyc hout_conv hξ c⟩
  have hminor : IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) H := by
    refine ⟨model, ?_, ?_, ?_, ?_⟩
    · rintro (i | j)
      · fin_cases i
        · exact ⟨v, hvK₀⟩
        · exact hUpos_ne
        · exact hUneg_ne
      · exact Set.singleton_nonempty _
    · rintro (i | j)
      · fin_cases i
        · exact hK₀_conn
        · exact hUpos_conn
        · exact hUneg_conn
      · have : Nonempty (model (Sum.inr j)) := ⟨⟨![b₀, b₁, b₂] j, Set.mem_singleton _⟩⟩
        refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
        have : x = y := (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm
        subst this; exact Reachable.refl _
    · intro x y hxy
      rcases x with i | i <;> rcases y with j | j
      · have hij : i ≠ j := fun h ↦ hxy (congrArg Sum.inl h)
        fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
        · exact Set.disjoint_left.mpr fun w hw1 hw2 ↦ by
            have hL : cross2D ξ (ν w) = c := hw1.1.1
            change c < cross2D ξ (ν w) at hw2; linarith
        · exact Set.disjoint_left.mpr fun w hw1 hw2 ↦ by
            have hL : cross2D ξ (ν w) = c := hw1.1.1
            change cross2D ξ (ν w) < c at hw2; linarith
        · exact Set.disjoint_left.mpr fun w hw1 hw2 ↦ by
            have hL : cross2D ξ (ν w) = c := hw2.1.1
            change c < cross2D ξ (ν w) at hw1; linarith
        · exact Set.disjoint_left.mpr fun w hw1 hw2 ↦ by
            change c < cross2D ξ (ν w) at hw1
            change cross2D ξ (ν w) < c at hw2; linarith
        · exact Set.disjoint_left.mpr fun w hw1 hw2 ↦ by
            have hL : cross2D ξ (ν w) = c := hw2.1.1
            change cross2D ξ (ν w) < c at hw1; linarith
        · exact Set.disjoint_left.mpr fun w hw1 hw2 ↦ by
            change cross2D ξ (ν w) < c at hw1
            change c < cross2D ξ (ν w) at hw2; linarith
      · have hB := (Finset.mem_filter.mp (hb_mem j)).2.1
        fin_cases i
        · exact Set.disjoint_singleton_right.mpr fun h ↦ h.1.2 hB
        · exact Set.disjoint_singleton_right.mpr fun h ↦ by
            have hL : cross2D ξ (ν (![b₀, b₁, b₂] j)) = c := hB.1
            change c < cross2D ξ (ν _) at h; linarith
        · exact Set.disjoint_singleton_right.mpr fun h ↦ by
            have hL : cross2D ξ (ν (![b₀, b₁, b₂] j)) = c := hB.1
            change cross2D ξ (ν _) < c at h; linarith
      · have hB := (Finset.mem_filter.mp (hb_mem i)).2.1
        fin_cases j
        · exact Set.disjoint_singleton_left.mpr fun h ↦ h.1.2 hB
        · exact Set.disjoint_singleton_left.mpr fun h ↦ by
            have hL : cross2D ξ (ν (![b₀, b₁, b₂] i)) = c := hB.1
            change c < cross2D ξ (ν _) at h; linarith
        · exact Set.disjoint_singleton_left.mpr fun h ↦ by
            have hL : cross2D ξ (ν (![b₀, b₁, b₂] i)) = c := hB.1
            change cross2D ξ (ν _) < c at h; linarith
      · have hij : i ≠ j := fun h ↦ hxy (congrArg Sum.inr h)
        exact Set.disjoint_singleton.mpr (hb_inj.ne hij)
    · intro x y hadj
      rcases x with i | i <;> rcases y with j | j
      · simp [completeBipartiteGraph] at hadj
      · have hspec := (Finset.mem_filter.mp (hb_mem j)).2
        fin_cases i
        · obtain ⟨w, hw, hwb⟩ := hspec.2
          exact ⟨w, hw, ![b₀, b₁, b₂] j, Set.mem_singleton _, hwb⟩
        · obtain ⟨w, hw, hbw⟩ := hspec.1.2.1
          exact ⟨w, hw, ![b₀, b₁, b₂] j, Set.mem_singleton _, hbw.symm⟩
        · obtain ⟨w, hw, hbw⟩ := hspec.1.2.2
          exact ⟨w, hw, ![b₀, b₁, b₂] j, Set.mem_singleton _, hbw.symm⟩
      · have hspec := (Finset.mem_filter.mp (hb_mem i)).2
        fin_cases j
        · obtain ⟨w, hw, hwb⟩ := hspec.2
          exact ⟨![b₀, b₁, b₂] i, Set.mem_singleton _, w, hw, hwb.symm⟩
        · obtain ⟨w, hw, hbw⟩ := hspec.1.2.1
          exact ⟨![b₀, b₁, b₂] i, Set.mem_singleton _, w, hw, hbw⟩
        · obtain ⟨w, hw, hbw⟩ := hspec.1.2.2
          exact ⟨![b₀, b₁, b₂] i, Set.mem_singleton _, w, hw, hbw⟩
      · simp [completeBipartiteGraph] at hadj
  exact (M.isWagnerPlanar hconn.preconnected).not_isMinor_completeBipartiteGraph_fin3 hminor


/-- Given any direction `ξ ≠ 0` that separates all vertices of `outer` and any injective
tie-breaker `tie : V → ℝ`, produces an injective height function `x : V → ℝ` preserving all strict
`cross2D ξ ∘ ν` inequalities, respecting `tie` on equal-`cross2D` vertices, and satisfying the
hypotheses of `euler_sign_change_eq`. -/
theorem exists_perturbed_height [Fintype V] {H : SimpleGraph V}
    (h3 : H.IsVertexConnected 3) (M : PlanarMap H) {outer : List V}
    (hout_cyc : H.IsCycleList outer) {ν₀ : V → ℂ} (hout_conv : IsStrictConvexPoly ν₀ outer)
    {ξ : ℂ} (hξ : ξ ≠ 0)
    (hξ_out : ∀ a ∈ outer, ∀ b ∈ outer, a ≠ b →
      cross2D ξ (ν₀ a) ≠ cross2D ξ (ν₀ b))
    {tie : V → ℝ} (htie_inj : Function.Injective tie) :
    let hconn := h3.connected (by decide)
    have hout_ne : outer ≠ [] := fun h ↦ by have := hout_conv.1; simp [h] at this
    let ν := tuttePos H hconn outer hout_ne ν₀
    ∃ (x : V → ℝ) (v_min v_max : V),
      Function.Injective x ∧
      v_min ∈ outer ∧ v_max ∈ outer ∧ v_min ≠ v_max ∧
      (∀ u w : V, cross2D ξ (ν u) < cross2D ξ (ν w) → x u < x w) ∧
      (∀ u w : V, cross2D ξ (ν u) = cross2D ξ (ν w) → (x u < x w ↔ tie u < tie w)) ∧
      (∀ v : V, v ≠ v_min → v ≠ v_max → vertexSignChanges M x v = 2) ∧
      vertexSignChanges M x v_min = 0 ∧
      vertexSignChanges M x v_max = 0 ∧
      (∀ d₀ : H.Dart, faceExtrema M x d₀ = 2) := by
  classical
  have hconn := h3.connected (by decide)
  have hout_ne : outer ≠ [] := fun h ↦ by have := hout_conv.1; simp [h] at this
  set ν := tuttePos H hconn outer hout_ne ν₀
  have hν_eq : ∀ w ∈ outer, ν w = ν₀ w := fun w hw ↦ tuttePos_eq_of_mem H hconn outer hout_ne ν₀ hw
  have hconv_ν : IsStrictConvexPoly ν outer := by
    refine ⟨hout_conv.1, hout_conv.2.1, fun i j h1 h2 ↦ ?_⟩
    rw [hν_eq _ (List.getElem_mem _), hν_eq _ (List.getElem_mem _), hν_eq _ (List.getElem_mem _)]
    exact hout_conv.2.2 i j h1 h2
  -- Choose ε > 0 small enough that ε * |tie u - tie w| < |cross2D ξ (ν w) - cross2D ξ (ν u)|
  -- whenever cross2D ξ (ν u) < cross2D ξ (ν w).
  let gaps : Finset ℝ :=
    ((Finset.univ : Finset (V × V)).filter fun p ↦ cross2D ξ (ν p.1) < cross2D ξ (ν p.2)).image
      fun p ↦ cross2D ξ (ν p.2) - cross2D ξ (ν p.1)
  have hδ_pos : ∃ δ > 0, ∀ u w : V, cross2D ξ (ν u) < cross2D ξ (ν w) →
      δ ≤ cross2D ξ (ν w) - cross2D ξ (ν u) := by
    by_cases hne : gaps.Nonempty
    · refine ⟨gaps.min' hne, ?_, fun u w hlt ↦ Finset.min'_le _ _ ?_⟩
      · obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp (Finset.min'_mem gaps hne)
        have hlt := (Finset.mem_filter.mp hp).2
        linarith
      · exact Finset.mem_image.mpr ⟨(u, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    · refine ⟨1, zero_lt_one, fun u w hlt ↦ (hne ⟨_, Finset.mem_image.mpr
        ⟨(u, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩⟩).elim⟩
  obtain ⟨δ, hδ, hδ_le⟩ := hδ_pos
  let Btie : ℝ := 1 + ∑ v : V, |tie v|
  have hBtie_pos : 0 < Btie := by
    have : 0 ≤ ∑ v : V, |tie v| := Finset.sum_nonneg fun v _ ↦ abs_nonneg _
    linarith
  have htie_diff : ∀ u w : V, |tie u - tie w| ≤ 2 * Btie := by
    intro u w
    have hu : |tie u| ≤ ∑ v : V, |tie v| :=
      Finset.single_le_sum (fun v _ ↦ abs_nonneg (tie v)) (Finset.mem_univ u)
    have hw : |tie w| ≤ ∑ v : V, |tie v| :=
      Finset.single_le_sum (fun v _ ↦ abs_nonneg (tie v)) (Finset.mem_univ w)
    have htri := abs_sub (tie u) (tie w)
    linarith
  let ε : ℝ := δ / (4 * Btie)
  have hε_pos : 0 < ε := div_pos hδ (by positivity)
  let x : V → ℝ := fun v ↦ cross2D ξ (ν v) + ε * tie v
  have hx_lt : ∀ u w : V, cross2D ξ (ν u) < cross2D ξ (ν w) → x u < x w := by
    intro u w hlt
    have hg := hδ_le u w hlt
    have hd : ε * (tie u - tie w) ≤ ε * (2 * Btie) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (htie_diff u w)) (le_of_lt hε_pos)
    have hhalf : ε * (2 * Btie) = δ / 2 := by dsimp [ε]; field_simp; ring
    dsimp [x]; linarith
  have hx_eq : ∀ u w : V, cross2D ξ (ν u) = cross2D ξ (ν w) → (x u < x w ↔ tie u < tie w) := by
    intro u w heq
    simp only [x, heq, add_lt_add_iff_left, mul_lt_mul_iff_right₀ hε_pos]
  have hx_inj : Function.Injective x := by
    intro u w heq
    rcases lt_trichotomy (cross2D ξ (ν u)) (cross2D ξ (ν w)) with hlt | hEq | hgt
    · linarith [hx_lt u w hlt]
    · by_contra hne
      rcases lt_or_gt_of_ne (htie_inj.ne hne) with h1 | h2
      · linarith [(hx_eq u w hEq).mpr h1]
      · linarith [(hx_eq w u hEq.symm).mpr h2]
    · linarith [hx_lt w u hgt]
  -- Unique min and max of cross2D ξ ∘ ν on outer.
  have hlen : 3 ≤ outer.length := hconv_ν.1
  let f : Fin outer.length → ℝ := fun i ↦ cross2D ξ (ν outer[i.val])
  obtain ⟨i_min, -, hi_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin outer.length)) f
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i_max, -, hi_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin outer.length)) f
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let v_min := outer[i_min.val]
  let v_max := outer[i_max.val]
  have hvmin_mem : v_min ∈ outer := List.getElem_mem _
  have hvmax_mem : v_max ∈ outer := List.getElem_mem _
  have hmin_ne_max : v_min ≠ v_max := by
    intro heq
    have h_other : ∃ j : Fin outer.length, j ≠ i_min := by
      by_cases h0 : i_min.val = 0
      · exact ⟨⟨1, by omega⟩, fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ h0 (congrArg Fin.val h).symm⟩
    obtain ⟨j, hj⟩ := h_other
    have hne_v : outer[j.val] ≠ v_min := fun h ↦
      hj (List.nodup_iff_injective_getElem.mp hconv_ν.2.1 h)
    have hne_f : f j ≠ f i_min := by
      dsimp [f]; rw [hν_eq _ (List.getElem_mem _), hν_eq _ hvmin_mem]
      exact hξ_out _ (List.getElem_mem _) _ hvmin_mem hne_v
    have hle1 : f i_min ≤ f j := hi_min j (Finset.mem_univ _)
    have hle2 : f j ≤ f i_max := hi_max j (Finset.mem_univ _)
    have heqf : f i_min = f i_max := by
      dsimp only [f]; rw [show outer[i_min.val] = outer[i_max.val] from heq]
    exact hne_f (le_antisymm (hle2.trans_eq heqf.symm) hle1)
  have hnonext : ∀ v : V, v ≠ v_min → v ≠ v_max →
      (∃ u₁ : V, H.Adj v u₁ ∧ x v < x u₁) ∧ (∃ u₂ : V, H.Adj v u₂ ∧ x u₂ < x v) := by
    intro v hv1 hv2
    by_cases hv_out : v ∈ outer
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv_out
      let i_fin : Fin outer.length := ⟨i, hi⟩
      let i_next : Fin outer.length := ⟨(i + 1) % outer.length, Nat.mod_lt _ (by omega)⟩
      let i_prev : Fin outer.length :=
        ⟨(i + outer.length - 1) % outer.length, Nat.mod_lt _ (by omega)⟩
      have hadj_next : H.Adj outer[i] outer[i_next.val] := (isCycleList_iff.mp hout_cyc).2.2 i_fin
      have hprev_succ : (i_prev.val + 1) % outer.length = i := by
        change ((i + outer.length - 1) % outer.length + 1) % outer.length = i
        rw [Nat.mod_add_mod, show i + outer.length - 1 + 1 = i + outer.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have hadj_prev : H.Adj outer[i] outer[i_prev.val] := by
        have h := (isCycleList_iff.mp hout_cyc).2.2 i_prev
        simpa only [hprev_succ] using h.symm
      constructor
      · by_contra hno
        push Not at hno
        have h1 : f i_next ≤ f i_fin := by
          by_contra hlt; push Not at hlt; linarith [hno _ hadj_next, hx_lt _ _ hlt]
        have h2 : f i_prev ≤ f i_fin := by
          by_contra hlt; push Not at hlt; linarith [hno _ hadj_prev, hx_lt _ _ hlt]
        have hloc := strictConvexPoly_local_max_strict hconv_ν hξ i_fin h1 h2
        have heq_val : f i_fin = f i_max :=
          le_antisymm (hi_max i_fin (Finset.mem_univ _)) (hloc.2.1 i_max)
        have : cross2D ξ (ν₀ outer[i]) = cross2D ξ (ν₀ v_max) := by
          rw [← hν_eq _ (List.getElem_mem _), ← hν_eq _ hvmax_mem]; exact heq_val
        exact hξ_out _ (List.getElem_mem _) _ hvmax_mem hv2 this
      · by_contra hno
        push Not at hno
        have h1 : f i_fin ≤ f i_next := by
          by_contra hlt; push Not at hlt; linarith [hno _ hadj_next, hx_lt _ _ hlt]
        have h2 : f i_fin ≤ f i_prev := by
          by_contra hlt; push Not at hlt; linarith [hno _ hadj_prev, hx_lt _ _ hlt]
        have hloc := strictConvexPoly_local_min_strict hconv_ν hξ i_fin h1 h2
        have heq_val : f i_fin = f i_min :=
          le_antisymm (hloc.2.1 i_min) (hi_min i_fin (Finset.mem_univ _))
        have : cross2D ξ (ν₀ outer[i]) = cross2D ξ (ν₀ v_min) := by
          rw [← hν_eq _ (List.getElem_mem _), ← hν_eq _ hvmin_mem]; exact heq_val
        exact hξ_out _ (List.getElem_mem _) _ hvmin_mem hv1 this
    · obtain ⟨⟨u₁, hvu₁, hgt⟩, ⟨u₂, hvu₂, hlt⟩⟩ :=
        tuttePos_exists_neighbors_both_sides h3 M hout_cyc hout_conv hξ hv_out
      exact ⟨⟨u₁, hvu₁, hx_lt v u₁ hgt⟩, ⟨u₂, hvu₂, hx_lt u₂ v hlt⟩⟩
  have h2 : H.IsVertexConnected 2 := by
    rw [isVertexConnected_iff] at h3 ⊢
    exact ⟨le_trans (by decide) h3.1, fun _ hs ↦ h3.2 (lt_trans hs (by decide))⟩
  obtain ⟨hsc, h0min, h0max, hext⟩ :=
    euler_sign_change_eq h2 M hx_inj hmin_ne_max hnonext
  exact ⟨x, v_min, v_max, hx_inj, hvmin_mem, hvmax_mem, hmin_ne_max, hx_lt, hx_eq,
    hsc, h0min, h0max, hext⟩

end TutteHarmonic

end Papers.arxiv_2410_12083

