module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Mashghdoust, Stephane Durocher,
   "Hyperplane Distance Depth", arXiv:2411.06114, https://arxiv.org/abs/2411.06114. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06114.Defs
public import Papers.arxiv_2411_06114.Properties

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hyperplane Distance Depth: Medians on Hyperplane Intersections

Formal proof of Theorem `\label{medianOnIntersections}` (`main.tex:145-184`) from
*Hyperplane Distance Depth* (Amirhossein Mashghdoust and Stephane Durocher, `arXiv:2411.06114`),
together with a sharpness counterexample for the non-unique case and a standing-hypothesis
non-vacuity witness.

## Main results

- `exists_hddMedian_on_intersection`: Theorem `\label{medianOnIntersections}` (`main.tex:145-184`),
  existence of an HDD median at the unique intersection of `d` hyperplanes in `H_P`.
- `exists_hddMedian_not_on_intersection_2D`: sharpness counterexample (equilateral triangle in
  strict general position) showing that non-unique HDD medians need not lie on any hyperplane in
  `H_P`.
- `standing_hypotheses_nonvacuity_2D`: concrete joint witness inhabiting `InGeneralPosition`,
  `HyperplanesSpanning`, central symmetry, and `IsHddMedian`.
-/

public section

namespace Papers.arxiv_2411_06114

/-! ### Helper Constructors for `ℝ^2` -/

/-- Helper constructor for points in `ℝ^2`. -/
public def pt2 (x y : ℝ) : Point 2 :=
  WithLp.toLp 2 ![x, y]

/-- Coordinate projection of `pt2 x y` at index `0`. -/
public theorem pt2_zero (x y : ℝ) : pt2 x y 0 = x := by
  rfl

/-- Coordinate projection of `pt2 x y` at index `1`. -/
public theorem pt2_one (x y : ℝ) : pt2 x y 1 = y := by
  rfl

/-- Inner product formula in `ℝ^2`. -/
public theorem inner_pt2 (x₁ y₁ x₂ y₂ : ℝ) :
    inner ℝ (pt2 x₁ y₁) (pt2 x₂ y₂) = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [pt2_zero, pt2_one, RCLike.inner_apply, conj_trivial]
  ring

/-- Three points in `ℝ^2` are affinely independent iff their 2D cross product is nonzero. -/
public theorem affineIndependent_three_pt2_iff {p₀ p₁ p₂ : Point 2} :
    AffineIndependent ℝ ![p₀, p₁, p₂] ↔
      (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0 := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![p₀, p₁, p₂] 0]
  have heq : LinearIndependent ℝ
      (fun i : {x : Fin 3 // x ≠ 0} => (![p₀, p₁, p₂] i) -ᵥ ![p₀, p₁, p₂] 0) ↔
      LinearIndependent ℝ ![p₁ - p₀, p₂ - p₀] := by
    let e : Fin 2 ≃ {x : Fin 3 // x ≠ 0} :=
      { toFun := fun i => if i = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩
        invFun := fun j => if j.1 = 1 then 0 else 1
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun j => by
          rcases j with ⟨j, hj⟩
          fin_cases j
          · exact (hj rfl).elim
          · rfl
          · rfl }
    constructor
    · intro h
      have hcomp : ![p₁ - p₀, p₂ - p₀] =
          (fun i : {x : Fin 3 // x ≠ 0} => (![p₀, p₁, p₂] i) -ᵥ ![p₀, p₁, p₂] 0) ∘ e := by
        funext i; fin_cases i <;> rfl
      rw [hcomp]
      exact h.comp e e.injective
    · intro h
      have hcomp : (fun i : {x : Fin 3 // x ≠ 0} => (![p₀, p₁, p₂] i) -ᵥ ![p₀, p₁, p₂] 0) =
          ![p₁ - p₀, p₂ - p₀] ∘ e.symm := by
        funext ⟨j, hj⟩
        fin_cases j
        · exact (hj rfl).elim
        · rfl
        · rfl
      rw [hcomp]
      exact h.comp e.symm e.symm.injective
  rw [heq, Fintype.linearIndependent_iff]
  constructor
  · intro h hdet
    by_cases h1 : p₁ 0 - p₀ 0 = 0 ∧ p₁ 1 - p₀ 1 = 0
    · have h0 := h ![1, 0] (by ext k; fin_cases k <;> simp [h1.1, h1.2]) 0
      norm_num at h0
    · by_cases hx : p₁ 0 - p₀ 0 ≠ 0
      · have h0 := h ![p₂ 0 - p₀ 0, -(p₁ 0 - p₀ 0)] (by
          ext k
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply]
          fin_cases k
          · change (p₂ 0 - p₀ 0) * (p₁ 0 - p₀ 0) + (-(p₁ 0 - p₀ 0)) * (p₂ 0 - p₀ 0) = 0
            ring
          · change (p₂ 0 - p₀ 0) * (p₁ 1 - p₀ 1) + (-(p₁ 0 - p₀ 0)) * (p₂ 1 - p₀ 1) = 0
            linarith) 1
        change -(p₁ 0 - p₀ 0) = 0 at h0
        exact hx (neg_eq_zero.mp h0)
      · push Not at hx
        have hy : p₁ 1 - p₀ 1 ≠ 0 := fun h' => h1 ⟨hx, h'⟩
        have h0 := h ![p₂ 1 - p₀ 1, -(p₁ 1 - p₀ 1)] (by
          ext k
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply]
          fin_cases k
          · change (p₂ 1 - p₀ 1) * (p₁ 0 - p₀ 0) + (-(p₁ 1 - p₀ 1)) * (p₂ 0 - p₀ 0) = 0
            linarith
          · change (p₂ 1 - p₀ 1) * (p₁ 1 - p₀ 1) + (-(p₁ 1 - p₀ 1)) * (p₂ 1 - p₀ 1) = 0
            ring) 1
        change -(p₁ 1 - p₀ 1) = 0 at h0
        exact hy (neg_eq_zero.mp h0)
  · intro hdet g hg i
    have h0 := congrArg (fun v : Point 2 => v 0) hg
    have h1 := congrArg (fun v : Point 2 => v 1) hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply] at h0 h1
    have hg0 : g 0 * ((p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)) = 0 := by
      calc
        g 0 * ((p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0))
            = (g 0 * (p₁ 0 - p₀ 0) + g 1 * (p₂ 0 - p₀ 0)) * (p₂ 1 - p₀ 1) -
              (g 0 * (p₁ 1 - p₀ 1) + g 1 * (p₂ 1 - p₀ 1)) * (p₂ 0 - p₀ 0) := by ring
        _ = 0 := by rw [h0, h1]; ring
    have hg1 : g 1 * ((p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)) = 0 := by
      calc
        g 1 * ((p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0))
            = (g 0 * (p₁ 1 - p₀ 1) + g 1 * (p₂ 1 - p₀ 1)) * (p₁ 0 - p₀ 0) -
              (g 0 * (p₁ 0 - p₀ 0) + g 1 * (p₂ 0 - p₀ 0)) * (p₁ 1 - p₀ 1) := by ring
        _ = 0 := by rw [h0, h1]; ring
    fin_cases i
    · exact (mul_eq_zero.mp hg0).resolve_right hdet
    · exact (mul_eq_zero.mp hg1).resolve_right hdet

/-- A hyperplane representation `r : HyperplaneRep 2` containing two distinct points `a ≠ b` equals
the affine line `affineSpan ℝ {a, b}`. -/
public theorem affineSpan_pair_eq_hyperplaneRep {a b : Point 2} (hab : a ≠ b)
    (r : HyperplaneRep 2) (ha : a ∈ r.toAffineSubspace) (hb : b ∈ r.toAffineSubspace) :
    affineSpan ℝ ({a, b} : Set (Point 2)) = r.toAffineSubspace := by
  have hle : affineSpan ℝ ({a, b} : Set (Point 2)) ≤ r.toAffineSubspace :=
    affineSpan_le.mpr (Set.pair_subset ha hb)
  have hdim1 : Module.finrank ℝ (affineSpan ℝ ({a, b} : Set (Point 2))).direction = 1 := by
    have hind := affineIndependent_of_ne ℝ hab
    have h1 := hind.finrank_vectorSpan (n := 1) (by decide)
    have hrange : Set.range ![a, b] = ({a, b} : Set (Point 2)) := by
      ext x
      simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [direction_affineSpan, ← hrange]
    exact h1
  have hdim2 : Module.finrank ℝ r.toAffineSubspace.direction = 1 := r.finrank_direction
  have hdir_eq : (affineSpan ℝ ({a, b} : Set (Point 2))).direction =
      r.toAffineSubspace.direction :=
    Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) (by rw [hdim1, hdim2])
  exact AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir_eq
    ⟨a, subset_affineSpan ℝ _ (Set.mem_insert a _)⟩ hle

/-! ### Theorem 3 (`\label{medianOnIntersections}`, `main.tex:145-184`) -/

private lemma exists_basis_subset_of_iInf_direction_eq_bot {d : ℕ}
    (S : Finset (AffineSubspace ℝ (Point d)))
    (hrep_ex : ∀ H ∈ S, ∃ rep : HyperplaneRep d, rep.toAffineSubspace = H)
    (hinf : ⨅ H ∈ S, H.direction = ⊥) :
    ∃ f : Fin d → AffineSubspace ℝ (Point d),
      (∀ i, f i ∈ S) ∧ ⨅ i : Fin d, (f i).direction = ⊥ := by
  classical
  let rep : ∀ H : AffineSubspace ℝ (Point d), H ∈ S → HyperplaneRep d :=
    fun H hH => (hrep_ex H hH).choose
  have hrep_eq : ∀ (H : AffineSubspace ℝ (Point d)) (hH : H ∈ S),
      (rep H hH).toAffineSubspace = H :=
    fun H hH => (hrep_ex H hH).choose_spec
  let normals : Set (Point d) := (fun H : {x // x ∈ S} => (rep H.1 H.2).normal) '' Set.univ
  have hspan_top : Submodule.span ℝ normals = ⊤ := by
    have horth : (Submodule.span ℝ normals)ᗮ = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_bot]
      have hv_in : v ∈ ⨅ H ∈ S, H.direction := by
        rw [Submodule.mem_iInf]
        intro H
        rw [Submodule.mem_iInf]
        intro hH
        have hinner0 : inner ℝ (rep H hH).normal v = 0 := by
          have hmem_span : (rep H hH).normal ∈ Submodule.span ℝ normals :=
            Submodule.subset_span ⟨⟨H, hH⟩, Set.mem_univ _, rfl⟩
          exact (Submodule.mem_orthogonal _ _).mp hv _ hmem_span
        rw [← hrep_eq H hH]
        exact ((rep H hH).mem_direction_iff v).mpr hinner0
      rwa [hinf, Submodule.mem_bot] at hv_in
    rw [← Submodule.orthogonal_orthogonal (Submodule.span ℝ normals), horth,
      Submodule.bot_orthogonal_eq_top]
  obtain ⟨I, hIsub, hIspan, hIind⟩ := exists_linearIndependent ℝ normals
  have hIspan_top : Submodule.span ℝ I = ⊤ := by rw [hIspan, hspan_top]
  have hIfin : I.Finite := (Set.finite_univ.image _).subset hIsub
  let Ifin : Finset (Point d) := hIfin.toFinset
  have hIfin_coe : (Ifin : Set (Point d)) = I := hIfin.coe_toFinset
  have hIfin_lin : LinearIndependent ℝ (Subtype.val : Ifin → Point d) := by
    let heq : Ifin ≃ I :=
      { toFun := fun x => ⟨x.1, hIfin.mem_toFinset.mp x.2⟩
        invFun := fun y => ⟨y.1, hIfin.mem_toFinset.mpr y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcomp : (Subtype.val : Ifin → Point d) = (Subtype.val : I → Point d) ∘ heq := by
      funext x; rfl
    rw [hcomp]
    exact hIind.comp heq heq.injective
  have hIcard : Ifin.card = d := by
    have hbasis : Module.Basis Ifin ℝ (Point d) :=
      Module.Basis.mk hIfin_lin (by
        have hrange : Set.range (Subtype.val : Ifin → Point d) = I := by
          rw [Subtype.range_coe, hIfin_coe]
        rw [hrange, hIspan_top])
    have hfin := Module.finrank_eq_card_basis hbasis
    rw [finrank_euclideanSpace, Fintype.card_fin, Fintype.card_coe] at hfin
    exact hfin.symm
  let eqv : Fin d ≃ Ifin :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hIcard])
  have hback : ∀ i : Fin d, ∃ H : {x // x ∈ S}, (rep H.1 H.2).normal = (eqv i).1 := by
    intro i
    have hmem : (eqv i).1 ∈ normals := hIsub (hIfin.mem_toFinset.mp (eqv i).2)
    obtain ⟨H, _, hHeq⟩ := hmem
    exact ⟨H, hHeq⟩
  refine ⟨fun i => (hback i).choose.1, fun i => (hback i).choose.2, ?_⟩
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  have hv_orth : v ∈ (Submodule.span ℝ I)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · intro u hu
      have hu' : u ∈ Ifin := hIfin.mem_toFinset.mpr hu
      let i : Fin d := eqv.symm ⟨u, hu'⟩
      have hui : (eqv i).1 = u := by simp [i]
      have hH_dir : v ∈ ((hback i).choose.1).direction := (Submodule.mem_iInf _).mp hv i
      let H := (hback i).choose
      rw [← hrep_eq H.1 H.2] at hH_dir
      have hzero : inner ℝ (rep H.1 H.2).normal v = 0 :=
        ((rep H.1 H.2).mem_direction_iff v).mp hH_dir
      rw [← hui, ← (hback i).choose_spec]
      exact hzero
    · exact inner_zero_left v
    · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
    · intro r x _ hx; rw [inner_smul_left, hx, mul_zero]
  rw [hIspan_top, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hv_orth
  exact hv_orth

/-- **Theorem `\label{medianOnIntersections}`** (`main.tex:145-184`, existential form):
For `1 ≤ d` and any point set `P` with `HyperplanesSpanning P`, there exists an HDD median `q` of
`P` that is the unique intersection point of `d` hyperplanes in `H_P`. -/
public theorem exists_hddMedian_on_intersection {d : ℕ} (hd : 1 ≤ d) {P : Finset (Point d)}
    (hspan : HyperplanesSpanning P) :
    ∃ (q : Point d) (f : Fin d → AffineSubspace ℝ (Point d)),
      IsHddMedian P q ∧ (∀ i, f i ∈ hyperplanesOf P) ∧
        (⋂ i : Fin d, (f i : Set (Point d))) = {q} := by
  classical
  let rep : ∀ H : AffineSubspace ℝ (Point d), H ∈ hyperplanesOf P → HyperplaneRep d :=
    fun H hH => (exists_hyperplaneRep_of_mem_hyperplanesOf hd hH).choose
  have hrep_eq : ∀ (H : AffineSubspace ℝ (Point d)) (hH : H ∈ hyperplanesOf P),
      (rep H hH).toAffineSubspace = H :=
    fun H hH => (exists_hyperplaneRep_of_mem_hyperplanesOf hd hH).choose_spec
  let activeDir : Point d → Submodule ℝ (Point d) := fun q =>
    ⨅ H ∈ (hyperplanesOf P).filter (fun H => q ∈ H), H.direction
  have hstep : ∀ k : ℕ, ∀ q : Point d, IsHddMedian P q →
      Module.finrank ℝ (activeDir q) ≤ k →
      ∃ q' : Point d, IsHddMedian P q' ∧ activeDir q' = ⊥ := by
    intro k
    induction k with
    | zero =>
      intro q hmed hdim
      exact ⟨q, hmed, Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hdim)⟩
    | succ k ih =>
      intro q hmed hdim
      by_cases hbot : activeDir q = ⊥
      · exact ⟨q, hmed, hbot⟩
      · obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        have hnot_all : ¬ v ∈ ⨅ H ∈ hyperplanesOf P, H.direction := by
          rw [hyperplanesSpanning_iff.mp hspan, Submodule.mem_bot]
          exact hv_ne
        simp only [Submodule.mem_iInf, not_forall] at hnot_all
        obtain ⟨H₀, hH₀, hvH₀⟩ := hnot_all
        have hactive_inner : ∀ (H : AffineSubspace ℝ (Point d)) (hH : H ∈ hyperplanesOf P),
            q ∈ H → inner ℝ (rep H hH).normal v = 0 := by
          intro H hH hqH
          have hvH : v ∈ H.direction :=
            (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hv_mem H)
              (Finset.mem_filter.mpr ⟨hH, hqH⟩)
          rw [← hrep_eq H hH] at hvH
          exact ((rep H hH).mem_direction_iff v).mp hvH
        have hH₀_inner_ne : inner ℝ (rep H₀ hH₀).normal v ≠ 0 := by
          intro h0
          apply hvH₀
          rw [← hrep_eq H₀ hH₀]
          exact ((rep H₀ hH₀).mem_direction_iff v).mpr h0
        have hq_not_H₀ : q ∉ H₀ := fun hq => hH₀_inner_ne (hactive_inner H₀ hH₀ hq)
        let s₀ : ℝ := (rep H₀ hH₀).signedDist q
        have hs₀_ne : s₀ ≠ 0 := by
          intro h0
          apply hq_not_H₀
          rw [← hrep_eq H₀ hH₀]
          exact ((rep H₀ hH₀).signedDist_eq_zero_iff q).mp h0
        let w : Point d := if 0 < -s₀ / inner ℝ (rep H₀ hH₀).normal v then v else -v
        have hw_mem : w ∈ activeDir q := by
          by_cases hpos : 0 < -s₀ / inner ℝ (rep H₀ hH₀).normal v
          · simp only [w, hpos, ↓reduceIte]; exact hv_mem
          · simp only [w, hpos, ↓reduceIte]; exact Submodule.neg_mem _ hv_mem
        have hw_active : ∀ (H : AffineSubspace ℝ (Point d)) (hH : H ∈ hyperplanesOf P),
            q ∈ H → inner ℝ (rep H hH).normal w = 0 := by
          intro H hH hqH
          by_cases hpos : 0 < -s₀ / inner ℝ (rep H₀ hH₀).normal v
          · simp only [w, hpos, ↓reduceIte]; exact hactive_inner H hH hqH
          · simp only [w, hpos, ↓reduceIte, inner_neg_right, hactive_inner H hH hqH, neg_zero]
        have hhit_H₀_pos : 0 < -s₀ / inner ℝ (rep H₀ hH₀).normal w := by
          by_cases hpos : 0 < -s₀ / inner ℝ (rep H₀ hH₀).normal v
          · simp only [w, hpos, ↓reduceIte]
          · simp only [w, hpos, ↓reduceIte, inner_neg_right, div_neg]
            have hne0 : -s₀ / inner ℝ (rep H₀ hH₀).normal v ≠ 0 :=
              div_ne_zero (neg_ne_zero.mpr hs₀_ne) hH₀_inner_ne
            have hlt : -s₀ / inner ℝ (rep H₀ hH₀).normal v < 0 :=
              lt_of_le_of_ne (not_lt.mp hpos) hne0
            linarith
        let hitTime : {H // H ∈ hyperplanesOf P} → ℝ := fun H =>
          -((rep H.1 H.2).signedDist q) / inner ℝ (rep H.1 H.2).normal w
        let posHits := (hyperplanesOf P).attach.filter fun H => 0 < hitTime H
        have hposHits_ne : posHits.Nonempty :=
          ⟨⟨H₀, hH₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hhit_H₀_pos⟩⟩
        let tStar : ℝ := (posHits.image hitTime).min' (hposHits_ne.image _)
        have htStar_pos : 0 < tStar := by
          obtain ⟨H, hHpos, hHeq⟩ :=
            Finset.mem_image.mp (Finset.min'_mem (posHits.image hitTime) (hposHits_ne.image _))
          have hHeq' : hitTime H = tStar := hHeq
          rw [← hHeq']
          exact (Finset.mem_filter.mp hHpos).2
        obtain ⟨HStar, hHStar_pos, hHStar_eq⟩ :=
          Finset.mem_image.mp (Finset.min'_mem (posHits.image hitTime) (hposHits_ne.image _))
        have hHStar_eq' : hitTime HStar = tStar := hHStar_eq
        have hsd_line : ∀ (H : {x // x ∈ hyperplanesOf P}) (t : ℝ),
            (rep H.1 H.2).signedDist (q + t • w) =
              (rep H.1 H.2).signedDist q + t * inner ℝ (rep H.1 H.2).normal w := by
          intro H t
          simp only [HyperplaneRep.signedDist_eq, inner_add_right, inner_smul_right]
          ring
        have hno_flip : ∀ (H : {x // x ∈ hyperplanesOf P}) (t : ℝ),
            0 ≤ t → t ≤ tStar → q ∉ H.1 →
            (rep H.1 H.2).signedDist q * (rep H.1 H.2).signedDist (q + t • w) ≥ 0 := by
          intro H t ht0 ht1 hqnot
          have hsne : (rep H.1 H.2).signedDist q ≠ 0 := by
            intro h0
            apply hqnot
            rw [← hrep_eq H.1 H.2]
            exact ((rep H.1 H.2).signedDist_eq_zero_iff q).mp h0
          rw [hsd_line]
          set s := (rep H.1 H.2).signedDist q
          set a := inner ℝ (rep H.1 H.2).normal w
          by_cases ha : a = 0
          · rw [ha, mul_zero, add_zero]
            exact mul_self_nonneg s
          · by_cases hpos : 0 < -s / a
            · have hH_in : H ∈ posHits := Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hpos⟩
              have ht_le : t ≤ -s / a := le_trans ht1
                (Finset.min'_le (posHits.image hitTime) (hitTime H)
                  (Finset.mem_image_of_mem _ hH_in))
              have hprod : s * (s + t * a) = s ^ 2 * (1 - t / (-s / a)) := by
                field_simp [hsne, ha]
                ring
              rw [hprod]
              have hdiv : t / (-s / a) ≤ 1 := (div_le_one hpos).mpr ht_le
              exact mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hdiv)
            · have hneg : -s / a ≤ 0 := not_lt.mp hpos
              rw [neg_div] at hneg
              have hsa : 0 ≤ s * a := by
                have : 0 ≤ s / a := by linarith
                have heq : s * a = (s / a) * a ^ 2 := by field_simp [ha]
                rw [heq]
                exact mul_nonneg this (sq_nonneg a)
              have : s * (s + t * a) = s ^ 2 + t * (s * a) := by ring
              rw [this]
              nlinarith [sq_nonneg s]
        let negHits := (hyperplanesOf P).attach.filter fun H => hitTime H < 0
        let ε : ℝ := if h : negHits.Nonempty then
            min tStar ((-(negHits.image hitTime).max' (h.image _)) / 2)
          else tStar
        have hε_pos : 0 < ε := by
          by_cases h : negHits.Nonempty
          · simp only [ε, h, ↓reduceDIte, lt_min_iff]
            refine ⟨htStar_pos, ?_⟩
            obtain ⟨H, hHneg, hHeq⟩ :=
              Finset.mem_image.mp (Finset.max'_mem (negHits.image hitTime) (h.image _))
            have hlt : hitTime H < 0 := (Finset.mem_filter.mp hHneg).2
            have hmax_lt : (negHits.image hitTime).max' (h.image _) < 0 := by rwa [← hHeq]
            linarith
          · simp only [ε, h, ↓reduceDIte]
            exact htStar_pos
        have hno_flip_neg : ∀ (H : {x // x ∈ hyperplanesOf P}), q ∉ H.1 →
            (rep H.1 H.2).signedDist q * (rep H.1 H.2).signedDist (q + (-ε) • w) ≥ 0 := by
          intro H hqnot
          have hsne : (rep H.1 H.2).signedDist q ≠ 0 := by
            intro h0
            apply hqnot
            rw [← hrep_eq H.1 H.2]
            exact ((rep H.1 H.2).signedDist_eq_zero_iff q).mp h0
          rw [hsd_line]
          set s := (rep H.1 H.2).signedDist q
          set a := inner ℝ (rep H.1 H.2).normal w
          by_cases ha : a = 0
          · rw [ha, mul_zero, add_zero]
            exact mul_self_nonneg s
          · by_cases hneg : -s / a < 0
            · have hH_in : H ∈ negHits := Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hneg⟩
              have hne : negHits.Nonempty := ⟨H, hH_in⟩
              have hle_max : -s / a ≤ (negHits.image hitTime).max' (hne.image _) :=
                Finset.le_max' (negHits.image hitTime) (hitTime H) (Finset.mem_image_of_mem _ hH_in)
              have hε_le : ε ≤ (-(negHits.image hitTime).max' (hne.image _)) / 2 := by
                simp only [ε, hne, ↓reduceDIte]
                exact min_le_right _ _
              have hneg_lt : -s / a ≤ -ε := by linarith
              have hprod : s * (s + -ε * a) = s ^ 2 * (1 - (-ε) / (-s / a)) := by
                field_simp [hsne, ha]
                ring
              rw [hprod]
              have hdiv : (-ε) / (-s / a) ≤ 1 := by
                rw [div_le_one_of_neg hneg]
                exact hneg_lt
              exact mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hdiv)
            · have hnonneg : 0 ≤ -s / a := not_lt.mp hneg
              rw [neg_div] at hnonneg
              have hsa : s * a ≤ 0 := by
                have : s / a ≤ 0 := by linarith
                have heq : s * a = (s / a) * a ^ 2 := by field_simp [ha]
                rw [heq]
                exact mul_nonpos_of_nonpos_of_nonneg this (sq_nonneg a)
              have : s * (s + -ε * a) = s ^ 2 + ε * (-(s * a)) := by ring
              rw [this]
              nlinarith [sq_nonneg s]
        let signOf : {x // x ∈ hyperplanesOf P} → ℝ := fun H =>
          if 0 < (rep H.1 H.2).signedDist q then 1
          else if (rep H.1 H.2).signedDist q < 0 then -1 else 0
        have hterm_affine : ∀ (H : {x // x ∈ hyperplanesOf P}) (t : ℝ),
            (q ∈ H.1 ∨ (rep H.1 H.2).signedDist q * (rep H.1 H.2).signedDist (q + t • w) ≥ 0) →
            Metric.infDist (q + t • w) (H.1 : Set (Point d)) =
              signOf H * ((rep H.1 H.2).signedDist q + t * inner ℝ (rep H.1 H.2).normal w) := by
          intro H t hcond
          conv_lhs => rw [← hrep_eq H.1 H.2]
          rw [(rep H.1 H.2).infDist_eq_abs_signedDist, hsd_line]
          rcases hcond with hqH | hprod
          · have hs0 : (rep H.1 H.2).signedDist q = 0 := by
              rw [← hrep_eq H.1 H.2] at hqH
              exact ((rep H.1 H.2).signedDist_eq_zero_iff q).mpr hqH
            have ha0 : inner ℝ (rep H.1 H.2).normal w = 0 := hw_active H.1 H.2 hqH
            rw [hs0, ha0]
            simp
          · rw [hsd_line] at hprod
            set s := (rep H.1 H.2).signedDist q
            set val := s + t * inner ℝ (rep H.1 H.2).normal w
            rcases lt_trichotomy 0 s with hspos | hs0 | hsneg
            · have hval : 0 ≤ val := nonneg_of_mul_nonneg_right hprod hspos
              change |val| = (if 0 < s then 1 else if s < 0 then -1 else 0) * val
              simp only [hspos, ↓reduceIte, one_mul]
              exact abs_of_nonneg hval
            · have hqH : q ∈ H.1 := by
                rw [← hrep_eq H.1 H.2]
                exact ((rep H.1 H.2).signedDist_eq_zero_iff q).mp hs0.symm
              have ha0 : inner ℝ (rep H.1 H.2).normal w = 0 := hw_active H.1 H.2 hqH
              simp only [val, ← hs0, ha0, mul_zero, add_zero, abs_zero, mul_zero]
            · have hval : val ≤ 0 := nonpos_of_mul_nonneg_right hprod hsneg
              have hnotpos : ¬ (0 < s) := not_lt.mpr hsneg.le
              change |val| = (if 0 < s then 1 else if s < 0 then -1 else 0) * val
              simp only [hnotpos, hsneg, ↓reduceIte, neg_one_mul]
              exact abs_of_nonpos hval
        let slope : ℝ :=
          ∑ H ∈ (hyperplanesOf P).attach, signOf H * inner ℝ (rep H.1 H.2).normal w
        have hhdd_line : ∀ t : ℝ,
            (∀ H : {x // x ∈ hyperplanesOf P}, q ∉ H.1 →
              (rep H.1 H.2).signedDist q * (rep H.1 H.2).signedDist (q + t • w) ≥ 0) →
            hdd P (q + t • w) = hdd P q + t * slope := by
          intro t ht
          have h0 : hdd P q = ∑ H ∈ (hyperplanesOf P).attach,
              signOf H * (rep H.1 H.2).signedDist q := by
            rw [hdd_eq_sum, ← Finset.sum_attach (hyperplanesOf P)]
            refine Finset.sum_congr rfl fun H _ => ?_
            have := hterm_affine H 0 (by
              by_cases hqH : q ∈ H.1
              · exact Or.inl hqH
              · right; rw [zero_smul, add_zero]; exact mul_self_nonneg _)
            simpa only [zero_smul, add_zero, zero_mul] using this
          rw [hdd_eq_sum, ← Finset.sum_attach (hyperplanesOf P), h0]
          have h1 : ∑ H ∈ (hyperplanesOf P).attach,
              Metric.infDist (q + t • w) (H.1 : Set (Point d)) =
              ∑ H ∈ (hyperplanesOf P).attach,
                (signOf H * (rep H.1 H.2).signedDist q +
                  t * (signOf H * inner ℝ (rep H.1 H.2).normal w)) := by
            refine Finset.sum_congr rfl fun H _ => ?_
            have hcond : q ∈ H.1 ∨
                (rep H.1 H.2).signedDist q * (rep H.1 H.2).signedDist (q + t • w) ≥ 0 := by
              by_cases hqH : q ∈ H.1
              · exact Or.inl hqH
              · exact Or.inr (ht H hqH)
            rw [hterm_affine H t hcond]
            ring
          rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hpos_val : hdd P (q + tStar • w) = hdd P q + tStar * slope :=
          hhdd_line tStar fun H hqnot => hno_flip H tStar htStar_pos.le le_rfl hqnot
        have hneg_val : hdd P (q + (-ε) • w) = hdd P q + (-ε) * slope :=
          hhdd_line (-ε) fun H hqnot => hno_flip_neg H hqnot
        have hslope_ge : 0 ≤ slope := by
          have h1 := isHddMedian_iff.mp hmed (q + tStar • w)
          rw [hpos_val] at h1
          nlinarith
        have hslope_le : slope ≤ 0 := by
          have h1 := isHddMedian_iff.mp hmed (q + (-ε) • w)
          rw [hneg_val] at h1
          nlinarith
        have hslope_zero : slope = 0 := le_antisymm hslope_le hslope_ge
        let q' : Point d := q + tStar • w
        have hq'_med : IsHddMedian P q' := by
          rw [isHddMedian_iff]
          intro x
          have hEq : hdd P q' = hdd P q := by rw [hpos_val, hslope_zero, mul_zero, add_zero]
          rw [hEq]
          exact isHddMedian_iff.mp hmed x
        have hq'_preserves : ∀ H ∈ hyperplanesOf P, q ∈ H → q' ∈ H := by
          intro H hH hqH
          have hts : tStar • w ∈ H.direction :=
            Submodule.smul_mem _ tStar
              ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hw_mem H)
                (Finset.mem_filter.mpr ⟨hH, hqH⟩))
          have hadd : tStar • w + q ∈ H := AffineSubspace.vadd_mem_of_mem_direction hts hqH
          rwa [add_comm] at hadd
        have hq'_mem_HStar : q' ∈ HStar.1 := by
          rw [← hrep_eq HStar.1 HStar.2]
          have hne_inner : inner ℝ (rep HStar.1 HStar.2).normal w ≠ 0 := by
            intro h0
            have : hitTime HStar = 0 := by simp [hitTime, h0]
            have hpos := (Finset.mem_filter.mp hHStar_pos).2
            linarith
          have hs0 : (rep HStar.1 HStar.2).signedDist q' = 0 := by
            rw [hsd_line, ← hHStar_eq']
            simp only [hitTime]
            field_simp [hne_inner]
            ring
          exact ((rep HStar.1 HStar.2).signedDist_eq_zero_iff q').mp hs0
        have hq_not_HStar : q ∉ HStar.1 := by
          intro hqH
          have ha0 := hw_active HStar.1 HStar.2 hqH
          have : hitTime HStar = 0 := by simp [hitTime, ha0]
          have hpos := (Finset.mem_filter.mp hHStar_pos).2
          linarith
        have hsub_dir : activeDir q' ≤ activeDir q := by
          refine le_iInf₂ fun H hH => ?_
          rw [Finset.mem_filter] at hH
          exact iInf₂_le H (Finset.mem_filter.mpr ⟨hH.1, hq'_preserves H hH.1 hH.2⟩)
        have hstrict_dir : activeDir q' < activeDir q := by
          refine lt_of_le_of_ne hsub_dir ?_
          intro hEq
          have hw_in_q' : w ∈ activeDir q' := hEq ▸ hw_mem
          have hw_HStar : w ∈ HStar.1.direction :=
            (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hw_in_q' HStar.1)
              (Finset.mem_filter.mpr ⟨HStar.2, hq'_mem_HStar⟩)
          have hq_in_HStar : q ∈ HStar.1 := by
            have hneg_ts : (-tStar) • w ∈ HStar.1.direction :=
              Submodule.smul_mem _ (-tStar) hw_HStar
            have hmem := AffineSubspace.vadd_mem_of_mem_direction hneg_ts hq'_mem_HStar
            have hsimp : (-tStar) • w + (q + tStar • w) = q := by
              rw [neg_smul]
              abel
            change (-tStar) • w + (q + tStar • w) ∈ HStar.1 at hmem
            rwa [hsimp] at hmem
          exact hq_not_HStar hq_in_HStar
        have hfin_lt : Module.finrank ℝ (activeDir q') < Module.finrank ℝ (activeDir q) :=
          Submodule.finrank_lt_finrank_of_lt hstrict_dir
        exact ih q' hq'_med (by omega)
  obtain ⟨q₀, hq₀_med⟩ := exists_isHddMedian hd hspan
  obtain ⟨q, hq_med, hq_bot⟩ := hstep (Module.finrank ℝ (activeDir q₀)) q₀ hq₀_med le_rfl
  let S := (hyperplanesOf P).filter (fun H => q ∈ H)
  obtain ⟨f, hfS, hf_bot⟩ := exists_basis_subset_of_iInf_direction_eq_bot S
    (fun H hH => exists_hyperplaneRep_of_mem_hyperplanesOf hd (Finset.mem_filter.mp hH).1) hq_bot
  refine ⟨q, f, hq_med, fun i => (Finset.mem_filter.mp (hfS i)).1, ?_⟩
  ext x
  simp only [Set.mem_iInter, Set.mem_singleton_iff, SetLike.mem_coe]
  constructor
  · intro hx
    have hv : x - q ∈ ⨅ i : Fin d, (f i).direction := by
      rw [Submodule.mem_iInf]
      intro i
      have hqi : q ∈ f i := (Finset.mem_filter.mp (hfS i)).2
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction (hx i) hqi
    rw [hf_bot, Submodule.mem_bot, sub_eq_zero] at hv
    exact hv
  · rintro rfl i
    exact (Finset.mem_filter.mp (hfS i)).2

/-! ### Sharpness Counterexample and Non-Vacuity Witness -/

/-- General-position criterion in `ℝ^2`: a finite set `P ⊂ ℝ^2` is in general position if every
triple of pairwise distinct points in `P` has nonzero 2D cross product. -/
public theorem inGeneralPosition_2D_of_cross {P : Finset (Point 2)}
    (hcross : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c →
      (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0) :
    InGeneralPosition P := by
  classical
  rw [inGeneralPosition_iff]
  intro S hS hcard
  by_cases h1 : S.card ≤ 1
  · have : Subsingleton S := by
      rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_coe]; exact h1
    exact affineIndependent_of_subsingleton ℝ _
  · by_cases h2 : S.card = 2
    · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp h2
      have hpair : AffineIndepOn ℝ id ({a, b} : Set (Point 2)) := affineIndepOn_pair ℝ a b
      rw [← Finset.coe_singleton, ← Finset.coe_insert] at hpair
      exact hpair
    · have h3 : S.card = 3 := by omega
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h3
      have hind3 : AffineIndependent ℝ ![a, b, c] := by
        rw [affineIndependent_three_pt2_iff]
        exact hcross a (hS (by simp)) b (hS (by simp)) c (hS (by simp)) hab hac hbc
      let idx : ({a, b, c} : Finset (Point 2)) → Fin 3 := fun x =>
        if x.1 = a then 0 else if x.1 = b then 1 else 2
      have hcomp : (Subtype.val : ({a, b, c} : Finset (Point 2)) → Point 2) =
          ![a, b, c] ∘ idx := by
        funext x
        have hx := x.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx | hx
        · simp [idx, hx]
        · simp [idx, hx, hab.symm]
        · simp [idx, hx, hac.symm, hbc.symm]
      have hinj : Function.Injective idx := by
        intro x y hxy
        apply Subtype.ext
        have hx := congrFun hcomp x
        have hy := congrFun hcomp y
        dsimp only [Function.comp_apply] at hx hy
        rw [hx, hy, hxy]
      rw [hcomp]
      exact hind3.comp_embedding ⟨idx, hinj⟩

/-- Sharpness counterexample for Theorem `\label{medianOnIntersections}` (`main.tex:145-184`):
for the equilateral triangle `P = {(0, 0), (2, 0), (1, √3)} ⊂ ℝ^2` (in strict general position),
the centroid `(1, √3 / 3)` is an HDD median that does not lie on any line in `H_P`. -/
public theorem exists_hddMedian_not_on_intersection_2D :
    ∃ (P : Finset (Point 2)) (q : Point 2),
      InGeneralPosition P ∧ P.card = 3 ∧ IsHddMedian P q ∧ ∀ H ∈ hyperplanesOf P, q ∉ H := by
  classical
  let p₀ : Point 2 := pt2 0 0
  let p₁ : Point 2 := pt2 2 0
  let p₂ : Point 2 := pt2 1 (Real.sqrt 3)
  let P : Finset (Point 2) := {p₀, p₁, p₂}
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h01 : p₀ ≠ p₁ := by
    intro h; have := congrArg (fun v => v 0) h; norm_num [p₀, p₁, pt2] at this
  have h02 : p₀ ≠ p₂ := by
    intro h; have := congrArg (fun v => v 0) h; norm_num [p₀, p₂, pt2] at this
  have h12 : p₁ ≠ p₂ := by
    intro h; have := congrArg (fun v => v 0) h; norm_num [p₁, p₂, pt2] at this
  have hPcard : P.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · exact Finset.notMem_singleton.mpr h12
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h02⟩
  have hgp : InGeneralPosition P := by
    refine inGeneralPosition_2D_of_cross fun a ha b hb c hc hab hac hbc => ?_
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl
    all_goals first
      | exact (hab rfl).elim
      | exact (hac rfl).elim
      | exact (hbc rfl).elim
      | (simp only [p₀, p₁, p₂, pt2_zero, pt2_one]; linarith)
  let r₀₁ : HyperplaneRep 2 :=
    ⟨pt2 0 1, by rw [EuclideanSpace.norm_eq]; simp [pt2_zero, pt2_one, Fin.sum_univ_two], 0⟩
  let r₁₂ : HyperplaneRep 2 :=
    ⟨pt2 (-(Real.sqrt 3 / 2)) (-(1 / 2)), by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [pt2_zero, pt2_one, Real.norm_eq_abs, sq_abs]
      have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have : (-(Real.sqrt 3 / 2)) ^ 2 + (-(1 / 2 : ℝ)) ^ 2 = 1 := by nlinarith
      rw [this, Real.sqrt_one], -Real.sqrt 3⟩
  let r₀₂ : HyperplaneRep 2 :=
    ⟨pt2 (Real.sqrt 3 / 2) (-(1 / 2)), by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [pt2_zero, pt2_one, Real.norm_eq_abs, sq_abs]
      have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have : (Real.sqrt 3 / 2) ^ 2 + (-(1 / 2 : ℝ)) ^ 2 = 1 := by nlinarith
      rw [this, Real.sqrt_one], 0⟩
  have h01_eq : affineSpan ℝ ({p₀, p₁} : Set (Point 2)) = r₀₁.toAffineSubspace := by
    apply affineSpan_pair_eq_hyperplaneRep h01 r₀₁
    · rw [HyperplaneRep.mem_toAffineSubspace_iff, inner_pt2]; ring
    · rw [HyperplaneRep.mem_toAffineSubspace_iff, inner_pt2]; ring
  have h12_eq : affineSpan ℝ ({p₁, p₂} : Set (Point 2)) = r₁₂.toAffineSubspace := by
    apply affineSpan_pair_eq_hyperplaneRep h12 r₁₂
    · rw [HyperplaneRep.mem_toAffineSubspace_iff, inner_pt2]; ring
    · rw [HyperplaneRep.mem_toAffineSubspace_iff, inner_pt2]; ring
  have h02_eq : affineSpan ℝ ({p₀, p₂} : Set (Point 2)) = r₀₂.toAffineSubspace := by
    apply affineSpan_pair_eq_hyperplaneRep h02 r₀₂
    · rw [HyperplaneRep.mem_toAffineSubspace_iff, inner_pt2]; ring
    · rw [HyperplaneRep.mem_toAffineSubspace_iff, inner_pt2]; ring
  have hpow : P.powersetCard 2 = {{p₀, p₁}, {p₁, p₂}, {p₀, p₂}} := by
    ext S
    simp only [Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, hcard⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      have ha : a ∈ P := hsub (Finset.mem_insert_self a _)
      have hb : b ∈ P := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (Finset.pair_comm _ _)
      · exact (hab rfl).elim
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Finset.pair_comm _ _))
      · exact Or.inr (Or.inl (Finset.pair_comm _ _))
      · exact (hab rfl).elim
    · rintro (rfl | rfl | rfl)
      · exact ⟨by intro x hx; simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto,
          Finset.card_pair h01⟩
      · exact ⟨by intro x hx; simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto,
          Finset.card_pair h12⟩
      · exact ⟨by intro x hx; simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto,
          Finset.card_pair h02⟩
  have hhdd_formula : ∀ x : Point 2,
      hdd P x = |r₀₁.signedDist x| + |r₁₂.signedDist x| + |r₀₂.signedDist x| := by
    intro x
    rw [hdd_eq_sum_powersetCard_of_generalPosition hgp, hpow]
    have hne1 : ({p₀, p₁} : Finset (Point 2)) ≠ {p₁, p₂} := by
      intro h; have : p₀ ∈ ({p₁, p₂} : Finset (Point 2)) := h ▸ Finset.mem_insert_self p₀ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.elim h01 h02
    have hne2 : ({p₀, p₁} : Finset (Point 2)) ≠ {p₀, p₂} := by
      intro h; have : p₁ ∈ ({p₀, p₂} : Finset (Point 2)) :=
        h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₁)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.elim h01.symm h12
    have hne3 : ({p₁, p₂} : Finset (Point 2)) ≠ {p₀, p₂} := by
      intro h; have : p₁ ∈ ({p₀, p₂} : Finset (Point 2)) := h ▸ Finset.mem_insert_self p₁ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.elim h01.symm h12
    rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
      Finset.sum_singleton]
    simp only [Finset.coe_insert, Finset.coe_singleton, h01_eq, h12_eq, h02_eq,
      HyperplaneRep.infDist_eq_abs_signedDist]
    ring
  let q : Point 2 := pt2 1 (Real.sqrt 3 / 3)
  refine ⟨P, q, hgp, hPcard, ?_, ?_⟩
  · rw [isHddMedian_iff]
    intro x
    have hsum_signed : r₀₁.signedDist x + r₁₂.signedDist x + r₀₂.signedDist x = Real.sqrt 3 := by
      have hx : x = pt2 (x 0) (x 1) := by ext i; fin_cases i <;> rfl
      rw [hx]
      simp only [HyperplaneRep.signedDist_eq, r₀₁, r₁₂, r₀₂, inner_pt2]
      ring
    have hq_val : hdd P q = Real.sqrt 3 := by
      rw [hhdd_formula]
      have h1 : r₀₁.signedDist q = Real.sqrt 3 / 3 := by
        simp only [HyperplaneRep.signedDist_eq, r₀₁, q, inner_pt2]; ring
      have h2 : r₁₂.signedDist q = Real.sqrt 3 / 3 := by
        simp only [HyperplaneRep.signedDist_eq, r₁₂, q, inner_pt2]; ring
      have h3 : r₀₂.signedDist q = Real.sqrt 3 / 3 := by
        simp only [HyperplaneRep.signedDist_eq, r₀₂, q, inner_pt2]; ring
      rw [h1, h2, h3, abs_of_pos (by linarith)]
      ring
    rw [hq_val, hhdd_formula, ← hsum_signed]
    have h1 := le_abs_self (r₀₁.signedDist x)
    have h2 := le_abs_self (r₁₂.signedDist x)
    have h3 := le_abs_self (r₀₂.signedDist x)
    linarith
  · intro H hH hqH
    rw [mem_hyperplanesOf_iff] at hH
    obtain ⟨S, hSsub, hScard, _, rfl⟩ := hH
    have hSmem : S ∈ P.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨hSsub, hScard⟩
    rw [hpow] at hSmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hSmem
    rcases hSmem with rfl | rfl | rfl
    · simp only [Finset.coe_insert, Finset.coe_singleton, h01_eq,
        HyperplaneRep.mem_toAffineSubspace_iff, r₀₁, q, inner_pt2] at hqH
      linarith
    · simp only [Finset.coe_insert, Finset.coe_singleton, h12_eq,
        HyperplaneRep.mem_toAffineSubspace_iff, r₁₂, q, inner_pt2] at hqH
      linarith
    · simp only [Finset.coe_insert, Finset.coe_singleton, h02_eq,
        HyperplaneRep.mem_toAffineSubspace_iff, r₀₂, q, inner_pt2] at hqH
      linarith

/-- Unconditional non-degenerate joint non-vacuity witness for `InGeneralPosition`,
`HyperplanesSpanning`, central symmetry, and `IsHddMedian` on a 4-point square in `ℝ^2`
(`{(0, 0), (2, 0), (0, 2), (2, 2)}`, with center `(1, 1)`). -/
public theorem standing_hypotheses_nonvacuity_2D :
    ∃ (P : Finset (Point 2)) (c : Point 2),
      InGeneralPosition P ∧ P.card = 4 ∧ (hyperplanesOf P).card = 6 ∧
        HyperplanesSpanning P ∧ (∀ p ∈ P, (2 : ℝ) • c - p ∈ P) ∧ IsHddMedian P c := by
  classical
  let p₀ := pt2 0 0
  let p₁ := pt2 2 0
  let p₂ := pt2 0 2
  let p₃ := pt2 2 2
  let P : Finset (Point 2) := {p₀, p₁, p₂, p₃}
  have hne01 : p₀ ≠ p₁ := by
    intro h; have := congrArg (fun v => v 0) h; norm_num [p₀, p₁, pt2] at this
  have hne02 : p₀ ≠ p₂ := by
    intro h; have := congrArg (fun v => v 1) h; norm_num [p₀, p₂, pt2] at this
  have hne03 : p₀ ≠ p₃ := by
    intro h; have := congrArg (fun v => v 0) h; norm_num [p₀, p₃, pt2] at this
  have hne12 : p₁ ≠ p₂ := by
    intro h; have := congrArg (fun v => v 0) h; norm_num [p₁, p₂, pt2] at this
  have hne13 : p₁ ≠ p₃ := by
    intro h; have := congrArg (fun v => v 1) h; norm_num [p₁, p₃, pt2] at this
  have hne23 : p₂ ≠ p₃ := by
    intro h; have := congrArg (fun v => v 0) h; norm_num [p₂, p₃, pt2] at this
  have hPcard : P.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · exact Finset.notMem_singleton.mpr hne23
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne12, hne13⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne01, hne02, hne03⟩
  have hgp : InGeneralPosition P := by
    refine inGeneralPosition_2D_of_cross fun a ha b hb c hc hab hac hbc => ?_
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl
    all_goals first
      | exact (hab rfl).elim
      | exact (hac rfl).elim
      | exact (hbc rfl).elim
      | (simp only [p₀, p₁, p₂, p₃, pt2_zero, pt2_one]; norm_num)
  have hHcard : (hyperplanesOf P).card = 6 := by
    rw [hyperplanesOf_card_of_generalPosition hgp, hPcard]
    rfl
  have hspan : HyperplanesSpanning P :=
    hyperplanesSpanning_of_affineSpan_eq_top (by omega)
      (affineSpan_eq_top_of_generalPosition hgp (by omega))
  let c := pt2 1 1
  have hsym : ∀ p ∈ P, (2 : ℝ) • c - p ∈ P := by
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    rcases hp with rfl | rfl | rfl | rfl
    · right; right; right
      ext i; fin_cases i <;>
        (simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, c, p₀, p₃, pt2]; norm_num)
    · right; right; left
      ext i; fin_cases i <;>
        (simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, c, p₁, p₂, pt2]; norm_num)
    · right; left
      ext i; fin_cases i <;>
        (simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, c, p₁, p₂, pt2]; norm_num)
    · left
      ext i; fin_cases i <;>
        (simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, c, p₀, p₃, pt2]; norm_num)
  exact ⟨P, c, hgp, hPcard, hHcard, hspan, hsym, isHddMedian_of_centralSymmetry hsym⟩

end Papers.arxiv_2411_06114
