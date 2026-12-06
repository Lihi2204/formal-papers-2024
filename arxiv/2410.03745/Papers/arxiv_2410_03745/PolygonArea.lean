module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David A. Cox, "Notes on Three Formulas of
   Abel", arXiv:2410.03745, https://arxiv.org/abs/2410.03745. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Pick
public import Papers.arxiv_2410_03745.NewtonPolygon

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Convex.Sequence.Rationality

/-!
# First-Quadrant Edges, Area, and Boundary Lattice Points of the Curve Newton Polygon

Formalization of the first-quadrant edge invariants $(n_i, m_i, \mu_i)$, the horizontal-slice area
formula (Lemma 5.5), the root-wise area identity, and the boundary lattice-point
count (equation (5.11)) in Section 5.2 of David A. Cox, *Notes on Three Formulas
of Abel* (`arXiv:2410.03745v1`), verified under standard Lean axioms.

## Main declarations

- `curveSlopeSet`, `edgeCount`, `edgeSlope`, `edgeMu`, `edgeM`, `edgeN`: distinct rational slopes
  $m_i / \mu_i$ in strictly decreasing order, reduced positive denominators $\mu_i$, numerators
  $m_i$, and lattice edge multiplicities $n_i$.
- `edgeSlope_strictAnti`, `edgeMu_pos`, `edgeM_coprime_edgeMu`, `edgeSlope_eq_div`,
  `edgeN_mul_edgeMu`, `sum_edgeN_mul_edgeMu`, `sum_edgeN_mul_edgeM`: divisibility of slope
  multiplicity by $\mu_i$, height sum $\sum_i n_i \mu_i = n$, and width sum
  $\sum_i n_i m_i = \deg_x p_0(x)$.
- `area_newtonPolygon`, `two_mul_area_newtonPolygon_eq_sum_slopes`: trapezoidal slice formula and
  slope-sum formula for $\mathrm{Area}(P(\chi))$.
- `boundary_latticePoints_newtonPolygon`: boundary lattice-point count
  $\sum_i n_i \mu_i + \sum_i n_i (m_i + 1)$ for two-dimensional $P(\chi)$.

## Source correspondence

- First-quadrant edge invariants and Remark 5.7 (`main.tex:1440-1445, 1529-1535`): `edgeCount`,
  `edgeSlope`, `edgeMu`, `edgeM`, `edgeN`, `edgeN_mul_edgeMu`, `sum_edgeN_mul_edgeMu`,
  `sum_edgeN_mul_edgeM`.
- Lemma 5.5 (`\label{AreaP}`, `main.tex:1477-1497`): `area_newtonPolygon`,
  `two_mul_area_newtonPolygon_eq_sum_slopes`.
- Equation (5.11) (`\label{boundary}`, `main.tex:1499-1507`):
  `boundary_latticePoints_newtonPolygon`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2410_03745

open Polynomial MvPolynomial MeasureTheory Set TauCeti
open scoped Polynomial.Bivariate LaurentSeries EuclideanGeometry

/-! ### Section 1: First-Quadrant Edge Invariants $(n_i, m_i, \mu_i)$ -/

section EdgeInvariants

variable {K : Type*} [Field K]

/-- The finite set of distinct rational slopes occurring among `curveSlopes χ`. -/
def curveSlopeSet (χ : MvPolynomial (Fin 2) K) : Finset ℚ :=
  Finset.univ.image (curveSlopes χ)

theorem curveSlopeSet_def (χ : MvPolynomial (Fin 2) K) :
    curveSlopeSet χ = Finset.univ.image (curveSlopes χ) := (rfl)

/-- Number $\varepsilon$ of first-quadrant edges of $P(\chi)$. -/
def edgeCount (χ : MvPolynomial (Fin 2) K) : ℕ :=
  (curveSlopeSet χ).card

theorem edgeCount_def (χ : MvPolynomial (Fin 2) K) :
    edgeCount χ = (curveSlopeSet χ).card := (rfl)

/-- The $i$-th distinct rational slope $m_i / \mu_i$ in strictly decreasing order. -/
def edgeSlope (χ : MvPolynomial (Fin 2) K) (i : Fin (edgeCount χ)) : ℚ :=
  ((curveSlopeSet χ).orderIsoOfFin (edgeCount_def χ).symm i.rev).val

theorem edgeSlope_def (χ : MvPolynomial (Fin 2) K) (i : Fin (edgeCount χ)) :
    edgeSlope χ i = ((curveSlopeSet χ).orderIsoOfFin (edgeCount_def χ).symm i.rev).val := (rfl)

/-- Reduced denominator $\mu_i > 0$ of the $i$-th edge outer normal $(1, m_i / \mu_i)$. -/
def edgeMu (χ : MvPolynomial (Fin 2) K) (i : Fin (edgeCount χ)) : ℕ :=
  (edgeSlope χ i).den

theorem edgeMu_def (χ : MvPolynomial (Fin 2) K) (i : Fin (edgeCount χ)) :
    edgeMu χ i = (edgeSlope χ i).den := (rfl)

/-- Reduced numerator $m_i \in \mathbb{Z}$ of the $i$-th edge outer normal $(1, m_i / \mu_i)$. -/
def edgeM (χ : MvPolynomial (Fin 2) K) (i : Fin (edgeCount χ)) : ℤ :=
  (edgeSlope χ i).num

theorem edgeM_def (χ : MvPolynomial (Fin 2) K) (i : Fin (edgeCount χ)) :
    edgeM χ i = (edgeSlope χ i).num := (rfl)

/-- Lattice edge multiplicity $n_i = \#\{\ell \mid h_\ell = m_i / \mu_i\} / \mu_i$. -/
def edgeN (χ : MvPolynomial (Fin 2) K) (i : Fin (edgeCount χ)) : ℕ :=
  (Finset.univ.filter fun ℓ : Fin (bivarPoly χ).natDegree ↦ curveSlopes χ ℓ = edgeSlope χ i).card /
    edgeMu χ i

theorem edgeN_def (χ : MvPolynomial (Fin 2) K) (i : Fin (edgeCount χ)) :
    edgeN χ i =
      (Finset.univ.filter fun ℓ : Fin (bivarPoly χ).natDegree ↦
        curveSlopes χ ℓ = edgeSlope χ i).card / edgeMu χ i := (rfl)

/-- The distinct edge slopes `edgeSlope χ` are strictly decreasing. -/
theorem edgeSlope_strictAnti (χ : MvPolynomial (Fin 2) K) : StrictAnti (edgeSlope χ) :=
  fun _ _ hij ↦
    ((curveSlopeSet χ).orderIsoOfFin (edgeCount_def χ).symm).strictMono (Fin.rev_lt_rev.mpr hij)

/-- Every edge denominator $\mu_i$ is strictly positive. -/
theorem edgeMu_pos (χ : MvPolynomial (Fin 2) K) (i : Fin (edgeCount χ)) : 0 < edgeMu χ i :=
  (edgeSlope χ i).pos

/-- For every edge $i$, $|m_i|$ and $\mu_i$ are coprime. -/
theorem edgeM_coprime_edgeMu (χ : MvPolynomial (Fin 2) K) (i : Fin (edgeCount χ)) :
    Nat.Coprime (edgeM χ i).natAbs (edgeMu χ i) := (edgeSlope χ i).reduced

/-- Each `edgeSlope χ i` equals $m_i / \mu_i$ in lowest terms. -/
theorem edgeSlope_eq_div (χ : MvPolynomial (Fin 2) K) (i : Fin (edgeCount χ)) :
    edgeSlope χ i = (edgeM χ i : ℚ) / (edgeMu χ i : ℚ) := ((edgeSlope χ i).num_div_den).symm

/-- For every edge $i$, $\mu_i$ divides the multiplicity of $m_i / \mu_i$ among `curveSlopes χ`,
so $\#\{\ell \mid h_\ell = m_i / \mu_i\} = n_i \mu_i$ with $n_i \ge 1$. -/
theorem edgeN_mul_edgeMu {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) (i : Fin (edgeCount χ)) :
    edgeN χ i * edgeMu χ i =
      (Finset.univ.filter fun ℓ : Fin (bivarPoly χ).natDegree ↦
        curveSlopes χ ℓ = edgeSlope χ i).card ∧
      1 ≤ edgeN χ i := by
  set f := laurentEvalPoly χ; set v := LaurentSeries.realAddVal K; set σ : ℚ := edgeSlope χ i
  obtain ⟨hm, _, _⟩ := laurentEvalPoly_monic_props hmon h0
  obtain ⟨l, u, hf⟩ :=
    Polynomial.exists_isFiniteFace_newtonPolygon (hm.newtonPolygon_ne_top v) (σ : ℝ)
  have hcount : (f.newtonSlopes v).count (σ : ℝ) =
      (Finset.univ.filter fun ℓ : Fin (bivarPoly χ).natDegree ↦ curveSlopes χ ℓ = σ).card := by
    rw [newtonSlopes_laurentEvalPoly hmon h0]
    have hmap : (List.ofFn (fun ℓ : Fin (bivarPoly χ).natDegree ↦ (curveSlopes χ ℓ : ℝ)) :
        Multiset ℝ) = (Finset.univ : Finset (Fin (bivarPoly χ).natDegree)).val.map
          (fun ℓ ↦ (curveSlopes χ ℓ : ℝ)) := by rw [Fin.univ_val_map]
    rw [hmap, Multiset.count_map]
    simp [Finset.card, Finset.filter_val, eq_comm, Rat.cast_inj]
  have hwidth : u - l = (Finset.univ.filter fun ℓ : Fin (bivarPoly χ).natDegree ↦
      curveSlopes χ ℓ = σ).card := by
    rw [← hcount, Polynomial.count_newtonSlopes_of_isFiniteFace hf]
  obtain ⟨ℓ₀, _, hℓ₀⟩ :=
    Finset.mem_image.mp (((curveSlopeSet χ).orderIsoOfFin (edgeCount_def χ).symm i.rev).2)
  have hcard_pos : 0 < (Finset.univ.filter fun ℓ : Fin (bivarPoly χ).natDegree ↦
      curveSlopes χ ℓ = σ).card :=
    Finset.card_pos.mpr ⟨ℓ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ₀⟩⟩
  have hint : ∀ m, v (f.coeff m) ≠ ⊤ → ∃ z : ℤ, v (f.coeff m) = ((z : ℝ) : WithTop ℝ) :=
    fun m h ↦ by
      have hcm : (bivarPoly χ).coeff m ≠ 0 := fun hz ↦ h (by simp [f, laurentEvalPoly_def, hz])
      exact ⟨-((bivarPoly χ).coeff m).natDegree, by
        change LaurentSeries.realAddVal K (f.coeff m) = _
        rw [show f.coeff m = Polynomial.aeval (laurentX K) ((bivarPoly χ).coeff m) by
          simp [f, laurentEvalPoly_def], realAddVal_aeval_laurentX hcm]; simp⟩
  obtain ⟨q, hq, hdvd⟩ :=
    (f.isLowerConvexEnvelope_newtonPolygon v).exists_rat_eq_and_den_dvd_of_isFiniteFace hint hf
      (by omega)
  have hqσ : q = σ := Rat.cast_injective hq; subst hqσ; rw [hwidth] at hdvd
  have hmul : edgeN χ i * edgeMu χ i =
      (Finset.univ.filter fun ℓ : Fin (bivarPoly χ).natDegree ↦ curveSlopes χ ℓ = σ).card :=
    Nat.div_mul_cancel hdvd
  exact ⟨hmul, Nat.pos_of_ne_zero fun h0n ↦ by rw [h0n, zero_mul] at hmul; omega⟩

private lemma sum_curveSlopeSet_eq_sum_edges {M : Type*} [AddCommMonoid M]
    (χ : MvPolynomial (Fin 2) K) (g : ℚ → M) :
    ∑ q ∈ curveSlopeSet χ, g q = ∑ i : Fin (edgeCount χ), g (edgeSlope χ i) :=
  (Finset.sum_bij (fun i _ ↦ edgeSlope χ i)
    (fun i _ ↦ ((curveSlopeSet χ).orderIsoOfFin (edgeCount_def χ).symm i.rev).2)
    (fun _ _ _ _ h ↦ (edgeSlope_strictAnti χ).injective h)
    (fun q hq ↦ ⟨(((curveSlopeSet χ).orderIsoOfFin (edgeCount_def χ).symm).symm ⟨q, hq⟩).rev,
      Finset.mem_univ _, by rw [edgeSlope_def, Fin.rev_rev, OrderIso.apply_symm_apply]⟩)
    (fun _ _ ↦ rfl)).symm

/-- Sum of vertical edge heights $\sum_{i=1}^\varepsilon n_i \mu_i = n$. -/
theorem sum_edgeN_mul_edgeMu {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) :
    ∑ i : Fin (edgeCount χ), edgeN χ i * edgeMu χ i = (bivarPoly χ).natDegree := by
  have h := Finset.card_eq_sum_card_fiberwise (f := curveSlopes χ)
    (s := (Finset.univ : Finset (Fin (bivarPoly χ).natDegree))) (t := curveSlopeSet χ)
    (fun _ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
  rw [Finset.card_univ, Fintype.card_fin, sum_curveSlopeSet_eq_sum_edges] at h
  exact (Finset.sum_congr rfl fun i _ ↦ (edgeN_mul_edgeMu hmon h0 i).1).trans h.symm

/-- Sum of horizontal edge increments $\sum_{i=1}^\varepsilon n_i m_i = \deg_x p_0(x)$. -/
theorem sum_edgeN_mul_edgeM {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) :
    ∑ i : Fin (edgeCount χ), (edgeN χ i : ℤ) * edgeM χ i =
      (((bivarPoly χ).coeff 0).natDegree : ℤ) := by
  have hrat : (∑ i : Fin (edgeCount χ), ((edgeN χ i : ℤ) * edgeM χ i : ℚ)) =
      ∑ ℓ : Fin (bivarPoly χ).natDegree, curveSlopes χ ℓ := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := curveSlopeSet χ)
      (g := curveSlopes χ) (fun _ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (f := curveSlopes χ)
    rw [← hfib, sum_curveSlopeSet_eq_sum_edges]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl (fun _ hℓ ↦ (Finset.mem_filter.mp hℓ).2), Finset.sum_const,
      ← (edgeN_mul_edgeMu hmon h0 i).1, nsmul_eq_mul, edgeSlope_eq_div]
    have hμ : (edgeMu χ i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (edgeMu_pos χ i).ne'
    push_cast; field_simp [hμ]
  have hsum := sum_curveSlopes_eq_natDegree hmon h0; rw [← hrat] at hsum; exact_mod_cast hsum

/-! ### Section 2: Lattice Polygon Construction, Area Formula, and Boundary Count -/

private def edgeStartIdx (χ : MvPolynomial (Fin 2) K) (r : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (edgeCount χ) ↦ j.val < r), edgeN χ j * edgeMu χ j

private def edgeRightVertexZ (χ : MvPolynomial (Fin 2) K) (r : ℕ) : Fin 2 → ℤ :=
  ![∑ j ∈ Finset.univ.filter (fun j : Fin (edgeCount χ) ↦ j.val < r),
      (edgeN χ j : ℤ) * edgeM χ j,
    ((bivarPoly χ).natDegree : ℤ) - (edgeStartIdx χ r : ℤ)]

private lemma edgeFilter_eq_biUnion {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) (r : ℕ) :
    Finset.univ.filter (fun ℓ : Fin (bivarPoly χ).natDegree ↦ ℓ.val < edgeStartIdx χ r) =
      (Finset.univ.filter (fun j : Fin (edgeCount χ) ↦ j.val < r)).biUnion
        (fun j ↦ Finset.univ.filter fun ℓ : Fin (bivarPoly χ).natDegree ↦
          curveSlopes χ ℓ = edgeSlope χ j) := by
  have hant := antitone_curveSlopes hmon h0; have hanti := edgeSlope_strictAnti χ
  set A := Finset.univ.filter (fun ℓ : Fin (bivarPoly χ).natDegree ↦ ℓ.val < edgeStartIdx χ r)
  set B := (Finset.univ.filter (fun j : Fin (edgeCount χ) ↦ j.val < r)).biUnion
    (fun j ↦ Finset.univ.filter fun ℓ : Fin (bivarPoly χ).natDegree ↦
      curveSlopes χ ℓ = edgeSlope χ j)
  have hdisj : Set.PairwiseDisjoint (Finset.univ.filter (fun j : Fin (edgeCount χ) ↦ j.val < r) :
      Set (Fin (edgeCount χ))) (fun j ↦ Finset.univ.filter fun ℓ ↦
        curveSlopes χ ℓ = edgeSlope χ j) := fun a _ b _ hab ↦
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hab (hanti.injective (h1.symm.trans h2))
  have hcardB : B.card = edgeStartIdx χ r :=
    (Finset.card_biUnion hdisj).trans
      (Finset.sum_congr rfl fun j _ ↦ (edgeN_mul_edgeMu hmon h0 j).1.symm)
  have hle_n : edgeStartIdx χ r ≤ (bivarPoly χ).natDegree :=
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (sum_edgeN_mul_edgeMu hmon h0).le
  have hcardA : A.card = edgeStartIdx χ r := by
    by_cases hlt : edgeStartIdx χ r < (bivarPoly χ).natDegree
    · rw [show A = Finset.Iio ⟨edgeStartIdx χ r, hlt⟩ by
        ext ℓ; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio,
          Fin.lt_def], Fin.card_Iio]
    · have heq : edgeStartIdx χ r = (bivarPoly χ).natDegree := by omega
      rw [show A = Finset.univ by ext ℓ; simp [A, heq], Finset.card_univ, Fintype.card_fin, heq]
  have hsub : B ⊆ A := fun ℓ hℓ ↦ by
    by_contra hnot
    have hge : edgeStartIdx χ r ≤ ℓ.val := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hnot; omega
    have hB_down : ∀ ℓ' : Fin (bivarPoly χ).natDegree, ℓ'.val < ℓ.val → ℓ' ∈ B := fun ℓ' h' ↦ by
      obtain ⟨j, hj, hslope⟩ := Finset.mem_biUnion.mp hℓ
      have hge' : edgeSlope χ j ≤ curveSlopes χ ℓ' :=
        (Finset.mem_filter.mp hslope).2 ▸ hant (Fin.mk_le_mk.mpr h'.le)
      let x := ((curveSlopeSet χ).orderIsoOfFin (edgeCount_def χ).symm).symm
        ⟨curveSlopes χ ℓ', Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      have hx : edgeSlope χ x.rev = curveSlopes χ ℓ' := by
        rw [edgeSlope_def, Fin.rev_rev, OrderIso.apply_symm_apply]
      have hxle : x.rev ≤ j := by
        by_contra hgt; exact (hanti (lt_of_not_ge hgt)).not_ge (hx ▸ hge')
      exact Finset.mem_biUnion.mpr ⟨x.rev, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, lt_of_le_of_lt hxle (Finset.mem_filter.mp hj).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.symm⟩⟩
    have hlt_sub : insert ℓ A ⊆ B := fun x hx ↦
      (Finset.mem_insert.mp hx).elim (· ▸ hℓ) fun hxA ↦
        hB_down x (lt_of_lt_of_le (Finset.mem_filter.mp hxA).2 hge)
    have hle := Finset.card_le_card hlt_sub
    rw [Finset.card_insert_of_notMem hnot, hcardA, hcardB] at hle; omega
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

private lemma edgeStartIdx_lt_natDegree {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) {r : ℕ} (hr : r < edgeCount χ) :
    edgeStartIdx χ r < (bivarPoly χ).natDegree := by
  rw [← sum_edgeN_mul_edgeMu hmon h0]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin (edgeCount χ) ↦ j.val < r) (fun j ↦ edgeN χ j * edgeMu χ j)
  have hle := Finset.single_le_sum (f := fun j : Fin (edgeCount χ) ↦ edgeN χ j * edgeMu χ j)
    (fun _ _ ↦ Nat.zero_le _) (show (⟨r, hr⟩ : Fin (edgeCount χ)) ∈
      Finset.univ.filter (fun j ↦ ¬j.val < r) by simp)
  have hpos := Nat.mul_pos (edgeN_mul_edgeMu hmon h0 ⟨r, hr⟩).2 (edgeMu_pos χ ⟨r, hr⟩)
  dsimp [edgeStartIdx]; omega

private lemma curveSlopes_edgeStartIdx {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) (j : Fin (edgeCount χ)) :
    curveSlopes χ ⟨edgeStartIdx χ j.val, edgeStartIdx_lt_natDegree hmon h0 j.isLt⟩ =
      edgeSlope χ j := by
  set ℓ : Fin (bivarPoly χ).natDegree := ⟨edgeStartIdx χ j.val,
    edgeStartIdx_lt_natDegree hmon h0 j.isLt⟩
  have hfilt : Finset.univ.filter (fun t : Fin (edgeCount χ) ↦ t.val < j.val + 1) =
      insert j (Finset.univ.filter (fun t : Fin (edgeCount χ) ↦ t.val < j.val)) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  have hstep : edgeStartIdx χ (j.val + 1) = edgeStartIdx χ j.val + edgeN χ j * edgeMu χ j := by
    unfold edgeStartIdx; rw [hfilt, Finset.sum_insert (by simp), add_comm]
  have hlt1 : ℓ.val < edgeStartIdx χ (j.val + 1) := by
    have := Nat.mul_pos (edgeN_mul_edgeMu hmon h0 j).2 (edgeMu_pos χ j); dsimp [ℓ]; omega
  have hmem1 : ℓ ∈ Finset.univ.filter (fun t : Fin (bivarPoly χ).natDegree ↦
      t.val < edgeStartIdx χ (j.val + 1)) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt1⟩
  rw [edgeFilter_eq_biUnion hmon h0 (j.val + 1), Finset.mem_biUnion] at hmem1
  obtain ⟨a, ha, hslope⟩ := hmem1
  have hnot : ℓ ∉ Finset.univ.filter (fun t : Fin (bivarPoly χ).natDegree ↦
      t.val < edgeStartIdx χ j.val) := by simp [ℓ]
  rw [edgeFilter_eq_biUnion hmon h0 j.val, Finset.mem_biUnion] at hnot
  have haj : a = j := by
    have := (Finset.mem_filter.mp ha).2
    by_contra hne
    exact hnot ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by have := Fin.ext_iff.not.mp hne; omega⟩, hslope⟩
  exact haj ▸ (Finset.mem_filter.mp hslope).2

private lemma edgeRightVertexZ_eq_curveBoundaryVertex {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) (r : ℕ) :
    TauCeti.Toric.intCastVec (edgeRightVertexZ χ r) =
      curveBoundaryVertex χ (edgeStartIdx χ r) := by
  have hanti := edgeSlope_strictAnti χ
  ext i; fin_cases i
  · simp only [Fin.zero_eta, TauCeti.Toric.intCastVec_apply, edgeRightVertexZ,
      curveBoundaryVertex_def, Matrix.cons_val_zero]
    rw [edgeFilter_eq_biUnion hmon h0 r]
    have hdisj : Set.PairwiseDisjoint (Finset.univ.filter (fun j : Fin (edgeCount χ) ↦ j.val < r) :
        Set (Fin (edgeCount χ))) (fun j ↦ Finset.univ.filter fun ℓ ↦
          curveSlopes χ ℓ = edgeSlope χ j) := fun a _ b _ hab ↦
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hab (hanti.injective (h1.symm.trans h2))
    rw [Finset.sum_biUnion hdisj, Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_congr rfl (fun _ hℓ ↦ congrArg Rat.cast (Finset.mem_filter.mp hℓ).2),
      Finset.sum_const, ← (edgeN_mul_edgeMu hmon h0 j).1, nsmul_eq_mul, edgeSlope_eq_div]
    have hμ : (edgeMu χ j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (edgeMu_pos χ j).ne'
    push_cast; field_simp [hμ]
  · simp [Fin.mk_one, TauCeti.Toric.intCastVec_apply, edgeRightVertexZ, curveBoundaryVertex_def]

private lemma ncard_latticePoints_frontier_eq_sum_gcd {nv : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) nv} {z : Fin nv → Fin 2 → ℤ}
    (hz : ∀ i, poly i = AlgebraicGeometry.intToEuclidean 2 (z i))
    (hspc : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation) :
    (Polygon.latticePoints (frontier (poly.hull ℝ))).ncard =
      ∑ i : Fin nv, Int.gcd (z (finRotate nv i) 0 - z i 0) (z (finRotate nv i) 1 - z i 1) := by
  have hsimp := hspc.isSimple
  have hinj_z : Function.Injective z := fun a b hab ↦ hspc.injective (by rw [hz a, hz b, hab])
  have hne_z : ∀ i : Fin nv, z i ≠ z (finRotate nv i) := fun i h ↦
    hsimp.hasNondegenerateEdges i (by rw [hz, hz, h])
  let V : Set (Fin 2 → ℤ) := Set.range z
  let O : Fin nv → Set (Fin 2 → ℤ) := fun i ↦
    Polygon.latticePoints (openSegment ℝ (poly i) (poly (finRotate nv i)))
  have hfin_hull := Polygon.finite_latticePoints_of_isBounded poly.isBounded_hull
  have hfinO : ∀ i, (O i).Finite := fun i ↦ hfin_hull.subset
    (Polygon.latticePoints_subset_latticePoints ((openSegment_subset_segment ℝ _ _).trans
      (by rw [← affineSegment_eq_segment]; exact poly.edgeSet_subset_hull ℝ i)))
  have hdisj_VO : ∀ i, Disjoint V (O i) := fun i ↦ Set.disjoint_left.mpr fun x hxV hxO ↦ by
    obtain ⟨k, rfl⟩ := hxV
    have hmem : poly k ∈ openSegment ℝ (poly i) (poly (finRotate nv i)) := by
      simpa only [O, Polygon.mem_latticePoints, ← hz k] using hxO
    by_cases hki : k = i
    · subst hki; exact hsimp.hasNondegenerateEdges k (left_mem_openSegment_iff.mp hmem)
    · by_cases hkr : k = finRotate nv i
      · subst hkr; exact hsimp.hasNondegenerateEdges i (right_mem_openSegment_iff.mp hmem)
      · exact hsimp.apply_notMem_edgeSet hki hkr (by
          rw [Polygon.edgeSet, affineSegment_eq_segment]
          exact openSegment_subset_segment ℝ _ _ hmem)
  have hdisj_OO : Set.PairwiseDisjoint (Set.univ : Set (Fin nv)) O := fun i _ j _ hij ↦
    Set.disjoint_left.mpr fun x hxi hxj ↦ by
      have hxi' := Polygon.mem_latticePoints.mp hxi
      have hxj' := Polygon.mem_latticePoints.mp hxj
      have hi_e : AlgebraicGeometry.intToEuclidean 2 x ∈ poly.edgeSet ℝ i := by
        rw [Polygon.edgeSet, affineSegment_eq_segment]; exact openSegment_subset_segment ℝ _ _ hxi'
      have hj_e : AlgebraicGeometry.intToEuclidean 2 x ∈ poly.edgeSet ℝ j := by
        rw [Polygon.edgeSet, affineSegment_eq_segment]; exact openSegment_subset_segment ℝ _ _ hxj'
      rcases hsimp.eq_vertex_of_mem_edgeSet hij hi_e hj_e with ⟨rfl, hxeq⟩ | ⟨rfl, hxeq⟩
      · exact hsimp.hasNondegenerateEdges i (right_mem_openSegment_iff.mp (hxeq ▸ hxi'))
      · exact hsimp.hasNondegenerateEdges j (right_mem_openSegment_iff.mp (hxeq ▸ hxj'))
  have hunion : Polygon.latticePoints (frontier (poly.hull ℝ)) = V ∪ ⋃ i : Fin nv, O i := by
    rw [hspc.frontier_hull_eq_boundary]
    ext x; simp only [Polygon.mem_latticePoints, Polygon.boundary, Polygon.edgeSet,
      affineSegment_eq_segment, Set.mem_union, Set.mem_range, Set.mem_iUnion, O, V]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ h.elim
      (fun ⟨k, hk⟩ ↦ ⟨k, by rw [← hk, ← hz k]; exact left_mem_segment ℝ _ _⟩)
      (fun ⟨i, hi⟩ ↦ ⟨i, openSegment_subset_segment ℝ _ _ hi⟩)⟩
    rw [← insert_endpoints_openSegment ℝ] at hi
    rcases hi with h1 | h2 | h3
    · exact Or.inl ⟨i, AlgebraicGeometry.intToEuclidean_injective 2 (hz i ▸ h1.symm)⟩
    · exact Or.inl ⟨finRotate nv i, AlgebraicGeometry.intToEuclidean_injective 2
        (hz (finRotate nv i) ▸ h2.symm)⟩
    · exact Or.inr ⟨i, h3⟩
  have hcard_U : (⋃ i : Fin nv, O i).ncard = ∑ i : Fin nv, (O i).ncard := by
    have haux : ∀ s : Finset (Fin nv), (⋃ i ∈ s, O i).ncard = ∑ i ∈ s, (O i).ncard := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s has ih =>
        have hbi : (⋃ i ∈ Finset.cons a s has, O i) = O a ∪ ⋃ i ∈ s, O i := by simp
        rw [hbi, Finset.sum_cons, Set.ncard_union_eq
          (Set.disjoint_iUnion₂_right.mpr fun b hb ↦ hdisj_OO (Set.mem_univ a)
            (Set.mem_univ b) (fun h ↦ has (h ▸ hb))) (hfinO a)
          (s.finite_toSet.biUnion fun b _ ↦ hfinO b), ih]
    simpa using haux Finset.univ
  have hcard_O : ∀ i : Fin nv, (O i).ncard =
      Int.gcd (z (finRotate nv i) 0 - z i 0) (z (finRotate nv i) 1 - z i 1) - 1 := fun i ↦ by
    have hseg : Polygon.latticePoints (segment ℝ (AlgebraicGeometry.intToEuclidean 2 (z i))
          (AlgebraicGeometry.intToEuclidean 2 (z (finRotate nv i)))) =
        insert (z i) (insert (z (finRotate nv i)) (O i)) := by
      ext x
      simp only [O, Polygon.mem_latticePoints, hz i, hz (finRotate nv i),
        ← insert_endpoints_openSegment ℝ, Set.mem_insert_iff,
        (AlgebraicGeometry.intToEuclidean_injective 2).eq_iff]
    have hnr : z (finRotate nv i) ∉ O i :=
      Set.disjoint_left.mp (hdisj_VO i) ⟨finRotate nv i, rfl⟩
    have hni : z i ∉ insert (z (finRotate nv i)) (O i) := fun h ↦
      (Set.mem_insert_iff.mp h).elim (hne_z i) (Set.disjoint_left.mp (hdisj_VO i) ⟨i, rfl⟩)
    have hsc := Polygon.ncard_latticePoints_segment (z i) (z (finRotate nv i))
    rw [hseg, Set.ncard_insert_of_notMem hni ((hfinO i).insert _),
      Set.ncard_insert_of_notMem hnr (hfinO i)] at hsc
    omega
  have hgcd_pos : ∀ i : Fin nv,
      1 ≤ Int.gcd (z (finRotate nv i) 0 - z i 0) (z (finRotate nv i) 1 - z i 1) := fun i ↦
    Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun hg0 ↦ hne_z i (funext fun c ↦ by
      have h0 := Int.gcd_eq_zero_iff.mp hg0; fin_cases c <;> simp at h0 ⊢ <;> omega))
  rw [hunion, Set.ncard_union_eq (Set.disjoint_iUnion_right.mpr hdisj_VO) (Set.finite_range z)
    (Set.finite_iUnion hfinO), Set.ncard_range_of_injective hinj_z, Nat.card_fin, hcard_U]
  have hsum_add : ∑ i : Fin nv, ((O i).ncard + 1) =
      ∑ i : Fin nv, Int.gcd (z (finRotate nv i) 0 - z i 0) (z (finRotate nv i) 1 - z i 1) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hcard_O i, Nat.sub_add_cancel (hgcd_pos i)]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, add_comm] at hsum_add
  exact hsum_add

private lemma edgeRightVertexZ_step {χ : MvPolynomial (Fin 2) K} (i : Fin (edgeCount χ)) :
    edgeRightVertexZ χ (i.val + 1) - edgeRightVertexZ χ i.val =
      ![(edgeN χ i : ℤ) * edgeM χ i, -((edgeN χ i * edgeMu χ i : ℕ) : ℤ)] := by
  have hfilt : Finset.univ.filter (fun j : Fin (edgeCount χ) ↦ j.val < i.val + 1) =
      insert i (Finset.univ.filter (fun j : Fin (edgeCount χ) ↦ j.val < i.val)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  ext c; fin_cases c
  · change (∑ j ∈ Finset.univ.filter (fun j : Fin (edgeCount χ) ↦ j.val < i.val + 1),
        (edgeN χ j : ℤ) * edgeM χ j) -
      (∑ j ∈ Finset.univ.filter (fun j : Fin (edgeCount χ) ↦ j.val < i.val),
        (edgeN χ j : ℤ) * edgeM χ j) = (edgeN χ i : ℤ) * edgeM χ i
    rw [hfilt, Finset.sum_insert (by simp), add_sub_cancel_right]
  · change (((bivarPoly χ).natDegree : ℤ) - (edgeStartIdx χ (i.val + 1) : ℤ)) -
      (((bivarPoly χ).natDegree : ℤ) - (edgeStartIdx χ i.val : ℤ)) =
      -((edgeN χ i * edgeMu χ i : ℕ) : ℤ)
    have hst : edgeStartIdx χ (i.val + 1) = edgeStartIdx χ i.val + edgeN χ i * edgeMu χ i := by
      unfold edgeStartIdx; rw [hfilt, Finset.sum_insert (by simp), add_comm]
    rw [hst, Nat.cast_add]; ring

private lemma edgeRightVertexZ_det {χ : MvPolynomial (Fin 2) K} (i : Fin (edgeCount χ))
    (q : Fin 2 → ℤ) :
    Polygon.intDet2 (edgeRightVertexZ χ i.val - edgeRightVertexZ χ (i.val + 1))
      (q - edgeRightVertexZ χ (i.val + 1)) =
    ((edgeN χ i * edgeMu χ i : ℕ) : ℤ) * (edgeRightVertexZ χ i.val 0 - q 0) +
      (edgeN χ i : ℤ) * edgeM χ i * (edgeRightVertexZ χ i.val 1 - q 1) := by
  have hs0 := congrFun (edgeRightVertexZ_step i) 0
  have hs1 := congrFun (edgeRightVertexZ_step i) 1
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hs0 hs1
  simp only [Polygon.intDet2_def, Pi.sub_apply]
  linear_combination (q 1 - edgeRightVertexZ χ (i.val + 1) 1) * (-hs0) +
    (q 0 - edgeRightVertexZ χ (i.val + 1) 0) * hs1 +
    (edgeRightVertexZ χ i.val 0 - edgeRightVertexZ χ (i.val + 1) 0) * (-hs1) +
    (edgeRightVertexZ χ i.val 1 - edgeRightVertexZ χ (i.val + 1) 1) * hs0

private lemma edgeRightVertexZ_det_strict {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) (i : Fin (edgeCount χ)) {r : ℕ}
    (hrε : r ≤ edgeCount χ) (hri : r ≠ i.val) (hri1 : r ≠ i.val + 1) :
    0 < Polygon.intDet2 (edgeRightVertexZ χ i.val - edgeRightVertexZ χ (i.val + 1))
      (edgeRightVertexZ χ r - edgeRightVertexZ χ (i.val + 1)) := by
  rw [edgeRightVertexZ_det i]
  have hμi : (0 : ℚ) < edgeMu χ i := Nat.cast_pos.mpr (edgeMu_pos χ i)
  have hni : (0 : ℚ) < edgeN χ i := Nat.cast_pos.mpr (edgeN_mul_edgeMu hmon h0 i).2
  have hanti := edgeSlope_strictAnti χ
  suffices hq : (0 : ℚ) < (((edgeN χ i * edgeMu χ i : ℕ) : ℤ) *
      (edgeRightVertexZ χ i.val 0 - edgeRightVertexZ χ r 0) +
      (edgeN χ i : ℤ) * edgeM χ i * (edgeRightVertexZ χ i.val 1 - edgeRightVertexZ χ r 1) : ℤ) by
    exact_mod_cast hq
  have hdiff : ∀ a b : ℕ, a ≤ b →
      (edgeN χ i : ℚ) * (edgeMu χ i : ℚ) *
        ((edgeRightVertexZ χ b 0 : ℚ) - (edgeRightVertexZ χ a 0 : ℚ)) +
      (edgeN χ i : ℚ) * (edgeM χ i : ℚ) *
        ((edgeRightVertexZ χ b 1 : ℚ) - (edgeRightVertexZ χ a 1 : ℚ)) =
      (edgeN χ i : ℚ) * (edgeMu χ i : ℚ) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin (edgeCount χ) ↦ a ≤ j.val ∧ j.val < b),
          (edgeN χ j : ℚ) * (edgeMu χ j : ℚ) * (edgeSlope χ j - edgeSlope χ i) := fun a b hab ↦ by
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin (edgeCount χ) ↦ j.val < a))
        (Finset.univ.filter (fun j : Fin (edgeCount χ) ↦ a ≤ j.val ∧ j.val < b)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion : Finset.univ.filter (fun j : Fin (edgeCount χ) ↦ j.val < b) =
        Finset.univ.filter (fun j : Fin (edgeCount χ) ↦ j.val < a) ∪
        Finset.univ.filter (fun j : Fin (edgeCount χ) ↦ a ≤ j.val ∧ j.val < b) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
    have hd0 : (edgeRightVertexZ χ b 0 : ℚ) - (edgeRightVertexZ χ a 0 : ℚ) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (edgeCount χ) ↦ a ≤ j.val ∧ j.val < b),
          (edgeN χ j : ℚ) * (edgeM χ j : ℚ) := by
      simp only [edgeRightVertexZ, Matrix.cons_val_zero, hunion, Finset.sum_union hdisj,
        Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast]; ring
    have hd1 : (edgeRightVertexZ χ a 1 : ℚ) - (edgeRightVertexZ χ b 1 : ℚ) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (edgeCount χ) ↦ a ≤ j.val ∧ j.val < b),
          (edgeN χ j : ℚ) * (edgeMu χ j : ℚ) := by
      simp only [edgeRightVertexZ, edgeStartIdx, Matrix.cons_val_one, Matrix.cons_val_zero,
        hunion, Finset.sum_union hdisj]
      push_cast; ring
    have hs : ∑ j ∈ Finset.univ.filter (fun j : Fin (edgeCount χ) ↦ a ≤ j.val ∧ j.val < b),
          (edgeN χ j : ℚ) * (edgeMu χ j : ℚ) * (edgeSlope χ j - edgeSlope χ i) =
        ((edgeRightVertexZ χ b 0 : ℚ) - (edgeRightVertexZ χ a 0 : ℚ)) -
          edgeSlope χ i * ((edgeRightVertexZ χ a 1 : ℚ) - (edgeRightVertexZ χ b 1 : ℚ)) := by
      rw [hd0, hd1, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hμj : (edgeMu χ j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (edgeMu_pos χ j).ne'
      rw [edgeSlope_eq_div χ j]; field_simp [hμj]
    rw [hs, edgeSlope_eq_div χ i]; field_simp [hμi.ne']; ring
  push_cast
  rcases lt_or_gt_of_ne hri with hlt | hgt
  · rw [hdiff r i.val hlt.le]
    exact mul_pos (mul_pos hni hμi) (Finset.sum_pos (fun j hj ↦
      mul_pos (mul_pos (Nat.cast_pos.mpr (edgeN_mul_edgeMu hmon h0 j).2)
        (Nat.cast_pos.mpr (edgeMu_pos χ j)))
        (sub_pos.mpr (hanti (Fin.mk_lt_mk.mpr (Finset.mem_filter.mp hj).2.2))))
      ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hlt⟩⟩)
  · have hgt1 : i.val + 1 < r := by omega
    have hneg := congrArg Neg.neg (hdiff i.val r hgt.le)
    have hlhs : -((edgeN χ i : ℚ) * (edgeMu χ i : ℚ) *
          ((edgeRightVertexZ χ r 0 : ℚ) - (edgeRightVertexZ χ i.val 0 : ℚ)) +
        (edgeN χ i : ℚ) * (edgeM χ i : ℚ) *
          ((edgeRightVertexZ χ r 1 : ℚ) - (edgeRightVertexZ χ i.val 1 : ℚ))) =
        (edgeN χ i : ℚ) * (edgeMu χ i : ℚ) *
          ((edgeRightVertexZ χ i.val 0 : ℚ) - (edgeRightVertexZ χ r 0 : ℚ)) +
        (edgeN χ i : ℚ) * (edgeM χ i : ℚ) *
          ((edgeRightVertexZ χ i.val 1 : ℚ) - (edgeRightVertexZ χ r 1 : ℚ)) := by ring
    rw [← hlhs, hneg, ← mul_neg, ← Finset.sum_neg_distrib]
    let j1 : Fin (edgeCount χ) := ⟨i.val + 1, by omega⟩
    have hmem1 : j1 ∈ Finset.univ.filter (fun j : Fin (edgeCount χ) ↦
        i.val ≤ j.val ∧ j.val < r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_succ _, hgt1⟩
    refine mul_pos (mul_pos hni hμi) ?_
    rw [← Finset.add_sum_erase _ _ hmem1]
    have hterm : 0 < -((edgeN χ j1 : ℚ) * (edgeMu χ j1 : ℚ) * (edgeSlope χ j1 - edgeSlope χ i)) :=
      by
        rw [show -((edgeN χ j1 : ℚ) * (edgeMu χ j1 : ℚ) * (edgeSlope χ j1 - edgeSlope χ i)) =
          (edgeN χ j1 : ℚ) * (edgeMu χ j1 : ℚ) * (edgeSlope χ i - edgeSlope χ j1) by ring]
        exact mul_pos (mul_pos (Nat.cast_pos.mpr (edgeN_mul_edgeMu hmon h0 j1).2)
          (Nat.cast_pos.mpr (edgeMu_pos χ j1)))
          (sub_pos.mpr (hanti (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val))))
    have hrest : 0 ≤ ∑ j ∈ (Finset.univ.filter (fun j : Fin (edgeCount χ) ↦
        i.val ≤ j.val ∧ j.val < r)).erase j1,
          -((edgeN χ j : ℚ) * (edgeMu χ j : ℚ) * (edgeSlope χ j - edgeSlope χ i)) :=
      Finset.sum_nonneg fun j hj ↦ by
        rw [show -((edgeN χ j : ℚ) * (edgeMu χ j : ℚ) * (edgeSlope χ j - edgeSlope χ i)) =
          (edgeN χ j : ℚ) * (edgeMu χ j : ℚ) * (edgeSlope χ i - edgeSlope χ j) by ring]
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (sub_nonneg.mpr (hanti.antitone (Fin.mk_le_mk.mpr
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2.1)))
    linarith

private lemma areaForm_intToEuclidean_sub (a b : Fin 2 → ℤ) (q : Fin 2 → ℝ) :
    EuclideanGeometry.stdPlaneOrientation.areaForm
      (AlgebraicGeometry.intToEuclidean 2 a - AlgebraicGeometry.intToEuclidean 2 b)
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm q - AlgebraicGeometry.intToEuclidean 2 b) =
    ((a 0 : ℝ) - (b 0 : ℝ)) * (q 1 - (b 1 : ℝ)) -
      ((a 1 : ℝ) - (b 1 : ℝ)) * (q 0 - (b 0 : ℝ)) := by
  simp [EuclideanGeometry.stdPlaneOrientation_areaForm_apply]; ring

private lemma edgeRightVertexZ_halfPlane {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) (hn : 1 ≤ (bivarPoly χ).natDegree)
    (j : Fin (edgeCount χ)) {q : Fin 2 → ℝ} (hq : q ∈ curveNewtonPolygon χ) :
    0 ≤ EuclideanGeometry.stdPlaneOrientation.areaForm
      (AlgebraicGeometry.intToEuclidean 2 (edgeRightVertexZ χ j.val) -
        AlgebraicGeometry.intToEuclidean 2 (edgeRightVertexZ χ (j.val + 1)))
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm q -
        AlgebraicGeometry.intToEuclidean 2 (edgeRightVertexZ χ (j.val + 1))) := by
  let ℓ : Fin (bivarPoly χ).natDegree := ⟨edgeStartIdx χ j.val,
    edgeStartIdx_lt_natDegree hmon h0 j.isLt⟩
  have hineq := ((mem_curveNewtonPolygon_iff_le hmon h0 hn q).mp hq).2.2.2 ℓ
  rw [curveSlopes_edgeStartIdx hmon h0 j, edgeSlope_eq_div χ j] at hineq
  have hV_eq := edgeRightVertexZ_eq_curveBoundaryVertex hmon h0 j.val
  have hQ0 : curveBoundaryVertex χ ℓ.val 0 = (edgeRightVertexZ χ j.val 0 : ℝ) := by
    simpa [ℓ] using (congrFun hV_eq 0).symm
  have hQ1 : curveBoundaryVertex χ ℓ.val 1 = (edgeRightVertexZ χ j.val 1 : ℝ) := by
    simpa [ℓ] using (congrFun hV_eq 1).symm
  rw [hQ0, hQ1] at hineq
  have hs0 := congrFun (edgeRightVertexZ_step j) 0
  have hs1 := congrFun (edgeRightVertexZ_step j) 1
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hs0 hs1
  have hs0' : (edgeRightVertexZ χ j.val 0 : ℝ) - (edgeRightVertexZ χ (j.val + 1) 0 : ℝ) =
      -((edgeN χ j : ℝ) * (edgeM χ j : ℝ)) := by exact_mod_cast (by linarith :
    edgeRightVertexZ χ j.val 0 - edgeRightVertexZ χ (j.val + 1) 0 =
      -((edgeN χ j : ℤ) * edgeM χ j))
  have hs1' : (edgeRightVertexZ χ j.val 1 : ℝ) - (edgeRightVertexZ χ (j.val + 1) 1 : ℝ) =
      (edgeN χ j : ℝ) * (edgeMu χ j : ℝ) := by exact_mod_cast (by push_cast at hs1; linarith :
    edgeRightVertexZ χ j.val 1 - edgeRightVertexZ χ (j.val + 1) 1 =
      (edgeN χ j : ℤ) * (edgeMu χ j : ℤ))
  have hμ_pos : (0 : ℝ) < edgeMu χ j := Nat.cast_pos.mpr (edgeMu_pos χ j)
  have hn_pos : (0 : ℝ) < edgeN χ j := Nat.cast_pos.mpr (edgeN_mul_edgeMu hmon h0 j).2
  rw [areaForm_intToEuclidean_sub]
  have hmul : 0 ≤ (edgeN χ j : ℝ) * (edgeMu χ j : ℝ) *
      (-((q 0 - (edgeRightVertexZ χ j.val 0 : ℝ)) +
        (q 1 - (edgeRightVertexZ χ j.val 1 : ℝ)) * ((edgeM χ j : ℝ) / (edgeMu χ j : ℝ)))) :=
    mul_nonneg (mul_nonneg hn_pos.le hμ_pos.le) (by push_cast at hineq; linarith)
  have hqmul : (edgeN χ j : ℝ) * (edgeMu χ j : ℝ) *
      (-((q 0 - (edgeRightVertexZ χ j.val 0 : ℝ)) +
        (q 1 - (edgeRightVertexZ χ j.val 1 : ℝ)) * ((edgeM χ j : ℝ) / (edgeMu χ j : ℝ)))) =
      -((edgeN χ j : ℝ) * (edgeMu χ j : ℝ) * (q 0 - (edgeRightVertexZ χ j.val 0 : ℝ)) +
        (edgeN χ j : ℝ) * (edgeM χ j : ℝ) * (q 1 - (edgeRightVertexZ χ j.val 1 : ℝ))) := by
    field_simp [hμ_pos.ne']
  rw [hqmul] at hmul
  have hid : ((edgeRightVertexZ χ j.val 0 : ℝ) - (edgeRightVertexZ χ (j.val + 1) 0 : ℝ)) *
        (q 1 - (edgeRightVertexZ χ (j.val + 1) 1 : ℝ)) -
      ((edgeRightVertexZ χ j.val 1 : ℝ) - (edgeRightVertexZ χ (j.val + 1) 1 : ℝ)) *
        (q 0 - (edgeRightVertexZ χ (j.val + 1) 0 : ℝ)) =
      -((edgeN χ j : ℝ) * (edgeMu χ j : ℝ) * (q 0 - (edgeRightVertexZ χ j.val 0 : ℝ)) +
        (edgeN χ j : ℝ) * (edgeM χ j : ℝ) * (q 1 - (edgeRightVertexZ χ j.val 1 : ℝ))) := by
    linear_combination (q 1 - (edgeRightVertexZ χ (j.val + 1) 1 : ℝ)) * hs0' -
      (q 0 - (edgeRightVertexZ χ (j.val + 1) 0 : ℝ)) * hs1' -
      ((edgeN χ j : ℝ) * (edgeMu χ j : ℝ)) * hs0' -
      ((edgeN χ j : ℝ) * (edgeM χ j : ℝ)) * hs1'
  linarith

/-- Strictly positively convex lattice polygon realization of $P(\chi)$ when $\chi$ depends
nontrivially on $x$, recording its trapezoid area sum and boundary gcd sum. -/
theorem exists_strictlyPosConvex_latticePolygon {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) (hn : 1 ≤ (bivarPoly χ).natDegree)
    (hx : ∃ s ∈ χ.support, 0 < s 0) :
    ∃ (nv : ℕ) (z : Fin nv → Fin 2 → ℤ) (poly : Polygon (EuclideanSpace ℝ (Fin 2)) nv),
      (∀ i, poly i = AlgebraicGeometry.intToEuclidean 2 (z i)) ∧
      poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation ∧
      poly.hull ℝ = (EuclideanSpace.equiv (Fin 2) ℝ).symm '' curveNewtonPolygon χ ∧
      (∑ i : Fin nv, ((z i 0 : ℝ) + (z (finRotate nv i) 0 : ℝ)) *
          ((z (finRotate nv i) 1 : ℝ) - (z i 1 : ℝ)) =
        2 * ∑ i : Fin (edgeCount χ), ((edgeN χ i * edgeMu χ i : ℕ) : ℝ) *
          ((∑ j ∈ Finset.Iio i, ((edgeN χ j : ℤ) * edgeM χ j : ℝ)) +
            ((edgeN χ i : ℤ) * edgeM χ i : ℝ) / 2)) ∧
      ((∑ i : Fin nv, (Int.gcd (z (finRotate nv i) 0 - z i 0)
          (z (finRotate nv i) 1 - z i 1) : ℤ)) =
        (∑ i : Fin (edgeCount χ), ((edgeN χ i * edgeMu χ i : ℕ) : ℤ)) +
        (∑ i : Fin (edgeCount χ), (edgeN χ i : ℤ) * (edgeM χ i + 1))) := by
  set ε := edgeCount χ; set n := (bivarPoly χ).natDegree
  set d₀ := ((bivarPoly χ).coeff 0).natDegree
  have hε_pos : 1 ≤ ε :=
    Finset.card_pos.mpr ⟨curveSlopes χ ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hpos := sum_curveSlopes_pos_of_exists_pos_x hmon h0 hx
  have hV_eq := edgeRightVertexZ_eq_curveBoundaryVertex hmon h0
  have hV0 : edgeRightVertexZ χ 0 = ![0, (n : ℤ)] := by
    ext i; fin_cases i <;> simp [edgeRightVertexZ, edgeStartIdx, n]
  have hVε : edgeRightVertexZ χ ε = ![(d₀ : ℤ), 0] := by
    ext i; fin_cases i
    · change (∑ j ∈ Finset.univ.filter (fun j : Fin ε ↦ j.val < ε),
          (edgeN χ j : ℤ) * edgeM χ j) = (d₀ : ℤ)
      rw [Finset.filter_true_of_mem (fun j _ ↦ j.isLt)]; exact sum_edgeN_mul_edgeM hmon h0
    · change (n : ℤ) - (edgeStartIdx χ ε : ℤ) = 0
      have : edgeStartIdx χ ε = n := by
        unfold edgeStartIdx; rw [Finset.filter_true_of_mem (fun j _ ↦ j.isLt)]
        exact sum_edgeN_mul_edgeMu hmon h0
      rw [this, sub_self]
  have hV_x_pos : ∀ r : ℕ, 1 ≤ r → r < ε → 0 < edgeRightVertexZ χ r 0 := fun r hr1 hrε ↦ by
    have hle := Finset.single_le_sum (f := fun j : Fin ε ↦ edgeN χ j * edgeMu χ j)
      (fun _ _ ↦ Nat.zero_le _) (show (⟨0, hε_pos⟩ : Fin ε) ∈
        Finset.univ.filter (fun j : Fin ε ↦ j.val < r) by simp; omega)
    have hmul := Nat.mul_pos (edgeN_mul_edgeMu hmon h0 ⟨0, hε_pos⟩).2 (edgeMu_pos χ ⟨0, hε_pos⟩)
    have hIdx1 : 1 ≤ edgeStartIdx χ r := lt_of_lt_of_le hmul hle
    have hpos_r := hpos.1 (edgeStartIdx χ r) hIdx1 (edgeStartIdx_lt_natDegree hmon h0 hrε)
    have hcast := congrFun (hV_eq r) 0
    simp only [TauCeti.Toric.intCastVec_apply, curveBoundaryVertex_def, Matrix.cons_val_zero]
      at hcast
    exact_mod_cast (show (0 : ℝ) < (edgeRightVertexZ χ r 0 : ℝ) by
      rw [hcast]; exact_mod_cast hpos_r)
  have hV_y_pos : ∀ r : ℕ, r < ε → 0 < edgeRightVertexZ χ r 1 := fun r hrε ↦ by
    have := edgeStartIdx_lt_natDegree hmon h0 hrε
    change 0 < (n : ℤ) - (edgeStartIdx χ r : ℤ); omega
  have hgcd_right : ∀ i : Fin ε,
      Int.gcd (edgeRightVertexZ χ i.val 0 - edgeRightVertexZ χ (i.val + 1) 0)
        (edgeRightVertexZ χ i.val 1 - edgeRightVertexZ χ (i.val + 1) 1) = edgeN χ i := fun i ↦ by
    have hs0 := congrFun (edgeRightVertexZ_step i) 0
    have hs1 := congrFun (edgeRightVertexZ_step i) 1
    simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hs0 hs1
    rw [Int.gcd,
      show (edgeRightVertexZ χ i.val 0 - edgeRightVertexZ χ (i.val + 1) 0).natAbs =
        edgeN χ i * (edgeM χ i).natAbs by
        rw [show edgeRightVertexZ χ i.val 0 - edgeRightVertexZ χ (i.val + 1) 0 =
          -((edgeN χ i : ℤ) * edgeM χ i) by linarith, Int.natAbs_neg, Int.natAbs_mul,
          Int.natAbs_natCast],
      show (edgeRightVertexZ χ i.val 1 - edgeRightVertexZ χ (i.val + 1) 1).natAbs =
        edgeN χ i * edgeMu χ i by
        rw [show edgeRightVertexZ χ i.val 1 - edgeRightVertexZ χ (i.val + 1) 1 =
          ((edgeN χ i * edgeMu χ i : ℕ) : ℤ) by linarith, Int.natAbs_natCast],
      Nat.gcd_mul_left, edgeM_coprime_edgeMu χ i, mul_one]
  have htrap_right : ∑ i : Fin ε,
      ((edgeRightVertexZ χ (i.val + 1) 0 : ℝ) + (edgeRightVertexZ χ i.val 0 : ℝ)) *
        ((edgeRightVertexZ χ i.val 1 : ℝ) - (edgeRightVertexZ χ (i.val + 1) 1 : ℝ)) =
      2 * ∑ i : Fin ε, ((edgeN χ i * edgeMu χ i : ℕ) : ℝ) *
        ((∑ j ∈ Finset.Iio i, ((edgeN χ j : ℤ) * edgeM χ j : ℝ)) +
          ((edgeN χ i : ℤ) * edgeM χ i : ℝ) / 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs0 := congrFun (edgeRightVertexZ_step i) 0
    have hs1 := congrFun (edgeRightVertexZ_step i) 1
    simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hs0 hs1
    have h0' : (edgeRightVertexZ χ (i.val + 1) 0 : ℝ) =
        (edgeRightVertexZ χ i.val 0 : ℝ) + ((edgeN χ i : ℤ) * edgeM χ i : ℝ) := by
      exact_mod_cast (by linarith :
        edgeRightVertexZ χ (i.val + 1) 0 =
          edgeRightVertexZ χ i.val 0 + (edgeN χ i : ℤ) * edgeM χ i)
    have h1' : (edgeRightVertexZ χ i.val 1 : ℝ) - (edgeRightVertexZ χ (i.val + 1) 1 : ℝ) =
        ((edgeN χ i * edgeMu χ i : ℕ) : ℝ) := by
      exact_mod_cast (by linarith : edgeRightVertexZ χ i.val 1 - edgeRightVertexZ χ (i.val + 1) 1 =
        ((edgeN χ i * edgeMu χ i : ℕ) : ℤ))
    have hxi : (edgeRightVertexZ χ i.val 0 : ℝ) =
        ∑ j ∈ Finset.Iio i, ((edgeN χ j : ℤ) * edgeM χ j : ℝ) := by
      have hf : Finset.univ.filter (fun j : Fin ε ↦ j.val < i.val) = Finset.Iio i := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
      dsimp only [edgeRightVertexZ, Matrix.cons_val_zero]; rw [hf]; push_cast; rfl
    rw [h0', h1', hxi]; ring
  have hV_mem : ∀ r ≤ ε, TauCeti.Toric.intCastVec (edgeRightVertexZ χ r) ∈ curveNewtonPolygon χ :=
    fun r _ ↦ hV_eq r ▸ curveBoundaryVertex_mem_curveNewtonPolygon hmon h0
      ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
        (sum_edgeN_mul_edgeMu hmon h0).le)
  have hhull_of : ∀ {nv : ℕ} (z : Fin nv → Fin 2 → ℤ)
      (poly : Polygon (EuclideanSpace ℝ (Fin 2)) nv),
      (∀ k, poly k = AlgebraicGeometry.intToEuclidean 2 (z k)) →
      (∀ k, TauCeti.Toric.intCastVec (z k) ∈ curveNewtonPolygon χ) →
      poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation →
      (∀ q ∈ curveNewtonPolygon χ, ∀ i : Fin nv,
        0 ≤ EuclideanGeometry.stdPlaneOrientation.areaForm
          (AlgebraicGeometry.intToEuclidean 2 (z (finRotate nv i)) -
            AlgebraicGeometry.intToEuclidean 2 (z i))
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm q - AlgebraicGeometry.intToEuclidean 2 (z i))) →
      poly.hull ℝ = (EuclideanSpace.equiv (Fin 2) ℝ).symm '' curveNewtonPolygon χ :=
    fun z poly hz hmem hspc hhp ↦ Subset.antisymm (by
      rw [Polygon.hull_def]
      refine convexHull_min (fun x ⟨k, hk⟩ ↦ ⟨TauCeti.Toric.intCastVec (z k), hmem k, by
        rw [← hk, hz k]; ext c; fin_cases c <;> simp⟩) ?_
      rw [curveNewtonPolygon_def]
      exact (TauCeti.Toric.convex_newtonPolygonHull _).linear_image
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearMap)
      (fun _ ⟨q, hq, hqw⟩ ↦ hqw ▸ (hspc.hull_eq_iInter_closedEdgeHalfPlane.symm ▸
        Set.mem_iInter.mpr fun i ↦ by
          rw [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub,
            hz (finRotate _ i), hz i]
          exact hhp q hq i))
  have hsumN : ∑ i : Fin ε, ((edgeN χ i * edgeMu χ i : ℕ) : ℤ) = (n : ℤ) := by
    exact_mod_cast sum_edgeN_mul_edgeMu hmon h0
  have hsumM : ∑ i : Fin ε, (edgeN χ i : ℤ) * edgeM χ i = (d₀ : ℤ) := sum_edgeN_mul_edgeM hmon h0
  have hmul_add : ∑ i : Fin ε, (edgeN χ i : ℤ) * (edgeM χ i + 1) =
      (d₀ : ℤ) + ∑ i : Fin ε, (edgeN χ i : ℤ) := by
    rw [← hsumM, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rcases Nat.eq_zero_or_pos d₀ with hd0 | hd0_pos
  · have hε2 : 2 ≤ ε := by
      by_contra hlt; have hε1 : ε = 1 := by omega
      have hall_eq : ∀ ℓ : Fin n, curveSlopes χ ℓ = curveSlopes χ ⟨0, hn⟩ := fun ℓ ↦
        Finset.card_le_one.mp hε1.le (curveSlopes χ ℓ)
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (curveSlopes χ ⟨0, hn⟩)
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hsum : ∑ ℓ : Fin n, curveSlopes χ ℓ = (n : ℚ) * curveSlopes χ ⟨0, hn⟩ := by
        rw [Finset.sum_congr rfl (fun ℓ _ ↦ hall_eq ℓ), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      have hsum0 : ∑ ℓ : Fin n, curveSlopes χ ℓ = 0 := by
        rw [sum_curveSlopes_eq_natDegree hmon h0,
          show ((bivarPoly χ).coeff 0).natDegree = 0 from hd0, Nat.cast_zero]
      linarith [mul_pos (Nat.cast_pos (α := ℚ) |>.mpr hn) (hpos.2 hn)]
    let nv := ε + 1
    let z : Fin nv → Fin 2 → ℤ := fun k ↦ edgeRightVertexZ χ (ε - k.val)
    let poly : Polygon (EuclideanSpace ℝ (Fin 2)) nv :=
      ⟨fun k ↦ AlgebraicGeometry.intToEuclidean 2 (z k)⟩
    have hrot_last : finRotate nv (Fin.last ε) = 0 := finRotate_last
    have hrot_lt : ∀ i : Fin nv, i.val < ε → (finRotate nv i).val = i.val + 1 := fun i hi ↦ by
      rw [finRotate_apply]; simp [nv, Fin.val_add,
        Nat.mod_eq_of_lt (show i.val + 1 < ε + 1 by omega)]
    have hz0 : z 0 = ![0, 0] := by simp [z, hVε, hd0]
    have hzlast : z (Fin.last ε) = ![0, (n : ℤ)] := by simp [z, hV0]
    have hspc : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation := by
      refine Polygon.isStrictlyPosConvex_iff.mpr ⟨by omega, fun i k hki hkir ↦ ?_⟩
      rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub]
      change 0 < EuclideanGeometry.stdPlaneOrientation.areaForm
        (AlgebraicGeometry.intToEuclidean 2 (z (finRotate nv i)) -
          AlgebraicGeometry.intToEuclidean 2 (z i))
        (AlgebraicGeometry.intToEuclidean 2 (z k) - AlgebraicGeometry.intToEuclidean 2 (z i))
      rw [← map_sub, ← map_sub, ← Polygon.intDet2_cast_eq_stdPlaneOrientation_areaForm]
      norm_cast
      by_cases hi : i.val = ε
      · have hi' : i = Fin.last ε := Fin.ext hi; subst hi'
        rw [hrot_last, hzlast, hz0]
        simp only [Polygon.intDet2_def, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hk0 : 1 ≤ k.val := Nat.pos_of_ne_zero fun h ↦ hkir (Fin.ext (by simp [hrot_last, h]))
        have hkε : k.val < ε := by
          have := k.isLt; have : k.val ≠ ε := fun h ↦ hki (Fin.ext h); omega
        nlinarith [hV_x_pos (ε - k.val) (by omega) (by omega), (Nat.cast_pos (α := ℤ)).mpr hn]
      · have hilt : i.val < ε := by have := i.isLt; omega
        let j : Fin ε := ⟨ε - 1 - i.val, by omega⟩
        rw [show z i = edgeRightVertexZ χ (j.val + 1) by dsimp [z, j]; congr 1; omega,
          show z (finRotate nv i) = edgeRightVertexZ χ j.val by
            dsimp [z, j]; rw [hrot_lt i hilt]; congr 1; omega]
        exact edgeRightVertexZ_det_strict hmon h0 j (Nat.sub_le _ _)
          (fun h ↦ hkir (Fin.ext (by rw [hrot_lt i hilt]; dsimp [j] at h; omega)))
          (fun h ↦ hki (Fin.ext (by dsimp [j] at h; omega)))
    have hhull := hhull_of z poly (fun _ ↦ rfl) (fun k ↦ hV_mem (ε - k.val) (Nat.sub_le _ _)) hspc
      (fun q hq i ↦ by
        by_cases hi : i.val = ε
        · have hi' : i = Fin.last ε := Fin.ext hi; subst hi'
          rw [hrot_last, hzlast, hz0, areaForm_intToEuclidean_sub]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_natCast]
          nlinarith [((mem_curveNewtonPolygon_iff_le hmon h0 hn q).mp hq).1,
            (Nat.cast_nonneg (α := ℝ) n)]
        · have hilt : i.val < ε := by have := i.isLt; omega
          let j : Fin ε := ⟨ε - 1 - i.val, by omega⟩
          rw [show z i = edgeRightVertexZ χ (j.val + 1) by dsimp [z, j]; congr 1; omega,
            show z (finRotate nv i) = edgeRightVertexZ χ j.val by
              dsimp [z, j]; rw [hrot_lt i hilt]; congr 1; omega]
          exact edgeRightVertexZ_halfPlane hmon h0 hn j hq)
    have hsum_rev : ∀ {α : Type} [AddCommMonoid α] (f : (Fin 2 → ℤ) → (Fin 2 → ℤ) → α),
        ∑ i : Fin ε, f (z i.castSucc) (z (finRotate nv i.castSucc)) =
        ∑ j : Fin ε, f (edgeRightVertexZ χ (j.val + 1)) (edgeRightVertexZ χ j.val) := fun f ↦
      Finset.sum_bij (fun i _ ↦ (⟨ε - 1 - i.val, by omega⟩ : Fin ε)) (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun j _ ↦ ⟨⟨ε - 1 - j.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun i _ ↦ by
          have hr := hrot_lt i.castSucc i.isLt
          simp only [z, Fin.val_castSucc, hr]
          rw [show ε - i.val = (ε - 1 - i.val) + 1 by omega,
            show ε - (i.val + 1) = ε - 1 - i.val by omega])
    have htrap : ∑ i : Fin nv, ((z i 0 : ℝ) + (z (finRotate nv i) 0 : ℝ)) *
        ((z (finRotate nv i) 1 : ℝ) - (z i 1 : ℝ)) =
        2 * ∑ i : Fin ε, ((edgeN χ i * edgeMu χ i : ℕ) : ℝ) *
          ((∑ j ∈ Finset.Iio i, ((edgeN χ j : ℤ) * edgeM χ j : ℝ)) +
            ((edgeN χ i : ℤ) * edgeM χ i : ℝ) / 2) := by
      rw [← htrap_right, Fin.sum_univ_castSucc, hrot_last, hzlast, hz0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, add_zero, zero_mul]
      exact hsum_rev (fun a b ↦ ((a 0 : ℝ) + (b 0 : ℝ)) * ((b 1 : ℝ) - (a 1 : ℝ)))
    have hgcd : (∑ i : Fin nv, (Int.gcd (z (finRotate nv i) 0 - z i 0)
          (z (finRotate nv i) 1 - z i 1) : ℤ)) =
        (∑ i : Fin ε, ((edgeN χ i * edgeMu χ i : ℕ) : ℤ)) +
          (∑ i : Fin ε, (edgeN χ i : ℤ) * (edgeM χ i + 1)) := by
      rw [Fin.sum_univ_castSucc, hrot_last, hzlast, hz0]
      have hinit : ∑ i : Fin ε, (Int.gcd (z (finRotate nv i.castSucc) 0 - z i.castSucc 0)
          (z (finRotate nv i.castSucc) 1 - z i.castSucc 1) : ℤ) = ∑ j : Fin ε, (edgeN χ j : ℤ) :=
        by
          rw [hsum_rev (fun a b : Fin 2 → ℤ ↦ (Int.gcd (b 0 - a 0) (b 1 - a 1) : ℤ))]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hgcd_right j]
      have hglast : (Int.gcd ((![0, 0] : Fin 2 → ℤ) 0 - (![0, (n : ℤ)] : Fin 2 → ℤ) 0)
          ((![0, 0] : Fin 2 → ℤ) 1 - (![0, (n : ℤ)] : Fin 2 → ℤ) 1) : ℤ) = n := by
        simp [Int.gcd]
      rw [hinit, hglast, hsumN, hmul_add, hd0]; ring
    exact ⟨nv, z, poly, fun _ ↦ rfl, hspc, hhull, htrap, hgcd⟩
  · let nv := ε + 2
    let z : Fin nv → Fin 2 → ℤ := fun k ↦
      if k.val = 0 then ![0, 0] else edgeRightVertexZ χ (ε + 1 - k.val)
    let poly : Polygon (EuclideanSpace ℝ (Fin 2)) nv :=
      ⟨fun k ↦ AlgebraicGeometry.intToEuclidean 2 (z k)⟩
    have hrot_last : finRotate nv (Fin.last (ε + 1)) = 0 := finRotate_last
    have hrot_lt : ∀ i : Fin nv, i.val < ε + 1 → (finRotate nv i).val = i.val + 1 := fun i hi ↦ by
      rw [finRotate_apply]
      simp [nv, Fin.val_add, Nat.mod_eq_of_lt (show i.val + 1 < ε + 2 by omega)]
    have hz0 : z 0 = ![0, 0] := by simp [z]
    have hz1 : z ⟨1, by omega⟩ = ![(d₀ : ℤ), 0] := by
      change (if (1 : ℕ) = 0 then ![0, 0] else edgeRightVertexZ χ (ε + 1 - 1)) = ![(d₀ : ℤ), 0]
      simp [hVε]
    have hzlast : z (Fin.last (ε + 1)) = ![0, (n : ℤ)] := by simp [z, hV0]
    have hdet_orig : ∀ j : Fin ε,
        0 < Polygon.intDet2 (edgeRightVertexZ χ j.val - edgeRightVertexZ χ (j.val + 1))
          (![0, 0] - edgeRightVertexZ χ (j.val + 1)) := fun j ↦ by
      by_cases hlast : j.val + 1 = ε
      · rw [edgeRightVertexZ_det j]
        have hs := edgeRightVertexZ_step j; rw [hlast, hVε] at hs
        have hs0 := congrFun hs 0; have hs1 := congrFun hs 1
        simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hs0 hs1 ⊢
        have hmul : 0 < ((edgeN χ j * edgeMu χ j : ℕ) : ℤ) * (d₀ : ℤ) :=
          mul_pos (Nat.cast_pos.mpr (Nat.mul_pos (edgeN_mul_edgeMu hmon h0 j).2 (edgeMu_pos χ j)))
            (Nat.cast_pos.mpr hd0_pos)
        have hid : ((edgeN χ j * edgeMu χ j : ℕ) : ℤ) * (edgeRightVertexZ χ j.val 0 - 0) +
              (edgeN χ j : ℤ) * edgeM χ j * (edgeRightVertexZ χ j.val 1 - 0) =
            ((edgeN χ j * edgeMu χ j : ℕ) : ℤ) * (d₀ : ℤ) := by
          push_cast at hs0 hs1 ⊢
          linear_combination -((edgeN χ j : ℤ) * (edgeMu χ j : ℤ)) * hs0 -
            ((edgeN χ j : ℤ) * edgeM χ j) * hs1
        linarith
      · have hVε_pos := edgeRightVertexZ_det_strict hmon h0 j le_rfl (by omega) (Ne.symm hlast)
        rw [edgeRightVertexZ_det j] at hVε_pos ⊢; rw [hVε] at hVε_pos
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at hVε_pos ⊢
        have : 0 ≤ ((edgeN χ j * edgeMu χ j : ℕ) : ℤ) * (d₀ : ℤ) := by positivity
        linarith
    have hspc : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation := by
      refine Polygon.isStrictlyPosConvex_iff.mpr ⟨by omega, fun i k hki hkir ↦ ?_⟩
      rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub]
      change 0 < EuclideanGeometry.stdPlaneOrientation.areaForm
        (AlgebraicGeometry.intToEuclidean 2 (z (finRotate nv i)) -
          AlgebraicGeometry.intToEuclidean 2 (z i))
        (AlgebraicGeometry.intToEuclidean 2 (z k) - AlgebraicGeometry.intToEuclidean 2 (z i))
      rw [← map_sub, ← map_sub, ← Polygon.intDet2_cast_eq_stdPlaneOrientation_areaForm]
      norm_cast
      by_cases hi0 : i.val = 0
      · have hi' : i = 0 := Fin.ext hi0; subst hi'
        have hr : finRotate nv 0 = ⟨1, by omega⟩ := Fin.ext (hrot_lt 0 (Nat.succ_pos ε))
        rw [hr, hz0, hz1]
        simp only [Polygon.intDet2_def, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hk0 : k.val ≠ 0 := fun h ↦ hki (Fin.ext h)
        have hk1 : k.val ≠ 1 := fun h ↦ hkir (Fin.ext (by rw [hr]; exact h))
        have hky : 0 < z k 1 := by
          dsimp only [z]; rw [ite_eq_right hk0]; exact hV_y_pos (ε + 1 - k.val) (by omega)
        nlinarith [hky, (Nat.cast_pos (α := ℤ)).mpr hd0_pos]
      · by_cases hi_last : i.val = ε + 1
        · have hi' : i = Fin.last (ε + 1) := Fin.ext hi_last; subst hi'
          rw [hrot_last, hzlast, hz0]
          simp only [Polygon.intDet2_def, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hk0 : k.val ≠ 0 := fun h ↦ hkir (Fin.ext (by rw [hrot_last]; exact h))
          have hkl : k.val ≠ ε + 1 := fun h ↦ hki (Fin.ext h)
          have hkx : 0 < z k 0 := by
            dsimp only [z]; rw [ite_eq_right hk0]
            by_cases hk1 : k.val = 1
            · rw [hk1, show ε + 1 - 1 = ε by omega, hVε]; exact Nat.cast_pos.mpr hd0_pos
            · exact hV_x_pos (ε + 1 - k.val) (by have := k.isLt; omega) (by omega)
          nlinarith [hkx, (Nat.cast_pos (α := ℤ)).mpr hn]
        · have hilt : i.val < ε + 1 := by have := i.isLt; omega
          let j : Fin ε := ⟨ε - i.val, by omega⟩
          rw [show z i = edgeRightVertexZ χ (j.val + 1) by
                dsimp only [z, j]; rw [ite_eq_right hi0]; congr 1; omega,
            show z (finRotate nv i) = edgeRightVertexZ χ j.val by
                dsimp only [z, j]; rw [hrot_lt i hilt, ite_eq_right (Nat.succ_ne_zero _)]
                congr 1; omega]
          by_cases hk0 : k.val = 0
          · rw [show z k = ![0, 0] by dsimp only [z]; rw [ite_eq_left hk0]]; exact hdet_orig j
          · dsimp only [z]; rw [ite_eq_right hk0]
            exact edgeRightVertexZ_det_strict hmon h0 j (by omega)
              (fun h ↦ hkir (Fin.ext (by rw [hrot_lt i hilt]; dsimp [j] at h; omega)))
              (fun h ↦ hki (Fin.ext (by dsimp [j] at h; omega)))
    have hhull := hhull_of z poly (fun _ ↦ rfl) (fun k ↦ by
        by_cases hk0 : k.val = 0
        · rw [show z k = ![0, 0] by dsimp only [z]; rw [ite_eq_left hk0], curveNewtonPolygon_def]
          exact TauCeti.Toric.subset_newtonPolygonHull _ ⟨![0, 0], origin_mem_curveSupport h0, rfl⟩
        · dsimp only [z]; rw [ite_eq_right hk0]; exact hV_mem (ε + 1 - k.val) (by omega))
      hspc (fun q hq i ↦ by
        have hq_le := (mem_curveNewtonPolygon_iff_le hmon h0 hn q).mp hq
        by_cases hi0 : i.val = 0
        · have hi' : i = 0 := Fin.ext hi0; subst hi'
          rw [show finRotate nv 0 = ⟨1, by omega⟩ from Fin.ext (hrot_lt 0 (Nat.succ_pos ε)),
            hz0, hz1, areaForm_intToEuclidean_sub]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_natCast]
          nlinarith [hq_le.2.1, (Nat.cast_nonneg (α := ℝ) d₀)]
        · by_cases hi_last : i.val = ε + 1
          · have hi' : i = Fin.last (ε + 1) := Fin.ext hi_last; subst hi'
            rw [hrot_last, hzlast, hz0, areaForm_intToEuclidean_sub]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_natCast]
            nlinarith [hq_le.1, (Nat.cast_nonneg (α := ℝ) n)]
          · have hilt : i.val < ε + 1 := by have := i.isLt; omega
            let j : Fin ε := ⟨ε - i.val, by omega⟩
            rw [show z i = edgeRightVertexZ χ (j.val + 1) by
                  dsimp only [z, j]; rw [ite_eq_right hi0]; congr 1; omega,
              show z (finRotate nv i) = edgeRightVertexZ χ j.val by
                  dsimp only [z, j]; rw [hrot_lt i hilt, ite_eq_right (Nat.succ_ne_zero _)]
                  congr 1; omega]
            exact edgeRightVertexZ_halfPlane hmon h0 hn j hq)
    have hsum_mid : ∀ {α : Type} [AddCommMonoid α] (f : (Fin 2 → ℤ) → (Fin 2 → ℤ) → α),
        ∑ i : Fin ε, f (z i.succ.castSucc) (z (finRotate nv i.succ.castSucc)) =
        ∑ j : Fin ε, f (edgeRightVertexZ χ (j.val + 1)) (edgeRightVertexZ χ j.val) := fun f ↦
      Finset.sum_bij (fun i _ ↦ (⟨ε - 1 - i.val, by omega⟩ : Fin ε)) (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun j _ ↦ ⟨⟨ε - 1 - j.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun i _ ↦ by
          have hr := hrot_lt i.succ.castSucc (by simp)
          simp only [Fin.val_castSucc, Fin.val_succ] at hr
          dsimp only [z, Fin.val_castSucc, Fin.val_succ]
          rw [ite_eq_right (Nat.succ_ne_zero _), hr, ite_eq_right (Nat.succ_ne_zero _),
            show ε + 1 - (i.val + 1) = (ε - 1 - i.val) + 1 by omega,
            show ε + 1 - (i.val + 1 + 1) = ε - 1 - i.val by omega])
    have hrot0 : finRotate nv (0 : Fin (ε + 1)).castSucc = ⟨1, by omega⟩ :=
      Fin.ext (hrot_lt 0 (Nat.succ_pos ε))
    have htrap : ∑ i : Fin nv, ((z i 0 : ℝ) + (z (finRotate nv i) 0 : ℝ)) *
        ((z (finRotate nv i) 1 : ℝ) - (z i 1 : ℝ)) =
        2 * ∑ i : Fin ε, ((edgeN χ i * edgeMu χ i : ℕ) : ℝ) *
          ((∑ j ∈ Finset.Iio i, ((edgeN χ j : ℤ) * edgeM χ j : ℝ)) +
            ((edgeN χ i : ℤ) * edgeM χ i : ℝ) / 2) := by
      rw [← htrap_right, Fin.sum_univ_castSucc, Fin.sum_univ_succ, hrot_last, hrot0, hzlast,
        show (0 : Fin (ε + 1)).castSucc = 0 from rfl, hz0, hz1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, sub_self, mul_zero,
        zero_add, add_zero, zero_mul]
      exact hsum_mid (fun a b ↦ ((a 0 : ℝ) + (b 0 : ℝ)) * ((b 1 : ℝ) - (a 1 : ℝ)))
    have hgcd : (∑ i : Fin nv, (Int.gcd (z (finRotate nv i) 0 - z i 0)
          (z (finRotate nv i) 1 - z i 1) : ℤ)) =
        (∑ i : Fin ε, ((edgeN χ i * edgeMu χ i : ℕ) : ℤ)) +
          (∑ i : Fin ε, (edgeN χ i : ℤ) * (edgeM χ i + 1)) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, hrot_last, hrot0, hzlast,
        show (0 : Fin (ε + 1)).castSucc = 0 from rfl, hz0, hz1]
      have hmid : ∑ i : Fin ε, (Int.gcd (z (finRotate nv i.succ.castSucc) 0 - z i.succ.castSucc 0)
          (z (finRotate nv i.succ.castSucc) 1 - z i.succ.castSucc 1) : ℤ) =
          ∑ j : Fin ε, (edgeN χ j : ℤ) := by
        rw [hsum_mid (fun a b : Fin 2 → ℤ ↦ (Int.gcd (b 0 - a 0) (b 1 - a 1) : ℤ))]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hgcd_right j]
      have hg0 : (Int.gcd ((![(d₀ : ℤ), 0] : Fin 2 → ℤ) 0 - (![0, 0] : Fin 2 → ℤ) 0)
          ((![(d₀ : ℤ), 0] : Fin 2 → ℤ) 1 - (![0, 0] : Fin 2 → ℤ) 1) : ℤ) = d₀ := by
        simp [Int.gcd]
      have hglast : (Int.gcd ((![0, 0] : Fin 2 → ℤ) 0 - (![0, (n : ℤ)] : Fin 2 → ℤ) 0)
          ((![0, 0] : Fin 2 → ℤ) 1 - (![0, (n : ℤ)] : Fin 2 → ℤ) 1) : ℤ) = n := by
        simp [Int.gcd]
      rw [hmid, hg0, hglast, hsumN, hmul_add]; ring
    exact ⟨nv, z, poly, fun _ ↦ rfl, hspc, hhull, htrap, hgcd⟩

/-- Real Lebesgue volume of `S ⊆ ℝ²` is preserved by `EuclideanSpace.equiv (Fin 2) ℝ`. -/
theorem volume_real_euclidean_image (S : Set (Fin 2 → ℝ)) :
    volume.real ((EuclideanSpace.equiv (Fin 2) ℝ).symm '' S) = volume.real S := by
  have hpre : (EuclideanSpace.equiv (Fin 2) ℝ).symm '' S =
      (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹' S := by
    ext x; exact ⟨fun ⟨_, hy, hxy⟩ ↦ hxy ▸ hy, fun hx ↦ ⟨WithLp.ofLp x, hx, rfl⟩⟩
  have hm : volume ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹' S) = volume S :=
    (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage_emb
      (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.measurableEmbedding S
  rw [hpre]; simp only [Measure.real, hm]

/-- Horizontal-slice area formula for $P(\chi)$ when $\chi(x, y)$ is monic of degree $n \ge 1$ in
$y$ with $\chi(0, 0) \neq 0$:
$$\mathrm{Area}(P(\chi)) = \sum_{i=1}^\varepsilon n_i \mu_i
  \Big(\sum_{j < i} n_j m_j + \frac{n_i m_i}{2}\Big).$$ -/
theorem area_newtonPolygon {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) (hn : 1 ≤ (bivarPoly χ).natDegree) :
    volume.real (curveNewtonPolygon χ) =
      ∑ i : Fin (edgeCount χ), ((edgeN χ i * edgeMu χ i : ℕ) : ℝ) *
        ((∑ j ∈ Finset.Iio i, ((edgeN χ j : ℤ) * edgeM χ j : ℝ)) +
          ((edgeN χ i : ℤ) * edgeM χ i : ℝ) / 2) := by
  by_cases hx : ∃ s ∈ χ.support, 0 < s 0
  · obtain ⟨nv, z, poly, hz, hspc, hhull, htrap, _⟩ :=
      exists_strictlyPosConvex_latticePolygon hmon h0 hn hx
    rw [← volume_real_euclidean_image, ← hhull, hspc.measureReal_hull_eq_signedArea,
      Polygon.signedArea_stdPlaneOrientation_eq_trapezoid]
    have hsum_eq : ∑ i : Fin nv, (poly i 0 + poly (finRotate nv i) 0) *
          (poly (finRotate nv i) 1 - poly i 1) =
        ∑ i : Fin nv, ((z i 0 : ℝ) + (z (finRotate nv i) 0 : ℝ)) *
          ((z (finRotate nv i) 1 : ℝ) - (z i 1 : ℝ)) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [hz]
    rw [hsum_eq, htrap]; ring
  · push Not at hx
    have hsub : curveNewtonPolygon χ ⊆ {q : Fin 2 → ℝ | q 0 = 0} := by
      rw [curveNewtonPolygon_def, TauCeti.Toric.newtonPolygonHull_def]
      exact convexHull_min
        (fun q ⟨z, hz, hzq⟩ ↦ by
          obtain ⟨s, hs, rfl⟩ := (mem_curveSupport_iff χ z).mp hz
          rw [← hzq]; simp [Nat.eq_zero_of_le_zero (hx s hs)])
        (fun x hx' y hy' a b _ _ _ ↦ by
          simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx' hy' ⊢
          rw [hx', hy']; ring)
    have hmeas0 : volume (curveNewtonPolygon χ) = 0 := measure_mono_null hsub (by
      have hzero : ({q : Fin 2 → ℝ | q 0 = 0} : Set (Fin 2 → ℝ)) =
          Set.univ.pi (fun i : Fin 2 ↦ if i = 0 then ({0} : Set ℝ) else Set.univ) := by
        ext q; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
        exact ⟨fun h i ↦ by fin_cases i <;> simp [h], fun h ↦ by simpa using h 0⟩
      rw [hzero, MeasureTheory.volume_pi, Measure.pi_pi]; simp [Fin.prod_univ_two])
    have hc0 : ((bivarPoly χ).coeff 0).natDegree = 0 := Nat.eq_zero_of_le_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
        by_contra hne
        have hne' : χ.coeff (Finsupp.single 0 i) ≠ 0 := by
          rw [← coeff_bivarPoly_coeff]; simpa using hne
        have := hx _ (MvPolynomial.mem_support_iff.mpr hne'); simp at this; omega)
    have h0le : curveSlopes χ ⟨0, hn⟩ ≤ 0 := by
      have hQ1 := hsub (curveBoundaryVertex_mem_curveNewtonPolygon hmon h0 hn)
      have hQ1_0 : curveBoundaryVertex χ 1 0 = (curveSlopes χ ⟨0, hn⟩ : ℝ) := by
        simp only [curveBoundaryVertex_def, Matrix.cons_val_zero]
        rw [show Finset.univ.filter (fun j : Fin (bivarPoly χ).natDegree ↦ j.val < 1) =
            {⟨0, hn⟩} by ext j; simp [Fin.ext_iff], Finset.sum_singleton]
      rw [Set.mem_ofPred_eq, hQ1_0] at hQ1
      exact le_of_eq (Rat.cast_eq_zero.mp hQ1)
    have hnonpos : ∀ ℓ, curveSlopes χ ℓ ≤ 0 := fun ℓ ↦
      (antitone_curveSlopes hmon h0 (Fin.mk_le_mk.mpr (Nat.zero_le ℓ.val))).trans h0le
    have hsum0 : ∑ ℓ : Fin (bivarPoly χ).natDegree, curveSlopes χ ℓ = 0 := by
      rw [sum_curveSlopes_eq_natDegree hmon h0, hc0, Nat.cast_zero]
    have hall0 : ∀ ℓ : Fin (bivarPoly χ).natDegree, curveSlopes χ ℓ = 0 := fun ℓ ↦
      le_antisymm (hnonpos ℓ) (by
        by_contra hlt; push Not at hlt
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ)] at hsum0
        have := Finset.sum_nonpos (s := Finset.univ.erase ℓ) fun j _ ↦ hnonpos j; linarith)
    have hm0 : ∀ i : Fin (edgeCount χ), edgeM χ i = 0 := fun i ↦ by
      obtain ⟨ℓ, _, hℓ⟩ :=
        Finset.mem_image.mp (((curveSlopeSet χ).orderIsoOfFin (edgeCount_def χ).symm i.rev).2)
      simp [edgeM_def, show edgeSlope χ i = 0 from hℓ.symm.trans (hall0 ℓ)]
    simp [Measure.real, hmeas0, hm0]

/-- Root-wise area identity expressing $2\,\mathrm{Area}(P(\chi))$ in terms of the ordered slopes:
$$2\,\mathrm{Area}(P(\chi)) = 2 \sum_{\ell=0}^{n-1} (n - 1 - \ell)\, h_\ell +
  \sum_{\ell=0}^{n-1} h_\ell.$$ -/
theorem two_mul_area_newtonPolygon_eq_sum_slopes {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) (hn : 1 ≤ (bivarPoly χ).natDegree) :
    2 * volume.real (curveNewtonPolygon χ) =
      2 * (∑ ℓ : Fin (bivarPoly χ).natDegree,
          (((bivarPoly χ).natDegree - 1 - ℓ.val : ℕ) : ℝ) * (curveSlopes χ ℓ : ℝ)) +
        ∑ ℓ : Fin (bivarPoly χ).natDegree, (curveSlopes χ ℓ : ℝ) := by
  set n := (bivarPoly χ).natDegree; set ε := edgeCount χ; have hanti := edgeSlope_strictAnti χ
  rw [area_newtonPolygon hmon h0 hn]
  have hswap : 2 * (∑ i : Fin ε, ((edgeN χ i * edgeMu χ i : ℕ) : ℝ) *
        ((∑ j ∈ Finset.Iio i, ((edgeN χ j : ℤ) * edgeM χ j : ℝ)) +
          ((edgeN χ i : ℤ) * edgeM χ i : ℝ) / 2)) =
      ∑ j : Fin ε, ((edgeN χ j : ℤ) * edgeM χ j : ℝ) *
        (2 * (∑ i ∈ Finset.Ioi j, ((edgeN χ i * edgeMu χ i : ℕ) : ℝ)) +
          ((edgeN χ j * edgeMu χ j : ℕ) : ℝ)) := by
    have hcomm : (∑ i : Fin ε, ∑ j ∈ Finset.Iio i,
          2 * ((edgeN χ i * edgeMu χ i : ℕ) : ℝ) * ((edgeN χ j : ℤ) * edgeM χ j : ℝ)) =
        ∑ j : Fin ε, ∑ i ∈ Finset.Ioi j,
          2 * ((edgeN χ i * edgeMu χ i : ℕ) : ℝ) * ((edgeN χ j : ℤ) * edgeM χ j : ℝ) := by
      have hL : ∀ i : Fin ε, ∑ j ∈ Finset.Iio i,
            2 * ((edgeN χ i * edgeMu χ i : ℕ) : ℝ) * ((edgeN χ j : ℤ) * edgeM χ j : ℝ) =
          ∑ j : Fin ε, if j < i then
            2 * ((edgeN χ i * edgeMu χ i : ℕ) : ℝ) * ((edgeN χ j : ℤ) * edgeM χ j : ℝ) else 0 :=
        fun i ↦ by rw [← Finset.sum_filter]; congr 1; ext j; simp
      have hR : ∀ j : Fin ε, ∑ i ∈ Finset.Ioi j,
            2 * ((edgeN χ i * edgeMu χ i : ℕ) : ℝ) * ((edgeN χ j : ℤ) * edgeM χ j : ℝ) =
          ∑ i : Fin ε, if j < i then
            2 * ((edgeN χ i * edgeMu χ i : ℕ) : ℝ) * ((edgeN χ j : ℤ) * edgeM χ j : ℝ) else 0 :=
        fun j ↦ by rw [← Finset.sum_filter]; congr 1; ext i; simp
      simp_rw [hL, hR]; exact Finset.sum_comm
    have hsplit : 2 * (∑ i : Fin ε, ((edgeN χ i * edgeMu χ i : ℕ) : ℝ) *
          ((∑ j ∈ Finset.Iio i, ((edgeN χ j : ℤ) * edgeM χ j : ℝ)) +
            ((edgeN χ i : ℤ) * edgeM χ i : ℝ) / 2)) =
        (∑ i : Fin ε, ∑ j ∈ Finset.Iio i,
          2 * ((edgeN χ i * edgeMu χ i : ℕ) : ℝ) * ((edgeN χ j : ℤ) * edgeM χ j : ℝ)) +
        ∑ i : Fin ε, ((edgeN χ i * edgeMu χ i : ℕ) : ℝ) * ((edgeN χ i : ℤ) * edgeM χ i : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show 2 * (((edgeN χ i * edgeMu χ i : ℕ) : ℝ) *
          ((∑ j ∈ Finset.Iio i, ((edgeN χ j : ℤ) * edgeM χ j : ℝ)) +
            ((edgeN χ i : ℤ) * edgeM χ i : ℝ) / 2)) =
        (2 * ((edgeN χ i * edgeMu χ i : ℕ) : ℝ)) *
          (∑ j ∈ Finset.Iio i, ((edgeN χ j : ℤ) * edgeM χ j : ℝ)) +
        ((edgeN χ i * edgeMu χ i : ℕ) : ℝ) * ((edgeN χ i : ℤ) * edgeM χ i : ℝ) by ring,
        Finset.mul_sum]
    rw [hsplit, hcomm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinner : ∑ i ∈ Finset.Ioi j,
          2 * ((edgeN χ i * edgeMu χ i : ℕ) : ℝ) * ((edgeN χ j : ℤ) * edgeM χ j : ℝ) =
        ((edgeN χ j : ℤ) * edgeM χ j : ℝ) * (2 * ∑ i ∈ Finset.Ioi j,
          ((edgeN χ i * edgeMu χ i : ℕ) : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hinner]; ring
  rw [hswap]
  have hpart : (Finset.univ : Finset (Fin n)) =
      Finset.univ.biUnion (fun j : Fin ε ↦
        Finset.univ.filter fun ℓ : Fin n ↦ curveSlopes χ ℓ = edgeSlope χ j) := by
    have h := edgeFilter_eq_biUnion hmon h0 ε
    have hstart : edgeStartIdx χ ε = n := by
      unfold edgeStartIdx; rw [Finset.filter_true_of_mem (fun j _ ↦ j.isLt)]
      exact sum_edgeN_mul_edgeMu hmon h0
    rw [hstart, Finset.filter_true_of_mem (fun ℓ _ ↦ ℓ.isLt),
      Finset.filter_true_of_mem (fun j _ ↦ j.isLt)] at h
    exact h
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin ε)) : Set (Fin ε))
      (fun j ↦ Finset.univ.filter fun ℓ : Fin n ↦ curveSlopes χ ℓ = edgeSlope χ j) :=
    fun a _ b _ hab ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
      hab (hanti.injective (h1.symm.trans h2))
  have hrhs : 2 * (∑ ℓ : Fin n, ((n - 1 - ℓ.val : ℕ) : ℝ) * (curveSlopes χ ℓ : ℝ)) +
        ∑ ℓ : Fin n, (curveSlopes χ ℓ : ℝ) =
      ∑ ℓ : Fin n, (2 * ((n - 1 - ℓ.val : ℕ) : ℝ) + 1) * (curveSlopes χ ℓ : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrhs, hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set F := Finset.univ.filter fun ℓ : Fin n ↦ curveSlopes χ ℓ = edgeSlope χ j
  set s := edgeStartIdx χ j.val; set len := edgeN χ j * edgeMu χ j
  have hins : Finset.univ.filter (fun a : Fin ε ↦ a.val < j.val + 1) =
      insert j (Finset.univ.filter (fun a : Fin ε ↦ a.val < j.val)) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  have hs_step : edgeStartIdx χ (j.val + 1) = s + len := by
    unfold edgeStartIdx; rw [hins, Finset.sum_insert (by simp), add_comm]; rfl
  have hF_eq : F = Finset.univ.filter (fun ℓ : Fin n ↦ s ≤ ℓ.val ∧ ℓ.val < s + len) := by
    have h1 := edgeFilter_eq_biUnion hmon h0 j.val
    have h2 := edgeFilter_eq_biUnion hmon h0 (j.val + 1); rw [hs_step] at h2
    ext ℓ; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hℓ ↦ ?_, fun ⟨_, hlt⟩ ↦ ?_⟩
    · have h2' : ℓ ∈ Finset.univ.filter (fun t : Fin n ↦ t.val < s + len) := by
        rw [h2, hins, Finset.biUnion_insert, Finset.mem_union]
        exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ⟩)
      have h1' : ℓ ∉ Finset.univ.filter (fun t : Fin n ↦ t.val < s) := by
        rw [h1, Finset.mem_biUnion]; rintro ⟨a, ha, hfa⟩
        have hja := hanti.injective (hℓ.symm.trans (Finset.mem_filter.mp hfa).2)
        have := (Finset.mem_filter.mp ha).2; have := congrArg Fin.val hja; omega
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'; omega
    · have h2' : ℓ ∈ Finset.univ.filter (fun t : Fin n ↦ t.val < s + len) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      rw [h2, hins, Finset.biUnion_insert, Finset.mem_union, ← h1] at h2'
      exact h2'.elim (fun h ↦ (Finset.mem_filter.mp h).2)
        fun h ↦ by have := (Finset.mem_filter.mp h).2; omega
  have hsum_F : ∑ ℓ ∈ F, (2 * ((n - 1 - ℓ.val : ℕ) : ℝ) + 1) * (curveSlopes χ ℓ : ℝ) =
      (∑ ℓ ∈ F, (2 * ((n - 1 - ℓ.val : ℕ) : ℝ) + 1)) * (edgeSlope χ j : ℝ) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [(Finset.mem_filter.mp hℓ).2]
  have hs_le : s + len ≤ n := hs_step ▸
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (sum_edgeN_mul_edgeMu hmon h0).le
  have htail : ∑ i ∈ Finset.Ioi j, edgeN χ i * edgeMu χ i = n - (s + len) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun a : Fin ε ↦ a.val < j.val + 1) (fun a ↦ edgeN χ a * edgeMu χ a)
    rw [show Finset.univ.filter (fun a : Fin ε ↦ ¬a.val < j.val + 1) = Finset.Ioi j by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi,
        Fin.lt_def]; omega, sum_edgeN_mul_edgeMu hmon h0] at hsplit
    have : ∑ a ∈ Finset.univ.filter (fun a : Fin ε ↦ a.val < j.val + 1), edgeN χ a * edgeMu χ a =
        s + len := hs_step
    omega
  have harith : ∑ ℓ ∈ F, (2 * ((n - 1 - ℓ.val : ℕ) : ℝ) + 1) =
      (len : ℝ) * (2 * ((n - (s + len) : ℕ) : ℝ) + len) := by
    have hbij : ∑ ℓ ∈ F, (2 * ((n - 1 - ℓ.val : ℕ) : ℝ) + 1) =
        ∑ r ∈ Finset.range len, (2 * ((n - (s + len) : ℕ) : ℝ) + 2 * (r : ℝ) + 1) :=
      Finset.sum_bij (fun ℓ _ ↦ s + len - 1 - ℓ.val)
        (fun ℓ hℓ ↦ by rw [hF_eq, Finset.mem_filter] at hℓ; rw [Finset.mem_range]; omega)
        (fun a ha b hb hab ↦ by rw [hF_eq, Finset.mem_filter] at ha hb; exact Fin.ext (by omega))
        (fun r hr ↦ ⟨⟨s + len - 1 - r, by rw [Finset.mem_range] at hr; omega⟩, by
          rw [hF_eq, Finset.mem_filter]; rw [Finset.mem_range] at hr; dsimp only
          exact ⟨Finset.mem_univ _, by omega, by omega⟩, by
          rw [Finset.mem_range] at hr; dsimp only; omega⟩)
        (fun ℓ hℓ ↦ by
          rw [hF_eq, Finset.mem_filter] at hℓ
          rw [show n - 1 - ℓ.val = (n - (s + len)) + (s + len - 1 - ℓ.val) by omega, Nat.cast_add]
          ring)
    have hgauss : 2 * (∑ r ∈ Finset.range len, (r : ℝ)) + (len : ℝ) = (len : ℝ) * len := by
      induction len with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ]; push_cast; linear_combination ih
    rw [hbij]; simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]; linarith
  have htailR : (∑ i ∈ Finset.Ioi j, ((edgeN χ i * edgeMu χ i : ℕ) : ℝ)) =
      ((n - (s + len) : ℕ) : ℝ) := by exact_mod_cast htail
  have hμ : (edgeMu χ j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (edgeMu_pos χ j).ne'
  rw [hsum_F, edgeSlope_eq_div χ j, harith, htailR]; dsimp [len]; push_cast; field_simp [hμ]

/-- Boundary lattice-point count for $P(\chi)$ when $\chi$ is monic of degree $n \ge 1$ with
$\chi(0,0) \neq 0$ and $\chi$ depends nontrivially on $x$:
$$\#(\partial P(\chi) \cap \mathbb{Z}^2) =
  \sum_{i=1}^\varepsilon n_i \mu_i + \sum_{i=1}^\varepsilon n_i (m_i + 1).$$ -/
theorem boundary_latticePoints_newtonPolygon {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) (hn : 1 ≤ (bivarPoly χ).natDegree)
    (hx : ∃ s ∈ χ.support, 0 < s 0) :
    ((Polygon.latticePoints ((EuclideanSpace.equiv (Fin 2) ℝ).symm ''
        frontier (curveNewtonPolygon χ))).ncard : ℤ) =
      (∑ i : Fin (edgeCount χ), ((edgeN χ i * edgeMu χ i : ℕ) : ℤ)) +
      (∑ i : Fin (edgeCount χ), (edgeN χ i : ℤ) * (edgeM χ i + 1)) := by
  obtain ⟨nv, z, poly, hz, hspc, hhull, _, hgcd⟩ :=
    exists_strictlyPosConvex_latticePolygon hmon h0 hn hx
  have hfr : (EuclideanSpace.equiv (Fin 2) ℝ).symm '' frontier (curveNewtonPolygon χ) =
      frontier (poly.hull ℝ) := by
    rw [hhull]; exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toHomeomorph.image_frontier _
  rw [hfr, ncard_latticePoints_frontier_eq_sum_gcd hz hspc, Nat.cast_sum]
  exact hgcd

end EdgeInvariants

end Papers.arxiv_2410_03745
