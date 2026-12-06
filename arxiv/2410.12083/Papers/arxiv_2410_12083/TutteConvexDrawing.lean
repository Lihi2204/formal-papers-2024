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

public import PaperLib.Combinatorics.StructuralDecomposition.ConvexDrawingGraph
public import Papers.arxiv_2410_12083.TutteFaceConvexity

/-!
# Tutte's Convex Embedding Theorem

Completes the proof of Tutte's spring-embedding theorem (`tutte_convexDrawing`) for any
`3`-connected combinatorial planar map `M : PlanarMap H` with an arbitrary strictly convex
counterclockwise outer cycle `outerCycle M d_out`: using a signed ray-crossing identity over
strictly convex polygons, every interior face has pairwise disjoint open interior, the vertex
placement `ν` is injective, no vertex lies on any open edge, and distinct open edges are disjoint.
-/

public section

open SimpleGraph Complex Finset Set Equiv Equiv.Perm

namespace Papers.arxiv_2410_12083

/-! ### 1. Signed Ray-Crossing Identity on a Strictly Convex Polygon -/

section RayCrossing

variable {V : Type*}

/-- Signed ray-crossing indicator (`+1` on exit, `-1` on entry, `0` otherwise) for the open ray
`{p + t • d | t > 0}` crossing the open directed segment `(a, b)`. -/
private noncomputable def rayCrossSign (a b p d : ℂ) : ℤ := by
  classical
  exact if ∃ t : ℝ, 0 < t ∧ p + t • d ∈ openSegment ℝ a b then
    if cross2D (b - a) d < 0 then 1 else if 0 < cross2D (b - a) d then -1 else 0
  else 0

private lemma rayCrossSign_swap (a b p d : ℂ) :
    rayCrossSign b a p d = -rayCrossSign a b p d := by
  classical
  simp only [rayCrossSign, openSegment_symm]
  have hneg : cross2D (a - b) d = -cross2D (b - a) d := by
    rw [show a - b = -(b - a) by ring, cross2D_neg_left]
  rw [hneg]
  split_ifs <;> first | rfl | linarith

private lemma cross2D_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℂ) (v : ℂ) :
    cross2D (∑ i ∈ s, f i) v = ∑ i ∈ s, cross2D (f i) v := by
  induction s using Finset.cons_induction with
  | empty => simp [cross2D_zero_left]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, cross2D_add_left, ih]

private lemma sum_poly_edges_eq_zero {L : List V} (hL : 0 < L.length) (ν : V → ℂ) :
    ∑ i : Fin L.length,
      (ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ hL)) - ν L[i.val]) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  let σ : Equiv.Perm (Fin L.length) :=
    { toFun := fun i ↦ ⟨(i.val + 1) % L.length, Nat.mod_lt _ hL⟩
      invFun := fun i ↦ ⟨(i.val + L.length - 1) % L.length, Nat.mod_lt _ hL⟩
      left_inv := fun i ↦ Fin.ext (by
        dsimp only
        have hi := i.isLt
        by_cases h : i.val + 1 < L.length
        · rw [Nat.mod_eq_of_lt h,
            show i.val + 1 + L.length - 1 = i.val + L.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · have heq : i.val + 1 = L.length := by omega
          rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega)
      right_inv := fun i ↦ Fin.ext (by
        dsimp only
        have hi := i.isLt
        rw [Nat.mod_add_mod, show i.val + L.length - 1 + 1 = i.val + L.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]) }
  exact Equiv.sum_comp σ (fun i : Fin L.length ↦ ν L[i.val])

/-- **Single-Polygon Signed Ray-Crossing Identity**: for any strictly convex CCW polygon `L` and
any point `p` and direction `d ≠ 0` such that the line through `p` in direction `d` avoids all
vertices of `L`, `d` is not parallel to any edge of `L`, and `p` avoids all open edges of `L`,
the sum of `rayCrossSign` over all directed edges of `L` equals `1` if `p ∈ polyOpen ν L` and
`0` otherwise. -/
private lemma sum_rayCrossSign_eq_indicator {ν : V → ℂ} {L : List V}
    (hL : IsStrictConvexPoly ν L) {p d : ℂ} [Decidable (p ∈ polyOpen ν L)]
    (hvert : ∀ v ∈ L, cross2D d (ν v - p) ≠ 0)
    (hdir : ∀ i : Fin L.length,
      cross2D (ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by have := hL.1; omega))) - ν L[i.val])
        d ≠ 0)
    (hoff : ∀ i : Fin L.length,
      p ∉ openSegment ℝ (ν L[i.val])
        (ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by have := hL.1; omega))))) :
    ∑ i : Fin L.length,
      rayCrossSign (ν L[i.val])
        (ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by have := hL.1; omega)))) p d =
      if p ∈ polyOpen ν L then 1 else 0 := by
  classical
  have hlen3 : 3 ≤ L.length := hL.1
  have hLpos : 0 < L.length := by omega
  let a : Fin L.length → ℂ := fun i ↦ ν L[i.val]
  let b : Fin L.length → ℂ := fun i ↦ ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ hLpos))
  let e : Fin L.length → ℂ := fun i ↦ b i - a i
  let c : Fin L.length → ℝ := fun i ↦ cross2D (e i) (p - a i)
  let s : Fin L.length → ℝ := fun i ↦ cross2D (e i) d
  have hs_ne : ∀ i, s i ≠ 0 := hdir
  have hsum_s : ∑ i : Fin L.length, s i = 0 := by
    rw [← cross2D_sum_left, sum_poly_edges_eq_zero hLpos ν, cross2D_zero_left]
  let Pos : Finset (Fin L.length) := Finset.univ.filter fun i ↦ 0 < s i
  let Neg : Finset (Fin L.length) := Finset.univ.filter fun i ↦ s i < 0
  have hPos_ne : Pos.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall_neg : ∀ i : Fin L.length, s i < 0 := fun i ↦ by
      have hni : i ∉ Pos := by rw [hemp]; exact Finset.notMem_empty i
      simp only [Pos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hni
      exact lt_of_le_of_ne hni (hs_ne i)
    have hlt : ∑ i : Fin L.length, s i < 0 :=
      Finset.sum_neg (fun i _ ↦ hall_neg i) ⟨⟨0, hLpos⟩, Finset.mem_univ _⟩
    linarith
  have hNeg_ne : Neg.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall_pos : ∀ i : Fin L.length, 0 < s i := fun i ↦ by
      have hni : i ∉ Neg := by rw [hemp]; exact Finset.notMem_empty i
      simp only [Neg, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hni
      exact lt_of_le_of_ne hni (hs_ne i).symm
    have hgt : 0 < ∑ i : Fin L.length, s i :=
      Finset.sum_pos (fun i _ ↦ hall_pos i) ⟨⟨0, hLpos⟩, Finset.mem_univ _⟩
    linarith
  let tval : Fin L.length → ℝ := fun i ↦ -c i / s i
  let t_lo : ℝ := Pos.sup' hPos_ne tval
  let t_hi : ℝ := Neg.inf' hNeg_ne tval
  have hlin : ∀ (i : Fin L.length) (t : ℝ),
      cross2D (e i) (p + t • d - a i) = c i + t * s i := fun i t ↦ by
    have : p + t • d - a i = (p - a i) + t • d := by ring
    rw [this, cross2D_add_right, cross2D_smul_right]
  have hpos_le : ∀ {i : Fin L.length} {t : ℝ}, 0 < s i →
      (0 ≤ c i + t * s i ↔ tval i ≤ t) := fun {i t} hsi ↦ by
    dsimp only [tval]
    rw [div_le_iff₀ hsi]
    constructor <;> intro h <;> linarith
  have hpos_lt : ∀ {i : Fin L.length} {t : ℝ}, 0 < s i →
      (0 < c i + t * s i ↔ tval i < t) := fun {i t} hsi ↦ by
    dsimp only [tval]
    rw [div_lt_iff₀ hsi]
    constructor <;> intro h <;> linarith
  have hneg_le : ∀ {i : Fin L.length} {t : ℝ}, s i < 0 →
      (0 ≤ c i + t * s i ↔ t ≤ tval i) := fun {i t} hsi ↦ by
    dsimp only [tval]
    rw [le_div_iff_of_neg hsi]
    constructor <;> intro h <;> linarith
  have hneg_lt : ∀ {i : Fin L.length} {t : ℝ}, s i < 0 →
      (0 < c i + t * s i ↔ t < tval i) := fun {i t} hsi ↦ by
    dsimp only [tval]
    rw [lt_div_iff_of_neg hsi]
    constructor <;> intro h <;> linarith
  have hmem_cl : ∀ t : ℝ, p + t • d ∈ polyClosed ν L ↔ t_lo ≤ t ∧ t ≤ t_hi := fun t ↦ by
    simp only [mem_polyClosed_iff, t_lo, t_hi, Finset.sup'_le_iff, Finset.le_inf'_iff,
      Pos, Neg, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨fun i hi ↦ (hpos_le hi).mp ?_, fun j hj ↦ (hneg_le hj).mp ?_⟩
      · rw [← hlin i t]; exact h i
      · rw [← hlin j t]; exact h j
    · rintro ⟨h1, h2⟩ i
      change 0 ≤ cross2D (e i) (p + t • d - a i)
      rw [hlin i t]
      rcases lt_or_gt_of_ne (hs_ne i) with hlt | hgt
      · exact (hneg_le hlt).mpr (h2 i hlt)
      · exact (hpos_le hgt).mpr (h1 i hgt)
  have hmem_open0 : p ∈ polyOpen ν L ↔ t_lo < 0 ∧ 0 < t_hi := by
    simp only [mem_polyOpen_iff, t_lo, t_hi, Finset.sup'_lt_iff, Finset.lt_inf'_iff,
      Pos, Neg, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨fun i hi ↦ (hpos_lt hi).mp ?_, fun j hj ↦ (hneg_lt hj).mp ?_⟩
      · simpa only [zero_mul, add_zero] using h i
      · simpa only [zero_mul, add_zero] using h j
    · rintro ⟨h1, h2⟩ i
      rcases lt_or_gt_of_ne (hs_ne i) with hlt | hgt
      · simpa only [zero_mul, add_zero] using (hneg_lt hlt).mpr (h2 i hlt)
      · simpa only [zero_mul, add_zero] using (hpos_lt hgt).mpr (h1 i hgt)
  have hhit_iff : ∀ (i : Fin L.length) (t : ℝ),
      p + t • d ∈ openSegment ℝ (a i) (b i) ↔ t = tval i ∧ t_lo ≤ t ∧ t ≤ t_hi := fun i t ↦ by
    constructor
    · intro hmem
      have hcr0 : cross2D (e i) (p + t • d - a i) = 0 := by
        rcases hmem with ⟨u, v, _, _, huv, hEq⟩
        have hsub : (u • a i + v • b i) - a i = v • e i := by
          have h1 : a i = (u + v) • a i := by rw [huv, one_smul]
          rw [add_smul] at h1
          calc u • a i + v • b i - a i
              = u • a i + v • b i - (u • a i + v • a i) := by rw [← h1]
            _ = v • (b i - a i) := by rw [smul_sub]; abel
        rw [← hEq, hsub, cross2D_smul_right, cross2D_self, mul_zero]
      rw [hlin] at hcr0
      have ht_eq : t = tval i := by
        dsimp only [tval]; rw [eq_div_iff (hs_ne i)]; linarith
      have hcl : p + t • d ∈ polyClosed ν L := by
        intro j
        by_cases hji : j = i
        · subst hji; rw [hlin]; linarith
        · exact (hL.cross2D_pos_of_mem_openSegment_edge i j hji hmem).le
      exact ⟨ht_eq, (hmem_cl t).mp hcl⟩
    · rintro ⟨rfl, h1, h2⟩
      have hcl : p + tval i • d ∈ polyClosed ν L := (hmem_cl (tval i)).mpr ⟨h1, h2⟩
      have hcr0 : cross2D (e i) (p + tval i • d - a i) = 0 := by
        rw [hlin]; dsimp only [tval]; field_simp [hs_ne i]; ring
      have hseg := hL.mem_segment_of_cross2D_eq_zero hcl i hcr0
      rcases hseg with ⟨u, v, hu, hv, huv, hEq⟩
      have hu_ne : u ≠ 0 := by
        rintro rfl
        have hv1 : v = 1 := by linarith
        rw [hv1, zero_smul, zero_add, one_smul] at hEq
        have hcr : cross2D d (b i - p) = 0 := by
          dsimp only [b]
          rw [hEq, add_sub_cancel_left, cross2D_smul_right, cross2D_self, mul_zero]
        exact hvert _ (List.getElem_mem _) hcr
      have hv_ne : v ≠ 0 := by
        rintro rfl
        have hu1 : u = 1 := by linarith
        rw [hu1, zero_smul, add_zero, one_smul] at hEq
        have hcr : cross2D d (a i - p) = 0 := by
          dsimp only [a]
          rw [hEq, add_sub_cancel_left, cross2D_smul_right, cross2D_self, mul_zero]
        exact hvert _ (List.getElem_mem _) hcr
      exact ⟨u, v, lt_of_le_of_ne hu hu_ne.symm, lt_of_le_of_ne hv hv_ne.symm, huv, hEq⟩
  -- Case split on `t_lo ≤ t_hi` vs `t_hi < t_lo`.
  by_cases hle : t_lo ≤ t_hi
  · obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hPos_ne tval
    obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.exists_mem_eq_inf' hNeg_ne tval
    have hi₀_pos : 0 < s i₀ := (Finset.mem_filter.mp hi₀_mem).2
    have hj₀_neg : s j₀ < 0 := (Finset.mem_filter.mp hj₀_mem).2
    have hij_ne : i₀ ≠ j₀ := fun h ↦ by rw [h] at hi₀_pos; linarith
    have hhit_i₀ : p + t_lo • d ∈ openSegment ℝ (a i₀) (b i₀) :=
      (hhit_iff i₀ t_lo).mpr ⟨hi₀_eq, le_rfl, hle⟩
    have hhit_j₀ : p + t_hi • d ∈ openSegment ℝ (a j₀) (b j₀) :=
      (hhit_iff j₀ t_hi).mpr ⟨hj₀_eq, hle, le_rfl⟩
    have hstrict_lo : ∀ k : Fin L.length, k ≠ i₀ → 0 < c k + t_lo * s k := fun k hk ↦ by
      rw [← hlin]; exact hL.cross2D_pos_of_mem_openSegment_edge i₀ k hk hhit_i₀
    have hstrict_hi : ∀ k : Fin L.length, k ≠ j₀ → 0 < c k + t_hi * s k := fun k hk ↦ by
      rw [← hlin]; exact hL.cross2D_pos_of_mem_openSegment_edge j₀ k hk hhit_j₀
    have hlt_lh : t_lo < t_hi := by
      have h := (hneg_lt hj₀_neg).mp (hstrict_lo j₀ hij_ne.symm)
      rwa [← hj₀_eq] at h
    have hlo_ne0 : t_lo ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul, add_zero] at hhit_i₀; exact hoff i₀ hhit_i₀
    have hhi_ne0 : t_hi ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul, add_zero] at hhit_j₀; exact hoff j₀ hhit_j₀
    have hother_zero : ∀ k : Fin L.length, k ∉ ({i₀, j₀} : Finset (Fin L.length)) →
        rayCrossSign (a k) (b k) p d = 0 := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp only [rayCrossSign]
      rw [ite_eq_right_iff]
      rintro ⟨t, -, ht_mem⟩
      obtain ⟨rfl, ht1, ht2⟩ := (hhit_iff k t).mp ht_mem
      rcases lt_or_gt_of_ne (hs_ne k) with hneg | hpos
      · have := (hneg_lt hneg).mp (hstrict_hi k hk.2); linarith
      · have := (hpos_lt hpos).mp (hstrict_lo k hk.1); linarith
    have hsum_pair :
        ∑ i : Fin L.length, rayCrossSign (a i) (b i) p d =
          rayCrossSign (a i₀) (b i₀) p d + rayCrossSign (a j₀) (b j₀) p d := by
      rw [← Finset.sum_subset (Finset.subset_univ ({i₀, j₀} : Finset (Fin L.length)))
        (fun k _ hk ↦ hother_zero k hk), Finset.sum_pair hij_ne]
    have hterm_i₀ : rayCrossSign (a i₀) (b i₀) p d = if 0 < t_lo then -1 else 0 := by
      simp only [rayCrossSign]
      have hex_iff : (∃ t : ℝ, 0 < t ∧ p + t • d ∈ openSegment ℝ (a i₀) (b i₀)) ↔ 0 < t_lo := by
        constructor
        · rintro ⟨t, ht0, hmem⟩
          obtain ⟨rfl, -, -⟩ := (hhit_iff i₀ t).mp hmem
          change 0 < Pos.sup' hPos_ne tval
          rw [hi₀_eq]; exact ht0
        · intro hpos; exact ⟨t_lo, hpos, hhit_i₀⟩
      have hi₀_pos' : 0 < cross2D (b i₀ - a i₀) d := hi₀_pos
      by_cases hpos : 0 < t_lo
      · simp only [hex_iff.mpr hpos, hpos, not_lt_of_gt hi₀_pos', hi₀_pos', ↓reduceIte]
      · simp only [mt hex_iff.mp hpos, hpos, ↓reduceIte]
    have hterm_j₀ : rayCrossSign (a j₀) (b j₀) p d = if 0 < t_hi then 1 else 0 := by
      simp only [rayCrossSign]
      have hex_iff : (∃ t : ℝ, 0 < t ∧ p + t • d ∈ openSegment ℝ (a j₀) (b j₀)) ↔ 0 < t_hi := by
        constructor
        · rintro ⟨t, ht0, hmem⟩
          obtain ⟨rfl, -, -⟩ := (hhit_iff j₀ t).mp hmem
          change 0 < Neg.inf' hNeg_ne tval
          rw [hj₀_eq]; exact ht0
        · intro hpos; exact ⟨t_hi, hpos, hhit_j₀⟩
      have hj₀_neg' : cross2D (b j₀ - a j₀) d < 0 := hj₀_neg
      by_cases hpos : 0 < t_hi
      · simp only [hex_iff.mpr hpos, hpos, hj₀_neg', ↓reduceIte]
      · simp only [mt hex_iff.mp hpos, hpos, ↓reduceIte]
    change ∑ i : Fin L.length, rayCrossSign (a i) (b i) p d = _
    rw [hsum_pair, hterm_i₀, hterm_j₀]
    simp only [hmem_open0]
    rcases lt_or_gt_of_ne hlo_ne0 with hlo_neg | hlo_pos <;>
      rcases lt_or_gt_of_ne hhi_ne0 with hhi_neg | hhi_pos
    · simp [not_lt_of_gt hlo_neg, not_lt_of_gt hhi_neg]
    · simp [not_lt_of_gt hlo_neg, hlo_neg, hhi_pos]
    · linarith
    · simp [hlo_pos, not_lt_of_gt hlo_pos, hhi_pos]
  · push Not at hle
    have hnot_open : p ∉ polyOpen ν L := by
      rw [hmem_open0]; rintro ⟨h1, h2⟩; linarith
    simp only [hnot_open, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    change rayCrossSign (a i) (b i) p d = 0
    simp only [rayCrossSign]
    rw [ite_eq_right_iff]
    rintro ⟨t, -, hmem⟩
    obtain ⟨-, h1, h2⟩ := (hhit_iff i t).mp hmem
    linarith

end RayCrossing

/-! ### 2. Degree-1 Covering Identity and `SimpleGraph.ConvexDrawing` via Tutte's Embedding -/

section TutteConvexDrawing

variable {V : Type*}

/-- Every nonempty open set in `ℂ` contains a point avoiding a finite set of points and a finite
family of lines. -/
private lemma exists_mem_open_notMem_lines {U : Set ℂ} (hUopen : IsOpen U) (hUne : U.Nonempty)
    {ι : Type*} [Finite ι] (p₀ d : ι → ℂ) (hd : ∀ i, d i ≠ 0) :
    ∃ z ∈ U, ∀ i : ι, cross2D (d i) (z - p₀ i) ≠ 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨z₀, hz₀⟩ := hUne
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hUopen z₀ hz₀
  obtain ⟨θ, _, hθ⟩ := exists_angle_in_Ioo_cross2D_ne_zero (a := 0) (b := 1) zero_lt_one
    (Finset.univ.image d)
  let w : ℂ := Complex.exp (θ * I)
  have hw_norm : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hwd : ∀ i : ι, cross2D (d i) w ≠ 0 := fun i ↦ by
    rw [cross2D_skew]
    exact neg_ne_zero.mpr (hθ (d i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) (hd i))
  let bad : Finset ℝ := Finset.univ.image fun i : ι ↦
    -cross2D (d i) (z₀ - p₀ i) / cross2D (d i) w
  obtain ⟨t, htIoo, htnot⟩ := ((Set.Ioo_infinite (show -(r / 2) < r / 2 by linarith)).sdiff
    bad.finite_toSet).nonempty
  refine ⟨z₀ + t • w, hrball ?_, fun i hzero ↦ ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hw_norm, mul_one,
      Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [htIoo.1], by linarith [htIoo.2]⟩
  · have hlin : cross2D (d i) (z₀ - p₀ i) + t * cross2D (d i) w = 0 := by
      rw [show z₀ + t • w - p₀ i = (z₀ - p₀ i) + t • w by ring, cross2D_add_right,
        cross2D_smul_right] at hzero
      exact hzero
    have ht_eq : t = -cross2D (d i) (z₀ - p₀ i) / cross2D (d i) w := by
      field_simp [hwd i]; linarith
    exact htnot (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ht_eq.symm⟩))

/-- Stepping from a vertex `v = L[k]` of a strictly convex polygon `L` along any direction `u`
strictly inside the corner cone at `v` enters `polyOpen ν L` for all sufficiently small `ε > 0`. -/
private lemma exists_small_step_mem_polyOpen_at_vertex {ν : V → ℂ} {L : List V}
    (hL : IsStrictConvexPoly ν L) {k : ℕ} (hk : k < L.length) {u : ℂ}
    (h1 : 0 < cross2D (ν (L[(k + 1) % L.length]'(Nat.mod_lt _ (by have := hL.1; omega))) -
        ν L[k]) u)
    (h2 : 0 < cross2D u (ν (L[(k + L.length - 1) % L.length]'(Nat.mod_lt _
        (by have := hL.1; omega))) - ν L[k])) :
    ∃ r > 0, ∀ ε : ℝ, 0 < ε → ε < r → ν L[k] + ε • u ∈ polyOpen ν L := by
  classical
  have hlen3 : 3 ≤ L.length := hL.1
  have hLpos : 0 < L.length := by omega
  let k_prev : Fin L.length := ⟨(k + L.length - 1) % L.length, Nat.mod_lt _ hLpos⟩
  let kf : Fin L.length := ⟨k, hk⟩
  have hk_prev_succ : (k_prev.val + 1) % L.length = k := by
    change ((k + L.length - 1) % L.length + 1) % L.length = k
    rw [Nat.mod_add_mod, show k + L.length - 1 + 1 = k + L.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  have hper_edge : ∀ i : Fin L.length, ∃ r_i > 0, ∀ ε : ℝ, 0 < ε → ε < r_i →
      0 < cross2D (ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ hLpos)) - ν L[i.val])
        (ν L[k] + ε • u - ν L[i.val]) := by
    intro i
    by_cases hi1 : i = kf
    · subst hi1
      refine ⟨1, zero_lt_one, fun ε hε _ ↦ ?_⟩
      simpa only [kf, add_sub_cancel_left, cross2D_smul_right] using mul_pos hε h1
    · by_cases hi2 : i = k_prev
      · subst hi2
        refine ⟨1, zero_lt_one, fun ε hε _ ↦ ?_⟩
        have hstep : L[(k_prev.val + 1) % L.length]'(Nat.mod_lt _ hLpos) = L[k] := by
          simp only [hk_prev_succ]
        rw [hstep]
        have hsub : ν L[k] + ε • u - ν L[k_prev.val] =
            (ν L[k] - ν L[k_prev.val]) + ε • u := by ring
        rw [hsub, cross2D_add_right, cross2D_self, zero_add, cross2D_smul_right]
        have heq : cross2D (ν L[k] - ν L[k_prev.val]) u = cross2D u (ν L[k_prev.val] - ν L[k]) := by
          rw [show ν L[k] - ν L[k_prev.val] = -(ν L[k_prev.val] - ν L[k]) by ring,
            cross2D_neg_left, cross2D_skew, neg_neg]
        rw [heq]; exact mul_pos hε h2
      · have hkn : k ≠ (i.val + 1) % L.length := by
          intro h
          have : i.val = k_prev.val := by
            dsimp only [k_prev]
            have hi := i.isLt
            by_cases hlt : i.val + 1 < L.length
            · rw [Nat.mod_eq_of_lt hlt] at h
              rw [show k + L.length - 1 = i.val + L.length by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt hi]
            · have heq : i.val + 1 = L.length := by omega
              rw [heq, Nat.mod_self] at h
              rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          exact hi2 (Fin.ext this)
        have hpos := hL.2.2 i kf (Ne.symm hi1) hkn
        set e_i := ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ hLpos)) - ν L[i.val]
        set c_i := cross2D e_i (ν L[k] - ν L[i.val])
        set s_i := cross2D e_i u
        refine ⟨c_i / (|s_i| + 1), div_pos hpos (by positivity), fun ε hε hεr ↦ ?_⟩
        rw [show ν L[k] + ε • u - ν L[i.val] = (ν L[k] - ν L[i.val]) + ε • u by ring,
          cross2D_add_right, cross2D_smul_right]
        have hbound : ε * (|s_i| + 1) < c_i := (lt_div_iff₀ (by positivity)).mp hεr
        have hle : ε * (-s_i) ≤ ε * |s_i| :=
          mul_le_mul_of_nonneg_left (neg_le_abs s_i) hε.le
        nlinarith
  let rfun : Fin L.length → ℝ := fun i ↦ (hper_edge i).choose
  have huniv_ne : (Finset.univ : Finset (Fin L.length)).Nonempty := ⟨kf, Finset.mem_univ _⟩
  refine ⟨Finset.univ.inf' huniv_ne rfun,
    (Finset.lt_inf'_iff huniv_ne).mpr fun i _ ↦ (hper_edge i).choose_spec.1,
    fun ε hε hεr i ↦ (hper_edge i).choose_spec.2 ε hε
      (lt_of_lt_of_le hεr (Finset.inf'_le rfun (Finset.mem_univ i)))⟩

/-- Stepping from a point `q ∈ openSegment ℝ (ν L[k]) (ν L[(k+1)%len])` on an edge of a strictly
convex polygon `L` along any direction `u` with `0 < cross2D (ν L[k+1] - ν L[k]) u` enters
`polyOpen ν L` for all sufficiently small `ε > 0`. -/
private lemma exists_small_step_mem_polyOpen_at_edge {ν : V → ℂ} {L : List V}
    (hL : IsStrictConvexPoly ν L) (k : Fin L.length) {q u : ℂ}
    (hq : q ∈ openSegment ℝ (ν L[k.val])
      (ν (L[(k.val + 1) % L.length]'(Nat.mod_lt _ (by have := hL.1; omega)))))
    (hu : 0 < cross2D (ν (L[(k.val + 1) % L.length]'(Nat.mod_lt _ (by have := hL.1; omega))) -
        ν L[k.val]) u) :
    ∃ r > 0, ∀ ε : ℝ, 0 < ε → ε < r → q + ε • u ∈ polyOpen ν L := by
  classical
  have hlen3 : 3 ≤ L.length := hL.1
  have hLpos : 0 < L.length := by omega
  have hper_edge : ∀ i : Fin L.length, ∃ r_i > 0, ∀ ε : ℝ, 0 < ε → ε < r_i →
      0 < cross2D (ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ hLpos)) - ν L[i.val])
        (q + ε • u - ν L[i.val]) := by
    intro i
    by_cases hik : i = k
    · subst hik
      refine ⟨1, zero_lt_one, fun ε hε _ ↦ ?_⟩
      have hq0 : cross2D (ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ hLpos)) - ν L[i.val])
          (q - ν L[i.val]) = 0 := by
        rcases hq with ⟨a, b, _, _, hab, hEq⟩
        have hsub : q - ν L[i.val] =
            b • (ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ hLpos)) - ν L[i.val]) := by
          have h1 : ν L[i.val] = (a + b) • ν L[i.val] := by rw [hab, one_smul]
          rw [add_smul] at h1; rw [← hEq, smul_sub]
          calc a • ν L[i.val] + b • ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ hLpos)) - ν L[i.val]
              = a • ν L[i.val] + b • ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ hLpos)) -
                (a • ν L[i.val] + b • ν L[i.val]) := by rw [← h1]
            _ = _ := by abel
        rw [hsub, cross2D_smul_right, cross2D_self, mul_zero]
      rw [show q + ε • u - ν L[i.val] = (q - ν L[i.val]) + ε • u by ring,
        cross2D_add_right, hq0, zero_add, cross2D_smul_right]
      exact mul_pos hε hu
    · have hpos := hL.cross2D_pos_of_mem_openSegment_edge k i hik hq
      set e_i := ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ hLpos)) - ν L[i.val]
      set c_i := cross2D e_i (q - ν L[i.val])
      set s_i := cross2D e_i u
      refine ⟨c_i / (|s_i| + 1), div_pos hpos (by positivity), fun ε hε hεr ↦ ?_⟩
      rw [show q + ε • u - ν L[i.val] = (q - ν L[i.val]) + ε • u by ring,
        cross2D_add_right, cross2D_smul_right]
      have hbound : ε * (|s_i| + 1) < c_i := (lt_div_iff₀ (by positivity)).mp hεr
      have hle : ε * (-s_i) ≤ ε * |s_i| :=
        mul_le_mul_of_nonneg_left (neg_le_abs s_i) hε.le
      nlinarith
  let rfun : Fin L.length → ℝ := fun i ↦ (hper_edge i).choose
  have huniv_ne : (Finset.univ : Finset (Fin L.length)).Nonempty := ⟨k, Finset.mem_univ _⟩
  refine ⟨Finset.univ.inf' huniv_ne rfun,
    (Finset.lt_inf'_iff huniv_ne).mpr fun i _ ↦ (hper_edge i).choose_spec.1,
    fun ε hε hεr i ↦ (hper_edge i).choose_spec.2 ε hε
      (lt_of_lt_of_le hεr (Finset.inf'_le rfun (Finset.mem_univ i)))⟩

/-- Every `3`-vertex-connected graph is `2`-vertex-connected. -/
private lemma isVertexConnected_two_of_three {H : SimpleGraph V}
    (h3 : H.IsVertexConnected 3) : H.IsVertexConnected 2 := by
  rw [isVertexConnected_iff] at h3 ⊢
  exact ⟨le_trans (by decide) h3.1, fun _ hs ↦ h3.2 (lt_trans hs (by decide))⟩

/-- The Tutte harmonic extension preserves strict convexity on the outer boundary cycle. -/
private lemma tuttePos_outer_isStrictConvexPoly [Fintype V] {H : SimpleGraph V}
    (hconn : H.Connected) {outer : List V} (hout_ne : outer ≠ []) {ν₀ : V → ℂ}
    (hout_conv : IsStrictConvexPoly ν₀ outer) :
    IsStrictConvexPoly (tuttePos H hconn outer hout_ne ν₀) outer := by
  refine ⟨hout_conv.1, hout_conv.2.1, fun i j h1 h2 ↦ ?_⟩
  rw [tuttePos_eq_of_mem H hconn outer hout_ne ν₀ (List.getElem_mem _),
    tuttePos_eq_of_mem H hconn outer hout_ne ν₀ (List.getElem_mem _),
    tuttePos_eq_of_mem H hconn outer hout_ne ν₀ (List.getElem_mem _)]
  exact hout_conv.2.2 i j h1 h2

private lemma tuttePos_full_setup [Fintype V] {H : SimpleGraph V}
    (h3 : H.IsVertexConnected 3) (M : PlanarMap H) (d_out : H.Dart)
    {ν₀ : V → ℂ} (hout_conv : IsStrictConvexPoly ν₀ (outerCycle M d_out)) :
    let hconn := h3.connected (by decide)
    have hout_ne : outerCycle M d_out ≠ [] := fun h ↦ by have := hout_conv.1; simp [h] at this
    let ν := tuttePos H hconn (outerCycle M d_out) hout_ne ν₀
    H.IsVertexConnected 2 ∧ H.IsCycleList (outerCycle M d_out) ∧
      (∀ w ∈ outerCycle M d_out, ν w = ν₀ w) ∧
      IsStrictConvexPoly ν (outerCycle M d_out) ∧
      (∀ F ∈ interiorFaces M d_out, H.IsCycleList F) ∧
      (∀ F ∈ interiorFaces M d_out, IsStrictConvexPoly ν F) := by
  have hconn := h3.connected (by decide)
  have h2 := isVertexConnected_two_of_three h3
  have hout_ne : outerCycle M d_out ≠ [] := fun h ↦ by have := hout_conv.1; simp [h] at this
  exact ⟨h2, isCycleList_outerCycle h2 M d_out,
    fun w hw ↦ tuttePos_eq_of_mem H hconn (outerCycle M d_out) hout_ne ν₀ hw,
    tuttePos_outer_isStrictConvexPoly hconn hout_ne hout_conv,
    fun _ hF ↦ faceCycle_eq_of_mem_interiorFaces h2 M d_out hF,
    tuttePos_interiorFaces_convex h3 M d_out hout_conv⟩

/-- Pairwise disjointness of the open interiors of distinct interior faces of a Tutte harmonic
embedding. -/
private lemma tuttePos_polyOpen_disjoint [Fintype V] {H : SimpleGraph V}
    (h3 : H.IsVertexConnected 3) (M : PlanarMap H) (d_out : H.Dart)
    {ν₀ : V → ℂ} (hout_conv : IsStrictConvexPoly ν₀ (outerCycle M d_out)) :
    let hconn := h3.connected (by decide)
    have hout_ne : outerCycle M d_out ≠ [] := fun h ↦ by have := hout_conv.1; simp [h] at this
    let ν := tuttePos H hconn (outerCycle M d_out) hout_ne ν₀
    ∀ F₁ ∈ interiorFaces M d_out, ∀ F₂ ∈ interiorFaces M d_out, F₁ ≠ F₂ →
      Disjoint (polyOpen ν F₁) (polyOpen ν F₂) := by
  classical
  dsimp only
  obtain ⟨h2, hout_cyc, hν_eq, hconv_ν, hfaces_cyc, hfaces_conv⟩ :=
    tuttePos_full_setup h3 M d_out hout_conv
  set outer := outerCycle M d_out; let faces := interiorFaces M d_out
  set ν := tuttePos H (h3.connected (by decide)) outer
    (fun h ↦ by have := hout_conv.1; simp [h] at this) ν₀
  have hinc_outer := interiorFaces_inc_outer h2 M d_out
  have hinc_inner := interiorFaces_inc_inner h2 M d_out
  have hadj_ne : ∀ ⦃u v : V⦄, H.Adj u v → ν u ≠ ν v :=
    fun _ _ h ↦ tuttePos_adj_ne h3 M hout_cyc hout_conv h
  -- Step 1: Degree-1 covering identity off vertices and open edge segments!
  have hsum_ind : ∀ p : ℂ,
      (∀ v : V, p ≠ ν v) →
      (∀ ⦃u v : V⦄, H.Adj u v → p ∉ openSegment ℝ (ν u) (ν v)) →
      ∑ F ∈ faces, (if p ∈ polyOpen ν F then (1 : ℤ) else 0) =
        if p ∈ polyOpen ν outer then 1 else 0 := by
    intro p hpv hpe
    -- Choose direction `d` avoiding all vertex rays `ν v - p` and all edge vectors `ν v - ν u`.
    let dirs : Finset ℂ :=
      (Finset.univ.image fun v : V ↦ ν v - p) ∪
      ((Finset.univ : Finset H.Dart).image fun e : H.Dart ↦ ν e.snd - ν e.fst)
    obtain ⟨θ, _, hθ⟩ := exists_angle_in_Ioo_cross2D_ne_zero (a := 0) (b := 1) zero_lt_one dirs
    let d : ℂ := Complex.exp (θ * I)
    have hd_vert : ∀ v : V, cross2D d (ν v - p) ≠ 0 := fun v ↦
      hθ (ν v - p) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
        (sub_ne_zero.mpr (hpv v).symm)
    have hd_edge : ∀ e : H.Dart, cross2D (ν e.snd - ν e.fst) d ≠ 0 := fun e ↦ by
      rw [cross2D_skew, neg_ne_zero]
      exact hθ (ν e.snd - ν e.fst)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
        (sub_ne_zero.mpr (hadj_ne e.adj).symm)
    -- Apply single-polygon identity to every `F ∈ faces` and to `outer`.
    have hF_eq : ∀ (F : List V) (hF : F ∈ faces),
        (if p ∈ polyOpen ν F then (1 : ℤ) else 0) =
          ∑ i : Fin F.length,
            rayCrossSign (ν F[i.val])
              (ν (F[(i.val + 1) % F.length]'(Nat.mod_lt _
                (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)))) p d := by
      intro F hF
      have hconv := hfaces_conv F hF
      have hcyc := hfaces_cyc F hF
      refine (sum_rayCrossSign_eq_indicator hconv
        (fun v _ ↦ hd_vert v)
        (fun i ↦ hd_edge ⟨(F[i.val], F[(i.val + 1) % F.length]'(Nat.mod_lt _
          (by have := hconv.1; omega))), (isCycleList_iff.mp hcyc).2.2 i⟩)
        (fun i ↦ hpe ((isCycleList_iff.mp hcyc).2.2 i))).symm
    have hlen_out : 3 ≤ outer.length := hconv_ν.1
    have hout_eq :
        (if p ∈ polyOpen ν outer then (1 : ℤ) else 0) =
          ∑ i : Fin outer.length,
            rayCrossSign (ν outer[i.val])
              (ν (outer[(i.val + 1) % outer.length]'(Nat.mod_lt _ (by omega))))
              p d :=
      (sum_rayCrossSign_eq_indicator hconv_ν
        (fun v _ ↦ hd_vert v)
        (fun i ↦ hd_edge ⟨(outer[i.val], outer[(i.val + 1) % outer.length]'(Nat.mod_lt _
          (by omega))), (isCycleList_iff.mp hout_cyc).2.2 i⟩)
        (fun i ↦ hpe ((isCycleList_iff.mp hout_cyc).2.2 i))).symm
    -- Reindex `∑ F ∈ faces, ∑ i : Fin F.length` onto `{e : H.Dart | ¬ M.SameFace e d_out}`.
    let D_int : Finset H.Dart := Finset.univ.filter fun e : H.Dart ↦ ¬ M.SameFace e d_out
    have hsum_faces :
        ∑ F ∈ faces, (if p ∈ polyOpen ν F then (1 : ℤ) else 0) =
          ∑ e ∈ D_int, rayCrossSign (ν e.fst) (ν e.snd) p d := by
      rw [← Finset.sum_attach faces, Finset.sum_congr rfl fun F _ ↦ hF_eq F.1 F.2]
      rw [← Finset.sum_sigma (faces.attach) (fun F ↦ (Finset.univ : Finset (Fin F.1.length)))
        (fun x ↦ rayCrossSign (ν x.1.1[x.2.val])
          (ν (x.1.1[(x.2.val + 1) % x.1.1.length]'(Nat.mod_lt _
            (Nat.lt_of_le_of_lt (Nat.zero_le _) x.2.isLt)))) p d)]
      refine Finset.sum_bij
        (fun x _ ↦ ⟨(x.1.1[x.2.val],
          x.1.1[(x.2.val + 1) % x.1.1.length]'(Nat.mod_lt _
            (by have := (hfaces_conv x.1.1 x.1.2).1; omega))),
          (isCycleList_iff.mp (hfaces_cyc x.1.1 x.1.2)).2.2 x.2⟩)
        ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · rintro ⟨⟨F, hF⟩, i⟩ _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases (mem_interiorFaces_iff M d_out F).mp hF with ⟨q, hqne, rfl⟩
        have hdir : hasDirEdge (faceCycle M q.out) (faceCycle M q.out)[i.val]
            ((faceCycle M q.out)[(i.val + 1) % (faceCycle M q.out).length]'(Nat.mod_lt _
              (by have := (hfaces_conv _ hF).1; omega))) := ⟨i.val, i.isLt, rfl, rfl⟩
        obtain ⟨e', hsf', hf', hs'⟩ := (hasDirEdge_faceCycle_iff M q.out _ _).mp hdir
        have he_eq : e' = ⟨((faceCycle M q.out)[i.val],
            (faceCycle M q.out)[(i.val + 1) % (faceCycle M q.out).length]'(Nat.mod_lt _
              (by have := (hfaces_conv _ hF).1; omega))),
            (isCycleList_iff.mp (hfaces_cyc _ hF)).2.2 i⟩ := by ext <;> assumption
        intro hsf_out
        apply hqne
        rw [← Quotient.out_eq q]
        exact Quotient.sound (M.sameFace_trans (M.sameFace_symm (he_eq ▸ hsf')) hsf_out)
      · rintro ⟨⟨F₁, hF₁⟩, i₁⟩ _ ⟨⟨F₂, hF₂⟩, i₂⟩ _ hEq
        have hf : F₁[i₁.val] = F₂[i₂.val] := congrArg (fun e : H.Dart ↦ e.fst) hEq
        have hs : F₁[(i₁.val + 1) % F₁.length]'(Nat.mod_lt _
            (by have := (hfaces_conv F₁ hF₁).1; omega)) =
            F₂[(i₂.val + 1) % F₂.length]'(Nat.mod_lt _
              (by have := (hfaces_conv F₂ hF₂).1; omega)) :=
          congrArg (fun e : H.Dart ↦ e.snd) hEq
        have hd1 : hasDirEdge F₁ F₁[i₁.val] (F₁[(i₁.val + 1) % F₁.length]'(Nat.mod_lt _
            (by have := (hfaces_conv F₁ hF₁).1; omega))) := ⟨i₁.val, i₁.isLt, rfl, rfl⟩
        have hd2 : hasDirEdge F₂ F₁[i₁.val] (F₁[(i₁.val + 1) % F₁.length]'(Nat.mod_lt _
            (by have := (hfaces_conv F₁ hF₁).1; omega))) := ⟨i₂.val, i₂.isLt, hf.symm, hs.symm⟩
        have hadj : H.Adj F₁[i₁.val] (F₁[(i₁.val + 1) % F₁.length]'(Nat.mod_lt _
            (by have := (hfaces_conv F₁ hF₁).1; omega))) :=
          (isCycleList_iff.mp (hfaces_cyc F₁ hF₁)).2.2 i₁
        have hF_eq' : F₁ = F₂ := by
          by_cases ho1 : hasDirEdge outer F₁[i₁.val] (F₁[(i₁.val + 1) % F₁.length]'(Nat.mod_lt _
              (by have := (hfaces_conv F₁ hF₁).1; omega)))
          · exact ((hinc_outer _ _ ho1).1.unique ⟨hF₁, hd1⟩ ⟨hF₂, hd2⟩)
          · by_cases ho2 : hasDirEdge outer (F₁[(i₁.val + 1) % F₁.length]'(Nat.mod_lt _
                (by have := (hfaces_conv F₁ hF₁).1; omega))) F₁[i₁.val]
            · exact ((hinc_outer _ _ ho2).2 F₁ hF₁ hd1).elim
            · exact ((hinc_inner _ _ hadj ho1 ho2).1.unique ⟨hF₁, hd1⟩ ⟨hF₂, hd2⟩)
        subst hF_eq'
        have hi_eq : i₁ = i₂ :=
          (List.nodup_iff_injective_getElem.mp (isCycleList_iff.mp (hfaces_cyc F₁ hF₁)).2.1) hf
        subst hi_eq; rfl
      · intro e he
        have hnot_out : ¬ M.SameFace e d_out := (Finset.mem_filter.mp he).2
        let q : Quotient (SameCycle.setoid M.facePerm) := Quotient.mk _ e
        have hqne : q ≠ Quotient.mk _ d_out := fun h ↦ hnot_out (Quotient.exact h)
        let F := faceCycle M q.out
        have hF : F ∈ faces := (mem_interiorFaces_iff M d_out F).mpr ⟨q, hqne, rfl⟩
        have hsf : M.SameFace e q.out := Quotient.exact (Quotient.out_eq q).symm
        have hdir : hasDirEdge F e.fst e.snd :=
          (hasDirEdge_faceCycle_iff M q.out e.fst e.snd).mpr ⟨e, hsf, rfl, rfl⟩
        obtain ⟨i, hi, hf, hs⟩ := hdir
        refine ⟨⟨⟨F, hF⟩, ⟨i, hi⟩⟩, by simp, ?_⟩
        ext
        · exact hf
        · exact hs
    -- Split `D_int` into `OuterRev` (`M.SameFace e.symm d_out`) and `Inner` (both sides interior).
    let OuterRev : Finset H.Dart := Finset.univ.filter fun e : H.Dart ↦ M.SameFace e.symm d_out
    let Inner : Finset H.Dart :=
      Finset.univ.filter fun e : H.Dart ↦ ¬ M.SameFace e d_out ∧ ¬ M.SameFace e.symm d_out
    have hD_split : D_int = OuterRev ∪ Inner := by
      ext e
      simp only [D_int, OuterRev, Inner, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · intro h
        by_cases hs : M.SameFace e.symm d_out
        · exact Or.inl hs
        · exact Or.inr ⟨h, hs⟩
      · rintro (hs | ⟨h, _⟩)
        · exact fun h ↦ not_sameFace_symm h2 M e (M.sameFace_trans h (M.sameFace_symm hs))
        · exact h
    have hdisj_OI : Disjoint OuterRev Inner := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact (Finset.mem_filter.mp he2).2.2 (Finset.mem_filter.mp he1).2
    have hInner_zero : ∑ e ∈ Inner, rayCrossSign (ν e.fst) (ν e.snd) p d = 0 := by
      have hsymm :
          ∑ e ∈ Inner, rayCrossSign (ν e.fst) (ν e.snd) p d =
            ∑ e ∈ Inner, rayCrossSign (ν e.symm.fst) (ν e.symm.snd) p d := by
        refine Finset.sum_bij (fun e _ ↦ e.symm)
          (fun e he ↦ by
            simp only [Inner, Finset.mem_filter, Finset.mem_univ, true_and,
              SimpleGraph.Dart.symm_symm] at he ⊢
            exact ⟨he.2, he.1⟩)
          (fun _ _ _ _ h ↦ by simpa using congrArg SimpleGraph.Dart.symm h)
          (fun e he ↦ ⟨e.symm, by
            simp only [Inner, Finset.mem_filter, Finset.mem_univ, true_and,
              SimpleGraph.Dart.symm_symm] at he ⊢
            exact ⟨he.2, he.1⟩, SimpleGraph.Dart.symm_symm e⟩)
          (fun _ _ ↦ rfl)
      have hneg :
          ∑ e ∈ Inner, rayCrossSign (ν e.symm.fst) (ν e.symm.snd) p d =
            -(∑ e ∈ Inner, rayCrossSign (ν e.fst) (ν e.snd) p d) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun e _ ↦ rayCrossSign_swap (ν e.fst) (ν e.snd) p d
      omega
    have hOuterRev_eq :
        ∑ e ∈ OuterRev, rayCrossSign (ν e.fst) (ν e.snd) p d =
          ∑ i : Fin outer.length,
            rayCrossSign (ν outer[i.val])
              (ν (outer[(i.val + 1) % outer.length]'(Nat.mod_lt _ (by have := hconv_ν.1; omega))))
              p d := by
      symm
      refine Finset.sum_bij
        (fun i _ ↦ ⟨(outer[i.val],
          outer[(i.val + 1) % outer.length]'(Nat.mod_lt _ (by have := hconv_ν.1; omega))),
          (isCycleList_iff.mp hout_cyc).2.2 i⟩)
        ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro i _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hdir : hasDirEdge outer outer[i.val]
            (outer[(i.val + 1) % outer.length]'(Nat.mod_lt _ (by have := hconv_ν.1; omega))) :=
          ⟨i.val, i.isLt, rfl, rfl⟩
        obtain ⟨e', hsf', hf', hs'⟩ := (hasDirEdge_outerCycle_iff h2 M d_out _ _).mp hdir
        have : e' = ⟨(outer[i.val],
            outer[(i.val + 1) % outer.length]'(Nat.mod_lt _ (by have := hconv_ν.1; omega))),
            (isCycleList_iff.mp hout_cyc).2.2 i⟩ := by ext <;> assumption
        exact this ▸ hsf'
      · intro i₁ _ i₂ _ hEq
        exact (List.nodup_iff_injective_getElem.mp (isCycleList_iff.mp hout_cyc).2.1)
          (congrArg (fun e : H.Dart ↦ e.fst) hEq)
      · intro e he
        have hdir : hasDirEdge outer e.fst e.snd :=
          (hasDirEdge_outerCycle_iff h2 M d_out e.fst e.snd).mpr
            ⟨e, (Finset.mem_filter.mp he).2, rfl, rfl⟩
        obtain ⟨i, hi, hf, hs⟩ := hdir
        refine ⟨⟨i, hi⟩, Finset.mem_univ _, ?_⟩
        ext
        · exact hf
        · exact hs
    rw [hsum_faces, hD_split, Finset.sum_union hdisj_OI, hInner_zero, add_zero, hOuterRev_eq,
      ← hout_eq]
  -- Helper: every nonempty open set contains a point avoiding all vertices and edge lines.
  have hex_off : ∀ {U : Set ℂ}, IsOpen U → U.Nonempty →
      ∃ p ∈ U, (∀ v : V, p ≠ ν v) ∧ (∀ ⦃u v : V⦄, H.Adj u v → p ∉ openSegment ℝ (ν u) (ν v)) := by
    intro U hUopen hUne
    let p₀ : V ⊕ H.Dart → ℂ := Sum.elim ν (fun e ↦ ν e.fst)
    let dir : V ⊕ H.Dart → ℂ := Sum.elim (fun _ ↦ 1) (fun e ↦ ν e.snd - ν e.fst)
    have hdir_ne : ∀ x, dir x ≠ 0 := by
      rintro (v | e)
      · exact one_ne_zero
      · exact sub_ne_zero.mpr (hadj_ne e.adj).symm
    obtain ⟨p, hpU, hp_avoid⟩ := exists_mem_open_notMem_lines hUopen hUne p₀ dir hdir_ne
    refine ⟨p, hpU, fun v hv ↦ hp_avoid (Sum.inl v) (by simp [p₀, dir, hv, cross2D_zero_right]),
      fun u v huv hseg ↦ ?_⟩
    apply hp_avoid (Sum.inr ⟨(u, v), huv⟩)
    rcases hseg with ⟨a, b, _, _, hab, hEq⟩
    have hsub : p - ν u = b • (ν v - ν u) := by
      have h1 : ν u = (a + b) • ν u := by rw [hab, one_smul]
      rw [add_smul] at h1; rw [← hEq, smul_sub]
      calc a • ν u + b • ν v - ν u
          = a • ν u + b • ν v - (a • ν u + b • ν u) := by rw [← h1]
        _ = _ := by abel
    simp only [p₀, dir, Sum.elim_inr]
    rw [hsub, cross2D_smul_right, cross2D_self, mul_zero]
  -- Step 2: Pairwise disjointness of `polyOpen ν F₁` and `polyOpen ν F₂` (`F₁ ≠ F₂ ∈ faces`).
  intro F₁ hF₁ F₂ hF₂ hne
  rw [Set.disjoint_left]
  intro q hq1 hq2
  obtain ⟨p, ⟨hp1, hp2⟩, hpv, hpe⟩ := hex_off
    ((isOpen_polyOpen ν F₁).inter (isOpen_polyOpen ν F₂)) ⟨q, hq1, hq2⟩
  have hsum := hsum_ind p hpv hpe
  have h2le : (2 : ℤ) ≤ ∑ F ∈ faces, (if p ∈ polyOpen ν F then (1 : ℤ) else 0) := by
    have hpair : ({F₁, F₂} : Finset (List V)) ⊆ faces := by
      intro F hF; simp only [Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl <;> assumption
    calc (2 : ℤ) = ∑ F ∈ ({F₁, F₂} : Finset (List V)),
            (if p ∈ polyOpen ν F then (1 : ℤ) else 0) := by
          simp only [Finset.sum_pair hne, hp1, hp2, ↓reduceIte]; norm_num
      _ ≤ ∑ F ∈ faces, (if p ∈ polyOpen ν F then (1 : ℤ) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hpair (fun _ _ _ ↦ by split_ifs <;> norm_num)
  rw [hsum] at h2le
  split_ifs at h2le <;> omega

/-- Local fan covering around any interior vertex `w ∉ outerCycle M d_out`: every generic ray from
`ν w` enters `polyOpen ν F` for some interior face `F` containing `w`. -/
private lemma tuttePos_exists_interior_face_ray [Fintype V] {H : SimpleGraph V}
    (h3 : H.IsVertexConnected 3) (M : PlanarMap H) (d_out : H.Dart)
    {ν₀ : V → ℂ} (hout_conv : IsStrictConvexPoly ν₀ (outerCycle M d_out))
    {w : V} (hw_out : w ∉ outerCycle M d_out) {u : ℂ} (hu_ne : u ≠ 0) :
    let hconn := h3.connected (by decide)
    have hout_ne : outerCycle M d_out ≠ [] := fun h ↦ by have := hout_conv.1; simp [h] at this
    let ν := tuttePos H hconn (outerCycle M d_out) hout_ne ν₀
    (∀ z : V, H.Adj w z → cross2D u (ν z - ν w) ≠ 0) →
    ∃ F ∈ interiorFaces M d_out, ∃ r > 0, w ∈ F ∧
      ∀ ε : ℝ, 0 < ε → ε < r → ν w + ε • u ∈ polyOpen ν F := by
  classical
  dsimp only
  intro hu_gen
  obtain ⟨h2, hout_cyc, _, _, hfaces_cyc, hfaces_conv⟩ := tuttePos_full_setup h3 M d_out hout_conv
  set outer := outerCycle M d_out; let faces := interiorFaces M d_out
  set ν := tuttePos H (h3.connected (by decide)) outer
    (fun h ↦ by have := hout_conv.1; simp [h] at this) ν₀
  obtain ⟨⟨z_pos, hwz_pos, hgt⟩, ⟨z_neg, hwz_neg, hlt⟩⟩ :=
    tuttePos_exists_neighbors_both_sides h3 M hout_cyc hout_conv hu_ne hw_out
  let d₀ : H.Dart := ⟨(w, z_pos), hwz_pos⟩
  obtain ⟨m_neg, hm_lt, hm_eq⟩ :=
    exists_rot_pow_lt M (d₀ := d₀) (d := ⟨(w, z_neg), hwz_neg⟩) rfl
  have hpow_fst : ∀ n : ℕ, ((M.rot ^ n) d₀).fst = w := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Perm.mul_apply, M.rot_fst, ih]
  have hneg_m : cross2D u (ν ((M.rot ^ m_neg) d₀).snd - ν w) < 0 := by
    rw [hm_eq, cross2D_sub_right]; linarith
  have hpos_0 : 0 < cross2D u (ν ((M.rot ^ 0) d₀).snd - ν w) := by
    simp only [pow_zero, Perm.one_apply, d₀, cross2D_sub_right]; linarith
  have hex_j : ∃ j : ℕ, 1 ≤ j ∧ j ≤ m_neg ∧
      cross2D u (ν ((M.rot ^ j) d₀).snd - ν w) < 0 ∧
      0 < cross2D u (ν ((M.rot ^ (j - 1)) d₀).snd - ν w) := by
    let S : Finset ℕ := (Finset.range (m_neg + 1)).filter fun j ↦
      cross2D u (ν ((M.rot ^ j) d₀).snd - ν w) < 0
    have hSne : S.Nonempty :=
      ⟨m_neg, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hneg_m⟩⟩
    let j := S.min' hSne
    have hj_mem := Finset.mem_filter.mp (Finset.min'_mem S hSne)
    have hj_le : j ≤ m_neg := by have := Finset.mem_range.mp hj_mem.1; omega
    have hj_pos : 1 ≤ j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      have hj2 : cross2D u (ν ((M.rot ^ j) d₀).snd - ν w) < 0 := hj_mem.2
      rw [hj0] at hj2; linarith
    have hj_prev_not : ¬ (cross2D u (ν ((M.rot ^ (j - 1)) d₀).snd - ν w) < 0) := by
      intro hlt'
      have hmem' : j - 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt'⟩
      have hmin := Finset.min'_le S (j - 1) hmem'
      omega
    have hj_prev_ne : cross2D u (ν ((M.rot ^ (j - 1)) d₀).snd - ν w) ≠ 0 := by
      have hadj : H.Adj w ((M.rot ^ (j - 1)) d₀).snd :=
        hpow_fst (j - 1) ▸ ((M.rot ^ (j - 1)) d₀).adj
      exact hu_gen _ hadj
    exact ⟨j, hj_pos, hj_le, hj_mem.2, lt_of_le_of_ne (not_lt.mp hj_prev_not) hj_prev_ne.symm⟩
  obtain ⟨j, hj1, -, hj_neg, hj_prev_pos⟩ := hex_j
  let d_j := (M.rot ^ j) d₀
  let d_prev := (M.rot ^ (j - 1)) d₀
  have hrot_prev : M.rot d_prev = d_j := by
    dsimp only [d_prev, d_j]
    rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hj1]
  have hdj_fst : d_j.fst = w := hpow_fst j
  have hprev_fst : d_prev.fst = w := hpow_fst (j - 1)
  have hnot_out : ¬ M.SameFace d_j d_out := by
    intro hsf
    have hw_mem : d_j.symm.snd ∈ outer := by
      have hdir : hasDirEdge outer d_j.symm.fst d_j.symm.snd :=
        (hasDirEdge_outerCycle_iff h2 M d_out _ _).mpr
          ⟨d_j.symm, by simpa using hsf, rfl, rfl⟩
      rcases hdir with ⟨i, hi, -, hs⟩
      rw [← hs]; exact List.getElem_mem _
    exact hw_out (by simpa [hdj_fst] using hw_mem)
  let q : Quotient (SameCycle.setoid M.facePerm) := Quotient.mk _ d_j
  have hqne : q ≠ Quotient.mk _ d_out := fun h ↦ hnot_out (Quotient.exact h)
  let F := faceCycle M q.out
  have hF : F ∈ faces := (mem_interiorFaces_iff M d_out F).mpr ⟨q, hqne, rfl⟩
  have hsf_q : M.SameFace d_j q.out := Quotient.exact (Quotient.out_eq q).symm
  have hdir_j : hasDirEdge F w d_j.snd :=
    (hasDirEdge_faceCycle_iff M q.out w d_j.snd).mpr ⟨d_j, hsf_q, hdj_fst, rfl⟩
  have hface_prev : M.facePerm d_prev.symm = d_j := by
    rw [M.facePerm_apply, SimpleGraph.Dart.symm_symm, hrot_prev]
  have hsf_prev : M.SameFace d_prev.symm q.out :=
    M.sameFace_trans ⟨1, by rw [zpow_one, hface_prev]⟩ hsf_q
  have hdir_prev : hasDirEdge F d_prev.snd w :=
    (hasDirEdge_faceCycle_iff M q.out d_prev.snd w).mpr ⟨d_prev.symm, hsf_prev, rfl, hprev_fst⟩
  obtain ⟨k, hk, hFk, hFk1⟩ := hdir_j
  have hFconv := hfaces_conv F hF
  have hLpos : 0 < F.length := by have := hFconv.1; omega
  have hFprev : F[(k + F.length - 1) % F.length]'(Nat.mod_lt _ hLpos) = d_prev.snd := by
    have hprev_succ : ((k + F.length - 1) % F.length + 1) % F.length = k := by
      rw [Nat.mod_add_mod, show k + F.length - 1 + 1 = k + F.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    have hd_prev2 : hasDirEdge F (F[(k + F.length - 1) % F.length]'(Nat.mod_lt _ hLpos)) w :=
      ⟨(k + F.length - 1) % F.length, Nat.mod_lt _ hLpos, rfl, by simp only [hprev_succ, hFk]⟩
    exact hasDirEdge_unique_pred (isCycleList_iff.mp (hfaces_cyc F hF)).2.1 hd_prev2 hdir_prev
  have hstep1 : 0 < cross2D (ν (F[(k + 1) % F.length]'(Nat.mod_lt _ hLpos)) - ν F[k]) u := by
    rw [hFk, hFk1, cross2D_skew]; linarith
  have hstep2 :
      0 < cross2D u (ν (F[(k + F.length - 1) % F.length]'(Nat.mod_lt _ hLpos)) - ν F[k]) := by
    rw [hFk, hFprev]; exact hj_prev_pos
  obtain ⟨r, hr_pos, hr_spec⟩ := exists_small_step_mem_polyOpen_at_vertex hFconv hk hstep1 hstep2
  exact ⟨F, hF, r, hr_pos, hFk ▸ List.getElem_mem hk, fun ε hε hεr ↦ by
    rw [← hFk]; exact hr_spec ε hε hεr⟩

/-- Injectivity of the Tutte harmonic vertex placement `ν`. -/
private lemma tuttePos_injective [Fintype V] {H : SimpleGraph V}
    (h3 : H.IsVertexConnected 3) (M : PlanarMap H) (d_out : H.Dart)
    {ν₀ : V → ℂ} (hout_conv : IsStrictConvexPoly ν₀ (outerCycle M d_out)) :
    let hconn := h3.connected (by decide)
    have hout_ne : outerCycle M d_out ≠ [] := fun h ↦ by have := hout_conv.1; simp [h] at this
    Function.Injective (tuttePos H hconn (outerCycle M d_out) hout_ne ν₀) := by
  classical
  dsimp only
  obtain ⟨h2, hout_cyc, hν_eq, _, _, hfaces_conv⟩ := tuttePos_full_setup h3 M d_out hout_conv
  set outer := outerCycle M d_out; let faces := interiorFaces M d_out
  set ν := tuttePos H (h3.connected (by decide)) outer
    (fun h ↦ by have := hout_conv.1; simp [h] at this) ν₀
  have hadj_ne : ∀ ⦃u v : V⦄, H.Adj u v → ν u ≠ ν v :=
    fun _ _ h ↦ tuttePos_adj_ne h3 M hout_cyc hout_conv h
  have hdisj := tuttePos_polyOpen_disjoint h3 M d_out hout_conv
  have hex_interior_face_ray :=
    fun {w : V} (hw : w ∉ outer) (u : ℂ) (hu : u ≠ 0) ↦
      tuttePos_exists_interior_face_ray h3 M d_out hout_conv hw hu
  intro w₁ w₂ hEq
  by_contra hne
  -- At least one of `w₁, w₂` is NOT on `outer` (since `strictConvexPoly_injOn` on `outer`).
  have hex_not_out : w₁ ∉ outer ∨ w₂ ∉ outer := by
    by_contra hboth; push Not at hboth
    exact hne (by
      by_contra hne'
      exact strictConvexPoly_injOn hout_conv hboth.1 hboth.2 hne'
        (by rw [← hν_eq w₁ hboth.1, ← hν_eq w₂ hboth.2, hEq]))
  -- WLOG `w₁ ∉ outer` (symmetrize via a helper).
  have hcore : ∀ a b : V, a ≠ b → a ∉ outer → ν a = ν b → False := by
    intro a b hab ha_out hab_eq
    -- Pick ANY interior face `F₂ ∈ faces` containing `b`!
    have hdeg_b := three_le_degree_of_isVertexConnected_three h3 b
    have hb_dart : ∃ d_b : H.Dart, d_b.fst = b ∧ ¬ M.SameFace d_b d_out := by
      obtain ⟨n1, hn1⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (H.neighborSet b).ncard ≠ 0)
      let d1 : H.Dart := ⟨(b, n1), hn1⟩
      by_cases h1 : M.SameFace d1 d_out
      · -- `M.rot d1` also has tail `b`, and `M.SameFace` visits `b` at most once.
        have hne_d : M.rot d1 ≠ d1 := by
          intro hfix
          have hsub : H.neighborSet b ⊆ {n1} := by
            intro z hz
            obtain ⟨k, hk⟩ := M.sameCycle_of_fst_eq d1 ⟨(b, z), hz⟩ rfl
            have hfixk : ∀ m : ℤ, (M.rot ^ m) d1 = d1 := fun m ↦
              Int.induction_on m rfl
                (fun n ih ↦ by rw [zpow_add_one, Perm.mul_apply, hfix, ih])
                (fun n ih ↦ by
                  have hinv : M.rot⁻¹ d1 = d1 := (Equiv.symm_apply_eq M.rot).mpr hfix.symm
                  rw [zpow_sub_one, Perm.mul_apply, hinv, ih])
            rw [hfixk k] at hk
            exact Set.mem_singleton_iff.mpr (congrArg (fun e : H.Dart ↦ e.snd) hk).symm
          have := Set.ncard_le_ncard hsub (Set.finite_singleton n1)
          rw [Set.ncard_singleton] at this; omega
        refine ⟨M.rot d1, M.rot_fst d1, fun h2' ↦ hne_d ?_⟩
        exact M.eq_of_sameFace_of_fst_eq h2 (M.sameFace_trans h2' (M.sameFace_symm h1))
          (M.rot_fst d1)
      · exact ⟨d1, rfl, h1⟩
    obtain ⟨d_b, hdb_fst, hdb_not_out⟩ := hb_dart
    let q₂ : Quotient (SameCycle.setoid M.facePerm) := Quotient.mk _ d_b
    have hq₂_ne : q₂ ≠ Quotient.mk _ d_out := fun h ↦ hdb_not_out (Quotient.exact h)
    let F₂ := faceCycle M q₂.out
    have hF₂ : F₂ ∈ faces := (mem_interiorFaces_iff M d_out F₂).mpr ⟨q₂, hq₂_ne, rfl⟩
    have hF₂_conv := hfaces_conv F₂ hF₂
    have hdir_b : hasDirEdge F₂ b d_b.snd :=
      (hasDirEdge_faceCycle_iff M q₂.out b d_b.snd).mpr
        ⟨d_b, Quotient.exact (Quotient.out_eq q₂).symm, hdb_fst, rfl⟩
    obtain ⟨k, hk, hFk, -⟩ := hdir_b
    have hLpos : 0 < F₂.length := by have := hF₂_conv.1; omega
    let e₁ := ν (F₂[(k + 1) % F₂.length]'(Nat.mod_lt _ hLpos)) - ν b
    let e₂ := ν (F₂[(k + F₂.length - 1) % F₂.length]'(Nat.mod_lt _ hLpos)) - ν b
    have he₁₂ : 0 < cross2D e₁ e₂ := by
      let kp : Fin F₂.length := ⟨(k + F₂.length - 1) % F₂.length, Nat.mod_lt _ hLpos⟩
      have hlen3 : 3 ≤ F₂.length := hF₂_conv.1
      have hkp_succ : (kp.val + 1) % F₂.length = k := by
        change ((k + F₂.length - 1) % F₂.length + 1) % F₂.length = k
        rw [Nat.mod_add_mod, show k + F₂.length - 1 + 1 = k + F₂.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      have hne1 : kp ≠ ⟨k, hk⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp only [kp] at this
        by_cases hk0 : k = 0
        · rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega)] at this; omega
        · rw [show k + F₂.length - 1 = (k - 1) + F₂.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at this; omega
      have hne2 : kp.val ≠ (k + 1) % F₂.length := fun h ↦ by
        have h1 : (kp.val + 1) % F₂.length = ((k + 1) % F₂.length + 1) % F₂.length := by rw [h]
        rw [hkp_succ, Nat.mod_add_mod] at h1
        by_cases hk2 : k + 2 < F₂.length
        · rw [Nat.mod_eq_of_lt hk2] at h1; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
      have hcr := hF₂_conv.2.2 ⟨k, hk⟩ kp hne1 hne2
      simpa only [e₁, e₂, kp, hFk] using hcr
    -- The open cone `{u | 0 < cross2D e₁ u ∧ 0 < cross2D u e₂}` contains `e₁ + e₂`.
    let Cone : Set ℂ := {u | 0 < cross2D e₁ u ∧ 0 < cross2D u e₂}
    have hCone_open : IsOpen Cone := by
      have hc1 : Continuous fun u : ℂ ↦ cross2D e₁ u := by
        have : (fun u : ℂ ↦ cross2D e₁ u) = fun u ↦ e₁.re * u.im - e₁.im * u.re :=
          funext fun u ↦ cross2D_def e₁ u
        rw [this]; fun_prop
      have hc2 : Continuous fun u : ℂ ↦ cross2D u e₂ := by
        have : (fun u : ℂ ↦ cross2D u e₂) = fun u ↦ u.re * e₂.im - u.im * e₂.re :=
          funext fun u ↦ cross2D_def u e₂
        rw [this]; fun_prop
      exact (isOpen_lt continuous_const hc1).inter (isOpen_lt continuous_const hc2)
    have hCone_ne : Cone.Nonempty := ⟨e₁ + e₂,
      by rw [cross2D_add_right, cross2D_self, zero_add]; exact he₁₂,
      by rw [cross2D_add_left, cross2D_self, add_zero]; exact he₁₂⟩
    -- Pick `u ∈ Cone` avoiding all rays `ν z - ν a` (`H.Adj a z`) and `0`!
    let rays : H.Dart → ℂ := fun e ↦ ν e.snd - ν e.fst
    obtain ⟨u, hu_cone, hu_avoid⟩ := exists_mem_open_notMem_lines hCone_open hCone_ne
      (fun _ : H.Dart ↦ (0 : ℂ)) rays (fun e ↦ sub_ne_zero.mpr (hadj_ne e.adj).symm)
    have hu_ne : u ≠ 0 := fun h0 ↦ by
      have := hu_cone.1; rw [h0, cross2D_zero_right] at this; exact lt_irrefl 0 this
    have hu_gen : ∀ z : V, H.Adj a z → cross2D u (ν z - ν a) ≠ 0 := fun z haz ↦ by
      rw [cross2D_skew, neg_ne_zero]
      simpa only [rays, sub_zero] using hu_avoid ⟨(a, z), haz⟩
    obtain ⟨F₁, hF₁, r₁, hr₁, ha_F₁, hstep₁⟩ := hex_interior_face_ray ha_out u hu_ne hu_gen
    obtain ⟨r₂, hr₂, hstep₂⟩ := exists_small_step_mem_polyOpen_at_vertex hF₂_conv hk
      (by simpa only [hFk] using hu_cone.1) (by simpa only [hFk] using hu_cone.2)
    let ε := min r₁ r₂ / 2
    have hε_pos : 0 < ε := by positivity
    have hmem1 : ν a + ε • u ∈ polyOpen ν F₁ :=
      hstep₁ ε hε_pos (by dsimp only [ε]; linarith [min_le_left r₁ r₂])
    have hmem2 : ν a + ε • u ∈ polyOpen ν F₂ := by
      rw [hab_eq, ← hFk]
      exact hstep₂ ε hε_pos (by dsimp only [ε]; linarith [min_le_right r₁ r₂])
    have hF_ne : F₁ ≠ F₂ := fun hEqF ↦ by
      have ha_F₂ : a ∈ F₂ := hEqF ▸ ha_F₁
      have hb_F₂ : b ∈ F₂ := hFk ▸ List.getElem_mem hk
      exact strictConvexPoly_injOn hF₂_conv ha_F₂ hb_F₂ hab hab_eq
    exact Set.disjoint_left.mp (hdisj F₁ hF₁ F₂ hF₂ hF_ne) hmem1 hmem2
  rcases hex_not_out with h1 | h2'
  · exact hcore w₁ w₂ hne h1 hEq
  · exact hcore w₂ w₁ (Ne.symm hne) h2' hEq.symm

/-- No placed vertex lies in the open straight-line segment of any edge in a Tutte embedding. -/
private lemma tuttePos_vertex_notMem_openSegment [Fintype V] {H : SimpleGraph V}
    (h3 : H.IsVertexConnected 3) (M : PlanarMap H) (d_out : H.Dart)
    {ν₀ : V → ℂ} (hout_conv : IsStrictConvexPoly ν₀ (outerCycle M d_out)) :
    let hconn := h3.connected (by decide)
    have hout_ne : outerCycle M d_out ≠ [] := fun h ↦ by have := hout_conv.1; simp [h] at this
    let ν := tuttePos H hconn (outerCycle M d_out) hout_ne ν₀
    ∀ ⦃u v : V⦄, H.Adj u v → ∀ w : V, ν w ∉ openSegment ℝ (ν u) (ν v) := by
  classical
  dsimp only
  obtain ⟨h2, hout_cyc, hν_eq, hconv_ν, _, hfaces_conv⟩ := tuttePos_full_setup h3 M d_out hout_conv
  set outer := outerCycle M d_out; let faces := interiorFaces M d_out
  set ν := tuttePos H (h3.connected (by decide)) outer
    (fun h ↦ by have := hout_conv.1; simp [h] at this) ν₀
  have hadj_ne : ∀ ⦃u v : V⦄, H.Adj u v → ν u ≠ ν v :=
    fun _ _ h ↦ tuttePos_adj_ne h3 M hout_cyc hout_conv h
  have hdisj := tuttePos_polyOpen_disjoint h3 M d_out hout_conv
  have hex_interior_face_ray :=
    fun {w : V} (hw : w ∉ outer) (u : ℂ) (hu : u ≠ 0) ↦
      tuttePos_exists_interior_face_ray h3 M d_out hout_conv hw hu
  have hinj_ν := tuttePos_injective h3 M d_out hout_conv
  intro u v huv w hw_seg
  have hwu : w ≠ u := fun h ↦ by
    subst h; rcases hw_seg with ⟨a, b, ha, hb, hab, hEq⟩
    have hsub : b • (ν v - ν w) = 0 := by
      have h1 : ν w = (a + b) • ν w := by rw [hab, one_smul]
      rw [add_smul] at h1
      calc b • (ν v - ν w) = (a • ν w + b • ν v) - (a • ν w + b • ν w) := by rw [smul_sub]; abel
        _ = ν w - ν w := by rw [hEq, ← h1]
        _ = 0 := sub_self _
    exact (sub_ne_zero.mpr (hadj_ne huv).symm) ((smul_eq_zero.mp hsub).resolve_left hb.ne')
  have hwv : w ≠ v := fun h ↦ by
    subst h; rcases hw_seg with ⟨a, b, ha, hb, hab, hEq⟩
    have hsub : a • (ν u - ν w) = 0 := by
      have h1 : ν w = (a + b) • ν w := by rw [hab, one_smul]
      rw [add_smul] at h1
      calc a • (ν u - ν w) = (a • ν u + b • ν w) - (a • ν w + b • ν w) := by rw [smul_sub]; abel
        _ = ν w - ν w := by rw [hEq, ← h1]
        _ = 0 := sub_self _
    exact (sub_ne_zero.mpr (hadj_ne huv)) ((smul_eq_zero.mp hsub).resolve_left ha.ne')
  by_cases hw_out : w ∈ outer
  · -- `w ∈ outer` is a strict extreme vertex of `polyClosed ν outer`.
    obtain ⟨i, hi, hwi⟩ := List.getElem_of_mem hw_out
    have hlen3 : 3 ≤ outer.length := hconv_ν.1
    have hLpos : 0 < outer.length := by omega
    let i_prev : Fin outer.length := ⟨(i + outer.length - 1) % outer.length, Nat.mod_lt _ hLpos⟩
    have hprev_succ : (i_prev.val + 1) % outer.length = i := by
      change ((i + outer.length - 1) % outer.length + 1) % outer.length = i
      rw [Nat.mod_add_mod, show i + outer.length - 1 + 1 = i + outer.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    have hu_cl := tuttePos_mem_polyClosed h3 hout_cyc hout_conv u
    have hv_cl := tuttePos_mem_polyClosed h3 hout_cyc hout_conv v
    set e₁ := ν (outer[(i + 1) % outer.length]'(Nat.mod_lt _ hLpos)) - ν w
    set e₀ := ν w - ν outer[i_prev.val]
    have hu1 : 0 ≤ cross2D e₁ (ν u - ν w) := by simpa only [e₁, hwi] using hu_cl ⟨i, hi⟩
    have hv1 : 0 ≤ cross2D e₁ (ν v - ν w) := by simpa only [e₁, hwi] using hv_cl ⟨i, hi⟩
    have hu0 : 0 ≤ cross2D e₀ (ν u - ν w) := by
      have h := hu_cl i_prev
      have hstep : outer[(i_prev.val + 1) % outer.length]'(Nat.mod_lt _ hLpos) = w := by
        simp only [hprev_succ, hwi]
      rw [hstep] at h
      have : ν u - ν outer[i_prev.val] = (ν u - ν w) + e₀ := by simp only [e₀]; ring
      rw [this, cross2D_add_right, cross2D_self, add_zero] at h; exact h
    have hv0 : 0 ≤ cross2D e₀ (ν v - ν w) := by
      have h := hv_cl i_prev
      have hstep : outer[(i_prev.val + 1) % outer.length]'(Nat.mod_lt _ hLpos) = w := by
        simp only [hprev_succ, hwi]
      rw [hstep] at h
      have : ν v - ν outer[i_prev.val] = (ν v - ν w) + e₀ := by simp only [e₀]; ring
      rw [this, cross2D_add_right, cross2D_self, add_zero] at h; exact h
    rcases hw_seg with ⟨a, b, ha, hb, hab, hEq⟩
    have hcomb : a • (ν u - ν w) + b • (ν v - ν w) = 0 := by
      have h1 : ν w = (a + b) • ν w := by rw [hab, one_smul]
      rw [add_smul] at h1
      calc a • (ν u - ν w) + b • (ν v - ν w)
          = (a • ν u + b • ν v) - (a • ν w + b • ν w) := by simp only [smul_sub]; abel
        _ = ν w - ν w := by rw [hEq, ← h1]
        _ = 0 := sub_self _
    have hc1 : a * cross2D e₁ (ν u - ν w) + b * cross2D e₁ (ν v - ν w) = 0 := by
      have : cross2D e₁ (a • (ν u - ν w) + b • (ν v - ν w)) = 0 := by
        rw [hcomb, cross2D_zero_right]
      rwa [cross2D_add_right, cross2D_smul_right, cross2D_smul_right] at this
    have hc0 : a * cross2D e₀ (ν u - ν w) + b * cross2D e₀ (ν v - ν w) = 0 := by
      have : cross2D e₀ (a • (ν u - ν w) + b • (ν v - ν w)) = 0 := by
        rw [hcomb, cross2D_zero_right]
      rwa [cross2D_add_right, cross2D_smul_right, cross2D_smul_right] at this
    have hu1_0 : cross2D e₁ (ν u - ν w) = 0 := by nlinarith
    have hu0_0 : cross2D e₀ (ν u - ν w) = 0 := by nlinarith
    have he01 : cross2D e₀ e₁ ≠ 0 := by
      have hne1 :
          (⟨(i + 1) % outer.length, Nat.mod_lt _ hLpos⟩ : Fin outer.length) ≠ i_prev := fun h ↦ by
        have h1 : (i_prev.val + 1) % outer.length =
            ((i + 1) % outer.length + 1) % outer.length := by
          rw [← congrArg Fin.val h]
        rw [hprev_succ, Nat.mod_add_mod] at h1
        by_cases hi2 : i + 2 < outer.length
        · rw [Nat.mod_eq_of_lt hi2] at h1; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
      have hne2 : (i + 1) % outer.length ≠ (i_prev.val + 1) % outer.length := by
        rw [hprev_succ]
        by_cases hi1 : i + 1 < outer.length
        · rw [Nat.mod_eq_of_lt hi1]; omega
        · rw [show i + 1 = outer.length by omega, Nat.mod_self]; omega
      have hcr := hconv_ν.2.2 i_prev ⟨(i + 1) % outer.length, Nat.mod_lt _ hLpos⟩ hne1 hne2
      have hstep : outer[(i_prev.val + 1) % outer.length]'(Nat.mod_lt _ hLpos) = w := by
        simp only [hprev_succ, hwi]
      rw [hstep] at hcr
      have hsplit : ν (outer[(i + 1) % outer.length]'(Nat.mod_lt _ hLpos)) - ν outer[i_prev.val] =
          e₁ + e₀ := by simp only [e₁, e₀]; ring
      rw [hsplit, cross2D_add_right, cross2D_self, add_zero] at hcr
      exact ne_of_gt hcr
    have hlin := cross2D_linear_comb (u := e₀) (v := e₁) (w := ν u - ν w) he01
    rw [show cross2D (ν u - ν w) e₁ = 0 by rw [cross2D_skew, hu1_0, neg_zero],
      hu0_0, zero_div, zero_smul, zero_add, zero_smul] at hlin
    exact hwu (hinj_ν (sub_eq_zero.mp hlin).symm)
  · -- `w ∉ outer`: pick an interior face `F_e ∈ faces` containing `u → v` or `v → u`!
    have hex_Fe : ∃ (a b : V) (F_e : List V), F_e ∈ faces ∧ hasDirEdge F_e a b ∧
        ν w ∈ openSegment ℝ (ν a) (ν b) ∧ w ≠ a ∧ w ≠ b := by
      let d_uv : H.Dart := ⟨(u, v), huv⟩
      by_cases h1 : M.SameFace d_uv d_out
      · have h2' : ¬ M.SameFace d_uv.symm d_out := fun h2' ↦
          not_sameFace_symm h2 M d_uv (M.sameFace_trans h1 (M.sameFace_symm h2'))
        let q : Quotient (SameCycle.setoid M.facePerm) := Quotient.mk _ d_uv.symm
        have hqne : q ≠ Quotient.mk _ d_out := fun h ↦ h2' (Quotient.exact h)
        refine ⟨v, u, faceCycle M q.out, (mem_interiorFaces_iff M d_out _).mpr ⟨q, hqne, rfl⟩,
          (hasDirEdge_faceCycle_iff M q.out v u).mpr
            ⟨d_uv.symm, Quotient.exact (Quotient.out_eq q).symm, rfl, rfl⟩,
          by rwa [openSegment_symm], hwv, hwu⟩
      · let q : Quotient (SameCycle.setoid M.facePerm) := Quotient.mk _ d_uv
        have hqne : q ≠ Quotient.mk _ d_out := fun h ↦ h1 (Quotient.exact h)
        exact ⟨u, v, faceCycle M q.out, (mem_interiorFaces_iff M d_out _).mpr ⟨q, hqne, rfl⟩,
          (hasDirEdge_faceCycle_iff M q.out u v).mpr
            ⟨d_uv, Quotient.exact (Quotient.out_eq q).symm, rfl, rfl⟩,
          hw_seg, hwu, hwv⟩
    obtain ⟨a, b, F_e, hFe, hdir_e, hw_ab, hwa, hwb⟩ := hex_Fe
    obtain ⟨k, hk, hka, hkb⟩ := hdir_e
    have hFe_conv := hfaces_conv F_e hFe
    have hLpos : 0 < F_e.length := by have := hFe_conv.1; omega
    have hw_not_Fe : w ∉ F_e := by
      intro hw_mem
      obtain ⟨j, hj, hjw⟩ := List.getElem_of_mem hw_mem
      have hne1 : (⟨j, hj⟩ : Fin F_e.length) ≠ ⟨k, hk⟩ := fun h ↦ by
        have heq : j = k := congrArg Fin.val h
        exact hwa (hjw.symm.trans (by simp only [heq, hka]))
      have hne2 : j ≠ (k + 1) % F_e.length := fun h ↦
        hwb (hjw.symm.trans (by simp only [h, hkb]))
      have hcr := hFe_conv.2.2 ⟨k, hk⟩ ⟨j, hj⟩ hne1 hne2
      simp only [hka, hkb, hjw] at hcr
      rcases hw_ab with ⟨r1, r2, _, _, hr12, hEq⟩
      have hsub : ν w - ν a = r2 • (ν b - ν a) := by
        have h1 : ν a = (r1 + r2) • ν a := by rw [hr12, one_smul]
        rw [add_smul] at h1; rw [← hEq, smul_sub]
        calc r1 • ν a + r2 • ν b - ν a
            = r1 • ν a + r2 • ν b - (r1 • ν a + r2 • ν a) := by rw [← h1]
          _ = _ := by abel
      rw [hsub, cross2D_smul_right, cross2D_self, mul_zero] at hcr
      exact lt_irrefl 0 hcr
    set ab := ν b - ν a
    have hab_ne : ab ≠ 0 := sub_ne_zero.mpr (hinj_ν.ne (by
      intro h; subst h; exact hwa (by
        rcases hw_ab with ⟨r1, r2, _, _, hr12, hEq⟩
        have : r1 • ν a + r2 • ν a = ν a := by rw [← add_smul, hr12, one_smul]
        exact hinj_ν (hEq.symm.trans this)))).symm
    let Half : Set ℂ := {z | 0 < cross2D ab z}
    have hHalf_open : IsOpen Half := by
      have hc : Continuous fun z : ℂ ↦ cross2D ab z := by
        have : (fun z : ℂ ↦ cross2D ab z) = fun z ↦ ab.re * z.im - ab.im * z.re :=
          funext fun z ↦ cross2D_def ab z
        rw [this]; fun_prop
      exact isOpen_lt continuous_const hc
    have hHalf_ne : Half.Nonempty := ⟨Complex.I * ab, cross2D_I_mul_pos hab_ne⟩
    obtain ⟨u_dir, hu_half, hu_avoid⟩ := exists_mem_open_notMem_lines hHalf_open hHalf_ne
      (fun _ : H.Dart ↦ (0 : ℂ)) (fun e ↦ ν e.snd - ν e.fst)
      (fun e ↦ sub_ne_zero.mpr (hadj_ne e.adj).symm)
    have hu_ne : u_dir ≠ 0 := fun h0 ↦ by
      change 0 < cross2D ab u_dir at hu_half
      rw [h0, cross2D_zero_right] at hu_half; exact lt_irrefl 0 hu_half
    have hu_gen : ∀ z : V, H.Adj w z → cross2D u_dir (ν z - ν w) ≠ 0 := fun z hwz ↦ by
      rw [cross2D_skew, neg_ne_zero]
      simpa only [sub_zero] using hu_avoid ⟨(w, z), hwz⟩
    obtain ⟨F_w, hFw, r₁, hr₁, hw_Fw, hstep₁⟩ := hex_interior_face_ray hw_out u_dir hu_ne hu_gen
    have hu_half' : 0 < cross2D ab u_dir := hu_half
    obtain ⟨r₂, hr₂, hstep₂⟩ := exists_small_step_mem_polyOpen_at_edge hFe_conv ⟨k, hk⟩
      (by simpa only [hka, hkb] using hw_ab)
      (by simpa only [hka, hkb] using hu_half')
    let ε := min r₁ r₂ / 2
    have hε_pos : 0 < ε := by positivity
    have hmem1 : ν w + ε • u_dir ∈ polyOpen ν F_w :=
      hstep₁ ε hε_pos (by dsimp only [ε]; linarith [min_le_left r₁ r₂])
    have hmem2 : ν w + ε • u_dir ∈ polyOpen ν F_e :=
      hstep₂ ε hε_pos (by dsimp only [ε]; linarith [min_le_right r₁ r₂])
    have hne_F : F_w ≠ F_e := fun hEq ↦ hw_not_Fe (hEq ▸ hw_Fw)
    exact Set.disjoint_left.mp (hdisj F_w hFw F_e hFe hne_F) hmem1 hmem2

/-- **Tutte's Convex Embedding Theorem**: for any `3`-connected finite combinatorial planar map
`M : PlanarMap H`, outer-face dart `d_out`, and strictly convex counterclockwise placement `ν₀` of
`outerCycle M d_out`, the Tutte harmonic embedding `ν = tuttePos H ... ν₀` defines a full
`SimpleGraph.ConvexDrawing H` with outer face `outerCycle M d_out` matching `ν₀` on `outerCycle`
and bounded faces `interiorFaces M d_out`. -/
theorem tutte_convexDrawing [Fintype V] {H : SimpleGraph V}
    (h3 : H.IsVertexConnected 3) (M : PlanarMap H) (d_out : H.Dart)
    {ν₀ : V → ℂ} (hout_conv : IsStrictConvexPoly ν₀ (outerCycle M d_out)) :
    let hconn := h3.connected (by decide)
    have hout_ne : outerCycle M d_out ≠ [] := fun h ↦ by have := hout_conv.1; simp [h] at this
    ∃ D : SimpleGraph.ConvexDrawing H,
      D.ν = tuttePos H hconn (outerCycle M d_out) hout_ne ν₀ ∧
      D.outer = outerCycle M d_out ∧
      D.faces = interiorFaces M d_out ∧
      ∀ v ∈ outerCycle M d_out, D.ν v = ν₀ v := by
  classical
  dsimp only
  obtain ⟨h2, hout_cyc, hν_eq, hconv_ν, hfaces_cyc, hfaces_conv⟩ :=
    tuttePos_full_setup h3 M d_out hout_conv
  set outer := outerCycle M d_out; let faces := interiorFaces M d_out
  set ν := tuttePos H (h3.connected (by decide)) outer
    (fun h ↦ by have := hout_conv.1; simp [h] at this) ν₀
  have hinc_outer := interiorFaces_inc_outer h2 M d_out
  have hinc_inner := interiorFaces_inc_inner h2 M d_out
  have hadj_ne : ∀ ⦃u v : V⦄, H.Adj u v → ν u ≠ ν v :=
    fun _ _ h ↦ tuttePos_adj_ne h3 M hout_cyc hout_conv h
  have hdisj : ∀ F₁ ∈ faces, ∀ F₂ ∈ faces, F₁ ≠ F₂ → Disjoint (polyOpen ν F₁) (polyOpen ν F₂) :=
    tuttePos_polyOpen_disjoint h3 M d_out hout_conv
  have hinj_ν : Function.Injective ν :=
    tuttePos_injective h3 M d_out hout_conv
  have hvert_off_edge : ∀ ⦃u v : V⦄, H.Adj u v → ∀ w : V, ν w ∉ openSegment ℝ (ν u) (ν v) :=
    tuttePos_vertex_notMem_openSegment h3 M d_out hout_conv
  -- Distinct unoriented edges have disjoint open interiors.
  have hedge_disj : ∀ ⦃u v u' v' : V⦄ (h₁ : H.Adj u v) (h₂ : H.Adj u' v'),
      s(u, v) ≠ s(u', v') → Disjoint (openSegment ℝ (ν u) (ν v)) (openSegment ℝ (ν u') (ν v')) := by
    intro u v u' v' h₁ h₂ hne_e
    rw [Set.disjoint_left]
    intro q hq1 hq2
    have hex_face_edge : ∀ ⦃a b : V⦄ (hab : H.Adj a b), q ∈ openSegment ℝ (ν a) (ν b) →
        ∃ (x y : V) (F : List V), F ∈ faces ∧ s(x, y) = s(a, b) ∧
          hasDirEdge F x y ∧ q ∈ openSegment ℝ (ν x) (ν y) := by
      intro a b hab hqab
      let d_ab : H.Dart := ⟨(a, b), hab⟩
      by_cases h1 : M.SameFace d_ab d_out
      · have h2' : ¬ M.SameFace d_ab.symm d_out := fun h2' ↦
          not_sameFace_symm h2 M d_ab (M.sameFace_trans h1 (M.sameFace_symm h2'))
        let qt : Quotient (SameCycle.setoid M.facePerm) := Quotient.mk _ d_ab.symm
        have hqne : qt ≠ Quotient.mk _ d_out := fun h ↦ h2' (Quotient.exact h)
        exact ⟨b, a, faceCycle M qt.out, (mem_interiorFaces_iff M d_out _).mpr ⟨qt, hqne, rfl⟩,
          Sym2.eq_swap,
          (hasDirEdge_faceCycle_iff M qt.out b a).mpr
            ⟨d_ab.symm, Quotient.exact (Quotient.out_eq qt).symm, rfl, rfl⟩,
          by rwa [openSegment_symm]⟩
      · let qt : Quotient (SameCycle.setoid M.facePerm) := Quotient.mk _ d_ab
        have hqne : qt ≠ Quotient.mk _ d_out := fun h ↦ h1 (Quotient.exact h)
        exact ⟨a, b, faceCycle M qt.out, (mem_interiorFaces_iff M d_out _).mpr ⟨qt, hqne, rfl⟩,
          rfl,
          (hasDirEdge_faceCycle_iff M qt.out a b).mpr
            ⟨d_ab, Quotient.exact (Quotient.out_eq qt).symm, rfl, rfl⟩,
          hqab⟩
    obtain ⟨a₁, b₁, F₁, hF₁, hs1, hd1, hq1'⟩ := hex_face_edge h₁ hq1
    obtain ⟨a₂, b₂, F₂, hF₂, hs2, hd2, hq2'⟩ := hex_face_edge h₂ hq2
    have hne_s : s(a₁, b₁) ≠ s(a₂, b₂) := by rw [hs1, hs2]; exact hne_e
    obtain ⟨k₁, hk₁, hk₁a, hk₁b⟩ := hd1
    obtain ⟨k₂, hk₂, hk₂a, hk₂b⟩ := hd2
    have hF₁_conv := hfaces_conv F₁ hF₁
    have hF₂_conv := hfaces_conv F₂ hF₂
    have hF_ne : F₁ ≠ F₂ := by
      rintro rfl
      have hk_ne : (⟨k₂, hk₂⟩ : Fin F₁.length) ≠ ⟨k₁, hk₁⟩ := fun h ↦ by
        have heq : k₂ = k₁ := congrArg Fin.val h
        have ha : a₂ = a₁ := hk₂a.symm.trans (by simp only [heq, hk₁a])
        have hb : b₂ = b₁ := hk₂b.symm.trans (by simp only [heq, hk₁b])
        exact hne_s (by rw [ha, hb])
      have hpos := hF₁_conv.cross2D_pos_of_mem_openSegment_edge ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hk_ne
        (by simpa only [hk₁a, hk₁b] using hq1')
      simp only [hk₂a, hk₂b] at hpos
      rcases hq2' with ⟨r1, r2, _, _, hr12, hEq⟩
      have hsub : q - ν a₂ = r2 • (ν b₂ - ν a₂) := by
        have h1' : ν a₂ = (r1 + r2) • ν a₂ := by rw [hr12, one_smul]
        rw [add_smul] at h1'; rw [← hEq, smul_sub]
        calc r1 • ν a₂ + r2 • ν b₂ - ν a₂
            = r1 • ν a₂ + r2 • ν b₂ - (r1 • ν a₂ + r2 • ν a₂) := by rw [← h1']
          _ = _ := by abel
      rw [hsub, cross2D_smul_right, cross2D_self, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    set e₁ := ν b₁ - ν a₁
    set e₂ := ν b₂ - ν a₂
    have hadj₁ : H.Adj a₁ b₁ := by
      have := (isCycleList_iff.mp (hfaces_cyc F₁ hF₁)).2.2 ⟨k₁, hk₁⟩
      simpa only [hk₁a, hk₁b] using this
    have hadj₂ : H.Adj a₂ b₂ := by
      have := (isCycleList_iff.mp (hfaces_cyc F₂ hF₂)).2.2 ⟨k₂, hk₂⟩
      simpa only [hk₂a, hk₂b] using this
    have he₁_ne : e₁ ≠ 0 := sub_ne_zero.mpr (hadj_ne hadj₁).symm
    have he₂_ne : e₂ ≠ 0 := sub_ne_zero.mpr (hadj_ne hadj₂).symm
    by_cases hanti : ∃ lam : ℝ, 0 < lam ∧ e₂ = (-lam) • e₁
    · -- Opposite collinear segments meeting at `q`: one endpoint lies inside the other.
      rcases hanti with ⟨lam, hlam_pos, hlam_eq⟩
      rcases hq1' with ⟨r1, s1, hr1, hs1', hrs1, hEq1⟩
      rcases hq2' with ⟨r2, s2, hr2, hs2', hrs2, hEq2⟩
      -- Parameterize line `ν a₁ + t • e₁`: `q` is at `s1`, `ν a₂` at `s1 + s2*lam`,
      -- `ν b₂` at `s1 - r2*lam`.
      have hq_e1 : q = ν a₁ + s1 • e₁ := by
        have h1' : ν a₁ = (r1 + s1) • ν a₁ := by rw [hrs1, one_smul]
        rw [add_smul] at h1'; rw [← hEq1, smul_sub]
        calc r1 • ν a₁ + s1 • ν b₁ = r1 • ν a₁ + s1 • ν a₁ + (s1 • ν b₁ - s1 • ν a₁) := by abel
          _ = ν a₁ + (s1 • ν b₁ - s1 • ν a₁) := by rw [← h1']
      have ha2_eq : ν a₂ = ν a₁ + (s1 + s2 * lam) • e₁ := by
        have hq_e2 : q = ν a₂ + s2 • e₂ := by
          have h1' : ν a₂ = (r2 + s2) • ν a₂ := by rw [hrs2, one_smul]
          rw [add_smul] at h1'; rw [← hEq2, smul_sub]
          calc r2 • ν a₂ + s2 • ν b₂ = r2 • ν a₂ + s2 • ν a₂ + (s2 • ν b₂ - s2 • ν a₂) := by abel
            _ = ν a₂ + (s2 • ν b₂ - s2 • ν a₂) := by rw [← h1']
        rw [hlam_eq, smul_smul] at hq_e2
        calc ν a₂ = q - (s2 * -lam) • e₁ := by rw [hq_e2]; abel
          _ = ν a₁ + s1 • e₁ - (s2 * -lam) • e₁ := by rw [hq_e1]
          _ = ν a₁ + (s1 + s2 * lam) • e₁ := by rw [add_smul]; ring_nf; module
      have hb2_eq : ν b₂ = ν a₁ + (s1 - r2 * lam) • e₁ := by
        calc ν b₂ = ν a₂ + e₂ := by simp only [e₂]; ring
          _ = ν a₁ + (s1 + s2 * lam) • e₁ + (-lam) • e₁ := by rw [ha2_eq, hlam_eq]
          _ = ν a₁ + (s1 - r2 * lam) • e₁ := by
              have : s1 + s2 * lam + -lam = s1 - r2 * lam := by nlinarith
              rw [add_assoc, ← add_smul, this]
      have hpt_on : ∀ t : ℝ, 0 < t → t < 1 → ν a₁ + t • e₁ ∈ openSegment ℝ (ν a₁) (ν b₁) := by
        intro t ht0 ht1
        refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
        simp only [e₁, sub_smul, one_smul, smul_sub]; abel
      have hpt_on2 : ∀ t : ℝ, s1 - r2 * lam < t → t < s1 + s2 * lam →
          ν a₁ + t • e₁ ∈ openSegment ℝ (ν a₂) (ν b₂) := by
        intro t ht1 ht2
        let α := (t - (s1 - r2 * lam)) / lam
        let β := ((s1 + s2 * lam) - t) / lam
        have hα : 0 < α := div_pos (by linarith) hlam_pos
        have hβ : 0 < β := div_pos (by linarith) hlam_pos
        have hαβ : α + β = 1 := by
          dsimp only [α, β]; field_simp [hlam_pos.ne']; nlinarith
        refine ⟨α, β, hα, hβ, hαβ, ?_⟩
        rw [ha2_eq, hb2_eq]
        have hcoeff : α * (s1 + s2 * lam) + β * (s1 - r2 * lam) = t := by
          dsimp only [α, β]
          have hr2_eq : r2 = 1 - s2 := by linarith
          rw [hr2_eq]; field_simp [hlam_pos.ne']; ring
        calc α • (ν a₁ + (s1 + s2 * lam) • e₁) + β • (ν a₁ + (s1 - r2 * lam) • e₁)
            = (α + β) • ν a₁ + (α * (s1 + s2 * lam) + β * (s1 - r2 * lam)) • e₁ := by module
          _ = ν a₁ + t • e₁ := by rw [hαβ, one_smul, hcoeff]
      by_cases h1lt : s1 + s2 * lam < 1
      · exact hvert_off_edge hadj₁ a₂ (ha2_eq ▸ hpt_on (s1 + s2 * lam) (by nlinarith) h1lt)
      · by_cases h1gt : 1 < s1 + s2 * lam
        · exact hvert_off_edge hadj₂ b₁
            (by rw [show ν b₁ = ν a₁ + (1 : ℝ) • e₁ by simp [e₁]]
                exact hpt_on2 1 (by nlinarith) h1gt)
        · have h1eq : s1 + s2 * lam = 1 := by linarith
          have ha2_b1 : a₂ = b₁ := hinj_ν (by rw [ha2_eq, h1eq, one_smul]; simp [e₁])
          by_cases h0gt : 0 < s1 - r2 * lam
          · exact hvert_off_edge hadj₁ b₂ (hb2_eq ▸ hpt_on (s1 - r2 * lam) h0gt (by nlinarith))
          · by_cases h0lt : s1 - r2 * lam < 0
            · exact hvert_off_edge hadj₂ a₁
                (by rw [show ν a₁ = ν a₁ + (0 : ℝ) • e₁ by simp]
                    exact hpt_on2 0 h0lt (by nlinarith))
            · have h0eq : s1 - r2 * lam = 0 := by linarith
              have hb2_a1 : b₂ = a₁ := hinj_ν (by rw [hb2_eq, h0eq, zero_smul, add_zero])
              exact hne_s (by rw [ha2_b1, hb2_a1, Sym2.eq_swap])
    · obtain ⟨ξ, -, hξ1, hξ2⟩ := exists_cross2D_pos_pair he₁_ne he₂_ne hanti
      let w := -ξ
      have hw1 : 0 < cross2D e₁ w := by rw [cross2D_neg_right, cross2D_skew, neg_neg]; exact hξ1
      have hw2 : 0 < cross2D e₂ w := by rw [cross2D_neg_right, cross2D_skew, neg_neg]; exact hξ2
      obtain ⟨r₁, hr₁, hstep₁⟩ := exists_small_step_mem_polyOpen_at_edge hF₁_conv ⟨k₁, hk₁⟩
        (by simpa only [hk₁a, hk₁b] using hq1') (by simpa only [hk₁a, hk₁b] using hw1)
      obtain ⟨r₂, hr₂, hstep₂⟩ := exists_small_step_mem_polyOpen_at_edge hF₂_conv ⟨k₂, hk₂⟩
        (by simpa only [hk₂a, hk₂b] using hq2') (by simpa only [hk₂a, hk₂b] using hw2)
      let ε := min r₁ r₂ / 2
      have hε_pos : 0 < ε := by positivity
      exact Set.disjoint_left.mp (hdisj F₁ hF₁ F₂ hF₂ hF_ne)
        (hstep₁ ε hε_pos (by dsimp only [ε]; linarith [min_le_left r₁ r₂]))
        (hstep₂ ε hε_pos (by dsimp only [ε]; linarith [min_le_right r₁ r₂]))
  -- Assemble `SimpleGraph.IsPlanarDrawing` and `SimpleGraph.ConvexDrawing`.
  have hseg_Ioo : ∀ a b : ℂ, _root_.Path.segment a b '' Set.Ioo (0 : unitInterval) 1 =
      openSegment ℝ a b := fun a b ↦ by
    ext z; constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨1 - (t : ℝ), (t : ℝ), sub_pos.mpr ht1, ht0, by ring, ?_⟩
      rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
    · rintro ⟨s, t, hs, ht, hst, rfl⟩
      have hs' : s = 1 - t := by linarith
      refine ⟨⟨t, Set.mem_Icc.mpr ⟨ht.le, by linarith⟩⟩, ⟨ht, by change t < 1; linarith⟩, ?_⟩
      rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
      change (1 - t) • a + t • b = s • a + t • b
      rw [hs']
  have hseg_range : ∀ a b : ℂ, Set.range (_root_.Path.segment a b) = segment ℝ a b := fun a b ↦ by
    ext z; constructor
    · rintro ⟨t, rfl⟩
      refine ⟨1 - (t : ℝ), (t : ℝ), sub_nonneg.mpr t.2.2, t.2.1, by ring, ?_⟩
      rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
    · rintro ⟨s, t, hs, ht, hst, rfl⟩
      have hs' : s = 1 - t := by linarith
      refine ⟨⟨t, Set.mem_Icc.mpr ⟨ht, by linarith⟩⟩, ?_⟩
      rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
      change (1 - t) • a + t • b = s • a + t • b
      rw [hs']
  have hplanar : H.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) := by
    rw [SimpleGraph.isPlanarDrawing_iff]
    refine ⟨hinj_ν, ?_, ?_, ?_, ?_⟩
    · intro u v huv t₁ t₂ hEq
      have hne : ν v - ν u ≠ 0 := sub_ne_zero.mpr (hadj_ne huv).symm
      rw [_root_.Path.segment_apply, _root_.Path.segment_apply,
        AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at hEq
      have hsub : ((t₁ : ℝ) - (t₂ : ℝ)) • (ν v - ν u) = 0 := by
        calc ((t₁ : ℝ) - (t₂ : ℝ)) • (ν v - ν u)
            = ((1 - (t₁ : ℝ)) • ν u + (t₁ : ℝ) • ν v) -
              ((1 - (t₂ : ℝ)) • ν u + (t₂ : ℝ) • ν v) := by module
          _ = 0 := by rw [hEq, sub_self]
      have hteq : (t₁ : ℝ) = (t₂ : ℝ) := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne)
      exact Subtype.ext hteq
    · intro u v _; rw [hseg_range, hseg_range, segment_symm]
    · intro u v huv w; rw [hseg_Ioo]; exact hvert_off_edge huv w
    · intro u v u' v' h₁ h₂ hne; rw [hseg_Ioo, hseg_Ioo]; exact hedge_disj h₁ h₂ hne
  exact ⟨{
    ν := ν
    planar := hplanar
    outer := outer
    outer_cycle := hout_cyc
    outer_convex := hconv_ν
    verts_in_outer := tuttePos_mem_polyClosed h3 hout_cyc hout_conv
    faces := faces
    faces_cycle := hfaces_cyc
    faces_convex := hfaces_conv
    inc_outer := hinc_outer
    inc_inner := hinc_inner }, rfl, rfl, rfl, hν_eq⟩

end TutteConvexDrawing

end Papers.arxiv_2410_12083
