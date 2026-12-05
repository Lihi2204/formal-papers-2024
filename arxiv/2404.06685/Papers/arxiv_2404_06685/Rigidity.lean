module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dandan Fan, Xiaofeng Gu, Huiqiu Lin,
   "Spectral expansion properties of pseudorandom bipartite graphs", arXiv:2404.06685 (v1),
   https://arxiv.org/abs/2404.06685. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06685.BipartiteMixing
public import Papers.arxiv_2404_06685.Connectivity
public import PaperLib.Combinatorics.Rigidity.PlanarRigidPacking
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.GortlerHealyThurston

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Planar Rigidity, Rigid Packings, and Global Rigidity of Biregular Graphs (`arXiv:2404.06685v1`)

Formalizes Section 2.4 (`\label{thm:rigid}`, Corollaries 1--2) and
repaired Section 3.4 of Fan--Gu--Lin (`arXiv:2404.06685v1`) via `biregular_edge_proportion`,
`SimpleGraph.hasSpanningRigidPacking_of_forall_covering`, and
`EuclideanGeometry.jacksonJordan_isGloballyRigid_iff`, avoiding the refuted Lemma 3.1
(`Papers.arxiv_2404_06685.lemma_three_one_false`; see `README.md#formalization-notes`).

## Main declarations

- `Papers.arxiv_2404_06685.biregular_edge_proportion`
- `Papers.arxiv_2404_06685.spanning_rigid_packing_of_biregular`
- `Papers.arxiv_2404_06685.spanning_two_connected_packing_of_biregular`
- `Papers.arxiv_2404_06685.spanning_two_connected_packing_of_isBipartite_isBiregularOfDegrees`
- `Papers.arxiv_2404_06685.isRigidGraph_of_biregular`
- `Papers.arxiv_2404_06685.isRigidGraph_of_isBipartite_isBiregularOfDegrees`
- `Papers.arxiv_2404_06685.vertex_connected_three_and_redundantly_rigid_of_biregular`
- `Papers.arxiv_2404_06685.globally_rigid_of_biregular`
-/

public section

namespace Papers.arxiv_2404_06685

open SimpleGraph Finset

section BiregularBasics

private lemma biregular_card_and_edge_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {a b k : ℕ}
    (h : G.IsBiregularWith X Y a b) (hcard : 1 < Fintype.card V)
    (hk : 1 ≤ k) (hka : 6 * k ≤ a) (hkb : 6 * k ≤ b) :
    6 ≤ X.card ∧ 6 ≤ Y.card ∧ X.card + Y.card = Fintype.card V ∧
      12 ≤ Fintype.card V ∧ 3 * k * Fintype.card V ≤ G.edgeFinset.card ∧
      k * (2 * Fintype.card V - 3) ≤ G.edgeFinset.card := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hXne, hYne⟩ := h.nonempty_parts (by omega) (by omega)
  have haY := h.card_le_right hXne; have hbX := h.card_le_left hYne
  have hXY : X.card + Y.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint h.disjoint, h.union_eq_univ, Finset.card_univ]
  have hEL := h.card_edgeFinset_eq_left; have hER := h.card_edgeFinset_eq_right
  have h3kn : 3 * k * Fintype.card V ≤ G.edgeFinset.card := by
    nlinarith [show 6 * k * X.card ≤ G.edgeFinset.card by nlinarith,
      show 6 * k * Y.card ≤ G.edgeFinset.card by nlinarith]
  have hkN : k * (2 * Fintype.card V - 3) ≤ G.edgeFinset.card := by
    have h2kn : k * (2 * Fintype.card V - 3) ≤ 2 * k * Fintype.card V := by
      zify [show 3 ≤ 2 * Fintype.card V by omega]; nlinarith
    nlinarith
  exact ⟨by omega, by omega, hXY, by omega, h3kn, hkN⟩

private lemma ceil_sub_one_div_two_ge_three {a : ℕ} (ha : 6 ≤ a) :
    3 ≤ Nat.ceil (((a : ℝ) - 1) / 2) := by
  by_contra hlt
  have hle : Nat.ceil (((a : ℝ) - 1) / 2) ≤ 2 := by omega
  rw [show ((a : ℝ) - 1) / 2 = (((a : ℤ) - 1 : ℤ) : ℝ) / 2 by push_cast; ring,
    nat_ceil_div_two_le_iff] at hle; omega

private lemma ceil_sub_two_div_two_ge_two {a : ℕ} (ha : 6 ≤ a) :
    2 ≤ Nat.ceil (((a : ℝ) - 2) / 2) := by
  by_contra hlt
  have hle : Nat.ceil (((a : ℝ) - 2) / 2) ≤ 1 := by omega
  rw [show ((a : ℝ) - 2) / 2 = (((a : ℤ) - 2 : ℤ) : ℝ) / 2 by push_cast; ring,
    nat_ceil_div_two_le_iff] at hle; omega

end BiregularBasics

section EdgeProportion

private lemma edge_proportion_linear_steps {a b x y n E e s t sp tp : ℤ}
    (ha : 6 ≤ a) (hb : 6 ≤ b) (hx : 6 ≤ x) (hy : 6 ≤ y)
    (hn : n = x + y) (hEx : E = a * x) (hEy : E = b * y) (hxs : s + sp = x) (hyt : t + tp = y)
    (hsp0 : 0 ≤ sp) (htp0 : 0 ≤ tp) (hST : 3 ≤ s + t) (heL : e ≤ a * s) (heR : e ≤ b * t)
    (heE : e ≤ E) (hbad : E * (2 * (s + t) - 3) < e * (2 * n - 3)) :
    1 ≤ s ∧ 1 ≤ t ∧ 1 ≤ sp ∧ 1 ≤ tp ∧
      2 * (t * x - s * y) < 3 * sp ∧ 2 * (s * y - t * x) < 3 * tp ∧
      3 * x * y * (sp + tp) ^ 2 < 4 * n ^ 2 * sp * tp := by
  have hEpos : 0 < E := by nlinarith
  have h2pos : 0 < E * (2 * (s + t) - 3) := mul_pos hEpos (by omega)
  have h2n3 : 0 ≤ 2 * n - 3 := by omega
  have hs1 : 1 ≤ s := by
    by_contra h; linarith [mul_nonpos_of_nonpos_of_nonneg (by nlinarith : e ≤ 0) h2n3]
  have ht1 : 1 ≤ t := by
    by_contra h; linarith [mul_nonpos_of_nonpos_of_nonneg (by nlinarith : e ≤ 0) h2n3]
  have hst_lt : s + t < n := by
    by_contra hge
    have := mul_le_mul_of_nonneg_right heE h2n3
    rw [show s + t = n by omega] at hbad; omega
  have hdiff1 : 2 * (t * x - s * y) < 3 * sp := by
    have hmul := lt_of_lt_of_le hbad (mul_le_mul_of_nonneg_right heL (by omega))
    rw [hEx, hn, ← hxs] at hmul
    have hmul_a : 2 * a * (t * (s + sp) - s * y) < 3 * a * sp := by linarith
    rw [hxs] at hmul_a; exact lt_of_not_ge fun _ ↦ by nlinarith
  have hdiff2 : 2 * (s * y - t * x) < 3 * tp := by
    have hmul := lt_of_lt_of_le hbad (mul_le_mul_of_nonneg_right heR (by omega))
    rw [hEy, hn, ← hyt] at hmul
    have hmul_b : 2 * b * (s * (t + tp) - t * x) < 3 * b * tp := by linarith
    rw [hyt] at hmul_b; exact lt_of_not_ge fun _ ↦ by nlinarith
  have hrel1 : (2 * y - 3) * sp < 2 * x * tp := by
    linarith [show t * x - s * y = y * sp - x * tp by linear_combination x * hyt - y * hxs]
  have hrel2 : (2 * x - 3) * tp < 2 * y * sp := by
    linarith [show s * y - t * x = x * tp - y * sp by linear_combination y * hxs - x * hyt]
  have hsp1 : 1 ≤ sp := by by_contra hle; rw [show sp = 0 by omega, mul_zero] at hrel2; nlinarith
  have htp1 : 1 ≤ tp := by by_contra hle; rw [show tp = 0 by omega, mul_zero] at hrel1; nlinarith
  have h3x : 3 * x * tp < 4 * y * sp := by nlinarith
  have h3y : 3 * y * sp < 4 * x * tp := by nlinarith
  have hquad : 3 * x * y * (sp + tp) ^ 2 < 4 * n ^ 2 * sp * tp := by
    have h1 := mul_pos (show 0 < x * sp by positivity) (show 0 < 4 * x * tp - 3 * y * sp by omega)
    have h2 := mul_pos (show 0 < y * tp by positivity) (show 0 < 4 * y * sp - 3 * x * tp by omega)
    have h3 : 0 < 2 * x * y * sp * tp := by positivity
    rw [hn]; linarith
  exact ⟨hs1, ht1, hsp1, htp1, hdiff1, hdiff2, hquad⟩

private lemma half_lt_left_of_edge_proportion_lt {a b x y n E e s t sp : ℤ}
    (ha : 6 ≤ a) (hb : 6 ≤ b) (hx : 6 ≤ x) (hn : n = x + y) (hEx : E = a * x) (hEy : E = b * y)
    (hxs : s + sp = x) (hs1 : 1 ≤ s) (ht1 : 1 ≤ t) (hST : 3 ≤ s + t) (heST : e ≤ s * t)
    (hdiff1 : 2 * (t * x - s * y) < 3 * sp)
    (hbad : E * (2 * (s + t) - 3) < e * (2 * n - 3)) :
    b < 2 * s := by
  by_contra hle
  have h2s : 2 * s ≤ b := by omega
  obtain ⟨hEpos, hypos⟩ : 0 < E ∧ 0 < y := ⟨by nlinarith, by nlinarith⟩
  have hlin : 2 * b * t < 2 * a * s + 3 * b := by
    have hmul : 2 * b * (t * x - s * y) < 3 * b * sp := by
      linarith [mul_lt_mul_of_pos_left hdiff1 (by omega : 0 < b)]
    have hbx : b * y = a * x := by linarith
    have h3bx : 3 * b * sp < 3 * b * x := mul_lt_mul_of_pos_left (by omega) (by omega : 0 < 3 * b)
    have hid : 2 * b * (t * x - s * y) = 2 * x * (b * t - a * s) := by
      linear_combination -2 * s * hbx
    have hlt_x : 0 < x * (2 * a * s + 3 * b - 2 * b * t) := by linarith
    exact lt_of_not_ge fun _ ↦ by nlinarith
  have hta : t < a := by nlinarith
  have hrect := lt_of_lt_of_le hbad (mul_le_mul_of_nonneg_right heST (by omega))
  have hcomb : 3 * a * b ≤ 2 * b * s * (a - t) + 2 * a * t * (b - s) := by
    by_cases ht3 : 3 ≤ t
    · have h1 : 0 ≤ 2 * b * s * (a - t) := by positivity
      have hbt : 3 * b ≤ t * (2 * (b - s)) := by nlinarith
      nlinarith
    · by_cases hs1' : s = 1
      · have ht_eq : t = 2 := by omega
        subst hs1' ht_eq; nlinarith
      · have hs2 : 2 ≤ s := by omega
        have hbat : 0 ≤ b * (a - t) := by nlinarith
        have h4b : 4 * b * (a - t) ≤ 2 * b * s * (a - t) := by
          nlinarith [mul_le_mul_of_nonneg_left (by omega : 4 ≤ 2 * s) hbat]
        have h1 : 2 * a * b ≤ 2 * b * s * (a - t) := by nlinarith
        have h2' := le_mul_of_one_le_right (show 0 ≤ a * (2 * (b - s)) by nlinarith) ht1
        have h1' : a * b ≤ a * (2 * (b - s)) := mul_le_mul_of_nonneg_left (by omega) (by omega)
        linarith
  have hid : a * b * (E * (2 * (s + t) - 3) - s * t * (2 * n - 3)) =
      E * (2 * b * s * (a - t) + 2 * a * t * (b - s) - 3 * a * b) + 3 * a * b * s * t := by
    rw [hn]; linear_combination 2 * b * s * t * hEx + 2 * a * s * t * hEy
  have h1 := mul_nonneg hEpos.le (show 0 ≤ 2 * b * s * (a - t) + 2 * a * t * (b - s) - 3 * a * b
    by omega)
  have h2 : 0 < 3 * a * b * s * t := by positivity
  have hneg := mul_neg_of_pos_of_neg (show 0 < a * b by positivity)
    (show E * (2 * (s + t) - 3) - s * t * (2 * n - 3) < 0 by omega)
  linarith

private lemma edge_proportion_max_bound {a b x y n E s t sp tp : ℤ}
    (hn : n = x + y) (hEx : E = a * x) (hEy : E = b * y) (hxs : s + sp = x) (hyt : t + tp = y)
    (hdiff1 : 2 * (t * x - s * y) < 3 * sp) (hdiff2 : 2 * (s * y - t * x) < 3 * tp) :
    (a * s + b * t) * (2 * n - 3) - 2 * E * (2 * (s + t) - 3) ≤ 3 * max a b * (sp + tp) := by
  rw [show (a * s + b * t) * (2 * n - 3) - 2 * E * (2 * (s + t) - 3) =
      2 * (a - b) * (s * y - t * x) + 3 * (a * sp + b * tp) by
    rw [hn, show 2 * E = a * x + b * y by linarith, ← hxs, ← hyt]; ring]
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]
    linarith [mul_le_mul_of_nonneg_left hdiff1.le (show 0 ≤ b - a by omega)]
  · rw [max_eq_left hba]
    linarith [mul_le_mul_of_nonneg_left hdiff2.le (show 0 ≤ a - b by omega)]

private lemma edge_proportion_real_contradiction {a b x y n E e s t sp tp m₁ m₂ cut : ℕ}
    {lam : ℝ} (ha : 6 ≤ a) (hn12 : 12 ≤ n) (hx : 0 < x) (hy : 0 < y)
    (hs1 : 1 ≤ s) (ht1 : 1 ≤ t) (hsp1 : 1 ≤ sp) (htp1 : 1 ≤ tp)
    (hm₁_ge : 3 ≤ m₁) (hm₂_ge : 3 ≤ m₂) (hm₁_le : m₁ ≤ s) (hm₂_le : m₂ ≤ t)
    (hbadZ : (E : ℤ) * (2 * ((s : ℤ) + (t : ℤ)) - 3) < (e : ℤ) * (2 * (n : ℤ) - 3))
    (hquadZ : 3 * (x : ℤ) * (y : ℤ) * ((sp : ℤ) + (tp : ℤ)) ^ 2 <
      4 * (n : ℤ) ^ 2 * (sp : ℤ) * (tp : ℤ))
    (hmax_Z : ((a : ℤ) * (s : ℤ) + (b : ℤ) * (t : ℤ)) * (2 * (n : ℤ) - 3) -
      2 * (E : ℤ) * (2 * ((s : ℤ) + (t : ℤ)) - 3) ≤
      3 * max (a : ℤ) (b : ℤ) * ((sp : ℤ) + (tp : ℤ)))
    (hdeg_id : cut + 2 * e = a * s + b * t)
    (he_eml : 2 * (Real.sqrt ((a : ℝ) * (b : ℝ)) - lam) /
        Real.sqrt ((x : ℝ) * (y : ℝ)) *
        Real.sqrt ((s : ℝ) * (sp : ℝ) * (t : ℝ) * (tp : ℝ)) ≤ (cut : ℝ))
    (hlam : lam ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) -
      (3 + (max a b : ℝ)) / Real.sqrt ((m₂ : ℝ) * (m₁ : ℝ))) :
    False := by
  set rxy : ℝ := Real.sqrt ((x : ℝ) * y); set rcut : ℝ := Real.sqrt ((s : ℝ) * sp * t * tp)
  set rm : ℝ := Real.sqrt ((m₂ : ℝ) * m₁)
  set rall : ℝ := Real.sqrt ((x : ℝ) * y * ((m₂ : ℝ) * m₁))
  have h12nR : (12 : ℝ) ≤ n := by exact_mod_cast hn12
  have h2n3_pos : (0 : ℝ) < 2 * n - 3 := by linarith only [h12nR]
  have hdegR : (cut : ℝ) + 2 * e = (a : ℝ) * s + b * t := by exact_mod_cast hdeg_id
  have hmul_upper := mul_le_mul_of_nonneg_right
    (show 2 * (e : ℝ) + 2 * (Real.sqrt ((a : ℝ) * b) - lam) / rxy * rcut ≤ (a : ℝ) * s + b * t
      by linarith only [hdegR, he_eml]) h2n3_pos.le
  have hmax_R : ((a : ℝ) * s + b * t) * (2 * n - 3) -
      2 * E * (2 * ((s : ℝ) + t) - 3) ≤ 3 * max (a : ℝ) b * ((sp : ℝ) + tp) := by
    have hcast : (((a : ℤ) * s + b * t) * (2 * (n : ℤ) - 3) - 2 * (E : ℤ) *
        (2 * ((s : ℤ) + t) - 3) : ℝ) ≤ ((3 * max (a : ℤ) b * ((sp : ℤ) + tp) : ℤ) : ℝ) := by
      exact_mod_cast hmax_Z
    push_cast at hcast; exact hcast
  have hbadR : (E : ℝ) * (2 * ((s : ℝ) + t) - 3) < (e : ℝ) * (2 * (n : ℝ) - 3) := by
    exact_mod_cast hbadZ
  set C : ℝ := 2 / rxy * rcut * (2 * n - 3)
  have hC_eq : (Real.sqrt ((a : ℝ) * b) - lam) * C =
      2 * (Real.sqrt ((a : ℝ) * b) - lam) / rxy * rcut * (2 * n - 3) := by dsimp only [C]; ring
  have hgap_lt : (Real.sqrt ((a : ℝ) * b) - lam) * C < 3 * max (a : ℝ) b * ((sp : ℝ) + tp) := by
    linarith only [hmul_upper, hmax_R, hbadR, hC_eq]
  have hm_sq_pos : 0 < rm := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (by omega))
    (Nat.cast_pos.mpr (by omega)))
  have hrxy_pos : 0 < rxy := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hx)
    (Nat.cast_pos.mpr hy))
  have hrall_pos : 0 < rall := Real.sqrt_pos.mpr (mul_pos (mul_pos (Nat.cast_pos.mpr hx)
    (Nat.cast_pos.mpr hy)) (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))))
  have hgap_lb : max (a : ℝ) b / rm < Real.sqrt ((a : ℝ) * b) - lam := by
    have hdiv := div_lt_div_of_pos_right
      (show max (a : ℝ) b < 3 + max (a : ℝ) b by linarith) hm_sq_pos
    change max (a : ℝ) b / rm < (3 + max (a : ℝ) b) / rm at hdiv
    change lam ≤ Real.sqrt ((a : ℝ) * b) - (3 + max (a : ℝ) b) / rm at hlam
    linarith only [hdiv, hlam]
  have hsub_lt := (mul_lt_mul_of_pos_right hgap_lb (by dsimp only [C]; positivity)).trans hgap_lt
  have hmax_pos : (0 : ℝ) < max (a : ℝ) b := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 6)
    (le_trans (by exact_mod_cast ha) (le_max_left (a : ℝ) b))
  have hcancel_max : 2 * (2 * (n : ℝ) - 3) * rcut < 3 * ((sp : ℝ) + tp) * rall := by
    have hid1 : max (a : ℝ) b * (2 * (2 * (n : ℝ) - 3) * rcut) =
        ((max (a : ℝ) b / rm) * C) * (rxy * rm) := by
      dsimp only [C]; field_simp [hm_sq_pos.ne', hrxy_pos.ne']
    rw [(Real.sqrt_mul (by positivity) _).symm] at hid1
    have hmul := mul_lt_mul_of_pos_right hsub_lt hrall_pos
    exact lt_of_mul_lt_mul_left (by linarith only [hid1, hmul] :
      max (a : ℝ) b * (2 * (2 * n - 3) * rcut) <
        max (a : ℝ) b * (3 * ((sp : ℝ) + tp) * rall)) hmax_pos.le
  have hsq_lt := sq_lt_sq' (by linarith [show (0 : ℝ) ≤ 2 * (2 * n - 3) * rcut by positivity,
    show (0 : ℝ) < 3 * ((sp : ℝ) + tp) * rall by positivity]) hcancel_max
  rw [show (2 * (2 * (n : ℝ) - 3) * rcut) ^ 2 = 4 * (2 * n - 3) ^ 2 * ((s : ℝ) * sp * t * tp)
      by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring,
    show (3 * ((sp : ℝ) + tp) * rall) ^ 2 = 9 * ((sp : ℝ) + tp) ^ 2 *
      ((x : ℝ) * y * ((m₂ : ℝ) * m₁)) by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring] at hsq_lt
  have hstep1 : 9 * ((sp : ℝ) + tp) ^ 2 * ((x : ℝ) * y * ((m₂ : ℝ) * m₁)) <
      12 * (n : ℝ) ^ 2 * ((m₂ : ℝ) * m₁) * sp * tp := by
    have hquadR : 3 * (x : ℝ) * y * ((sp : ℝ) + tp) ^ 2 < 4 * (n : ℝ) ^ 2 * sp * tp := by
      exact_mod_cast hquadZ
    linarith only [mul_lt_mul_of_pos_right hquadR
      (by positivity : (0 : ℝ) < 3 * ((m₂ : ℝ) * m₁))]
  have hstep2 := mul_le_mul_of_nonneg_right
    (mul_le_mul (by nlinarith only [h12nR] : 3 * (n : ℝ) ^ 2 ≤ (2 * n - 3) ^ 2)
      (by exact_mod_cast (mul_comm t s ▸ Nat.mul_le_mul hm₂_le hm₁_le) :
        (m₂ : ℝ) * m₁ ≤ (s : ℝ) * t) (by positivity) (by positivity))
    (show 0 ≤ 4 * ((sp : ℝ) * tp) by positivity)
  linarith only [hsq_lt, hstep1, hstep2]

/-- **Spectral biregular edge-proportion covering inequality**: for an `(a, b)`-biregular
bipartite graph `G` with bipartition `(X, Y)` on at least `2` vertices, `6 ≤ a, b`, and
`λ₂ ≤ √(a * b) - (3 + max a b) / √(⌈(a - 1) / 2⌉ * ⌈(b - 1) / 2⌉)`, every pair of subsets
`S ⊆ X` and `T ⊆ Y` with `|S| + |T| ≥ 3` satisfies
`e_G(S, T) * (2 * |V| - 3) ≤ |E(G)| * (2 * (|S| + |T|) - 3)`. -/
theorem biregular_edge_proportion {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {a b : ℕ}
    (h : G.IsBiregularWith X Y a b) (hcard : 1 < Fintype.card V)
    (ha : 6 ≤ a) (hb : 6 ≤ b)
    (hlam : G.adjEigenvalues ⟨1, hcard⟩ ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) -
      (3 + (max a b : ℝ)) /
        Real.sqrt ((Nat.ceil (((a : ℝ) - 1) / 2) : ℝ) * (Nat.ceil (((b : ℝ) - 1) / 2) : ℝ)))
    {S T : Finset V} (hS : S ⊆ X) (hT : T ⊆ Y) (hST : 3 ≤ S.card + T.card) :
    G.bipartiteEdgeCount S T * (2 * Fintype.card V - 3) ≤
      G.edgeFinset.card * (2 * (S.card + T.card) - 3) := by
  by_contra hbad_nat
  push Not at hbad_nat
  obtain ⟨hx6, hy6, hXY, hn12, _, _⟩ :=
    biregular_card_and_edge_bounds h hcard (by decide : 1 ≤ 1) (by omega) (by omega)
  have hsx : S.card ≤ X.card := Finset.card_le_card hS
  have hty : T.card ≤ Y.card := Finset.card_le_card hT
  have heL := bipartiteEdgeCount_le_left_mul h hS hT
  have heR := bipartiteEdgeCount_le_right_mul h hS hT
  have heST := bipartiteEdgeCount_le_card_mul G S T
  have heE : G.bipartiteEdgeCount S T ≤ G.edgeFinset.card :=
    heL.trans (by rw [h.card_edgeFinset_eq_left]; exact Nat.mul_le_mul_left a hsx)
  let sp : ℕ := X.card - S.card; let tp : ℕ := Y.card - T.card
  have hbadZ : (G.edgeFinset.card : ℤ) * (2 * ((S.card : ℤ) + T.card) - 3) <
      (G.bipartiteEdgeCount S T : ℤ) * (2 * Fintype.card V - 3) := by
    have hcast : ((G.edgeFinset.card * (2 * (S.card + T.card) - 3) : ℕ) : ℤ) <
        ((G.bipartiteEdgeCount S T * (2 * Fintype.card V - 3) : ℕ) : ℤ) :=
      Nat.cast_lt.mpr hbad_nat
    zify [show 3 ≤ 2 * (S.card + T.card) by omega, show 3 ≤ 2 * Fintype.card V by omega] at hcast
    exact hcast
  have hExZ : (G.edgeFinset.card : ℤ) = a * X.card := by exact_mod_cast h.card_edgeFinset_eq_left
  have hEyZ : (G.edgeFinset.card : ℤ) = b * Y.card := by exact_mod_cast h.card_edgeFinset_eq_right
  have hnZ : (Fintype.card V : ℤ) = X.card + Y.card := by exact_mod_cast hXY.symm
  have hxsZ : (S.card : ℤ) + sp = X.card := by dsimp only [sp]; zify [hsx]; ring
  have hytZ : (T.card : ℤ) + tp = Y.card := by dsimp only [tp]; zify [hty]; ring
  obtain ⟨hs1, ht1, hsp1, htp1, hdiff1, hdiff2, hquadZ⟩ :=
    edge_proportion_linear_steps (by omega) (by omega) (by omega) (by omega) hnZ hExZ hEyZ
      hxsZ hytZ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hST)
      (by exact_mod_cast heL) (by exact_mod_cast heR) (by exact_mod_cast heE) hbadZ
  have hb_lt : (b : ℤ) < 2 * S.card :=
    half_lt_left_of_edge_proportion_lt (by omega) (by omega) (by omega) hnZ hExZ hEyZ hxsZ hs1 ht1
      (by exact_mod_cast hST) (by exact_mod_cast heST) hdiff1 hbadZ
  have ha_lt : (a : ℤ) < 2 * T.card := by
    have hnZ' : (Fintype.card V : ℤ) = Y.card + X.card := by linarith
    have heST' : (G.bipartiteEdgeCount S T : ℤ) ≤ T.card * S.card := by
      exact_mod_cast (mul_comm S.card T.card ▸ heST)
    have hbadZ' : (G.edgeFinset.card : ℤ) * (2 * ((T.card : ℤ) + S.card) - 3) <
        (G.bipartiteEdgeCount S T : ℤ) * (2 * Fintype.card V - 3) := by linarith
    exact half_lt_left_of_edge_proportion_lt (by omega) (by omega) (by omega) hnZ' hEyZ hExZ
      hytZ ht1 hs1 (by exact_mod_cast (by omega : 3 ≤ T.card + S.card)) heST' hdiff2 hbadZ'
  set m₁ : ℕ := Nat.ceil (((b : ℝ) - 1) / 2); set m₂ : ℕ := Nat.ceil (((a : ℝ) - 1) / 2)
  have hm₁_le : m₁ ≤ S.card := by have : 2 * m₁ ≤ b := ceil_sub_one_div_two_le_half; omega
  have hm₂_le : m₂ ≤ T.card := by have : 2 * m₂ ≤ a := ceil_sub_one_div_two_le_half; omega
  let A : Finset V := S ∪ T
  have hAX : A ∩ X = S := by
    dsimp only [A]; rw [Finset.inter_comm, Finset.inter_union_distrib_left, Finset.inter_comm X S,
      Finset.inter_eq_left.mpr hS, Finset.inter_comm X T,
      Finset.disjoint_iff_inter_eq_empty.mp (h.disjoint.symm.mono_left hT), Finset.union_empty]
  have hAY : A ∩ Y = T := by
    dsimp only [A]; rw [Finset.inter_comm, Finset.inter_union_distrib_left, Finset.inter_comm Y S,
      Finset.disjoint_iff_inter_eq_empty.mp (h.disjoint.mono_left hS), Finset.inter_comm Y T,
      Finset.inter_eq_left.mpr hT, Finset.empty_union]
  have hdeg_id := card_edgeBoundaryFinset_add_two_mul_bipartiteEdgeCount h A
  have he_eml := biregular_cut_ge_eml h hcard A (by rw [hAX]; omega)
    (by rw [hAX, Finset.card_sdiff_of_subset hS]; omega)
    (by rw [hAY]; omega) (by rw [hAY, Finset.card_sdiff_of_subset hT]; omega)
  rw [hAX, hAY] at hdeg_id he_eml
  rw [show (X.card : ℝ) - S.card = sp by exact_mod_cast (by omega : sp = sp),
    show (Y.card : ℝ) - T.card = tp by exact_mod_cast (by omega : tp = tp)] at he_eml
  exact edge_proportion_real_contradiction ha hn12 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (ceil_sub_one_div_two_ge_three hb) (ceil_sub_one_div_two_ge_three ha)
    hm₁_le hm₂_le hbadZ hquadZ (edge_proportion_max_bound hnZ hExZ hEyZ hxsZ hytZ hdiff1 hdiff2)
    hdeg_id he_eml hlam

end EdgeProportion

section SpanningRigidPacking

private lemma sum_card_edgeFinsetOn_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {𝒞 : Finset (Finset V)}
    (h𝒞 : SimpleGraph.IsRigidCovering 𝒞) :
    ∑ S ∈ 𝒞, (G.edgeFinsetOn S).card ≤ G.edgeFinset.card := by
  have hpw : (𝒞 : Set (Finset V)).PairwiseDisjoint G.edgeFinsetOn := fun S₁ h₁ S₂ h₂ hne ↦
    G.disjoint_edgeFinsetOn_of_card_inter_le_one
      ((SimpleGraph.isRigidCovering_iff.mp h𝒞).2 h₁ h₂ hne)
  rw [← Finset.card_biUnion hpw]
  exact Finset.card_le_card
    (Finset.biUnion_subset.mpr fun S _ ↦ G.edgeFinsetOn_subset_edgeFinset S)

private lemma sum_edgeFinsetOn_mul_le_edgeFinset_mul_sum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {a b : ℕ}
    (h : G.IsBiregularWith X Y a b) (hcard : 1 < Fintype.card V)
    (ha : 6 ≤ a) (hb : 6 ≤ b)
    (hlam : G.adjEigenvalues ⟨1, hcard⟩ ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) -
      (3 + (max a b : ℝ)) /
        Real.sqrt ((Nat.ceil (((a : ℝ) - 1) / 2) : ℝ) * (Nat.ceil (((b : ℝ) - 1) / 2) : ℝ)))
    {𝒞 : Finset (Finset V)} (h𝒞 : SimpleGraph.IsRigidCovering 𝒞) :
    (∑ S ∈ 𝒞, (G.edgeFinsetOn S).card) * (2 * Fintype.card V - 3) ≤
      G.edgeFinset.card * ∑ S ∈ 𝒞, (2 * S.card - 3) := by
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun S hS ↦ ?_
  have hS3 : 3 ≤ S.card := (SimpleGraph.isRigidCovering_iff.mp h𝒞).1 S hS
  have hS_split : (S ∩ X).card + (S ∩ Y).card = S.card := by
    have hdisj : Disjoint (S ∩ X) (S ∩ Y) :=
      h.disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left,
      h.union_eq_univ, Finset.inter_univ]
  have hprop := biregular_edge_proportion h hcard ha hb hlam
    (Finset.inter_subset_right : S ∩ X ⊆ X) (Finset.inter_subset_right : S ∩ Y ⊆ Y) (by omega)
  rw [card_edgeFinsetOn_eq_bipartiteEdgeCount h S]; rwa [hS_split] at hprop

private lemma covering_packing_step {M K E N k : ℕ} (hEpos : 0 < E)
    (hME : M ≤ E) (hkN : k * N ≤ E) (hMN : M * N ≤ E * K) :
    M + k * N ≤ E + k * K := by
  have hZ : (E : ℤ) * (((E : ℤ) + k * K) - (M + k * N)) ≥ 0 := by
    have h1 := mul_nonneg (show 0 ≤ (E : ℤ) - M by omega) (show 0 ≤ (E : ℤ) - k * N by omega)
    have h2 := mul_nonneg (show (0 : ℤ) ≤ k by positivity)
      (sub_nonneg.mpr (by exact_mod_cast hMN : (M : ℤ) * N ≤ E * K))
    linarith
  have := nonneg_of_mul_nonneg_right hZ (by exact_mod_cast hEpos)
  exact_mod_cast (by omega : (M : ℤ) + k * N ≤ E + k * K)

/-- Sufficient spectral gap condition for `k` pairwise edge-disjoint spanning `2`-rigid
subgraphs in an `(a, b)`-biregular bipartite graph with `a, b ≥ 6 * k`:
if `λ₂ ≤ √(a * b) - (3 * k + max a b) / √(⌈(a - 1) / 2⌉ * ⌈(b - 1) / 2⌉)`, then `G` admits a
spanning `2`-rigid `k`-packing. -/
theorem spanning_rigid_packing_of_biregular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {a b k : ℕ}
    (h : G.IsBiregularWith X Y a b) (hcard : 1 < Fintype.card V)
    (hka : 6 * k ≤ a) (hkb : 6 * k ≤ b)
    (hlam : G.adjEigenvalues ⟨1, hcard⟩ ≤
      Real.sqrt ((a : ℝ) * (b : ℝ)) -
        (3 * (k : ℝ) + (max a b : ℝ)) /
          Real.sqrt ((Nat.ceil (((a : ℝ) - 1) / 2) : ℝ) *
            (Nat.ceil (((b : ℝ) - 1) / 2) : ℝ))) :
    G.HasSpanningRigidPacking k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact SimpleGraph.hasSpanningRigidPacking_zero G
  have ha6 : 6 ≤ a := by omega
  have hb6 : 6 ≤ b := by omega
  obtain ⟨_, _, _, hn12, _, hkN⟩ := biregular_card_and_edge_bounds h hcard hk hka hkb
  have hlam1 : G.adjEigenvalues ⟨1, hcard⟩ ≤
      Real.sqrt ((a : ℝ) * (b : ℝ)) -
        (3 + (max a b : ℝ)) /
          Real.sqrt ((Nat.ceil (((a : ℝ) - 1) / 2) : ℝ) *
            (Nat.ceil (((b : ℝ) - 1) / 2) : ℝ)) := by
    have hsq_pos : 0 < Real.sqrt ((Nat.ceil (((a : ℝ) - 1) / 2) : ℝ) *
        (Nat.ceil (((b : ℝ) - 1) / 2) : ℝ)) := Real.sqrt_pos.mpr (mul_pos
      (Nat.cast_pos.mpr (by have := ceil_sub_one_div_two_ge_three ha6; omega))
      (Nat.cast_pos.mpr (by have := ceil_sub_one_div_two_ge_three hb6; omega)))
    linarith [div_le_div_of_nonneg_right (show 3 + (max a b : ℝ) ≤ 3 * (k : ℝ) + (max a b : ℝ)
      by linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]) hsq_pos.le]
  exact SimpleGraph.hasSpanningRigidPacking_of_forall_covering (by omega) fun 𝒞 h𝒞 ↦
    covering_packing_step (lt_of_lt_of_le (Nat.mul_pos hk (by omega)) hkN)
      (sum_card_edgeFinsetOn_le G h𝒞) hkN
      (sum_edgeFinsetOn_mul_le_edgeFinset_mul_sum h hcard ha6 hb6 hlam1 h𝒞)

/-- Sufficient spectral gap condition for `k` pairwise edge-disjoint spanning `2`-vertex-connected
subgraphs in an `(a, b)`-biregular bipartite graph with `a, b ≥ 6 * k`. -/
theorem spanning_two_connected_packing_of_biregular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {a b k : ℕ}
    (h : G.IsBiregularWith X Y a b) (hcard : 1 < Fintype.card V)
    (hka : 6 * k ≤ a) (hkb : 6 * k ≤ b)
    (hlam : G.adjEigenvalues ⟨1, hcard⟩ ≤
      Real.sqrt ((a : ℝ) * (b : ℝ)) -
        (3 * (k : ℝ) + (max a b : ℝ)) /
          Real.sqrt ((Nat.ceil (((a : ℝ) - 1) / 2) : ℝ) *
            (Nat.ceil (((b : ℝ) - 1) / 2) : ℝ))) :
    ∃ H : Fin k → SimpleGraph V,
      (∀ i, H i ≤ G ∧ (H i).IsVertexConnected 2) ∧
      Pairwise fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  obtain ⟨_, _, _, hn12, _, _⟩ := biregular_card_and_edge_bounds h hcard hk hka hkb
  obtain ⟨H, hH, hdisj⟩ := spanning_rigid_packing_of_biregular h hcard hka hkb hlam
  exact ⟨H, fun i ↦ ⟨(hH i).1, (hH i).2.isVertexConnected_two (by omega)⟩, hdisj⟩

/-- Degree-pair formulation of `spanning_two_connected_packing_of_biregular` for bipartite
`(a, b)`-biregular graphs (`G.IsBipartite` and `G.IsBiregularOfDegrees a b`). -/
theorem spanning_two_connected_packing_of_isBipartite_isBiregularOfDegrees
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b k : ℕ} (hbip : G.IsBipartite) (hreg : G.IsBiregularOfDegrees a b)
    (hcard : 1 < Fintype.card V) (hka : 6 * k ≤ a) (hkb : 6 * k ≤ b)
    (hlam : G.adjEigenvalues ⟨1, hcard⟩ ≤
      Real.sqrt ((a : ℝ) * (b : ℝ)) -
        (3 * (k : ℝ) + (max a b : ℝ)) /
          Real.sqrt ((Nat.ceil (((a : ℝ) - 1) / 2) : ℝ) *
            (Nat.ceil (((b : ℝ) - 1) / 2) : ℝ))) :
    ∃ H : Fin k → SimpleGraph V,
      (∀ i, H i ≤ G ∧ (H i).IsVertexConnected 2) ∧
      Pairwise fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet := by
  obtain ⟨X, Y, h⟩ := exists_isBiregularWith_of_isBipartite_isBiregularOfDegrees hbip hreg
  exact spanning_two_connected_packing_of_biregular h hcard hka hkb hlam

/-- Sufficient spectral gap condition for generic `2`-rigidity (`G.IsRigidGraph 2`) of an
`(a, b)`-biregular bipartite graph with `a, b ≥ 6`. -/
theorem isRigidGraph_of_biregular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {a b : ℕ}
    (h : G.IsBiregularWith X Y a b) (hcard : 1 < Fintype.card V)
    (ha : 6 ≤ a) (hb : 6 ≤ b)
    (hlam : G.adjEigenvalues ⟨1, hcard⟩ ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) -
      (3 + (max a b : ℝ)) /
        Real.sqrt ((Nat.ceil (((a : ℝ) - 1) / 2) : ℝ) * (Nat.ceil (((b : ℝ) - 1) / 2) : ℝ))) :
    G.IsRigidGraph 2 :=
  SimpleGraph.hasSpanningRigidPacking_one_iff.mp
    (spanning_rigid_packing_of_biregular h hcard (by omega) (by omega) (by simpa using hlam))

/-- Degree-pair formulation of `isRigidGraph_of_biregular` for bipartite `(a, b)`-biregular
graphs (`G.IsBipartite` and `G.IsBiregularOfDegrees a b`). -/
theorem isRigidGraph_of_isBipartite_isBiregularOfDegrees {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ}
    (hbip : G.IsBipartite) (hreg : G.IsBiregularOfDegrees a b)
    (hcard : 1 < Fintype.card V) (ha : 6 ≤ a) (hb : 6 ≤ b)
    (hlam : G.adjEigenvalues ⟨1, hcard⟩ ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) -
      (3 + (max a b : ℝ)) /
        Real.sqrt ((Nat.ceil (((a : ℝ) - 1) / 2) : ℝ) * (Nat.ceil (((b : ℝ) - 1) / 2) : ℝ))) :
    G.IsRigidGraph 2 := by
  obtain ⟨X, Y, h⟩ := exists_isBiregularWith_of_isBipartite_isBiregularOfDegrees hbip hreg
  exact isRigidGraph_of_biregular h hcard ha hb hlam

end SpanningRigidPacking

section GlobalRigidity

private lemma hlam_global_implies_conn {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ} (hcard : 1 < Fintype.card V)
    (ha : 6 ≤ a) (hb : 6 ≤ b)
    (hlam : G.adjEigenvalues ⟨1, hcard⟩ ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) -
      (3 + (max a b : ℝ)) /
        Real.sqrt ((Nat.ceil (((a : ℝ) - 2) / 2) : ℝ) * (Nat.ceil (((b : ℝ) - 2) / 2) : ℝ))) :
    G.adjEigenvalues ⟨1, hcard⟩ ≤
      Real.sqrt ((a : ℝ) * (b : ℝ)) -
        (((3 : ℕ) : ℝ) - 1) * ((max a b : ℕ) : ℝ) /
          (2 * Real.sqrt (((a : ℝ) * (b : ℝ)) -
            (((3 : ℕ) : ℝ) - 1) * ((max a b : ℕ) : ℝ))) := by
  set c₂ : ℕ := Nat.ceil (((a : ℝ) - 2) / 2); set c₁ : ℕ := Nat.ceil (((b : ℝ) - 2) / 2)
  have hc₂_ge := ceil_sub_two_div_two_ge_two ha; have hc₁_ge := ceil_sub_two_div_two_ge_two hb
  have hc₂_le := ceil_sub_two_div_two_le_sub_one_half (a := a) (by omega)
  have hc₁_le := ceil_sub_two_div_two_le_sub_one_half (a := b) (by omega)
  have h2max_lt : 2 * max a b < a * b := by
    rcases le_total a b with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;> nlinarith
  have hprod_lt : 4 * (c₂ * c₁) < 4 * (a * b - 2 * max a b) := by
    have h1 : 4 * (c₂ * c₁) ≤ (a - 1) * (b - 1) := by nlinarith
    have h2 : (a - 1) * (b - 1) < 4 * (a * b - 2 * max a b) := by
      zify [show 1 ≤ a by omega, show 1 ≤ b by omega, h2max_lt.le]
      rcases le_total (a : ℤ) b with h | h <;>
        [rw [max_eq_right h]; rw [max_eq_left h]] <;> nlinarith
    omega
  have hc_ltR : (c₂ : ℝ) * c₁ < (a : ℝ) * b - 2 * ((max a b : ℕ) : ℝ) := by
    have hcast : ((c₂ * c₁ : ℕ) : ℝ) < ((a * b - 2 * max a b : ℕ) : ℝ) :=
      Nat.cast_lt.mpr (by omega)
    push_cast [h2max_lt.le] at hcast; rwa [← Nat.cast_max] at hcast
  have hsqrt_c_pos : 0 < Real.sqrt ((c₂ : ℝ) * c₁) :=
    Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
  have hstep1 := div_le_div_of_nonneg_left (Nat.cast_nonneg (max a b)) hsqrt_c_pos
    (Real.sqrt_le_sqrt hc_ltR.le)
  have hstep2 := div_le_div_of_nonneg_right (show ((max a b : ℕ) : ℝ) ≤ 3 + (max a b : ℝ) by
    rw [Nat.cast_max]; linarith) hsqrt_c_pos.le
  rw [show (((3 : ℕ) : ℝ) - 1) * ((max a b : ℕ) : ℝ) /
      (2 * Real.sqrt (((a : ℝ) * b) - (((3 : ℕ) : ℝ) - 1) * ((max a b : ℕ) : ℝ))) =
      ((max a b : ℕ) : ℝ) / Real.sqrt ((a : ℝ) * b - 2 * ((max a b : ℕ) : ℝ)) by norm_num; ring]
  linarith

private lemma hlam_global_implies_edge_proportion {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ} (hcard : 1 < Fintype.card V)
    (ha : 6 ≤ a) (hb : 6 ≤ b)
    (hlam : G.adjEigenvalues ⟨1, hcard⟩ ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) -
      (3 + (max a b : ℝ)) /
        Real.sqrt ((Nat.ceil (((a : ℝ) - 2) / 2) : ℝ) * (Nat.ceil (((b : ℝ) - 2) / 2) : ℝ))) :
    G.adjEigenvalues ⟨1, hcard⟩ ≤
      Real.sqrt ((a : ℝ) * (b : ℝ)) -
        (3 + (max a b : ℝ)) /
          Real.sqrt ((Nat.ceil (((a : ℝ) - 1) / 2) : ℝ) *
            (Nat.ceil (((b : ℝ) - 1) / 2) : ℝ)) := by
  have ha2 := ceil_sub_two_div_two_ge_two ha; have hb2 := ceil_sub_two_div_two_ge_two hb
  have hprod_le : (Nat.ceil (((a : ℝ) - 2) / 2) : ℝ) * (Nat.ceil (((b : ℝ) - 2) / 2) : ℝ) ≤
      (Nat.ceil (((a : ℝ) - 1) / 2) : ℝ) * (Nat.ceil (((b : ℝ) - 1) / 2) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul ceil_sub_two_le_ceil_sub_one ceil_sub_two_le_ceil_sub_one
  have hsqrt_pos : 0 < Real.sqrt ((Nat.ceil (((a : ℝ) - 2) / 2) : ℝ) *
      (Nat.ceil (((b : ℝ) - 2) / 2) : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
  linarith [div_le_div_of_nonneg_left (show 0 ≤ 3 + (max a b : ℝ) by positivity) hsqrt_pos
    (Real.sqrt_le_sqrt hprod_le)]

private lemma edgeFinset_deleteEdges_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : Sym2 V) :
    (G.deleteEdges {f}).edgeFinset = G.edgeFinset.erase f := by
  ext e; simp only [mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff,
    Set.mem_singleton_iff, Finset.mem_erase, ne_eq, and_comm]

private lemma edgeFinsetOn_deleteEdges_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : Sym2 V) (S : Finset V) :
    (G.deleteEdges {f}).edgeFinsetOn S = (G.edgeFinsetOn S).erase f := by
  ext e; simp only [mem_edgeFinsetOn, edgeFinset_deleteEdges_singleton, Finset.mem_erase]; tauto

private lemma deleteEdges_singleton_isRigidGraph_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {a b : ℕ}
    (h : G.IsBiregularWith X Y a b) (hcard : 1 < Fintype.card V)
    (ha : 6 ≤ a) (hb : 6 ≤ b)
    (hlam : G.adjEigenvalues ⟨1, hcard⟩ ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) -
      (3 + (max a b : ℝ)) /
        Real.sqrt ((Nat.ceil (((a : ℝ) - 2) / 2) : ℝ) * (Nat.ceil (((b : ℝ) - 2) / 2) : ℝ)))
    {f : Sym2 V} (hf : f ∈ G.edgeSet) :
    (G.deleteEdges {f}).IsRigidGraph 2 := by
  obtain ⟨_, _, _, hn12, h3nE, hkN⟩ :=
    biregular_card_and_edge_bounds h hcard (by decide : 1 ≤ 1) (by omega) (by omega)
  refine SimpleGraph.hasSpanningRigidPacking_one_iff.mp ?_
  refine SimpleGraph.hasSpanningRigidPacking_of_forall_covering (by omega) fun 𝒞 h𝒞 ↦ ?_
  simp only [one_mul]
  set E : ℕ := G.edgeFinset.card; set N : ℕ := 2 * Fintype.card V - 3
  set K : ℕ := ∑ S ∈ 𝒞, (2 * S.card - 3); set M : ℕ := ∑ S ∈ 𝒞, (G.edgeFinsetOn S).card
  set M' : ℕ := ∑ S ∈ 𝒞, ((G.deleteEdges {f}).edgeFinsetOn S).card
  have hf_fin : f ∈ G.edgeFinset := G.mem_edgeFinset.mpr hf
  have hE_del : (G.deleteEdges {f}).edgeFinset.card = E - 1 := by
    rw [edgeFinset_deleteEdges_singleton, Finset.card_erase_of_mem hf_fin]
  have hE_ge1 : 1 ≤ E := Finset.card_pos.mpr ⟨f, hf_fin⟩
  have hMN : M * N ≤ E * K := sum_edgeFinsetOn_mul_le_edgeFinset_mul_sum h hcard ha hb
    (hlam_global_implies_edge_proportion hcard ha hb hlam) h𝒞
  have hME : M ≤ E := sum_card_edgeFinsetOn_le G h𝒞
  have hpw : (𝒞 : Set (Finset V)).PairwiseDisjoint G.edgeFinsetOn := fun S₁ h₁ S₂ h₂ hne ↦
    G.disjoint_edgeFinsetOn_of_card_inter_le_one
      ((SimpleGraph.isRigidCovering_iff.mp h𝒞).2 h₁ h₂ hne)
  rw [hE_del]
  by_cases hex : ∃ S₀ ∈ 𝒞, f ∈ G.edgeFinsetOn S₀
  · obtain ⟨S₀, hS₀, hfS₀⟩ := hex
    have hS₀' : ((G.deleteEdges {f}).edgeFinsetOn S₀).card + 1 = (G.edgeFinsetOn S₀).card := by
      rw [edgeFinsetOn_deleteEdges_singleton, Finset.card_erase_add_one hfS₀]
    have hrest : ∑ S ∈ 𝒞.erase S₀, ((G.deleteEdges {f}).edgeFinsetOn S).card =
        ∑ S ∈ 𝒞.erase S₀, (G.edgeFinsetOn S).card := Finset.sum_congr rfl fun S hS ↦ by
      rw [edgeFinsetOn_deleteEdges_singleton, Finset.erase_eq_of_notMem (Finset.disjoint_right.mp
        (hpw (Finset.mem_of_mem_erase hS) hS₀ (Finset.ne_of_mem_erase hS)) hfS₀)]
    have hM'_eq : M' + 1 = M := by
      dsimp only [M', M]
      rw [← Finset.add_sum_erase _ _ hS₀, ← Finset.add_sum_erase _ _ hS₀, hrest]; omega
    have hcov := covering_packing_step (k := 1) hE_ge1 hME (by simpa using hkN) hMN
    simp only [one_mul] at hcov; change M' + N ≤ E - 1 + K; omega
  · push Not at hex
    have hM'_eq : M' = M := Finset.sum_congr rfl fun S hS ↦ by
      rw [edgeFinsetOn_deleteEdges_singleton, Finset.erase_eq_of_notMem (hex S hS)]
    have hU : M ≤ E - 1 := by
      have hsub : 𝒞.biUnion G.edgeFinsetOn ⊆ G.edgeFinset.erase f :=
        Finset.biUnion_subset.mpr fun S hS ↦ Finset.subset_erase.mpr
          ⟨G.edgeFinsetOn_subset_edgeFinset S, fun hfS ↦ hex S hS hfS⟩
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_biUnion hpw, Finset.card_erase_of_mem hf_fin] at hcard_le; exact hcard_le
    set U : ℤ := (E : ℤ) - M
    have hEN : 15 ≤ (E : ℤ) - N := by
      dsimp only [N]; zify [show 3 ≤ 2 * Fintype.card V by omega]
      linarith [show (12 : ℤ) ≤ Fintype.card V by exact_mod_cast hn12,
        show 3 * (Fintype.card V : ℤ) ≤ E by exact_mod_cast h3nE]
    have h15 : 15 ≤ U * ((E : ℤ) - N) := by
      nlinarith only [show 1 ≤ U by dsimp only [U]; omega, hEN]
    have hid : (E : ℤ) * (((E : ℤ) - 1) + K - M' - N) =
        U * ((E : ℤ) - N) - E + ((E : ℤ) * K - M * N) := by rw [hM'_eq]; dsimp only [U]; ring
    have hpos : 0 < (E : ℤ) * ((((E : ℤ) - 1) + K - M' - N) + 1) := by
      linarith [show (M : ℤ) * N ≤ E * K by exact_mod_cast hMN]
    have := pos_of_mul_pos_right hpos (by exact_mod_cast (by omega : 0 ≤ E))
    change M' + N ≤ E - 1 + K; zify [hE_ge1]; omega

/-- Spectral gap sufficient condition for simultaneous `3`-vertex-connectivity and redundant
`2`-rigidity of an `(a, b)`-biregular bipartite graph with `a, b ≥ 6`. -/
theorem vertex_connected_three_and_redundantly_rigid_of_biregular
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} {a b : ℕ} (h : G.IsBiregularWith X Y a b) (hcard : 1 < Fintype.card V)
    (ha : 6 ≤ a) (hb : 6 ≤ b)
    (hlam : G.adjEigenvalues ⟨1, hcard⟩ ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) -
      (3 + (max a b : ℝ)) /
        Real.sqrt ((Nat.ceil (((a : ℝ) - 2) / 2) : ℝ) * (Nat.ceil (((b : ℝ) - 2) / 2) : ℝ))) :
    G.IsVertexConnected 3 ∧ G.IsRedundantlyRigidGraph 2 := by
  obtain ⟨_, _, _, hn12, h3nE, _⟩ :=
    biregular_card_and_edge_bounds h hcard (by decide : 1 ≤ 1) (by omega) (by omega)
  have hconn := vertex_connectivity_of_biregular h hcard (k := 3) (by decide) (by omega)
    (by omega) (hlam_global_implies_conn hcard ha hb hlam)
  have hdel_rig : ∀ f ∈ G.edgeSet, (G.deleteEdges {f}).IsRigidGraph 2 := fun f hf ↦
    deleteEdges_singleton_isRigidGraph_two h hcard ha hb hlam hf
  have hch : (2 + 1).choose 2 = 3 := by decide
  have hrk : ∀ {H : SimpleGraph V},
      H.IsRigidGraph 2 → H.rigidityRank 2 + 3 = 2 * Fintype.card V := fun hH ↦ by
    simpa [hch] using (SimpleGraph.isRigidGraph_iff_rigidityRank
      (by omega : 2 ≤ Fintype.card V)).mp hH
  have hG_rig : G.IsRigidGraph 2 := by
    obtain ⟨f, hf⟩ := Finset.card_pos.mp (by omega : 0 < G.edgeFinset.card)
    exact (hdel_rig f (G.mem_edgeFinset.mp hf)).mono (G.deleteEdges_le {f})
  exact ⟨hconn, SimpleGraph.isRedundantlyRigidGraph_two_iff.mpr
    ⟨by omega, hrk hG_rig, fun f hf ↦ hrk (hdel_rig f hf)⟩⟩

/-- **Planar global rigidity of biregular bipartite graphs**: for an `(a, b)`-biregular
bipartite graph `G` with `a, b ≥ 6` and
`λ₂ ≤ √(a * b) - (3 + max a b) / √(⌈(a - 2) / 2⌉ * ⌈(b - 2) / 2⌉)`, every generic planar
framework `(G, p)` is globally rigid in `ℝ²`. -/
theorem globally_rigid_of_biregular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {a b : ℕ}
    (h : G.IsBiregularWith X Y a b) (hcard : 1 < Fintype.card V)
    (ha : 6 ≤ a) (hb : 6 ≤ b)
    (hlam : G.adjEigenvalues ⟨1, hcard⟩ ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) -
      (3 + (max a b : ℝ)) /
        Real.sqrt ((Nat.ceil (((a : ℝ) - 2) / 2) : ℝ) * (Nat.ceil (((b : ℝ) - 2) / 2) : ℝ)))
    {p : V → EuclideanSpace ℝ (Fin 2)} (hp : EuclideanGeometry.IsGenericConfig p) :
    EuclideanGeometry.IsGloballyRigid G p := by
  obtain ⟨_, _, _, hn12, _, _⟩ :=
    biregular_card_and_edge_bounds h hcard (by decide : 1 ≤ 1) (by omega) (by omega)
  obtain ⟨hconn, hred⟩ :=
    vertex_connected_three_and_redundantly_rigid_of_biregular h hcard ha hb hlam
  exact (EuclideanGeometry.jacksonJordan_isGloballyRigid_iff (by omega) hp).mpr ⟨hconn, hred⟩

end GlobalRigidity

end Papers.arxiv_2404_06685
