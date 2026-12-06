module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David A. Cox, "Notes on Three Formulas of
   Abel", arXiv:2410.03745, https://arxiv.org/abs/2410.03745. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Transcendence.DerivationExtension.Polynomial
public import PaperLib.Geometry.Polygon.Pick
public import PaperLib.Geometry.Toric.NewtonPolygon
public import Papers.arxiv_2410_03745.PuiseuxSlopes
import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.RingTheory.HahnSeries.Map

/-!
# Curve Newton Polygons, Interior Monomials, and Abel's Space $\Omega$

Formalization of the planar Newton polygon $P(\chi)$, its supporting half-plane and interior
characterizations, Lemma 5.2, and Proposition 5.3 (1)--(3) in Section 5.2 of David A. Cox,
*Notes on Three Formulas of Abel* (`arXiv:2410.03745v1`), verified under standard Lean axioms.

## Main declarations
- `curveSupport`, `curveNewtonPolygon`, `curveBoundaryVertex`, `mem_curveNewtonPolygon_iff_le`,
  `mem_curveNewtonPolygon_iff`, `mem_interior_curveNewtonPolygon_iff`: planar Newton polygon
  $P(\chi)$, right-boundary vertices $Q_k$, and half-plane / interior characterizations.
- `puiseuxMapRingHom`, `derivation_aeval_eq_mvMapCoeffsAlg`,
  `puiseuxHighestExp_derivation_aeval_div_le_zero`: base-change and $h(\delta\theta/\theta) \le 0$.
- `newton_lemma`, `abelOmegaMonomials`, `abelOmegaPolySpace`, `abelTau`,
  `newton_corollary_abel_minus_one`, `newton_corollary_pi_zero`, `newton_corollary_pi_zero_theta`,
  `newton_corollary_tau`, `newton_corollary_dim`: interior lattice-point criterion, $\varPi = 0$ on
  $\Omega$, ceiling formula for $\tau_m$, and dimension / interior lattice-point count.

## Source correspondence
- `\label{Abelminus1}` parameter-derivative bound (`main.tex:1224-1231`):
  `derivation_aeval_eq_mvMapCoeffsAlg`, `puiseuxHighestExp_derivation_aeval_div_le_zero`.
- `\label{Pineq}` (`main.tex:1344-1362`): `curveNewtonPolygon`, `curveBoundaryVertex`,
  `curveBoundaryVertex_mem_curveNewtonPolygon`, `mem_curveNewtonPolygon_iff_le`,
  `mem_curveNewtonPolygon_iff`, `mem_interior_curveNewtonPolygon_iff`.
- Lemma 5.2 (`\label{NewtonLem}`, `main.tex:1363-1379`): `newton_lemma`.
- Proposition 5.3 and Remark 5.4 (`\label{NewtonCor}`,
  `main.tex:1381-1430`): `abelOmegaMonomials`, `abelOmegaPolySpace`, `abelTau`,
  `newton_corollary_pi_zero`, `newton_corollary_pi_zero_theta`, `newton_corollary_tau`,
  `newton_corollary_dim`.

## Formalization Notes
None.
-/

public section
noncomputable section

namespace Papers.arxiv_2410_03745
open Polynomial MvPolynomial Set TauCeti
open scoped Polynomial.Bivariate LaurentSeries EuclideanGeometry

/-! ### Section 1: Planar Newton Polygon $P(\chi)$ and Supporting Half-Planes -/

section CurveNewtonPolygon
variable {K : Type*} [Field K]

/-- The exponent support of $\chi \in K[x, y]$ inside $\mathbb{Z}^2$. -/
def curveSupport (χ : MvPolynomial (Fin 2) K) : Finset (Fin 2 → ℤ) :=
  @Finset.image _ _ (Classical.decEq _) (fun s ↦ ![(s 0 : ℤ), (s 1 : ℤ)]) χ.support
theorem curveSupport_def (χ : MvPolynomial (Fin 2) K) :
    curveSupport χ =
      @Finset.image _ _ (Classical.decEq _) (fun s ↦ ![(s 0 : ℤ), (s 1 : ℤ)]) χ.support := (rfl)
/-- The Newton polygon $P(\chi) \subseteq \mathbb{R}^2$ of $\chi(x, y)$. -/
def curveNewtonPolygon (χ : MvPolynomial (Fin 2) K) : Set (Fin 2 → ℝ) :=
  TauCeti.Toric.newtonPolygonHull (curveSupport χ)
theorem curveNewtonPolygon_def (χ : MvPolynomial (Fin 2) K) :
    curveNewtonPolygon χ = TauCeti.Toric.newtonPolygonHull (curveSupport χ) := (rfl)
/-- The $k$-th right-boundary point $Q_k = (\sum_{j < k} h_j, n - k) \in \mathbb{R}^2$ of
$P(\chi)$. -/
def curveBoundaryVertex (χ : MvPolynomial (Fin 2) K) (k : ℕ) : Fin 2 → ℝ :=
  ![∑ j ∈ Finset.univ.filter (fun j : Fin (bivarPoly χ).natDegree ↦ j.val < k),
      (curveSlopes χ j : ℝ), ((bivarPoly χ).natDegree : ℝ) - k]
theorem curveBoundaryVertex_def (χ : MvPolynomial (Fin 2) K) (k : ℕ) :
    curveBoundaryVertex χ k =
      ![∑ j ∈ Finset.univ.filter (fun j : Fin (bivarPoly χ).natDegree ↦ j.val < k),
          (curveSlopes χ j : ℝ), ((bivarPoly χ).natDegree : ℝ) - k] := (rfl)

theorem curveBoundaryVertex_zero (χ : MvPolynomial (Fin 2) K) :
    curveBoundaryVertex χ 0 = ![0, ((bivarPoly χ).natDegree : ℝ)] := by
  ext i; fin_cases i <;> simp [curveBoundaryVertex_def]
theorem curveBoundaryVertex_natDegree {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) :
    curveBoundaryVertex χ (bivarPoly χ).natDegree =
      ![(((bivarPoly χ).coeff 0).natDegree : ℝ), 0] := by
  ext i; fin_cases i
  · change (∑ j ∈ Finset.univ.filter (fun j : Fin (bivarPoly χ).natDegree ↦
        j.val < (bivarPoly χ).natDegree), (curveSlopes χ j : ℝ)) =
      (((bivarPoly χ).coeff 0).natDegree : ℝ)
    rw [Finset.filter_true_of_mem (fun j _ ↦ j.isLt)]
    simpa using congrArg (Rat.cast (K := ℝ)) (sum_curveSlopes_eq_natDegree hmon h0)
  · simp [curveBoundaryVertex_def]

theorem mem_curveSupport_iff (χ : MvPolynomial (Fin 2) K) (z : Fin 2 → ℤ) :
    z ∈ curveSupport χ ↔ ∃ s ∈ χ.support, ![(s 0 : ℤ), (s 1 : ℤ)] = z := by
  classical simp [curveSupport_def]
theorem origin_mem_curveSupport {χ : MvPolynomial (Fin 2) K} (h0 : χ.coeff 0 ≠ 0) :
    (![0, 0] : Fin 2 → ℤ) ∈ curveSupport χ :=
  (mem_curveSupport_iff χ _).mpr ⟨0, MvPolynomial.mem_support_iff.mpr h0,
    by ext i; fin_cases i <;> simp⟩
theorem top_mem_curveSupport {χ : MvPolynomial (Fin 2) K} (hmon : (bivarPoly χ).Monic) :
    (![0, ((bivarPoly χ).natDegree : ℤ)] : Fin 2 → ℤ) ∈ curveSupport χ :=
  (mem_curveSupport_iff χ _).mpr ⟨Finsupp.single 1 (bivarPoly χ).natDegree,
    MvPolynomial.mem_support_iff.mpr (by rw [← coeff_bivarPoly_coeff]; simp [hmon.leadingCoeff]),
    by ext i; fin_cases i <;> simp⟩

private lemma contact_mem_curveSupport {χ : MvPolynomial (Fin 2) K} {j : ℕ}
    (hfin : ((laurentEvalPoly χ).newtonPolygon (LaurentSeries.realAddVal K)) j ≠ ⊤)
    (heq : ((laurentEvalPoly χ).newtonPolygon (LaurentSeries.realAddVal K)) j =
      LaurentSeries.realAddVal K ((laurentEvalPoly χ).coeff j)) :
    (![(-(((laurentEvalPoly χ).newtonPolygon (LaurentSeries.realAddVal K)) j).untop₀),
        (j : ℝ)] : Fin 2 → ℝ) ∈ curveNewtonPolygon χ := by
  have hc : (bivarPoly χ).coeff j ≠ 0 := fun hz ↦ hfin (by
    rw [heq, laurentEvalPoly_def, Polynomial.coeff_map, hz, map_zero, AddValuation.map_zero])
  set d := ((bivarPoly χ).coeff j).natDegree
  have hs : Finsupp.single 0 d + Finsupp.single 1 j ∈ χ.support := by
    rw [MvPolynomial.mem_support_iff, ← coeff_bivarPoly_coeff]
    simpa [d] using Polynomial.leadingCoeff_ne_zero.mpr hc
  have hval : ((laurentEvalPoly χ).newtonPolygon (LaurentSeries.realAddVal K)) j =
      ((-(d : ℤ) : ℝ) : WithTop ℝ) := by
    rw [heq, laurentEvalPoly_def, Polynomial.coeff_map]; exact realAddVal_aeval_laurentX hc
  have hmem : (![(d : ℤ), (j : ℤ)] : Fin 2 → ℤ) ∈ curveSupport χ :=
    (mem_curveSupport_iff χ _).mpr ⟨_, hs, by ext i; fin_cases i <;> simp⟩
  have hpt : TauCeti.Toric.intCastVec (![(d : ℤ), (j : ℤ)] : Fin 2 → ℤ) =
      ![-(((laurentEvalPoly χ).newtonPolygon (LaurentSeries.realAddVal K)) j).untop₀, (j : ℝ)] :=
    by rw [hval, WithTop.untop₀_coe]; ext i; fin_cases i <;> simp
  rw [← hpt, curveNewtonPolygon_def]; exact TauCeti.Toric.subset_newtonPolygonHull _ ⟨_, hmem, rfl⟩

/-- Every right-boundary point $Q_k$ ($0 \le k \le n$) belongs to $P(\chi)$. -/
theorem curveBoundaryVertex_mem_curveNewtonPolygon {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) {k : ℕ} (hk : k ≤ (bivarPoly χ).natDegree) :
    curveBoundaryVertex χ k ∈ curveNewtonPolygon χ := by
  set n := (bivarPoly χ).natDegree; set f := laurentEvalPoly χ; set v := LaurentSeries.realAddVal K
  set g := f.newtonPolygon v; set j := n - k
  obtain ⟨hm, hdeg, htr⟩ := laurentEvalPoly_monic_props hmon h0
  have hv : ∀ x, v x = ⊤ → x = 0 := fun _ h ↦ LaurentSeries.realAddVal_eq_top_iff.mp h
  have hj_ne : g j ≠ ⊤ := by
    change f.newtonPolygon v j ≠ ⊤
    rw [Polynomial.newtonPolygon_ne_top_iff v hv hm.ne_zero, hdeg, htr]; omega
  obtain ⟨c, σ, hsup, hcj⟩ := (f.isConvexSeq_newtonPolygon v).exists_affine_minorant_eq hj_ne
  obtain ⟨l, u, hf⟩ := Polynomial.exists_isFiniteFace_newtonPolygon (hm.newtonPolygon_ne_top v) σ
  obtain ⟨c', hc', hface⟩ := hf.exists_intercept
  have hcc' : c = c' := by
    have hsup' := isSupportingLine_iff_forall.mpr hsup
    have hjf : j ∈ supportingFace g σ c := by
      rw [mem_supportingFace, hcj, WithTop.coe_untop₀_of_ne_top hj_ne]
    have hlf : l ∈ supportingFace g σ c' := hface.symm.subset ⟨le_rfl, hf.left_le_right⟩
    exact EReal.coe_injective ((supportingValue_eq_coe_of_mem_supportingFace hsup' hjf).symm.trans
      (supportingValue_eq_coe_of_mem_supportingFace hc' hlf))
  subst c'
  have hj_icc : j ∈ Set.Icc l u := hface.subset (by
    rw [mem_supportingFace, hcj, WithTop.coe_untop₀_of_ne_top hj_ne])
  rw [show curveBoundaryVertex χ k = ![-(g j).untop₀, (j : ℝ)] by
    ext i; fin_cases i
    · simpa [curveBoundaryVertex_def] using sum_curveSlopes_lt_eq_neg_newtonPolygon hmon h0 hk
    · change (n : ℝ) - k = (j : ℝ); rw [Nat.cast_sub hk]]
  have hl_mem := contact_mem_curveSupport hf.left_ne_top
    ((f.isLowerConvexEnvelope_newtonPolygon v).eq_left_of_isFiniteFace hf)
  have hu_mem := contact_mem_curveSupport hf.right_ne_top
    ((f.isLowerConvexEnvelope_newtonPolygon v).eq_right_of_isFiniteFace hf)
  rcases eq_or_lt_of_le hf.left_le_right with rfl | hlu
  · rwa [le_antisymm hj_icc.2 hj_icc.1]
  · set t : ℝ := ((j : ℝ) - l) / ((u : ℝ) - l)
    have hden : (0 : ℝ) < (u : ℝ) - l := sub_pos.mpr (Nat.cast_lt.mpr hlu)
    have ht0 := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj_icc.1)) hden.le
    have ht1 := (div_le_one hden).mpr (sub_le_sub_right (Nat.cast_le.mpr hj_icc.2) _)
    have hgl' : (g l).untop₀ = c + σ * l := by
      change (f.newtonPolygon v l).untop₀ = _
      rw [mem_supportingFace.mp (hface.symm.subset ⟨le_rfl, hf.left_le_right⟩), WithTop.untop₀_coe]
    have hgu' : (g u).untop₀ = c + σ * u := by
      change (f.newtonPolygon v u).untop₀ = _
      rw [mem_supportingFace.mp (hface.symm.subset ⟨hf.left_le_right, le_rfl⟩), WithTop.untop₀_coe]
    rw [show (![-(g j).untop₀, (j : ℝ)] : Fin 2 → ℝ) =
        (1 - t) • ![-(g l).untop₀, (l : ℝ)] + t • ![-(g u).untop₀, (u : ℝ)] by
      ext i; fin_cases i
      · change -(g j).untop₀ = (1 - t) * -(g l).untop₀ + t * -(g u).untop₀
        rw [← hcj, hgl', hgu']; dsimp [t]; field_simp [hden.ne']; ring
      · change (j : ℝ) = (1 - t) * (l : ℝ) + t * (u : ℝ); dsimp [t]; field_simp [hden.ne']; ring]
    exact (TauCeti.Toric.convex_newtonPolygonHull _) hl_mem hu_mem (sub_nonneg.mpr ht1) ht0
      (sub_add_cancel 1 t)

/-- Supporting half-plane characterization of $P(\chi)$ for all monic $\chi$ of degree $n \ge 1$
in $y$ with $\chi(0,0) \neq 0$. -/
theorem mem_curveNewtonPolygon_iff_le {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) (hn : 1 ≤ (bivarPoly χ).natDegree)
    (p : Fin 2 → ℝ) :
    p ∈ curveNewtonPolygon χ ↔
      0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ (bivarPoly χ).natDegree ∧
      ∀ ℓ : Fin (bivarPoly χ).natDegree,
        (p 0 - curveBoundaryVertex χ ℓ.val 0) +
          (p 1 - curveBoundaryVertex χ ℓ.val 1) * (curveSlopes χ ℓ : ℝ) ≤ 0 := by
  set n := (bivarPoly χ).natDegree; set f := laurentEvalPoly χ; set v := LaurentSeries.realAddVal K
  set g := f.newtonPolygon v; obtain ⟨hm, hdeg, htr⟩ := laurentEvalPoly_monic_props hmon h0
  have hv : ∀ x, v x = ⊤ → x = 0 := fun _ h ↦ LaurentSeries.realAddVal_eq_top_iff.mp h
  constructor
  · intro hp
    rw [curveNewtonPolygon_def, TauCeti.Toric.newtonPolygonHull_def] at hp
    let T : Set (Fin 2 → ℝ) := {q | 0 ≤ q 0 ∧ 0 ≤ q 1 ∧ q 1 ≤ (n : ℝ) ∧
      ∀ ℓ : Fin n, (q 0 - curveBoundaryVertex χ ℓ.val 0) +
        (q 1 - curveBoundaryVertex χ ℓ.val 1) * (curveSlopes χ ℓ : ℝ) ≤ 0}
    refine Set.mem_ofPred.mp (convexHull_min (t := T) (fun q hq ↦ ?_)
      (fun x hx y hy a b ha hb hab ↦ ?_) hp)
    · obtain ⟨z, hz, rfl⟩ := (Set.mem_image _ _ _).mp hq
      obtain ⟨s, hs, rfl⟩ := (mem_curveSupport_iff χ z).mp hz
      have hcs : ((bivarPoly χ).coeff (s 1)).coeff (s 0) ≠ 0 :=
        (coeff_bivarPoly_coeff χ s).symm ▸ MvPolynomial.mem_support_iff.mp hs
      have hcj : (bivarPoly χ).coeff (s 1) ≠ 0 := fun hz' ↦ hcs (by simp [hz'])
      have hs1 : s 1 ≤ n := Polynomial.le_natDegree_of_ne_zero hcj
      have hs0 : (s 0 : ℝ) ≤ ((bivarPoly χ).coeff (s 1)).natDegree :=
        Nat.cast_le.mpr (Polynomial.le_natDegree_of_ne_zero hcs)
      refine Set.mem_ofPred.mpr ⟨by simp, by simp, by simpa using hs1, fun ℓ ↦ ?_⟩
      set j := n - 1 - ℓ.val
      have hj_ne : g j ≠ ⊤ := by
        change f.newtonPolygon v j ≠ ⊤
        rw [Polynomial.newtonPolygon_ne_top_iff v hv hm.ne_zero, hdeg, htr]; have := ℓ.isLt; omega
      have hj1_ne : g (j + 1) ≠ ⊤ := by
        change f.newtonPolygon v (j + 1) ≠ ⊤
        rw [Polynomial.newtonPolygon_ne_top_iff v hv hm.ne_zero, hdeg, htr]; have := ℓ.isLt; omega
      have hle_v := ((f.isConvexSeq_newtonPolygon v).supportingLine_le hj_ne hj1_ne (s 1)).trans
        (f.newtonPolygon_le v (s 1))
      rw [show f.coeff (s 1) = Polynomial.aeval (laurentX K) ((bivarPoly χ).coeff (s 1)) by
          simp [f, laurentEvalPoly_def], realAddVal_aeval_laurentX hcj, WithTop.coe_le_coe,
        ← curveSlopes_cast hmon h0 ℓ] at hle_v
      have hQ0 : curveBoundaryVertex χ ℓ.val 0 = -(g (j + 1)).untop₀ := by
        have hsub : n - ℓ.val = j + 1 := by have := ℓ.isLt; omega
        have hsum_eq := sum_curveSlopes_lt_eq_neg_newtonPolygon hmon h0 ℓ.isLt.le
        rw [curveBoundaryVertex_def, Matrix.cons_val_zero]
        exact hsum_eq.trans (by dsimp only [g, f, v, n] at hsub ⊢; rw [hsub])
      have hQ1 : curveBoundaryVertex χ ℓ.val 1 = (j : ℝ) + 1 := by
        change (n : ℝ) - (ℓ.val : ℝ) = (j : ℝ) + 1
        have : ((j + 1 + ℓ.val : ℕ) : ℝ) = (n : ℝ) := congrArg Nat.cast (by have := ℓ.isLt; omega)
        push_cast at this; linarith
      have hgj : (g j).untop₀ = (g (j + 1)).untop₀ - (curveSlopes χ ℓ : ℝ) := by
        have : (curveSlopes χ ℓ : ℝ) = (g (j + 1)).untop₀ - (g j).untop₀ := by
          simpa [unitSlope_def] using curveSlopes_cast hmon h0 ℓ
        linarith
      simp only [TauCeti.Toric.intCastVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Int.cast_natCast, hQ0, hQ1]; rw [hgj] at hle_v; push_cast at hle_v; linarith
    · obtain ⟨hx1, hx2, hx3, hx4⟩ := Set.mem_ofPred.mp hx
      obtain ⟨hy1, hy2, hy3, hy4⟩ := Set.mem_ofPred.mp hy
      refine Set.mem_ofPred.mpr
        ⟨by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith,
         by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith,
         by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith, fun ℓ ↦ ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hxℓ := hx4 ℓ; have hyℓ := hy4 ℓ
      set Q := curveBoundaryVertex χ ℓ.val; set sℓ : ℝ := (curveSlopes χ ℓ : ℝ)
      have hid : (a * x 0 + b * y 0 - Q 0) + (a * x 1 + b * y 1 - Q 1) * sℓ =
          a * ((x 0 - Q 0) + (x 1 - Q 1) * sℓ) + b * ((y 0 - Q 0) + (y 1 - Q 1) * sℓ) := by
        linear_combination (Q 0 + Q 1 * sℓ) * hab
      rw [hid]; nlinarith
  · rintro ⟨hu, hv0, hvn, hineq⟩
    have hnpos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
    have hleft_mem : (![0, p 1] : Fin 2 → ℝ) ∈ curveNewtonPolygon χ := by
      set t : ℝ := p 1 / n; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos
      have h00 : (![0, 0] : Fin 2 → ℝ) ∈ curveNewtonPolygon χ :=
        TauCeti.Toric.subset_newtonPolygonHull _ ⟨![0, 0], origin_mem_curveSupport h0,
          by ext i; fin_cases i <;> simp⟩
      have h0n : (![0, (n : ℝ)] : Fin 2 → ℝ) ∈ curveNewtonPolygon χ :=
        TauCeti.Toric.subset_newtonPolygonHull _ ⟨![0, n], top_mem_curveSupport hmon,
          by ext i; fin_cases i <;> simp⟩
      rw [show (![0, p 1] : Fin 2 → ℝ) = (1 - t) • ![0, 0] + t • ![0, (n : ℝ)] by
        ext i; fin_cases i <;> simp [t, div_mul_cancel₀ _ hn_pos.ne']]
      exact (TauCeti.Toric.convex_newtonPolygonHull _) h00 h0n
        (sub_nonneg.mpr ((div_le_one hn_pos).mpr hvn)) (div_nonneg hv0 hn_pos.le)
        (sub_add_cancel 1 t)
    set m : ℕ := min ⌊p 1⌋₊ (n - 1)
    have hm_lt : m < n := lt_of_le_of_lt (min_le_right _ _) (by omega)
    have hm_le : (m : ℝ) ≤ p 1 := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hv0)
    have hp1_le : p 1 ≤ (m : ℝ) + 1 := by
      rcases le_total ⌊p 1⌋₊ (n - 1) with hfl | hfl
      · rw [show m = ⌊p 1⌋₊ from min_eq_left hfl]; exact (Nat.lt_floor_add_one (p 1)).le
      · rw [show m = n - 1 from min_eq_right hfl, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
        exact hvn
    let ℓ : Fin n := ⟨n - 1 - m, by omega⟩
    set s : ℝ := p 1 - m; have hs0 : 0 ≤ s := sub_nonneg.mpr hm_le; have hs1 : s ≤ 1 := by linarith
    set R := s • curveBoundaryVertex χ ℓ.val + (1 - s) • curveBoundaryVertex χ (ℓ.val + 1)
    have hR_mem : R ∈ curveNewtonPolygon χ :=
      (TauCeti.Toric.convex_newtonPolygonHull _)
        (curveBoundaryVertex_mem_curveNewtonPolygon hmon h0 ℓ.isLt.le)
        (curveBoundaryVertex_mem_curveNewtonPolygon hmon h0 (Nat.succ_le_of_lt ℓ.isLt))
        hs0 (sub_nonneg.mpr hs1) (add_sub_cancel s 1)
    have hQ_step : curveBoundaryVertex χ (ℓ.val + 1) 0 =
        curveBoundaryVertex χ ℓ.val 0 + (curveSlopes χ ℓ : ℝ) := by
      simp only [curveBoundaryVertex_def, Matrix.cons_val_zero]
      rw [show Finset.univ.filter (fun j : Fin n ↦ j.val < ℓ.val + 1) =
          insert ℓ (Finset.univ.filter (fun j : Fin n ↦ j.val < ℓ.val)) by
        ext j; simp [Fin.ext_iff]; omega, Finset.sum_insert (by simp), add_comm]
    have hQ1 : curveBoundaryVertex χ ℓ.val 1 = (m : ℝ) + 1 := by
      change (n : ℝ) - (ℓ.val : ℝ) = (m : ℝ) + 1
      have : ((ℓ.val + m + 1 : ℕ) : ℝ) = (n : ℝ) := congrArg Nat.cast (by dsimp [ℓ]; omega)
      push_cast at this; linarith
    have hQ1' : curveBoundaryVertex χ (ℓ.val + 1) 1 = (m : ℝ) := by
      change (n : ℝ) - ((ℓ.val + 1 : ℕ) : ℝ) = (m : ℝ)
      have : ((ℓ.val + 1 + m : ℕ) : ℝ) = (n : ℝ) := congrArg Nat.cast (by dsimp [ℓ]; omega)
      push_cast at this ⊢; linarith
    have hR1 : R 1 = p 1 := by
      simp only [R, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hQ1, hQ1', s]; ring
    have hR0 : p 0 ≤ R 0 := by
      have hℓ := hineq ℓ; simp only [R, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hQ_step]
      rw [hQ1] at hℓ; dsimp [s]; linarith
    rcases eq_or_lt_of_le (hu.trans hR0) with hR0_zero | hR0_pos
    · rwa [show p = ![0, p 1] by
        ext i; fin_cases i; exacts [le_antisymm (hR0.trans hR0_zero.symm.le) hu, rfl]]
    · set t : ℝ := p 0 / R 0
      rw [show p = (1 - t) • ![0, p 1] + t • R by
        ext i; fin_cases i; · simp [t, div_mul_cancel₀ _ hR0_pos.ne']
        · simp [hR1]; ring]
      exact (TauCeti.Toric.convex_newtonPolygonHull _) hleft_mem hR_mem
        (sub_nonneg.mpr ((div_le_one hR0_pos).mpr hR0)) (div_nonneg hu hR0_pos.le)
        (sub_add_cancel 1 t)

/-- Outer-normal half-plane characterization of $P(\chi)$ when $\chi(0,0) \neq 0$ and $h_0 > 0$. -/
theorem mem_curveNewtonPolygon_iff {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) (hn : 1 ≤ (bivarPoly χ).natDegree)
    (hh0 : 0 < curveSlopes χ ⟨0, hn⟩) (p : Fin 2 → ℝ) :
    p ∈ curveNewtonPolygon χ ↔ 0 ≤ p 0 ∧ 0 ≤ p 1 ∧
      ∀ ℓ : Fin (bivarPoly χ).natDegree,
        (p 0 - curveBoundaryVertex χ ℓ.val 0) +
          (p 1 - curveBoundaryVertex χ ℓ.val 1) * (curveSlopes χ ℓ : ℝ) ≤ 0 := by
  rw [mem_curveNewtonPolygon_iff_le hmon h0 hn]
  refine ⟨fun ⟨h1, h2, _, h4⟩ ↦ ⟨h1, h2, h4⟩, fun ⟨h1, h2, h4⟩ ↦ ⟨h1, h2, ?_, h4⟩⟩
  have h := h4 ⟨0, hn⟩; rw [curveBoundaryVertex_zero] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at h
  have : (0 : ℝ) < (curveSlopes χ ⟨0, hn⟩ : ℝ) := by exact_mod_cast hh0
  nlinarith

/-- Interior half-plane characterization of $P(\chi)$, valid for all monic $\chi$ of degree
$n \ge 1$ with $\chi(0,0) \neq 0$. -/
theorem mem_interior_curveNewtonPolygon_iff {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) (hn : 1 ≤ (bivarPoly χ).natDegree)
    (p : Fin 2 → ℝ) :
    p ∈ interior (curveNewtonPolygon χ) ↔
      0 < p 0 ∧ 0 < p 1 ∧ p 1 < (bivarPoly χ).natDegree ∧
      ∀ ℓ : Fin (bivarPoly χ).natDegree,
        (p 0 - curveBoundaryVertex χ ℓ.val 0) +
          (p 1 - curveBoundaryVertex χ ℓ.val 1) * (curveSlopes χ ℓ : ℝ) < 0 := by
  set n := (bivarPoly χ).natDegree
  have hP : curveNewtonPolygon χ =
      {q : Fin 2 → ℝ | 0 ≤ q 0} ∩ {q : Fin 2 → ℝ | 0 ≤ q 1} ∩ {q : Fin 2 → ℝ | q 1 ≤ (n : ℝ)} ∩
      ⋂ ℓ : Fin n, {q : Fin 2 → ℝ |
        (q 0 - curveBoundaryVertex χ ℓ.val 0) +
          (q 1 - curveBoundaryVertex χ ℓ.val 1) * (curveSlopes χ ℓ : ℝ) ≤ 0} := by
    ext q; simp only [mem_curveNewtonPolygon_iff_le hmon h0 hn, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, and_assoc]; rfl
  have hopen : ∀ (a b c : ℝ), a ≠ 0 ∨ b ≠ 0 →
      interior {q : Fin 2 → ℝ | a * q 0 + b * q 1 ≤ c} =
        {q : Fin 2 → ℝ | a * q 0 + b * q 1 < c} := fun a b c hab ↦
    Subset.antisymm (fun q hq ↦ by
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq)
      have hq_mem : q ∈ {q : Fin 2 → ℝ | a * q 0 + b * q 1 ≤ c} := interior_subset hq
      have hq_le : a * q 0 + b * q 1 ≤ c := Set.mem_ofPred.mp hq_mem
      refine Set.mem_ofPred.mpr (lt_of_le_of_ne hq_le fun heq ↦ ?_)
      let s : ℝ → ℝ := fun x ↦ if 0 < x then ε / 2 else -(ε / 2)
      have hs_nn : ∀ x, 0 ≤ x * s x := fun x ↦ by dsimp [s]; split_ifs <;> nlinarith [half_pos hε]
      have hs_pos : ∀ {x}, x ≠ 0 → 0 < x * s x := fun {x} hx ↦ by
        dsimp [s]; split_ifs with hxp
        · exact mul_pos hxp (half_pos hε)
        · have := lt_of_le_of_ne (not_lt.mp hxp) hx; nlinarith [half_pos hε]
      have hdist : dist (![q 0 + s a, q 1 + s b] : Fin 2 → ℝ) q < ε :=
        (dist_pi_lt_iff hε).mpr fun i ↦ by
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
            Matrix.cons_val_one, Real.dist_eq, add_sub_cancel_left] <;>
            dsimp [s] <;> split_ifs <;> simp [abs_of_pos (half_pos hε), half_lt_self hε]
      have hmem : a * (q 0 + s a) + b * (q 1 + s b) ≤ c := Set.mem_ofPred.mp (hball hdist)
      rcases hab with ha | hb <;> [nlinarith [hs_pos ha, hs_nn b]; nlinarith [hs_nn a, hs_pos hb]])
    (interior_maximal (fun _ h ↦ Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp h)))
      (isOpen_lt ((continuous_const.mul (continuous_apply 0)).add
        (continuous_const.mul (continuous_apply 1))) continuous_const))
  rw [hP, interior_inter, interior_inter, interior_inter, interior_iInter_of_finite]
  have h1 : interior {q : Fin 2 → ℝ | 0 ≤ q 0} = {q | 0 < q 0} := by
    rw [show {q : Fin 2 → ℝ | 0 ≤ q 0} = {q | (-1 : ℝ) * q 0 + 0 * q 1 ≤ 0} by ext q; simp,
      hopen (-1) 0 0 (Or.inl (by norm_num))]; ext q; simp
  have h2 : interior {q : Fin 2 → ℝ | 0 ≤ q 1} = {q | 0 < q 1} := by
    rw [show {q : Fin 2 → ℝ | 0 ≤ q 1} = {q | (0 : ℝ) * q 0 + (-1) * q 1 ≤ 0} by ext q; simp,
      hopen 0 (-1) 0 (Or.inr (by norm_num))]; ext q; simp
  have h3 : interior {q : Fin 2 → ℝ | q 1 ≤ (n : ℝ)} = {q | q 1 < (n : ℝ)} := by
    rw [show {q : Fin 2 → ℝ | q 1 ≤ (n : ℝ)} = {q | (0 : ℝ) * q 0 + 1 * q 1 ≤ n} by ext q; simp,
      hopen 0 1 n (Or.inr (by norm_num))]; ext q; simp
  have h4 : ∀ ℓ : Fin n, interior {q : Fin 2 → ℝ |
        (q 0 - curveBoundaryVertex χ ℓ.val 0) +
          (q 1 - curveBoundaryVertex χ ℓ.val 1) * (curveSlopes χ ℓ : ℝ) ≤ 0} =
      {q | (q 0 - curveBoundaryVertex χ ℓ.val 0) +
        (q 1 - curveBoundaryVertex χ ℓ.val 1) * (curveSlopes χ ℓ : ℝ) < 0} := fun ℓ ↦ by
    set cℓ := curveBoundaryVertex χ ℓ.val 0 + curveBoundaryVertex χ ℓ.val 1 * (curveSlopes χ ℓ : ℝ)
    rw [show {q : Fin 2 → ℝ | (q 0 - curveBoundaryVertex χ ℓ.val 0) +
          (q 1 - curveBoundaryVertex χ ℓ.val 1) * (curveSlopes χ ℓ : ℝ) ≤ 0} =
        {q | 1 * q 0 + (curveSlopes χ ℓ : ℝ) * q 1 ≤ cℓ} by
      ext q; simp only [Set.mem_ofPred_eq, cℓ]; constructor <;> intro h <;> linarith,
      hopen 1 (curveSlopes χ ℓ : ℝ) cℓ (Or.inl one_ne_zero)]
    ext q; simp only [Set.mem_ofPred_eq, cℓ]; constructor <;> intro h <;> linarith
  simp only [h1, h2, h3, h4, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, and_assoc]; rfl

end CurveNewtonPolygon

/-! ### Section 2: Lemma 5.2 and Proposition 5.3 ($\Omega$, $\tau_m$, and Dimension Count) -/

section AbelLemmaAndProp
variable {K : Type*} [Field K]

/-- When $\chi$ is monic of degree $n \ge 1$ with $\chi(0,0) \neq 0$ and Puiseux roots $y^{(\ell)}$
having distinct highest terms, $h(x^a (y^{(\ell)})^m / \chi'(y^{(\ell)})) < -1$ for all $\ell$ iff
$(a + 1, m + 1) \in \mathrm{interior}(P(\chi))$. -/
theorem newton_lemma {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) (hn : 1 ≤ (bivarPoly χ).natDegree)
    (y : Fin (bivarPoly χ).natDegree → puiseuxField K) (hy : HasDistinctHighestTerms y)
    (hslopes : ∀ ℓ, puiseuxExp (hy.ne_zero ℓ) = curveSlopes χ ℓ) (a m : ℕ) :
    (∀ ℓ : Fin (bivarPoly χ).natDegree,
        puiseuxHighestExp (puiseuxX K ^ a * y ℓ ^ m /
          (∏ k ∈ Finset.univ.erase ℓ, (y ℓ - y k))) < (-1 : ℚ)) ↔
      (![(a : ℝ) + 1, (m : ℝ) + 1] : Fin 2 → ℝ) ∈ interior (curveNewtonPolygon χ) := by
  have hant : Antitone (fun ℓ ↦ puiseuxExp (hy.ne_zero ℓ)) := fun i j hij ↦ by
    dsimp only; rw [hslopes i, hslopes j]; exact antitone_curveSlopes hmon h0 hij
  rw [abel_ineq_iff_ordered_sum hy hant, mem_interior_curveNewtonPolygon_iff hmon h0 hn]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have heq : ∀ ℓ : Fin (bivarPoly χ).natDegree,
      ((a : ℚ) < (∑ k ∈ Finset.Iio ℓ, puiseuxExp (hy.ne_zero k)) +
        (((bivarPoly χ).natDegree : ℚ) - 1 - ℓ.val - m) * puiseuxExp (hy.ne_zero ℓ) - 1) ↔
      ((a : ℝ) + 1 - curveBoundaryVertex χ ℓ.val 0) +
        ((m : ℝ) + 1 - curveBoundaryVertex χ ℓ.val 1) * (curveSlopes χ ℓ : ℝ) < 0 := fun ℓ ↦ by
    have hsum : (∑ k ∈ Finset.Iio ℓ, (puiseuxExp (hy.ne_zero k) : ℝ)) =
        curveBoundaryVertex χ ℓ.val 0 := by
      simp only [curveBoundaryVertex_def, Matrix.cons_val_zero]
      rw [show Finset.Iio ℓ = Finset.univ.filter (fun j : Fin (bivarPoly χ).natDegree ↦
          j.val < ℓ.val) by ext j; simp]
      exact Finset.sum_congr rfl fun k _ ↦ congrArg Rat.cast (hslopes k)
    rw [← Rat.cast_lt (K := ℝ)]; push_cast; rw [hsum, hslopes ℓ]
    change _ ↔ ((a : ℝ) + 1 - _) + ((m : ℝ) + 1 - (((bivarPoly χ).natDegree : ℝ) - ℓ.val)) * _ < 0
    constructor <;> intro h <;> linarith
  refine ⟨fun hall ↦ ⟨by positivity, by positivity, ?_, fun ℓ ↦ (heq ℓ).mp (hall ℓ)⟩,
    fun ⟨_, _, _, hall⟩ ℓ ↦ (heq ℓ).mpr (hall ℓ)⟩
  by_contra hge; push Not at hge; set n := (bivarPoly χ).natDegree
  have h0_ineq := (heq ⟨0, hn⟩).mp (hall ⟨0, hn⟩)
  rw [curveBoundaryVertex_zero] at h0_ineq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at h0_ineq
  have hh0_neg : (curveSlopes χ ⟨0, hn⟩ : ℝ) < 0 := by by_contra hnn; push Not at hnn; nlinarith
  have hpos : 0 < ∑ j : Fin n, -(curveSlopes χ j : ℝ) :=
    Finset.sum_pos (fun j _ ↦ neg_pos.mpr (lt_of_le_of_lt (Rat.cast_le.mpr
      (antitone_curveSlopes hmon h0 (Fin.le_def.mpr (Nat.zero_le j.val)))) hh0_neg))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [Finset.sum_neg_distrib] at hpos
  have hsum_nn : (0 : ℝ) ≤ ∑ j : Fin n, (curveSlopes χ j : ℝ) := by
    have := congrArg (Rat.cast (K := ℝ)) (sum_curveSlopes_eq_natDegree hmon h0)
    simp only [Rat.cast_sum, Rat.cast_natCast] at this; rw [this]; exact Nat.cast_nonneg _
  linarith

/-- The finite set of exponent pairs $(a, m) \in \mathbb{N}^2$ such that $(a + 1, m + 1)$ lies
in the interior of $P(\chi)$. -/
def abelOmegaMonomials (χ : MvPolynomial (Fin 2) K) : Finset (ℕ × ℕ) :=
  let N := ((bivarPoly χ).support.sup fun j ↦ ((bivarPoly χ).coeff j).natDegree) + 1
  @Finset.filter _ (fun p ↦
      (![(p.1 : ℝ) + 1, (p.2 : ℝ) + 1] : Fin 2 → ℝ) ∈ interior (curveNewtonPolygon χ))
    (fun _ ↦ Classical.propDecidable _) (Finset.range N ×ˢ Finset.range (bivarPoly χ).natDegree)

theorem mem_abelOmegaMonomials_iff {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) (hn : 1 ≤ (bivarPoly χ).natDegree)
    {p : ℕ × ℕ} :
    p ∈ abelOmegaMonomials χ ↔
      (![(p.1 : ℝ) + 1, (p.2 : ℝ) + 1] : Fin 2 → ℝ) ∈ interior (curveNewtonPolygon χ) := by
  classical
  simp only [abelOmegaMonomials, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hp
  have hp_int := (mem_interior_curveNewtonPolygon_iff hmon h0 hn _).mp hp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hp_int
  have hlt2 : p.2 < (bivarPoly χ).natDegree := by
    have : p.2 + 1 < (bivarPoly χ).natDegree := by exact_mod_cast hp_int.2.2.1
    omega
  set M := (bivarPoly χ).support.sup fun j ↦ ((bivarPoly χ).coeff j).natDegree
  have hp_mem : (![(p.1 : ℝ) + 1, (p.2 : ℝ) + 1] : Fin 2 → ℝ) ∈
      convexHull ℝ ((TauCeti.Toric.intCastVec (d := 2)) '' (curveSupport χ : Set (Fin 2 → ℤ))) := by
    simpa [curveNewtonPolygon_def, TauCeti.Toric.newtonPolygonHull_def] using interior_subset hp
  have hle1 : (p.1 : ℝ) + 1 ≤ (M : ℝ) := Set.mem_ofPred.mp (convexHull_min
    (t := {q : Fin 2 → ℝ | q 0 ≤ (M : ℝ)})
    (fun q hq ↦ Set.mem_ofPred.mpr (by
      obtain ⟨z, hz, hzq⟩ := (Set.mem_image _ _ _).mp hq
      obtain ⟨s, hs, rfl⟩ := (mem_curveSupport_iff χ z).mp hz
      have hcs : ((bivarPoly χ).coeff (s 1)).coeff (s 0) ≠ 0 :=
        (coeff_bivarPoly_coeff χ s).symm ▸ MvPolynomial.mem_support_iff.mp hs
      have hcj : s 1 ∈ (bivarPoly χ).support :=
        Polynomial.mem_support_iff.mpr fun hz' ↦ hcs (by simp [hz'])
      have hs0 := (Polynomial.le_natDegree_of_ne_zero hcs).trans
        (Finset.le_sup (f := fun j ↦ ((bivarPoly χ).coeff j).natDegree) hcj)
      rw [← hzq]; simpa using Nat.cast_le (α := ℝ) |>.mpr hs0))
    (fun x hx y hy a b ha hb hab ↦ Set.mem_ofPred.mpr (by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hx' : x 0 ≤ (M : ℝ) := Set.mem_ofPred.mp hx
      have hy' : y 0 ≤ (M : ℝ) := Set.mem_ofPred.mp hy
      nlinarith)) hp_mem)
  have : p.1 + 1 ≤ M := by exact_mod_cast hle1
  exact ⟨by omega, hlt2⟩

/-- Abel's vector space $\Omega \subseteq K[x, y]$ of numerator polynomials
$f_1(x, y) = \sum c_{a,m} x^a y^m$ indexed by interior lattice points of $P(\chi)$. -/
def abelOmegaPolySpace (χ : MvPolynomial (Fin 2) K) : Submodule K (MvPolynomial (Fin 2) K) :=
  Submodule.span K ((fun p : ℕ × ℕ ↦ MvPolynomial.X 0 ^ p.1 * MvPolynomial.X 1 ^ p.2) ''
    (abelOmegaMonomials χ : Set (ℕ × ℕ)))
theorem abelOmegaPolySpace_def (χ : MvPolynomial (Fin 2) K) :
    abelOmegaPolySpace χ =
      Submodule.span K ((fun p : ℕ × ℕ ↦ MvPolynomial.X 0 ^ p.1 * MvPolynomial.X 1 ^ p.2) ''
        (abelOmegaMonomials χ : Set (ℕ × ℕ))) := (rfl)

theorem mem_abelOmegaPolySpace_iff_support {χ f₁ : MvPolynomial (Fin 2) K} :
    f₁ ∈ abelOmegaPolySpace χ ↔ ∀ s ∈ f₁.support, (s 0, s 1) ∈ abelOmegaMonomials χ := by
  rw [abelOmegaPolySpace_def]
  refine ⟨fun hf ↦ Submodule.span_induction
    (p := fun g _ ↦ ∀ s ∈ g.support, (s 0, s 1) ∈ abelOmegaMonomials χ) ?_ (by simp)
    (fun _ _ _ _ ih₁ ih₂ s hs ↦ (Finset.mem_union.mp (MvPolynomial.support_add hs)).elim
      (ih₁ s) (ih₂ s)) (fun _ _ _ ih s hs ↦ ih s (MvPolynomial.support_smul hs)) hf,
    fun hsupp ↦ ?_⟩
  · rintro g ⟨p, hp, rfl⟩ s hs; dsimp only at hs
    have hmon_eq : (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ p.1 * MvPolynomial.X 1 ^ p.2 =
        MvPolynomial.monomial (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) (1 : K) := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_add_index'
        (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]; simp
    rw [hmon_eq, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hs
    split_ifs at hs with heq; · subst heq; simpa using hp
    · exact (hs rfl).elim
  · classical rw [f₁.as_sum]; refine Submodule.sum_mem _ fun s hs ↦ ?_
    have hprod : (s.prod fun n e ↦ (MvPolynomial.X n : MvPolynomial (Fin 2) K) ^ e) =
        MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 1 ^ s 1 := by
      conv_lhs => rw [show s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) from
        Finsupp.ext fun i ↦ by fin_cases i <;> simp]
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]; simp
    rw [show MvPolynomial.monomial s (f₁.coeff s) =
        f₁.coeff s • (MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 1 ^ s 1) by
      simp [MvPolynomial.monomial_eq, hprod, Algebra.smul_def]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(s 0, s 1), hsupp s hs, rfl⟩)

private lemma ext_puiseux {L : Type*} [Field L] {a b : puiseuxField L}
    (h : ∀ q, (a : HahnSeries ℚ L).coeff q = (b : HahnSeries ℚ L).coeff q) : a = b :=
  Subtype.ext (HahnSeries.ext (funext h))
private lemma algebraMap_puiseux_eq_single_zero {F : Type*} [Field F] (c : F) :
    algebraMap F (puiseuxField F) c = puiseuxField.single F 0 c := by
  have h1 : puiseuxField.single F 0 (1 : F) = 1 := Subtype.ext (by simp [puiseuxField.coe_single])
  simpa [h1] using puiseuxField.algebraMap_mul_single c 0 (1 : F)

/-- Coefficientwise field homomorphism `puiseuxField K →+* puiseuxField L` along $\varphi$. -/
def puiseuxMapRingHom {L : Type*} [Field L] (φ : K →+* L) : puiseuxField K →+* puiseuxField L where
  toFun R := ⟨HahnSeries.mapRingHom φ (R : HahnSeries ℚ K), by
    obtain ⟨n, hn⟩ := TauCeti.mem_puiseuxField_iff_exists_den_dvd.mp R.2
    exact TauCeti.mem_puiseuxField_iff_exists_den_dvd.mpr ⟨n, fun q hq ↦ hn q (by
      rwa [HahnSeries.mapRingHom_apply, HahnSeries.support_map_of_injective _ φ.injective] at hq)⟩⟩
  map_one' := Subtype.ext (by simp); map_mul' _ _ := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp); map_add' _ _ := Subtype.ext (by simp)
@[simp] theorem coe_puiseuxMapRingHom {L : Type*} [Field L] (φ : K →+* L) (R : puiseuxField K) :
    (puiseuxMapRingHom φ R : HahnSeries ℚ L) = HahnSeries.mapRingHom φ (R : HahnSeries ℚ K) := (rfl)
@[simp] theorem puiseuxMapRingHom_puiseuxX {L : Type*} [Field L] (φ : K →+* L) :
    puiseuxMapRingHom φ (puiseuxX K) = puiseuxX L := ext_puiseux fun q ↦ by
  simp only [coe_puiseuxMapRingHom, HahnSeries.coeff_mapRingHom, puiseuxX_def,
    puiseuxField.coe_single, HahnSeries.coeff_single]; split_ifs <;> simp
@[simp] theorem puiseuxMapRingHom_algebraMap {L : Type*} [Field L] (φ : K →+* L) (c : K) :
    puiseuxMapRingHom φ (algebraMap K (puiseuxField K) c) = algebraMap L (puiseuxField L) (φ c) :=
  ext_puiseux fun q ↦ by
    simp only [coe_puiseuxMapRingHom, HahnSeries.coeff_mapRingHom,
      algebraMap_puiseux_eq_single_zero, puiseuxField.coe_single, HahnSeries.coeff_single]
    split_ifs <;> simp
@[simp] theorem puiseuxHighestExp_puiseuxMapRingHom {L : Type*} [Field L] (φ : K →+* L)
    (R : puiseuxField K) : puiseuxHighestExp (puiseuxMapRingHom φ R) = puiseuxHighestExp R := by
  simp only [puiseuxHighestExp_def, puiseuxField.addVal_apply, coe_puiseuxMapRingHom,
    HahnSeries.mapRingHom_apply, HahnSeries.orderTop_map_of_injective _ φ.injective]

private lemma coeff_aeval_mvMapCoeffsAlg {L : Type*} [Field L] [Algebra K L]
    (D : Derivation K L L) (yK : puiseuxField K) (θ : MvPolynomial (Fin 2) L) (q : ℚ) :
    (MvPolynomial.aeval ![puiseuxX L, puiseuxMapRingHom (algebraMap K L) yK]
      (PaperLib.Derivation.mvMapCoeffsAlg D θ) : HahnSeries ℚ L).coeff q =
    D ((MvPolynomial.aeval ![puiseuxX L, puiseuxMapRingHom (algebraMap K L) yK] θ :
      HahnSeries ℚ L).coeff q) := by
  induction θ using MvPolynomial.induction_on generalizing q with
  | C c =>
    simp only [PaperLib.Derivation.mvMapCoeffsAlg_C, MvPolynomial.aeval_C,
      algebraMap_puiseux_eq_single_zero, puiseuxField.coe_single, HahnSeries.coeff_single]
    split_ifs <;> simp
  | add p r hp hr =>
    simp only [map_add, IntermediateField.coe_add, HahnSeries.coeff_add, hp, hr]
  | mul_X p i ih =>
    obtain ⟨wK, hwK⟩ : ∃ wK : puiseuxField K,
        (![puiseuxX L, puiseuxMapRingHom (algebraMap K L) yK] : Fin 2 → puiseuxField L) i =
          puiseuxMapRingHom (algebraMap K L) wK := by
      fin_cases i
      · exact ⟨puiseuxX K, (puiseuxMapRingHom_puiseuxX (algebraMap K L)).symm⟩
      · exact ⟨yK, rfl⟩
    rw [PaperLib.Derivation.mvMapCoeffsAlg_mul, PaperLib.Derivation.mvMapCoeffsAlg_X, mul_zero,
      zero_add, MvPolynomial.map_X, map_mul, map_mul, MvPolynomial.aeval_X, hwK,
      mul_comm (puiseuxMapRingHom (algebraMap K L) wK), IntermediateField.coe_mul,
      IntermediateField.coe_mul]
    set A : HahnSeries ℚ L :=
      (MvPolynomial.aeval ![puiseuxX L, puiseuxMapRingHom (algebraMap K L) yK] p).1
    set A' : HahnSeries ℚ L := (MvPolynomial.aeval
      ![puiseuxX L, puiseuxMapRingHom (algebraMap K L) yK]
      (PaperLib.Derivation.mvMapCoeffsAlg D p)).1
    set W : HahnSeries ℚ L := (puiseuxMapRingHom (algebraMap K L) wK).1
    have hsupp : A'.support ⊆ A.support := fun r hr ↦ by
      rw [HahnSeries.mem_support] at hr ⊢; exact fun h0 ↦ hr (by rw [ih r, h0, map_zero])
    change (A' * W).coeff q = D ((A * W).coeff q)
    rw [HahnSeries.coeff_mul_left' A.isPWO_support hsupp, HahnSeries.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun rs _ ↦ ?_
    have hW : W.coeff rs.2 = algebraMap K L ((wK : HahnSeries ℚ K).coeff rs.2) :=
      HahnSeries.coeff_mapRingHom _ _ _
    rw [ih rs.1, hW, mul_comm (A.coeff rs.1), ← Algebra.smul_def, D.map_smul, Algebra.smul_def,
      mul_comm]

private lemma puiseuxHighestExp_mvMapCoeffsAlg_le {L : Type*} [Field L] [Algebra K L]
    (D : Derivation K L L) (yK : puiseuxField K) (θ : MvPolynomial (Fin 2) L) :
    puiseuxHighestExp (MvPolynomial.aeval ![puiseuxX L, puiseuxMapRingHom (algebraMap K L) yK]
      (PaperLib.Derivation.mvMapCoeffsAlg D θ)) ≤
    puiseuxHighestExp
      (MvPolynomial.aeval ![puiseuxX L, puiseuxMapRingHom (algebraMap K L) yK] θ) := by
  set R' := MvPolynomial.aeval ![puiseuxX L, puiseuxMapRingHom (algebraMap K L) yK]
    (PaperLib.Derivation.mvMapCoeffsAlg D θ)
  set R := MvPolynomial.aeval ![puiseuxX L, puiseuxMapRingHom (algebraMap K L) yK] θ
  by_cases hR' : R' = 0; · simp [hR']
  have hR : R ≠ 0 := fun h0 ↦ hR' <| ext_puiseux fun q ↦ by
    rw [ZeroMemClass.coe_zero, HahnSeries.coeff_zero, coeff_aeval_mvMapCoeffsAlg]
    change D ((R : HahnSeries ℚ L).coeff q) = 0
    rw [h0, ZeroMemClass.coe_zero, HahnSeries.coeff_zero, map_zero]
  rw [puiseuxHighestExp_of_ne_zero hR', puiseuxHighestExp_of_ne_zero hR, WithBot.coe_le_coe,
    puiseuxExp_def, puiseuxExp_def, neg_le_neg_iff]
  refine (HahnSeries.le_order_iff_forall (ZeroMemClass.coe_eq_zero.not.mpr hR')).mpr fun q hq ↦ ?_
  rw [coeff_aeval_mvMapCoeffsAlg, HahnSeries.coeff_eq_zero_of_lt_order hq, map_zero]

/-- Any derivation $D'$ on `puiseuxField L` killing $x_0, y_0$ and extending $D$ on $L$ evaluates
on $\theta(x_0, y_0)$ to `(PaperLib.Derivation.mvMapCoeffsAlg D θ)(x_0, y_0)`. -/
theorem derivation_aeval_eq_mvMapCoeffsAlg {L : Type*} [Field L] [Algebra K L]
    (D : Derivation K L L) (D' : Derivation ℤ (puiseuxField L) (puiseuxField L))
    {x₀ y₀ : puiseuxField L} (hx₀ : D' x₀ = 0) (hy₀ : D' y₀ = 0)
    (hL : ∀ c : L, D' (algebraMap L (puiseuxField L) c) = algebraMap L (puiseuxField L) (D c))
    (θ : MvPolynomial (Fin 2) L) :
    D' (MvPolynomial.aeval ![x₀, y₀] θ) =
      MvPolynomial.aeval ![x₀, y₀] (PaperLib.Derivation.mvMapCoeffsAlg D θ) := by
  induction θ using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, hL c, PaperLib.Derivation.mvMapCoeffsAlg_C, MvPolynomial.aeval_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i ih =>
    have hXi : D' (MvPolynomial.aeval ![x₀, y₀] (MvPolynomial.X i : MvPolynomial (Fin 2) L)) = 0 :=
      by fin_cases i <;> [simpa using hx₀; simpa using hy₀]
    rw [map_mul, Derivation.leibniz, ih, hXi, smul_zero, zero_add, smul_eq_mul,
      PaperLib.Derivation.mvMapCoeffsAlg_mul, PaperLib.Derivation.mvMapCoeffsAlg_X, mul_zero,
      zero_add, MvPolynomial.map_X, map_mul]

/-- Logarithmic parameter-derivative bound $h(D'(\theta(x, y_0)) / \theta(x, y_0)) \le 0$ for any
$\theta \in L[x, y]$, $y_0$ over $K$, and derivation $D'$ killing $x, y_0$ and extending $D$. -/
theorem puiseuxHighestExp_derivation_aeval_div_le_zero {L : Type*} [Field L] [Algebra K L]
    (D : Derivation K L L) (D' : Derivation ℤ (puiseuxField L) (puiseuxField L))
    (yK : puiseuxField K) (hx : D' (puiseuxX L) = 0)
    (hy : D' (puiseuxMapRingHom (algebraMap K L) yK) = 0)
    (hL : ∀ c : L, D' (algebraMap L (puiseuxField L) c) = algebraMap L (puiseuxField L) (D c))
    (θ : MvPolynomial (Fin 2) L) :
    puiseuxHighestExp (D' (MvPolynomial.aeval ![puiseuxX L,
        puiseuxMapRingHom (algebraMap K L) yK] θ) /
      MvPolynomial.aeval ![puiseuxX L, puiseuxMapRingHom (algebraMap K L) yK] θ) ≤ (0 : ℚ) := by
  rw [derivation_aeval_eq_mvMapCoeffsAlg D D' hx hy hL θ]
  exact puiseuxHighestExp_div_le_zero_of_le (puiseuxHighestExp_mvMapCoeffsAlg_le D yK θ)

/-- Every polynomial $f_1 \in \mathrm{abelOmegaPolySpace}\,\chi$ satisfies the strict Puiseux
exponent bound $h(f_1(x, y^{(\ell)}) / \chi'(y^{(\ell)})) < -1$ at each branch $y^{(\ell)}$. -/
theorem newton_corollary_abel_minus_one {χ f₁ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) (hn : 1 ≤ (bivarPoly χ).natDegree)
    (y : Fin (bivarPoly χ).natDegree → puiseuxField K) (hy : HasDistinctHighestTerms y)
    (hslopes : ∀ ℓ, puiseuxExp (hy.ne_zero ℓ) = curveSlopes χ ℓ)
    (hf₁ : f₁ ∈ abelOmegaPolySpace χ) (ℓ : Fin (bivarPoly χ).natDegree) :
    puiseuxHighestExp (MvPolynomial.aeval ![puiseuxX K, y ℓ] f₁ /
      (∏ k ∈ Finset.univ.erase ℓ, (y ℓ - y k))) < (-1 : ℚ) := by
  classical set d := ∏ k ∈ Finset.univ.erase ℓ, (y ℓ - y k)
  have hexp : MvPolynomial.aeval ![puiseuxX K, y ℓ] f₁ / d =
      ∑ s ∈ f₁.support, algebraMap K (puiseuxField K) (f₁.coeff s) *
        (puiseuxX K ^ s 0 * y ℓ ^ s 1 / d) := by
    conv_lhs => rw [f₁.as_sum]
    rw [map_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hprod : (s.prod fun i k ↦ (![puiseuxX K, y ℓ] : Fin 2 → puiseuxField K) i ^ k) =
        puiseuxX K ^ s 0 * y ℓ ^ s 1 := by
      conv_lhs => rw [show s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) from
        Finsupp.ext fun i ↦ by fin_cases i <;> simp]
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]; simp
    rw [MvPolynomial.aeval_monomial, hprod, mul_div_assoc]
  rw [hexp]; refine puiseuxHighestExp_sum_lt _ _ (-1) fun s hs ↦ ?_
  have hterm := (newton_lemma hmon h0 hn y hy hslopes (s 0) (s 1)).mpr
    ((mem_abelOmegaMonomials_iff hmon h0 hn).mp (mem_abelOmegaPolySpace_iff_support.mp hf₁ s hs)) ℓ
  rw [puiseuxHighestExp_mul]
  exact (add_le_add_left (puiseuxHighestExp_algebraMap_le_zero _) _).trans_lt
    ((zero_add _).trans_lt hterm)

/-- For every numerator $f_1 \in \mathrm{abelOmegaPolySpace}\,\chi$ and every family
$w : \mathrm{Fin}\,n \to \mathrm{puiseuxField}\,L$ with $h(w_\ell) \le 0$, each branch ratio has
highest exponent $< -1$ and
$\varPi(\sum_\ell (f_1(x, y^{(\ell)}) / \chi'(y^{(\ell)})) w_\ell) = 0$. -/
theorem newton_corollary_pi_zero {L : Type*} [Field L] [Algebra K L]
    {χ f₁ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) (hn : 1 ≤ (bivarPoly χ).natDegree)
    (y : Fin (bivarPoly χ).natDegree → puiseuxField K) (hy : HasDistinctHighestTerms y)
    (hslopes : ∀ ℓ, puiseuxExp (hy.ne_zero ℓ) = curveSlopes χ ℓ)
    (hf₁ : f₁ ∈ abelOmegaPolySpace χ) (w : Fin (bivarPoly χ).natDegree → puiseuxField L)
    (hw : ∀ ℓ, puiseuxHighestExp (w ℓ) ≤ (0 : ℚ)) :
    (∀ ℓ, puiseuxHighestExp (MvPolynomial.aeval ![puiseuxX K, y ℓ] f₁ /
        (∏ k ∈ Finset.univ.erase ℓ, (y ℓ - y k))) < (-1 : ℚ)) ∧
      puiseuxPi (∑ ℓ : Fin (bivarPoly χ).natDegree,
        puiseuxMapRingHom (algebraMap K L)
          (MvPolynomial.aeval ![puiseuxX K, y ℓ] f₁ /
            (∏ k ∈ Finset.univ.erase ℓ, (y ℓ - y k))) * w ℓ) = 0 := by
  have hlt := newton_corollary_abel_minus_one hmon h0 hn y hy hslopes hf₁
  exact ⟨hlt, puiseuxPi_sum_mul_eq_zero Finset.univ _ w
    (fun ℓ _ ↦ by rw [puiseuxHighestExp_puiseuxMapRingHom]; exact hlt ℓ) (fun ℓ _ ↦ hw ℓ)⟩

/-- Specialization of `newton_corollary_pi_zero` to logarithmic parameter derivatives
$\delta\theta(x, y^{(\ell)}) / \theta(x, y^{(\ell)})$ for $\theta \in L[x, y]$ and $D$. -/
theorem newton_corollary_pi_zero_theta {L : Type*} [Field L] [Algebra K L]
    {χ f₁ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) (hn : 1 ≤ (bivarPoly χ).natDegree)
    (y : Fin (bivarPoly χ).natDegree → puiseuxField K) (hy : HasDistinctHighestTerms y)
    (hslopes : ∀ ℓ, puiseuxExp (hy.ne_zero ℓ) = curveSlopes χ ℓ)
    (hf₁ : f₁ ∈ abelOmegaPolySpace χ) (θ : MvPolynomial (Fin 2) L) (D : Derivation K L L) :
    puiseuxPi (∑ ℓ : Fin (bivarPoly χ).natDegree,
      puiseuxMapRingHom (algebraMap K L)
        (MvPolynomial.aeval ![puiseuxX K, y ℓ] f₁ /
          (∏ k ∈ Finset.univ.erase ℓ, (y ℓ - y k))) *
      (MvPolynomial.aeval ![puiseuxX L, puiseuxMapRingHom (algebraMap K L) (y ℓ)]
          (PaperLib.Derivation.mvMapCoeffsAlg D θ) /
        MvPolynomial.aeval ![puiseuxX L, puiseuxMapRingHom (algebraMap K L) (y ℓ)] θ)) = 0 :=
  (newton_corollary_pi_zero hmon h0 hn y hy hslopes hf₁ _ fun ℓ ↦
    puiseuxHighestExp_div_le_zero_of_le (puiseuxHighestExp_mvMapCoeffsAlg_le D (y ℓ) θ)).2

/-- Row maximum $\tau_m \in \mathbb{Z}$: the largest integer $a \ge 0$ with
$(a + 1, m + 1) \in \mathrm{interior}(P(\chi))$, or $-1$ if no such $a$ exists. -/
def abelTau (χ : MvPolynomial (Fin 2) K) (m : ℕ) : ℤ :=
  let row := (abelOmegaMonomials χ).filter (fun p ↦ p.2 = m)
  if h : row.Nonempty then ((row.image Prod.fst).max' (h.image Prod.fst) : ℤ) else -1
theorem abelTau_def (χ : MvPolynomial (Fin 2) K) (m : ℕ) :
    abelTau χ m =
      let row := (abelOmegaMonomials χ).filter (fun p ↦ p.2 = m)
      if h : row.Nonempty then ((row.image Prod.fst).max' (h.image Prod.fst) : ℤ) else -1 := (rfl)

private lemma max_row_eq_ceil_sub_two (s : Finset (ℕ × ℕ)) (m : ℕ) (S : ℚ) (hS : 0 < S)
    (hiff : ∀ a : ℕ, (a, m) ∈ s ↔ (a : ℚ) + 1 < S) :
    (let row := s.filter (fun p ↦ p.2 = m)
     if h : row.Nonempty then ((row.image Prod.fst).max' (h.image Prod.fst) : ℤ) else -1) =
      ⌈S⌉ - 2 := by
  have hceil_pos : (1 : ℤ) ≤ ⌈S⌉ := Int.ceil_pos.mpr hS
  set row := s.filter (fun p ↦ p.2 = m)
  change (if h : row.Nonempty then ((row.image Prod.fst).max' (h.image Prod.fst) : ℤ)
    else -1) = ⌈S⌉ - 2
  split_ifs with hne
  · set M := (row.image Prod.fst).max' (hne.image Prod.fst)
    obtain ⟨p, hp, hp1⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hne.image Prod.fst))
    have hM_mem : (M, m) ∈ s :=
      (show p = (M, m) from Prod.ext hp1 (Finset.mem_filter.mp hp).2) ▸ (Finset.mem_filter.mp hp).1
    have hM_lt : (((M : ℤ) + 1 : ℤ) : ℚ) < S := by push_cast; exact (hiff M).mp hM_mem
    have hM1_ge : S ≤ (((M : ℤ) + 2 : ℤ) : ℚ) := by
      by_contra hlt; push Not at hlt
      have := Finset.le_max' (row.image Prod.fst) (M + 1) (Finset.mem_image.mpr
        ⟨(M + 1, m), Finset.mem_filter.mpr
          ⟨(hiff (M + 1)).mpr (by push_cast at hlt ⊢; linarith), rfl⟩, rfl⟩)
      omega
    have := Int.lt_ceil.mpr hM_lt; have := Int.ceil_le.mpr hM1_ge; omega
  · have hS_le1 : S ≤ ((1 : ℤ) : ℚ) := by
      by_contra hgt; push Not at hgt
      exact hne ⟨(0, m), Finset.mem_filter.mpr ⟨(hiff 0).mpr (by simpa using hgt), rfl⟩⟩
    have := Int.ceil_le.mpr hS_le1; omega

/-- When $\chi$ is monic of degree $n \ge 1$ with $\chi(0,0) \neq 0$ and $\chi$ depends
nontrivially on $x$, $\tau_m = \lceil \sum_{j < n - 1 - m} h_j \rceil - 2$ for $0 \le m \le n-2$. -/
theorem newton_corollary_tau {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0)
    (hx : ∃ s ∈ χ.support, 0 < s 0) {m : ℕ} (hm : m + 1 < (bivarPoly χ).natDegree) :
    abelTau χ m =
      ⌈∑ j ∈ Finset.univ.filter (fun j : Fin (bivarPoly χ).natDegree ↦
          j.val < (bivarPoly χ).natDegree - 1 - m), curveSlopes χ j⌉ - 2 := by
  set n := (bivarPoly χ).natDegree; have hn : 1 ≤ n := (by omega); set k := n - 1 - m
  set S : ℚ := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), curveSlopes χ j
  have hSpos : 0 < S := (sum_curveSlopes_pos_of_exists_pos_x hmon h0 hx).1 k (by omega) (by omega)
  have hpref_diff : ∀ (a b : Fin n), a ≤ b → curveBoundaryVertex χ b.val 0 =
      curveBoundaryVertex χ a.val 0 + ∑ j ∈ Finset.Ico a b, (curveSlopes χ j : ℝ) :=
    fun a b hab ↦ by
      simp only [curveBoundaryVertex_def, Matrix.cons_val_zero]
      rw [show Finset.univ.filter (fun j : Fin n ↦ j.val < b.val) =
          Finset.univ.filter (fun j : Fin n ↦ j.val < a.val) ∪ Finset.Ico a b by
        ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and,
          Finset.mem_Ico, Fin.le_def, Fin.lt_def]; have := Fin.le_def.mp hab; omega,
        Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 ↦ by
          have := (Finset.mem_filter.mp h1).2
          have := Fin.le_def.mp (Finset.mem_Ico.mp h2).1; omega)]
  have hiff : ∀ a : ℕ, (a, m) ∈ abelOmegaMonomials χ ↔ ((a : ℚ) + 1) < S := fun a ↦ by
    rw [mem_abelOmegaMonomials_iff hmon h0 hn, mem_interior_curveNewtonPolygon_iff hmon h0 hn]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hQk0 : curveBoundaryVertex χ k 0 = (S : ℝ) := by
      dsimp only [curveBoundaryVertex_def, Matrix.cons_val_zero, S]; push_cast; rfl
    have hn_eq : ((k + m + 1 : ℕ) : ℝ) = n := by exact_mod_cast (by omega : k + m + 1 = n)
    refine ⟨fun ⟨_, _, _, hall⟩ ↦ ?_, fun haS ↦
      ⟨by positivity, by positivity, by exact_mod_cast hm, fun ℓ ↦ ?_⟩⟩
    · have hℓ := hall ⟨k, by omega⟩; dsimp only at hℓ
      have hQk1 : curveBoundaryVertex χ k 1 = (m : ℝ) + 1 := by
        change (n : ℝ) - k = (m : ℝ) + 1; push_cast at hn_eq; linarith
      rw [hQk0, hQk1, sub_self, zero_mul, add_zero, sub_lt_zero] at hℓ; exact_mod_cast hℓ
    · have hant := antitone_curveSlopes hmon h0; let k' : Fin n := ⟨k, by omega⟩
      have hQ1 : curveBoundaryVertex χ ℓ.val 1 - ((m : ℝ) + 1) = (k : ℝ) - ℓ.val := by
        change ((n : ℝ) - ℓ.val) - ((m : ℝ) + 1) = (k : ℝ) - ℓ.val; push_cast at hn_eq; linarith
      have hbound : (S : ℝ) ≤ curveBoundaryVertex χ ℓ.val 0 +
          ((k : ℝ) - ℓ.val) * (curveSlopes χ ℓ : ℝ) := by
        rcases le_total ℓ k' with hℓk | hkℓ
        · have hd := hpref_diff ℓ k' hℓk; dsimp [k'] at hd; rw [hQk0] at hd
          have hle : ∑ j ∈ Finset.Ico ℓ k', (curveSlopes χ j : ℝ) ≤
              ((k - ℓ.val : ℕ) : ℝ) * (curveSlopes χ ℓ : ℝ) :=
            (Finset.sum_le_sum fun j hj ↦ Rat.cast_le.mpr (hant (Finset.mem_Ico.mp hj).1)).trans_eq
              (by rw [Finset.sum_const, Fin.card_Ico, nsmul_eq_mul])
          rw [Nat.cast_sub (Fin.le_def.mp hℓk)] at hle; linarith
        · have hd := hpref_diff k' ℓ hkℓ; dsimp [k'] at hd; rw [hQk0] at hd
          have hge : ((ℓ.val - k : ℕ) : ℝ) * (curveSlopes χ ℓ : ℝ) ≤
              ∑ j ∈ Finset.Ico k' ℓ, (curveSlopes χ j : ℝ) := by
            rw [show ℓ.val - k = (Finset.Ico k' ℓ).card by rw [Fin.card_Ico],
              ← nsmul_eq_mul, ← Finset.sum_const]
            exact Finset.sum_le_sum fun j hj ↦ Rat.cast_le.mpr (hant (Finset.mem_Ico.mp hj).2.le)
          rw [Nat.cast_sub (Fin.le_def.mp hkℓ)] at hge; linarith
      have haS' : (a : ℝ) + 1 < (S : ℝ) := by exact_mod_cast haS
      have hprod : ((m : ℝ) + 1 - curveBoundaryVertex χ ℓ.val 1) * (curveSlopes χ ℓ : ℝ) =
          -((k : ℝ) - ℓ.val) * (curveSlopes χ ℓ : ℝ) := by
        linear_combination -(curveSlopes χ ℓ : ℝ) * hQ1
      linarith
  rw [abelTau_def]; exact max_row_eq_ceil_sub_two (abelOmegaMonomials χ) m S hSpos hiff

/-- Dimension of $\Omega$, row-sum formula $\sum_{m=0}^{n-2} (\tau_m + 1)$, and bijection with the
interior lattice points of $P(\chi)$. -/
theorem newton_corollary_dim {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) (hn : 1 ≤ (bivarPoly χ).natDegree) :
    Module.finrank K (abelOmegaPolySpace χ) = (abelOmegaMonomials χ).card ∧
      ((abelOmegaMonomials χ).card : ℤ) =
        ∑ m ∈ Finset.range ((bivarPoly χ).natDegree - 1), (abelTau χ m + 1) ∧
      (abelOmegaMonomials χ).card =
        (Polygon.latticePoints ((EuclideanSpace.equiv (Fin 2) ℝ).symm ''
          interior (curveNewtonPolygon χ))).ncard := by
  set n := (bivarPoly χ).natDegree
  have hfinrank : Module.finrank K (abelOmegaPolySpace χ) = (abelOmegaMonomials χ).card := by
    let e : ℕ × ℕ → (Fin 2 →₀ ℕ) := fun p ↦ Finsupp.single 0 p.1 + Finsupp.single 1 p.2
    have he_inj : Function.Injective e := fun p q hpq ↦ Prod.ext
      (by simpa [e] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hpq)
      (by simpa [e] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hpq)
    have hli : LinearIndependent K (fun p : abelOmegaMonomials χ ↦
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ p.1.1 * MvPolynomial.X 1 ^ p.1.2) := by
      rw [show (fun p : abelOmegaMonomials χ ↦
            (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ p.1.1 * MvPolynomial.X 1 ^ p.1.2) =
          (MvPolynomial.basisMonomials (Fin 2) K) ∘ (fun p : abelOmegaMonomials χ ↦ e p.1) from
        funext fun p ↦ by rw [Function.comp_apply, MvPolynomial.coe_basisMonomials]; simp [e,
          MvPolynomial.monomial_eq]]
      exact (MvPolynomial.basisMonomials (Fin 2) K).linearIndependent.comp _
        (he_inj.comp Subtype.val_injective)
    rw [show abelOmegaPolySpace χ = Submodule.span K (Set.range fun p : abelOmegaMonomials χ ↦
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ p.1.1 * MvPolynomial.X 1 ^ p.1.2) by
      rw [abelOmegaPolySpace_def]; congr 1; ext g; simp,
      finrank_span_eq_card hli, Fintype.card_coe]
  have hsum_tau : ((abelOmegaMonomials χ).card : ℤ) =
      ∑ m ∈ Finset.range (n - 1), (abelTau χ m + 1) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd)
      (s := abelOmegaMonomials χ) (t := Finset.range (n - 1)) fun p hp ↦ by
        have hlt := ((mem_interior_curveNewtonPolygon_iff hmon h0 hn _).mp
          ((mem_abelOmegaMonomials_iff hmon h0 hn).mp hp)).2.2.1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hlt
        have : p.2 + 1 < n := by exact_mod_cast hlt
        exact Finset.mem_range.mpr (by omega), Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [abelTau_def]; set row := (abelOmegaMonomials χ).filter (fun p ↦ p.2 = m)
    change (row.card : ℤ) =
      (if h : row.Nonempty then ((row.image Prod.fst).max' (h.image Prod.fst) : ℤ) else -1) + 1
    split_ifs with hne
    · set M := (row.image Prod.fst).max' (hne.image Prod.fst)
      have hrow_eq : row.image Prod.fst = Finset.range (M + 1) := by
        ext a; simp only [Finset.mem_image, Finset.mem_range]
        refine ⟨fun ⟨p, hp, hpa⟩ ↦ Nat.lt_succ_of_le (Finset.le_max' _ a
            (Finset.mem_image.mpr ⟨p, hp, hpa⟩)), fun ha ↦ ?_⟩
        obtain ⟨q, hqm, hq1⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hne.image Prod.fst))
        have hM_int := (mem_interior_curveNewtonPolygon_iff hmon h0 hn _).mp
          ((mem_abelOmegaMonomials_iff hmon h0 hn).mp (Finset.mem_filter.mp hqm).1)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hq1,
          (Finset.mem_filter.mp hqm).2] at hM_int
        have hab : (a : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp ha)
        refine ⟨(a, m), Finset.mem_filter.mpr ⟨(mem_abelOmegaMonomials_iff hmon h0 hn).mpr
          ((mem_interior_curveNewtonPolygon_iff hmon h0 hn _).mpr ?_), rfl⟩, rfl⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨by positivity, by positivity, hM_int.2.2.1, fun ℓ ↦ by linarith [hM_int.2.2.2 ℓ]⟩
      have hinj : Set.InjOn Prod.fst (row : Set (ℕ × ℕ)) := fun p hp q hq h1 ↦
        Prod.ext h1 ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
      rw [← Finset.card_image_of_injOn hinj, hrow_eq, Finset.card_range]; push_cast; ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hncard : (abelOmegaMonomials χ).card =
      (Polygon.latticePoints ((EuclideanSpace.equiv (Fin 2) ℝ).symm ''
        interior (curveNewtonPolygon χ))).ncard := by
    let φ : ℕ × ℕ → (Fin 2 → ℤ) := fun p ↦ ![(p.1 : ℤ) + 1, (p.2 : ℤ) + 1]
    have hφ_inj : Function.Injective φ := fun p q hpq ↦ Prod.ext
      (by have := congrFun hpq 0; simp [φ] at this; omega)
      (by have := congrFun hpq 1; simp [φ] at this; omega)
    have himg : Polygon.latticePoints ((EuclideanSpace.equiv (Fin 2) ℝ).symm ''
        interior (curveNewtonPolygon χ)) = φ '' (abelOmegaMonomials χ : Set (ℕ × ℕ)) := by
      ext z; rw [Polygon.mem_latticePoints, Set.mem_image]
      refine ⟨fun ⟨q, hq, hqz⟩ ↦ ?_, fun ⟨p, hp, hpz⟩ ↦ ⟨![(p.1 : ℝ) + 1, (p.2 : ℝ) + 1],
        (mem_abelOmegaMonomials_iff hmon h0 hn).mp hp, by
          subst hpz; ext i; fin_cases i <;> simp [φ, AlgebraicGeometry.intToEuclidean_apply]⟩⟩
      have hq_eq : q = ![(z 0 : ℝ), (z 1 : ℝ)] := by
        ext i; have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hqz
        rw [AlgebraicGeometry.intToEuclidean_apply] at hi; fin_cases i <;> simpa using hi
      rw [hq_eq] at hq
      have hint := (mem_interior_curveNewtonPolygon_iff hmon h0 hn _).mp hq
      have hz0 : (0 : ℤ) < z 0 := by exact_mod_cast (show (0 : ℝ) < (z 0 : ℝ) from hint.1)
      have hz1 : (0 : ℤ) < z 1 := by exact_mod_cast (show (0 : ℝ) < (z 1 : ℝ) from hint.2.1)
      refine ⟨((z 0 - 1).toNat, (z 1 - 1).toNat), ?_, by ext i; fin_cases i <;> simp [φ] <;> omega⟩
      rw [Finset.mem_coe, mem_abelOmegaMonomials_iff hmon h0 hn]
      have hc0 : ((z 0 - 1).toNat : ℝ) + 1 = z 0 := by
        exact_mod_cast (by omega : ((z 0 - 1).toNat : ℤ) + 1 = z 0)
      have hc1 : ((z 1 - 1).toNat : ℝ) + 1 = z 1 := by
        exact_mod_cast (by omega : ((z 1 - 1).toNat : ℤ) + 1 = z 1)
      rwa [hc0, hc1]
    rw [himg, Set.ncard_image_of_injective _ hφ_inj, Set.ncard_coe_finset]
  exact ⟨hfinrank, hsum_tau, hncard⟩

end AbelLemmaAndProp
end Papers.arxiv_2410_03745
