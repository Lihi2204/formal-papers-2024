module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kristian Haugland, "A generalization of
   the hexastix arrangement to higher dimensions", arXiv:2408.07112 (v1),
   https://arxiv.org/abs/2408.07112. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.PermutohedralLattice.Basic
public import PaperLib.Geometry.Euclidean.PermutohedralLattice.Volume
public import PaperLib.Geometry.Euclidean.PermutohedralLattice.Voronoi
public import PaperLib.NumberTheory.GeometryOfNumbers.VoronoiCovering
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2408_07112.DiscreteLogMatrix
public import Papers.arxiv_2408_07112.HexastixExample
public import Papers.arxiv_2408_07112.LineArrangement
public import Papers.arxiv_2408_07112.PrimePowerFamily
public import Papers.arxiv_2408_07112.PrismDefs

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Three-Dimensional Hexastix Coverage and Four-Dimensional Rhombic Dodecahedron Prisms

Formalization of the three-dimensional hexastix cross-section area $\frac{\sqrt{3}}{16}$ and
$\frac{3}{4}$ space-coverage formula together with the four-dimensional rhombic dodecahedron
cross-section, its $14$ extreme vertices, volume $\frac{2}{27}$, and $\frac{20}{27}$ coverage
formula from Jan Kristian Haugland, *"A generalization of the hexastix arrangement to higher
dimensions"*, `arXiv:2408.07112v1`, verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_07112.voronoiCell_rootLatticeA_eq`,
  `Papers.arxiv_2408_07112.voronoiCell_permutohedralLattice_two_eq`
* `Papers.arxiv_2408_07112.primePowerAnchor_zmodThree_eq_hexastixAnchor`,
  `Papers.arxiv_2408_07112.prismCrossSection_hexastix_eq_ineq`,
  `Papers.arxiv_2408_07112.volume_prismCrossSection_hexastix`,
  `Papers.arxiv_2408_07112.coverageFormula_hexastix`
* `Papers.arxiv_2408_07112.fourDimAnchor`,
  `Papers.arxiv_2408_07112.prismCrossSection_four_eq_ineq`,
  `Papers.arxiv_2408_07112.rhombicDodecahedronVertices`,
  `Papers.arxiv_2408_07112.card_rhombicDodecahedronVertices`,
  `Papers.arxiv_2408_07112.prismCrossSection_four_eq_convexHull`,
  `Papers.arxiv_2408_07112.extremePoints_prismCrossSection_four_eq`,
  `Papers.arxiv_2408_07112.volume_prismCrossSection_four_eq`,
  `Papers.arxiv_2408_07112.coverageFormula_prismCrossSection_four_eq`,
  `Papers.arxiv_2408_07112.galoisFourAnchor`

## Source correspondence

* `main.tex` (`arXiv:2408.07112v1`), Section 1 (`n = 3` coverage
  $\frac{3}{4}$) and Section 4, Example 4.1 (`n = 4` rhombic dodecahedron, volume $\frac{2}{27}$,
  coverage $\frac{20}{27}$).
-/

public section

namespace Papers.arxiv_2408_07112

open Finset MeasureTheory Module Submodule
open scoped EuclideanSpace Pointwise RealInnerProductSpace

private lemma norm_le_norm_sub_iff_two_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) : ‖x‖ ≤ ‖x - y‖ ↔ 2 * ⟪x, y⟫ ≤ ‖y‖ ^ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg x) (norm_nonneg (x - y)), norm_sub_sq_real]
  constructor <;> intro h <;> linarith

private lemma doubleDeleteEmb_succ_last {m : ℕ} (hm : 1 ≤ m) (i : Fin (m + 1)) (r : Fin m) :
    doubleDeleteEmb (m + 1) (by omega) i.castSucc (Fin.last (m + 1))
      (Fin.ne_of_lt (Fin.castSucc_lt_last i)) (r.cast (by omega)) =
      (i.succAbove r).castSucc := by
  have hij : i.castSucc ≠ Fin.last (m + 1) := Fin.ne_of_lt (Fin.castSucc_lt_last i)
  let f := doubleDeleteEmb (m + 1) (by omega) i.castSucc (Fin.last (m + 1)) hij
  let g : Fin (m + 1 - 2 + 1) → Fin (m + 1 + 1) := fun s ↦
    (i.succAbove (s.cast (by omega))).castSucc
  have hg : StrictMono g := fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.2
    ((Fin.strictMono_succAbove i) (Fin.lt_def.2 (Fin.lt_def.1 h)))
  have hrange : Set.range f = Set.range g := by
    ext k; simp only [Set.mem_range]; refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
    · subst hs
      obtain ⟨k₀, hk₀⟩ := Fin.exists_castSucc_eq.2 (doubleDeleteEmb_ne_right (by omega) hij s)
      have hk₀_ne : k₀ ≠ i := fun h ↦ doubleDeleteEmb_ne_left (by omega) hij s (by rw [← hk₀, h])
      obtain ⟨r₀, hr₀⟩ := Fin.exists_succAbove_eq hk₀_ne
      exact ⟨r₀.cast (by omega), by simp [f, g, hr₀, hk₀]⟩
    · subst hs
      exact exists_doubleDeleteEmb_eq (by omega) hij
        (fun h ↦ Fin.succAbove_ne i _ (Fin.castSucc_injective _ h))
        (Fin.ne_of_lt (Fin.castSucc_lt_last _))
  exact (congrFun ((f.strictMono.range_inj_of_wellFoundedLT hg).1 hrange)
    (r.cast (by omega))).trans (by simp [g])

/-! ### 1. Root Lattice $A_d$ Voronoi Cell and Homothety Volume -/

private noncomputable def rootPairVec (d : ℕ) (p q : Fin (d + 1)) :
    Euclidean.zeroSumHyperplane d :=
  ⟨WithLp.toLp 2 fun k : Fin (d + 1) ↦ (if k = p then (1 : ℝ) else 0) - if k = q then 1 else 0,
   by rw [Euclidean.mem_zeroSumHyperplane_iff]; simp⟩

private lemma inner_rootPairVec (d : ℕ) (x : Euclidean.zeroSumHyperplane d) (p q : Fin (d + 1)) :
    ⟪x, rootPairVec d p q⟫ =
      (x : EuclideanSpace ℝ (Fin (d + 1))) p - (x : EuclideanSpace ℝ (Fin (d + 1))) q := by
  change ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
    (rootPairVec d p q : EuclideanSpace ℝ (Fin (d + 1)))⟫ = _
  rw [PiLp.inner_apply]; simp [rootPairVec, RCLike.inner_apply, sub_mul, Finset.sum_sub_distrib]

private lemma norm_sq_rootPairVec {d : ℕ} {p q : Fin (d + 1)} (hpq : p ≠ q) :
    ‖rootPairVec d p q‖ ^ 2 = 2 := by
  change ‖(rootPairVec d p q : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 = 2
  rw [EuclideanSpace.real_norm_sq_eq]
  have hterm (k : Fin (d + 1)) : (rootPairVec d p q : EuclideanSpace ℝ (Fin (d + 1))) k ^ 2 =
      (if k = p then (1 : ℝ) else 0) + if k = q then 1 else 0 := by
    by_cases hkp : k = p <;> by_cases hkq : k = q <;> simp [rootPairVec, hkp, hkq, hpq, hpq.symm]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  norm_num

/-- Closed Voronoi cell of `Euclidean.rootLatticeA d` cut out by `x_i - x_j ≤ 1` (`i ≠ j`). -/
theorem voronoiCell_rootLatticeA_eq (d : ℕ) :
    ZLattice.voronoiCell (Euclidean.rootLatticeA d) =
      {x : Euclidean.zeroSumHyperplane d | ∀ i j : Fin (d + 1), i ≠ j →
        (x : EuclideanSpace ℝ (Fin (d + 1))) i - (x : EuclideanSpace ℝ (Fin (d + 1))) j ≤ 1} := by
  ext x; simp only [ZLattice.mem_voronoiCell_iff, Set.mem_ofPred_eq]
  refine ⟨fun hx i j hij ↦ ?_, fun hx y hy ↦ ?_⟩
  · have hr : rootPairVec d i j ∈ Euclidean.rootLatticeA d := by
      refine Euclidean.mem_rootLatticeA_iff.2 fun k ↦ ?_
      by_cases hki : k = i <;> by_cases hkj : k = j
      · exact absurd (hki.symm.trans hkj) hij
      · exact ⟨1, by simp [rootPairVec, hki, hij]⟩
      · exact ⟨-1, by simp [rootPairVec, hkj, hij.symm]⟩
      · exact ⟨0, by simp [rootPairVec, hki, hkj]⟩
    have hb := (norm_le_norm_sub_iff_two_inner_le x _).1 (hx _ hr)
    rw [inner_rootPairVec, norm_sq_rootPairVec hij] at hb; linarith
  · rw [norm_le_norm_sub_iff_two_inner_le]
    let f (k : Fin (d + 1)) : ℝ := (x : EuclideanSpace ℝ (Fin (d + 1))) k
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    have hMm : Finset.univ.sup' Finset.univ_nonempty f -
        Finset.univ.inf' Finset.univ_nonempty f ≤ 1 := by
      rw [hi₀, hj₀]; rcases eq_or_ne i₀ j₀ with rfl | hij; · simp
      exact hx i₀ j₀ hij
    let c := (Finset.univ.sup' Finset.univ_nonempty f +
      Finset.univ.inf' Finset.univ_nonempty f) / 2
    have hxc (k : Fin (d + 1)) : |f k - c| ≤ 1 / 2 := abs_le.2
      ⟨by have := Finset.inf'_le f (Finset.mem_univ k); dsimp [c]; linarith,
       by have := Finset.le_sup' f (Finset.mem_univ k); dsimp [c]; linarith⟩
    choose z hz using (Euclidean.mem_rootLatticeA_iff).1 hy
    have hin : 2 * ⟪x, y⟫ = ∑ k : Fin (d + 1), 2 * ((f k - c) * (z k : ℝ)) := by
      have h1 : ⟪x, y⟫ = ∑ k, f k * (y : EuclideanSpace ℝ (Fin (d + 1))) k := by
        change ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ = _
        rw [PiLp.inner_apply]; simp [f, RCLike.inner_apply, mul_comm]
      rw [h1, ← sub_zero (∑ k, f k * _), ← mul_zero c, ← Euclidean.sum_coe_zeroSumHyperplane y,
        Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hz k]; ring
    have hny : ‖y‖ ^ 2 = ∑ k : Fin (d + 1), (z k : ℝ) ^ 2 := by
      change ‖(y : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 = _
      rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hz k]
    rw [hin, hny]; refine Finset.sum_le_sum fun k _ ↦ ?_
    have hmul : |(f k - c) * (z k : ℝ)| ≤ (1 / 2) * |(z k : ℝ)| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hxc k) (abs_nonneg _)
    rcases eq_or_ne (z k) 0 with h0 | hne; · simp [h0]
    have h1 : (1 : ℝ) ≤ |(z k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    nlinarith [le_abs_self ((f k - c) * (z k : ℝ)), sq_abs (z k : ℝ)]

private lemma voronoi_eq_smul_voronoiCell_rootLatticeA (d : ℕ) {c : ℝ} (hc : 0 < c)
    {S : Set (Euclidean.zeroSumHyperplane d)}
    (hsub : S ⊆ c • (Euclidean.rootLatticeA d : Set (Euclidean.zeroSumHyperplane d)))
    (hmem : ∀ i j : Fin (d + 1), i ≠ j → c • rootPairVec d i j ∈ S) :
    {x : Euclidean.zeroSumHyperplane d | ∀ y ∈ S, ‖x‖ ≤ ‖x - y‖} =
      c • ZLattice.voronoiCell (Euclidean.rootLatticeA d) := by
  have hscale (x z : Euclidean.zeroSumHyperplane d) :
      ‖x‖ ≤ ‖x - c • z‖ ↔ ‖c⁻¹ • x‖ ≤ ‖c⁻¹ • x - z‖ := by
    have h1 : ‖x‖ = c * ‖c⁻¹ • x‖ := (congrArg norm (smul_inv_smul₀ hc.ne' x).symm).trans
      (by rw [norm_smul, Real.norm_of_nonneg hc.le])
    have h2 : ‖x - c • z‖ = c * ‖c⁻¹ • x - z‖ :=
      (congrArg norm (show x - c • z = c • (c⁻¹ • x - z) by
        rw [smul_sub, smul_inv_smul₀ hc.ne'])).trans
        (by rw [norm_smul, Real.norm_of_nonneg hc.le])
    rw [h1, h2]; exact mul_le_mul_iff_right₀ hc
  ext x; rw [Set.mem_ofPred_eq, Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']
  refine ⟨fun hx ↦ ?_, fun hx y hy ↦ ?_⟩
  · rw [voronoiCell_rootLatticeA_eq d, Set.mem_ofPred_eq]; intro i j hij
    have hb := (norm_le_norm_sub_iff_two_inner_le (c⁻¹ • x) (rootPairVec d i j)).1
      ((hscale x _).1 (hx _ (hmem i j hij)))
    rw [inner_rootPairVec, norm_sq_rootPairVec hij] at hb; linarith
  · obtain ⟨z, hz, rfl⟩ := hsub hy
    exact (hscale x z).2 (ZLattice.mem_voronoiCell_iff.1 hx z hz)

private lemma volume_smul_voronoiCell_rootLatticeA (d : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    volume.real (c • ZLattice.voronoiCell (Euclidean.rootLatticeA d)) =
      c ^ d * Real.sqrt ((d : ℝ) + 1) := by
  rw [measureReal_def, Measure.addHaar_smul_of_nonneg volume hc,
    Euclidean.finrank_zeroSumHyperplane, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hc d), ← measureReal_def,
    ZLattice.volume_voronoiCell_eq_covolume (Euclidean.rootLatticeA d),
    Euclidean.covolume_rootLatticeA]

/-! ### 2. Dimension `n = 3`: Hexastix Cross-Section Area `√3 / 16` and Coverage `3 / 4` -/

section HexastixThree

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Canonical enumeration `0 ↦ 0, 1 ↦ 1, 2 ↦ 2` of `ZMod 3`. -/
def finEquivZMod3 : Fin (Fintype.card (ZMod 3)) ≃ ZMod 3 := finCongr (ZMod.card 3)

/-- Definitional unfolding of `finEquivZMod3`. -/
theorem finEquivZMod3_def :
    (finEquivZMod3 : Fin (Fintype.card (ZMod 3)) → ZMod 3) =
      fun i : Fin (Fintype.card (ZMod 3)) ↦ ((i : ℕ) : ZMod 3) := by
  ext i; exact (ZMod.natCast_zmod_val (finEquivZMod3 i)).symm

/-- Evaluation of `finEquivZMod3` as a natural-number cast into `ZMod 3`. -/
@[simp, grind =]
theorem finEquivZMod3_apply (i : Fin (Fintype.card (ZMod 3))) :
    finEquivZMod3 i = ((i : ℕ) : ZMod 3) := congrFun finEquivZMod3_def i

/-- Primitive root `2 ∈ (ZMod 3)ˣ` generating `(ZMod 3)ˣ`. -/
def zmodThreePrimitiveRoot : (ZMod 3)ˣ := Units.mk0 (2 : ZMod 3) (by decide)

/-- Definitional unfolding of `zmodThreePrimitiveRoot`. -/
theorem zmodThreePrimitiveRoot_def :
    zmodThreePrimitiveRoot = Units.mk0 (2 : ZMod 3) (by decide) := by rfl

/-- Underlying value of `zmodThreePrimitiveRoot` in `ZMod 3`. -/
@[simp, grind =]
theorem val_zmodThreePrimitiveRoot : (zmodThreePrimitiveRoot : ZMod 3) = 2 := by rfl

/-- `zmodThreePrimitiveRoot` generates `(ZMod 3)ˣ`. -/
theorem zmodThreePrimitiveRoot_zpowers : Subgroup.zpowers zmodThreePrimitiveRoot = ⊤ := by
  have hu : ∀ u : (ZMod 3)ˣ, ∃ k : Fin 2, zmodThreePrimitiveRoot ^ (k : ℕ) = u := by decide
  rw [eq_top_iff]; intro u _; obtain ⟨k, hk⟩ := hu u
  exact ⟨(k : ℕ), by simpa using hk⟩

/-- Over `ZMod 3` with generator `2`, `primePowerAnchor` coincides with `hexastixAnchor`. -/
theorem primePowerAnchor_zmodThree_eq_hexastixAnchor :
    primePowerAnchor finEquivZMod3 zmodThreePrimitiveRoot zmodThreePrimitiveRoot_zpowers =
      hexastixAnchor := by
  have hlog (x : ZMod 3) (hx : x ≠ 0) :
      discreteLog zmodThreePrimitiveRoot zmodThreePrimitiveRoot_zpowers x hx =
        if x = 1 then 0 else 1 := by
    symm; split_ifs with h1
    · subst h1; exact discreteLog_eq_of_pow_eq _ _ _ (by decide) (Units.ext (by simp))
    · have : x = 2 := by revert x hx h1; decide
      subst this; exact discreteLog_eq_of_pow_eq _ _ _ (by decide) (Units.ext (by simp))
  have hcard : (Fintype.card (ZMod 3) : ℝ) = 3 := by exact_mod_cast ZMod.card 3
  ext i j; rw [coe_primePowerAnchor_apply]
  rcases eq_or_ne i (Fin.last (Fintype.card (ZMod 3))) with rfl | hi3
  · rw [primePowerAnchorFun_last_left]
    change (0 : ℝ) = (hexastixAnchor 3 : EuclideanSpace ℝ (Fin 4)) _
    rw [hexastixAnchor_three_eq_zero]; rfl
  rcases eq_or_ne j (Fin.last (Fintype.card (ZMod 3))) with rfl | hj3
  · rw [primePowerAnchorFun_last_right]
    let i' : Fin 4 := i.cast (congrArg (· + 1) (ZMod.card 3))
    change (0 : ℝ) = (hexastixAnchor i' : EuclideanSpace ℝ (Fin 4)) 3
    rcases eq_or_ne i' 0 with h | h; · simp [h]
    rcases eq_or_ne i' 1 with h1 | h1; · simp [h1]
    rcases eq_or_ne i' 2 with h2 | h2; · simp [h2]
    simp [show i' = 3 by omega]
  obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 hi3
  obtain ⟨b, rfl⟩ := Fin.exists_castSucc_eq.2 hj3
  rcases eq_or_ne a b with rfl | hab
  · rw [primePowerAnchorFun_diag]; exact (hexastixAnchor_diag_eq_zero _).symm
  have hcond : ¬ (a.castSucc = b.castSucc ∨ a.castSucc = Fin.last (Fintype.card (ZMod 3)) ∨
      b.castSucc = Fin.last (Fintype.card (ZMod 3))) := by simp [hab, Fin.castSucc_ne_last]
  have hoff : primePowerAnchorFun finEquivZMod3 zmodThreePrimitiveRoot
      zmodThreePrimitiveRoot_zpowers a.castSucc b.castSucc =
      if finEquivZMod3 a - finEquivZMod3 b = 1 then -1 / 4 else 1 / 4 := by
    rw [primePowerAnchorFun_def, ite_eq_right_iff.mpr fun h ↦ absurd h hcond,
      discreteLogMatrix_castSucc _ _ _ hab, hlog, hcard]
    split_ifs <;> norm_num
  rw [hoff]
  let e : Fin (Fintype.card (ZMod 3)) ≃ Fin 3 := finCongr (ZMod.card 3)
  obtain ⟨a', rfl⟩ := e.symm.surjective a; obtain ⟨b', rfl⟩ := e.symm.surjective b
  have hab' : a' ≠ b' := fun h ↦ hab (congrArg e.symm h)
  let a4 : Fin 4 := (e.symm a').castSucc.cast (congrArg (· + 1) (ZMod.card 3))
  let b4 : Fin 4 := (e.symm b').castSucc.cast (congrArg (· + 1) (ZMod.card 3))
  have hfa : a4 = a'.castSucc := by ext; rfl
  have hfb : b4 = b'.castSucc := by ext; rfl
  change (if finEquivZMod3 (e.symm a') - finEquivZMod3 (e.symm b') = 1 then -1 / 4 else 1 / 4) =
    (hexastixAnchor a4 : EuclideanSpace ℝ (Fin 4)) b4
  rw [hfa, hfb, finEquivZMod3_apply, finEquivZMod3_apply]
  simp only [e, finCongr_symm, finCongr_apply, Fin.val_cast]
  fin_cases a' <;> fin_cases b' <;> try exact absurd rfl hab'
  · rw [ite_eq_right_iff.mpr (by decide)]; simp
  · rw [ite_eq_left_iff.mpr (by decide)]; simp
  · rw [ite_eq_left_iff.mpr (by decide)]; simp
  · rw [ite_eq_right_iff.mpr (by decide)]; simp
  · rw [ite_eq_right_iff.mpr (by decide)]; simp
  · rw [ite_eq_left_iff.mpr (by decide)]; simp

/-- Closed Voronoi cell of `Euclidean.permutohedralLattice 2` cut out by `|w_k| ≤ 1 / 3`. -/
theorem voronoiCell_permutohedralLattice_two_eq :
    ZLattice.voronoiCell (Euclidean.permutohedralLattice 2) =
      {w : Euclidean.zeroSumHyperplane 2 |
        ∀ k : Fin 3, |(w : EuclideanSpace ℝ (Fin 3)) k| ≤ 1 / 3} := by
  ext w; simp only [ZLattice.mem_voronoiCell_iff, Set.mem_ofPred_eq]
  refine ⟨fun hw k ↦ ?_, fun hw y hy ↦ ?_⟩
  · let v := Euclidean.permutohedralLatticeShortestVec 2 k
    have hp := (norm_le_norm_sub_iff_two_inner_le w v).1 (hw v v.2)
    have hn := (norm_le_norm_sub_iff_two_inner_le w (-v)).1
      (hw (-v) ((Euclidean.permutohedralLattice 2).neg_mem v.2))
    rw [Euclidean.inner_permutohedralLatticeShortestVec,
      Euclidean.norm_coe_permutohedralLatticeShortestVec_sq] at hp
    rw [inner_neg_right, norm_neg, Euclidean.inner_permutohedralLatticeShortestVec,
      Euclidean.norm_coe_permutohedralLatticeShortestVec_sq] at hn
    norm_num at hp hn; exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [norm_le_norm_sub_iff_two_inner_le]
    have hy_sum := Fin.sum_univ_three (f := fun k ↦ (y : EuclideanSpace ℝ (Fin 3)) k) ▸
      Euclidean.sum_coe_zeroSumHyperplane y
    have hw_sum := Fin.sum_univ_three (f := fun k ↦ (w : EuclideanSpace ℝ (Fin 3)) k) ▸
      Euclidean.sum_coe_zeroSumHyperplane w
    obtain ⟨m01, hm01⟩ := (Euclidean.mem_permutohedralLattice_iff.1 hy) 0 1
    obtain ⟨m02, hm02⟩ := (Euclidean.mem_permutohedralLattice_iff.1 hy) 0 2
    let n0 : ℤ := m01 + m02; let n1 : ℤ := n0 - 3 * m01; let n2 : ℤ := n0 - 3 * m02
    have hy0 : (y : EuclideanSpace ℝ (Fin 3)) 0 = (n0 : ℝ) / 3 := by
      dsimp [n0]; push_cast; linarith
    have hy1 : (y : EuclideanSpace ℝ (Fin 3)) 1 = (n1 : ℝ) / 3 := by
      dsimp [n1, n0]; push_cast; linarith
    have hy2 : (y : EuclideanSpace ℝ (Fin 3)) 2 = (n2 : ℝ) / 3 := by
      dsimp [n2, n0]; push_cast; linarith
    have hin : ⟪w, y⟫ =
        ∑ k : Fin 3, (w : EuclideanSpace ℝ (Fin 3)) k * (y : EuclideanSpace ℝ (Fin 3)) k := by
      change ⟪(w : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫ = _
      rw [PiLp.inner_apply]; simp [RCLike.inner_apply, mul_comm]
    have hny : ‖y‖ ^ 2 = ∑ k : Fin 3, (y : EuclideanSpace ℝ (Fin 3)) k ^ 2 := by
      change ‖(y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = _; exact EuclideanSpace.real_norm_sq_eq _
    rw [Fin.sum_univ_three] at hin hny; rw [hin, hny, hy0, hy1, hy2]
    have hw0 := abs_le.1 (hw 0); have hw1 := abs_le.1 (hw 1); have hw2 := abs_le.1 (hw 2)
    by_cases hsmall : |n0| ≤ 2 ∧ |n1| ≤ 2 ∧ |n2| ≤ 2
    · have hm01_b : m01 = -1 ∨ m01 = 0 ∨ m01 = 1 := by
        simp only [abs_le, n0, n1, n2] at hsmall; omega
      have hm02_b : m02 = -1 ∨ m02 = 0 ∨ m02 = 1 := by
        simp only [abs_le, n0, n1, n2] at hsmall; omega
      rcases hm01_b with rfl | rfl | rfl <;> rcases hm02_b with rfl | rfl | rfl <;>
        first | (exfalso; simp only [abs_le, n0, n1, n2] at hsmall; omega)
              | (dsimp only [n0, n1, n2]; push_cast; linarith)
    · have hterm (k : Fin 3) (z : ℤ) :
          6 * ((w : EuclideanSpace ℝ (Fin 3)) k * (z : ℝ)) ≤ 2 * |(z : ℝ)| := by
        have hmul : |(w : EuclideanSpace ℝ (Fin 3)) k * (z : ℝ)| ≤ (1 / 3) * |(z : ℝ)| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hw k) (abs_nonneg _)
        linarith [le_abs_self ((w : EuclideanSpace ℝ (Fin 3)) k * (z : ℝ))]
      have hge (z : ℤ) : -1 ≤ (z : ℝ) ^ 2 - 2 * |(z : ℝ)| := by
        nlinarith [sq_abs (z : ℝ), sq_nonneg (|(z : ℝ)| - 1)]
      have hbg {z : ℤ} (hz : 2 < |z|) : 3 ≤ (z : ℝ) ^ 2 - 2 * |(z : ℝ)| := by
        have : (3 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast (show 3 ≤ |z| by omega)
        nlinarith [sq_abs (z : ℝ), sq_nonneg (|(z : ℝ)| - 3)]
      rw [not_and_or, not_and_or, not_le, not_le, not_le] at hsmall
      rcases hsmall with h0 | h1 | h2
      · linarith [hterm 0 n0, hterm 1 n1, hterm 2 n2, hbg h0, hge n1, hge n2]
      · linarith [hterm 0 n0, hterm 1 n1, hterm 2 n2, hge n0, hbg h1, hge n2]
      · linarith [hterm 0 n0, hterm 1 n1, hterm 2 n2, hge n0, hge n1, hbg h2]

private lemma unclippedPrismCrossSection_hexastix_eq_smul_voronoiCell :
    unclippedPrismCrossSection 3 (by decide) hexastixAnchor =
      (1 / 4 : ℝ) • ZLattice.voronoiCell (Euclidean.rootLatticeA 2) := by
  rw [unclippedPrismCrossSection_def]
  refine voronoi_eq_smul_voronoiCell_rootLatticeA 2 (by norm_num) ?_ ?_
  · intro y hy; rw [mem_skewCompetitorUnion_iff] at hy; obtain ⟨i, hyi⟩ := hy
    rw [mem_skewCompetitorSlice_iff_coords] at hyi; obtain ⟨hy0, P, hP, hyc⟩ := hyi
    refine ⟨(4 : ℝ) • y, ?_, by simp⟩
    rw [SetLike.mem_coe, Euclidean.mem_rootLatticeA_iff]; intro k
    rw [SetLike.val_smul, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_ne k i with rfl | hki; · exact ⟨0, by simpa using hy0⟩
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hki
    have hc := hyc r
    rw [Euclidean.deleteCoord_apply, doubleDelete_apply, show r = r.cast rfl from rfl,
      doubleDeleteEmb_succ_last (by decide : 1 ≤ 2)] at hc
    simp only [Fin.cast_eq_self] at hc
    have hP_sum := Fin.sum_univ_two (f := fun s ↦ (P : EuclideanSpace ℝ (Fin 2)) s) ▸
      Euclidean.sum_coe_zeroSumHyperplane P
    obtain ⟨m, hm⟩ := (Euclidean.mem_permutohedralLattice_iff.1 hP) r 0
    obtain ⟨m', hm'⟩ := (Euclidean.mem_permutohedralLattice_iff.1 hP) r 1
    have h4P : 4 * (P : EuclideanSpace ℝ (Fin 2)) r = ((2 * (m + m') : ℤ) : ℝ) := by
      push_cast; linarith
    obtain ⟨u4, hu4⟩ : ∃ u4 : ℤ, 4 * (hexastixAnchor i.castSucc : EuclideanSpace ℝ (Fin 4))
        (i.succAbove r).castSucc = (u4 : ℝ) := by
      fin_cases i <;> fin_cases r <;>
        [exact ⟨1, by simp⟩; exact ⟨-1, by simp; norm_num⟩;
         exact ⟨-1, by simp [Fin.succAbove]; norm_num⟩;
         exact ⟨1, by simp [Fin.succAbove]⟩; exact ⟨1, by simp [Fin.succAbove]⟩;
         exact ⟨-1, by simp [Fin.succAbove]; norm_num⟩]
    refine ⟨2 * (m + m') + u4, ?_⟩
    change 4 * (y : EuclideanSpace ℝ (Fin 3)) (i.succAbove r) = _
    rw [hc, mul_add, h4P, hu4]; push_cast; ring
  · intro a b hab
    let pPos := Euclidean.permutohedralLatticeShortestVec 1 0
    have hpPos := (Euclidean.permutohedralLatticeShortestVec 1 0).2
    have hpNeg := (Euclidean.permutohedralLattice 1).neg_mem hpPos
    have hp0 := (Euclidean.permutohedralLattice 1).zero_mem
    have hwit (idx : Fin 3) (lat : Euclidean.zeroSumHyperplane 1)
        (hlat : lat ∈ Euclidean.permutohedralLattice 1)
        (h0 : ((1 / 4 : ℝ) • rootPairVec 2 a b : EuclideanSpace ℝ (Fin 3)) idx = 0)
        (hr : ∀ r : Fin 2,
          ((1 / 4 : ℝ) • rootPairVec 2 a b : EuclideanSpace ℝ (Fin 3)) (idx.succAbove r) =
            (lat : EuclideanSpace ℝ (Fin 2)) r +
              (hexastixAnchor idx.castSucc : EuclideanSpace ℝ (Fin 4))
                (idx.succAbove r).castSucc) :
        (1 / 4 : ℝ) • rootPairVec 2 a b ∈ skewCompetitorUnion 3 (by decide) hexastixAnchor := by
      rw [mem_skewCompetitorUnion_iff]
      refine ⟨idx, mem_skewCompetitorSlice_iff_coords.2
        ⟨by simpa using h0, lat, hlat, fun r ↦ ?_⟩⟩
      rw [Euclidean.deleteCoord_apply, doubleDelete_apply, show r = r.cast rfl from rfl,
        doubleDeleteEmb_succ_last (by decide : 1 ≤ 2)]
      simpa using hr r
    fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
    · exact hwit 2 0 hp0 (by simp [rootPairVec]) fun r ↦ by
        fin_cases r <;> simp [rootPairVec, Fin.succAbove]; norm_num
    · exact hwit 1 pPos hpPos (by simp [rootPairVec]) fun r ↦ by
        fin_cases r <;> simp [rootPairVec, Fin.succAbove, pPos,
          Euclidean.coe_permutohedralLatticeShortestVec_apply] <;> norm_num
    · exact hwit 2 (-pPos) hpNeg (by simp [rootPairVec]) fun r ↦ by
        fin_cases r <;> simp [rootPairVec, Fin.succAbove, pPos,
          Euclidean.coe_permutohedralLatticeShortestVec_apply] <;> norm_num
    · exact hwit 0 0 hp0 (by simp [rootPairVec]) fun r ↦ by
        fin_cases r <;> simp [rootPairVec]; norm_num
    · exact hwit 1 0 hp0 (by simp [rootPairVec]) fun r ↦ by
        fin_cases r <;> simp [rootPairVec, Fin.succAbove]; norm_num
    · exact hwit 0 (-pPos) hpNeg (by simp [rootPairVec]) fun r ↦ by
        fin_cases r <;> simp [rootPairVec, pPos,
          Euclidean.coe_permutohedralLatticeShortestVec_apply] <;> norm_num

private lemma unclippedPrismCrossSection_hexastix_eq_ineq :
    unclippedPrismCrossSection 3 (by decide) hexastixAnchor =
      {z : Euclidean.zeroSumHyperplane 2 |
        |(z : EuclideanSpace ℝ (Fin 3)) 0 - (z : EuclideanSpace ℝ (Fin 3)) 1| ≤ 1 / 4 ∧
        |(z : EuclideanSpace ℝ (Fin 3)) 0 - (z : EuclideanSpace ℝ (Fin 3)) 2| ≤ 1 / 4 ∧
        |(z : EuclideanSpace ℝ (Fin 3)) 1 - (z : EuclideanSpace ℝ (Fin 3)) 2| ≤ 1 / 4} := by
  rw [unclippedPrismCrossSection_hexastix_eq_smul_voronoiCell]; ext z
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (1 / 4 : ℝ) ≠ 0),
    voronoiCell_rootLatticeA_eq 2, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun ⟨h01, h02, h12⟩ i j hij ↦ ?_⟩
  · have h01 := h 0 1 (by decide); have h10 := h 1 0 (by decide)
    have h02 := h 0 2 (by decide); have h20 := h 2 0 (by decide)
    have h12 := h 1 2 (by decide); have h21 := h 2 1 (by decide)
    simp only [SetLike.val_smul, PiLp.smul_apply, smul_eq_mul] at h01 h10 h02 h20 h12 h21
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
      abs_le.2 ⟨by linarith, by linarith⟩⟩
  · have h01' := abs_le.1 h01; have h02' := abs_le.1 h02; have h12' := abs_le.1 h12
    simp only [SetLike.val_smul, PiLp.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals dsimp; linarith

/-- `unclippedPrismCrossSection` for `hexastixAnchor` lies inside `voronoiCell (A*_2)`. -/
theorem unclippedPrismCrossSection_hexastix_subset_voronoiCell :
    unclippedPrismCrossSection 3 (by decide) hexastixAnchor ⊆
      ZLattice.voronoiCell (Euclidean.permutohedralLattice 2) := by
  intro z hz; rw [unclippedPrismCrossSection_hexastix_eq_ineq, Set.mem_ofPred_eq] at hz
  rw [voronoiCell_permutohedralLattice_two_eq, Set.mem_ofPred_eq]
  have hsum := Fin.sum_univ_three (f := fun k ↦ (z : EuclideanSpace ℝ (Fin 3)) k) ▸
    Euclidean.sum_coe_zeroSumHyperplane z
  have h01 := abs_le.1 hz.1; have h02 := abs_le.1 hz.2.1; have h12 := abs_le.1 hz.2.2
  intro k; fin_cases k <;> dsimp <;> exact abs_le.2 ⟨by linarith, by linarith⟩

/-- For `hexastixAnchor`, `prismCrossSection` equals `unclippedPrismCrossSection`. -/
theorem prismCrossSection_hexastix_eq_unclipped :
    prismCrossSection 3 (by decide) hexastixAnchor =
      unclippedPrismCrossSection 3 (by decide) hexastixAnchor :=
  prismCrossSection_eq_unclipped_of_subset unclippedPrismCrossSection_hexastix_subset_voronoiCell

/-- Coordinate-difference inequality description of `prismCrossSection` for `hexastixAnchor`. -/
theorem prismCrossSection_hexastix_eq_ineq :
    prismCrossSection 3 (by decide) hexastixAnchor =
      {z : Euclidean.zeroSumHyperplane 2 |
        |(z : EuclideanSpace ℝ (Fin 3)) 0 - (z : EuclideanSpace ℝ (Fin 3)) 1| ≤ 1 / 4 ∧
        |(z : EuclideanSpace ℝ (Fin 3)) 0 - (z : EuclideanSpace ℝ (Fin 3)) 2| ≤ 1 / 4 ∧
        |(z : EuclideanSpace ℝ (Fin 3)) 1 - (z : EuclideanSpace ℝ (Fin 3)) 2| ≤ 1 / 4} :=
  prismCrossSection_hexastix_eq_unclipped.trans unclippedPrismCrossSection_hexastix_eq_ineq

/-- `prismCrossSection` for `hexastixAnchor` equals the projected `hexastixCentralPrism` image. -/
theorem prismCrossSection_hexastix_eq_image_hexastixCentralPrism :
    prismCrossSection 3 (by decide) hexastixAnchor =
      Euclidean.projectAlongShortestVec 3 3 '' hexastixCentralPrism :=
  prismCrossSection_hexastix_eq_ineq.trans image_hexastixCentralPrism_eq.symm

/-- `centralPrism 3 _ hexastixAnchor` coincides with `hexastixCentralPrism`. -/
theorem centralPrism_hexastix_eq_hexastixCentralPrism :
    centralPrism 3 (by decide) hexastixAnchor = hexastixCentralPrism := by
  have hproj {inst : NeZero 3} :
      @Euclidean.projectAlongShortestVec 3 inst (Fin.last 3) =
        Euclidean.projectAlongShortestVec 3 3 := by
    rw [Subsingleton.elim inst inferInstance]; rfl
  rw [centralPrism_def, hproj, prismCrossSection_hexastix_eq_image_hexastixCentralPrism,
    ← hexastixCentralPrism_eq_preimage]

/-- The `2`-dimensional Euclidean area of the hexastix cross-section equals `√3 / 16`. -/
theorem volume_prismCrossSection_hexastix :
    volume.real (prismCrossSection 3 (by decide) hexastixAnchor) = Real.sqrt 3 / 16 := by
  rw [prismCrossSection_hexastix_eq_unclipped,
    unclippedPrismCrossSection_hexastix_eq_smul_voronoiCell,
    volume_smul_voronoiCell_rootLatticeA 2 (by norm_num)]
  norm_num; ring

/-- Evaluating `(n + 1) √n λ(V)` at `n = 3` for `hexastixAnchor` gives `3 / 4`. -/
theorem coverageFormula_hexastix :
    ((3 : ℝ) + 1) * Real.sqrt 3 *
      volume.real (prismCrossSection 3 (by decide) hexastixAnchor) = 3 / 4 := by
  rw [volume_prismCrossSection_hexastix]
  nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

end HexastixThree

/-! ### 3. Dimension `n = 4`: Cross-Section Inequalities -/

section DimensionFour

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Optimal anchor family in `H_4` transported along `hF : Fintype.card F = 4` from
`primePowerAnchor a α hα`. -/
noncomputable def fourDimAnchor (hF : Fintype.card F = 4) (a : Fin (Fintype.card F) ≃ F)
    (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) (i : Fin 5) : Euclidean.zeroSumHyperplane 4 :=
  ⟨WithLp.toLp 2 fun j : Fin 5 ↦
      primePowerAnchorFun a α hα (i.cast (congrArg (· + 1) hF.symm))
        (j.cast (congrArg (· + 1) hF.symm)), by
    rw [Euclidean.mem_zeroSumHyperplane_iff]
    let e := finCongr (congrArg (· + 1) hF.symm)
    change ∑ j : Fin 5, primePowerAnchorFun a α hα (e i) (e j) = 0
    rw [Equiv.sum_comp e (fun r ↦ primePowerAnchorFun a α hα (e i) r)]
    exact sum_primePowerAnchorFun_eq_zero a α hα (e i)⟩

/-- Definitional unfolding of `fourDimAnchor`. -/
theorem fourDimAnchor_def (hF : Fintype.card F = 4) (a : Fin (Fintype.card F) ≃ F) (α : Fˣ)
    (hα : Subgroup.zpowers α = ⊤) (i : Fin 5) :
    (fourDimAnchor hF a α hα i : EuclideanSpace ℝ (Fin 5)) =
      WithLp.toLp 2 fun j : Fin 5 ↦ primePowerAnchorFun a α hα
        (i.cast (congrArg (· + 1) hF.symm)) (j.cast (congrArg (· + 1) hF.symm)) := by rfl

/-- Coordinate evaluation of `fourDimAnchor`. -/
@[simp, grind =]
theorem coe_fourDimAnchor_apply (hF : Fintype.card F = 4) (a : Fin (Fintype.card F) ≃ F)
    (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) (i j : Fin 5) :
    (fourDimAnchor hF a α hα i : EuclideanSpace ℝ (Fin 5)) j =
      primePowerAnchorFun a α hα (i.cast (congrArg (· + 1) hF.symm))
        (j.cast (congrArg (· + 1) hF.symm)) := by rfl

/-- Vanishing diagonal entries of `fourDimAnchor`. -/
theorem fourDimAnchor_diag_eq_zero (hF : Fintype.card F = 4) (a : Fin (Fintype.card F) ≃ F)
    (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) (i : Fin 5) :
    (fourDimAnchor hF a α hα i : EuclideanSpace ℝ (Fin 5)) i = 0 := by simp

/-- The fifth anchor vector `fourDimAnchor hF a α hα (Fin.last 4)` is zero. -/
@[simp]
theorem fourDimAnchor_last_eq_zero (hF : Fintype.card F = 4) (a : Fin (Fintype.card F) ≃ F)
    (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) :
    fourDimAnchor hF a α hα (Fin.last 4) = 0 := by
  ext j
  have hlast : (Fin.last 4).cast (congrArg (· + 1) hF.symm) = Fin.last (Fintype.card F) := by
    ext; simp [hF]
  rw [coe_fourDimAnchor_apply, hlast, primePowerAnchorFun_last_left]; rfl

private lemma three_mul_fourDimAnchor_eq_int (hF : Fintype.card F = 4)
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) {i k : Fin 4}
    (hik : i ≠ k) :
    3 * (fourDimAnchor hF a α hα i.castSucc : EuclideanSpace ℝ (Fin 5)) k.castSucc =
      ((discreteLogMatrix a α hα
          ((i.cast hF.symm).castSucc) ((k.cast hF.symm).castSucc) : ℤ) - 1 : ℝ) := by
  rw [coe_fourDimAnchor_apply]
  have hci : i.castSucc.cast (congrArg (· + 1) hF.symm) = (i.cast hF.symm).castSucc := by ext; rfl
  have hck : k.castSucc.cast (congrArg (· + 1) hF.symm) = (k.cast hF.symm).castSucc := by ext; rfl
  have hne : (i.cast hF.symm).castSucc ≠ (k.cast hF.symm).castSucc := fun h ↦
    hik (Fin.ext (by simpa using congrArg Fin.val h))
  have hcond : ¬ ((i.cast hF.symm).castSucc = (k.cast hF.symm).castSucc ∨
      (i.cast hF.symm).castSucc = Fin.last (Fintype.card F) ∨
      (k.cast hF.symm).castSucc = Fin.last (Fintype.card F)) := by
    simp [hne, Fin.castSucc_ne_last]
  have hcardR : (Fintype.card F : ℝ) = 4 := by exact_mod_cast hF
  rw [hci, hck, primePowerAnchorFun_def, ite_eq_right_iff.mpr fun h ↦ absurd h hcond, hcardR]
  push_cast; ring

/-- Every skew competitor for `fourDimAnchor` lies in `(1 / 3) • rootLatticeA 3`. -/
theorem skewCompetitorUnion_four_subset (hF : Fintype.card F = 4) (a : Fin (Fintype.card F) ≃ F)
    (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) :
    skewCompetitorUnion 4 (by decide) (fourDimAnchor hF a α hα) ⊆
      (1 / 3 : ℝ) • (Euclidean.rootLatticeA 3 : Set (Euclidean.zeroSumHyperplane 3)) := by
  intro y hy; rw [mem_skewCompetitorUnion_iff] at hy; obtain ⟨i, hyi⟩ := hy
  rw [mem_skewCompetitorSlice_iff_coords] at hyi; obtain ⟨hy0, P, hP, hyc⟩ := hyi
  refine ⟨(3 : ℝ) • y, ?_, by simp⟩
  rw [SetLike.mem_coe, Euclidean.mem_rootLatticeA_iff]; intro k
  rw [SetLike.val_smul, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_ne k i with rfl | hki; · exact ⟨0, by simpa using hy0⟩
  obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hki
  have hc := hyc r
  rw [Euclidean.deleteCoord_apply, doubleDelete_apply, show r = r.cast rfl from rfl,
    doubleDeleteEmb_succ_last (by decide : 1 ≤ 3)] at hc
  simp only [Fin.cast_eq_self] at hc
  have hP_sum := Fin.sum_univ_three (f := fun s ↦ (P : EuclideanSpace ℝ (Fin 3)) s) ▸
    Euclidean.sum_coe_zeroSumHyperplane P
  obtain ⟨m0, hm0⟩ := (Euclidean.mem_permutohedralLattice_iff.1 hP) r 0
  obtain ⟨m1, hm1⟩ := (Euclidean.mem_permutohedralLattice_iff.1 hP) r 1
  obtain ⟨m2, hm2⟩ := (Euclidean.mem_permutohedralLattice_iff.1 hP) r 2
  have h3P : 3 * (P : EuclideanSpace ℝ (Fin 3)) r = ((m0 + m1 + m2 : ℤ) : ℝ) := by
    push_cast; linarith
  have h3u := three_mul_fourDimAnchor_eq_int hF a α hα (Fin.succAbove_ne i r).symm
  refine ⟨m0 + m1 + m2 + ((discreteLogMatrix a α hα
    ((i.cast hF.symm).castSucc) (((i.succAbove r).cast hF.symm).castSucc) : ℤ) - 1), ?_⟩
  change 3 * (y : EuclideanSpace ℝ (Fin 4)) (i.succAbove r) = _
  rw [hc, mul_add, h3P, h3u]; push_cast; ring

private lemma one_third_root_mem_skewCompetitorUnion_four (hF : Fintype.card F = 4)
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) {p q : Fin 4}
    (hpq : p ≠ q) :
    (1 / 3 : ℝ) • rootPairVec 3 p q ∈
      skewCompetitorUnion 4 (by decide) (fourDimAnchor hF a α hα) := by
  let pF := (p.cast hF.symm).castSucc; let qF := (q.cast hF.symm).castSucc
  have hpqF : pF ≠ qF := fun h ↦ hpq (Fin.ext (by simpa [pF, qF] using congrArg Fin.val h))
  obtain ⟨kF, hkF⟩ := discreteLogMatrix_row_sub_surjective a α hα hpqF
    (2 : ZMod (Fintype.card F - 1))
  dsimp only at hkF
  have hk_ne_last : kF.1 ≠ Fin.last (Fintype.card F) := fun hlast ↦ by
    rw [hlast, discreteLogMatrix_last_right, discreteLogMatrix_last_right, sub_self] at hkF
    have h3 : Fintype.card F - 1 = 3 := by omega
    have hkF' := hkF.symm; revert hkF'; rw [h3]; decide
  obtain ⟨i₀, hi₀⟩ := Fin.exists_castSucc_eq.2 hk_ne_last
  let i : Fin 4 := i₀.cast hF
  have hi_cast : (i.cast hF.symm).castSucc = kF.1 := by rw [← hi₀]; ext; rfl
  have hip : i ≠ p := fun h ↦ kF.2.1 (by rw [← hi_cast, h])
  have hiq : i ≠ q := fun h ↦ kF.2.2 (by rw [← hi_cast, h])
  have hneg1 : (-1 : F) = 1 := by
    have hcu : Fintype.card Fˣ = 3 := by rw [Fintype.card_units, hF]
    simpa [pow_three] using congrArg Units.val (hcu ▸ pow_card_eq_one : (-1 : Fˣ) ^ 3 = 1)
  have hsym (u v : Fin (Fintype.card F)) (huv : u ≠ v) :
      discreteLogMatrix a α hα u.castSucc v.castSucc =
        discreteLogMatrix a α hα v.castSucc u.castSucc := by
    rw [discreteLogMatrix_castSucc a α hα huv, discreteLogMatrix_castSucc a α hα huv.symm]
    have heq : a u - a v = a v - a u := calc
      a u - a v = (-1 : F) * (a v - a u) := by ring
      _ = a v - a u := by rw [hneg1, one_mul]
    simp_rw [heq]
  rw [← hi_cast, hsym (p.cast hF.symm) (i.cast hF.symm) (fun h ↦ hip.symm (Fin.ext (by
    simpa using congrArg Fin.val h))), hsym (q.cast hF.symm) (i.cast hF.symm)
    (fun h ↦ hiq.symm (Fin.ext (by simpa using congrArg Fin.val h)))] at hkF
  rw [mem_skewCompetitorUnion_iff]
  refine ⟨i, mem_skewCompetitorSlice_iff_coords.2 ⟨by simp [rootPairVec, hip, hiq], ?_⟩⟩
  let y : Euclidean.zeroSumHyperplane 3 := (1 / 3 : ℝ) • rootPairVec 3 p q
  let u_i : EuclideanSpace ℝ (Fin 5) := fourDimAnchor hF a α hα i.castSucc
  let Pfun (r : Fin 3) : ℝ :=
    (y : EuclideanSpace ℝ (Fin 4)) (i.succAbove r) - u_i ((i.succAbove r).castSucc)
  have hP_sum : ∑ r : Fin 3, Pfun r = 0 := by
    have hy1 := Fin.sum_univ_succAbove (fun k : Fin 4 ↦ (y : EuclideanSpace ℝ (Fin 4)) k) i
    have hy0 := Euclidean.sum_coe_zeroSumHyperplane y
    have hyi : (y : EuclideanSpace ℝ (Fin 4)) i = 0 := by simp [y, rootPairVec, hip, hiq]
    have hu1 := Fin.sum_univ_castSucc (fun k : Fin 5 ↦ u_i k)
    have hu2 := Fin.sum_univ_succAbove (fun r : Fin 4 ↦ u_i r.castSucc) i
    have hu0 := Euclidean.sum_coe_zeroSumHyperplane (fourDimAnchor hF a α hα i.castSucc)
    have hui : u_i i.castSucc = 0 := fourDimAnchor_diag_eq_zero hF a α hα i.castSucc
    have hu4 : u_i (Fin.last 4) = 0 := by
      have hlast : (Fin.last 4).cast (congrArg (· + 1) hF.symm) = Fin.last (Fintype.card F) := by
        ext; simp [hF]
      rw [show u_i (Fin.last 4) = _ from coe_fourDimAnchor_apply hF a α hα i.castSucc _,
        hlast, primePowerAnchorFun_last_right]
    simp only [Pfun, Finset.sum_sub_distrib]; linarith
  let P : Euclidean.zeroSumHyperplane 2 :=
    ⟨WithLp.toLp 2 Pfun, (Euclidean.mem_zeroSumHyperplane_iff).2 hP_sum⟩
  refine ⟨P, ?_, fun r ↦ ?_⟩
  · rw [Euclidean.mem_permutohedralLattice_iff]
    have hne (r : Fin 3) : i.cast hF.symm ≠ (i.succAbove r).cast hF.symm := fun h ↦
      Fin.succAbove_ne i r (Fin.ext (by simpa using congrArg Fin.val h)).symm
    let dF (r : Fin 3) : Fin 3 :=
      ⟨discreteLogMatrix a α hα ((i.cast hF.symm).castSucc)
        (((i.succAbove r).cast hF.symm).castSucc), by
        rw [discreteLogMatrix_castSucc a α hα (hne r)]
        have := discreteLog_lt α hα _ (sub_ne_zero.mpr (a.injective.ne (hne r))); omega⟩
    have hdF_inj : Function.Injective dF := fun r₁ r₂ hr ↦ by
      have hval : discreteLog α hα _ (sub_ne_zero.mpr (a.injective.ne (hne r₁))) =
          discreteLog α hα _ (sub_ne_zero.mpr (a.injective.ne (hne r₂))) := by
        simpa [dF, discreteLogMatrix_castSucc a α hα (hne r₁),
          discreteLogMatrix_castSucc a α hα (hne r₂)] using congrArg Fin.val hr
      have hcast_eq : (i.succAbove r₁).cast hF.symm = (i.succAbove r₂).cast hF.symm :=
        a.injective (by linear_combination -(discreteLog_inj α hα _ _ hval))
      exact Fin.succAbove_right_injective (Fin.ext (by simpa using congrArg Fin.val hcast_eq))
    obtain ⟨rp, hrp⟩ := Fin.exists_succAbove_eq hip.symm
    obtain ⟨rq, hrq⟩ := Fin.exists_succAbove_eq hiq.symm
    have hrpq : rp ≠ rq := fun h ↦ hpq (hrp.symm.trans (h ▸ hrq))
    have hd_diff : ((dF rp : ℕ) : ZMod 3) - ((dF rq : ℕ) : ZMod 3) = 2 := by
      have h3 : Fintype.card F - 1 = 3 := by omega
      have hkF' : ((dF rp : ℕ) : ZMod (Fintype.card F - 1)) -
          ((dF rq : ℕ) : ZMod (Fintype.card F - 1)) = 2 := by
        simpa [dF, hrp, hrq, pF, qF] using hkF
      revert hkF'; rw [h3]; exact id
    let m (r : Fin 3) : ℤ :=
      (if r = rp then 1 else 0) - (if r = rq then 1 else 0) - (dF r : ℕ) + 1
    have hPm (r : Fin 3) : (P : EuclideanSpace ℝ (Fin 3)) r = (m r : ℝ) / 3 := by
      change Pfun r = (m r : ℝ) / 3
      have h3u := three_mul_fourDimAnchor_eq_int hF a α hα (Fin.succAbove_ne i r).symm
      simp only [Int.cast_natCast] at h3u
      have hp_iff : (i.succAbove r = p) ↔ (r = rp) :=
        ⟨fun h ↦ Fin.succAbove_right_injective (h.trans hrp.symm), fun h ↦ h ▸ hrp⟩
      have hq_iff : (i.succAbove r = q) ↔ (r = rq) :=
        ⟨fun h ↦ Fin.succAbove_right_injective (h.trans hrq.symm), fun h ↦ h ▸ hrq⟩
      have h3y : 3 * (y : EuclideanSpace ℝ (Fin 4)) (i.succAbove r) =
          (if r = rp then (1 : ℝ) else 0) - if r = rq then 1 else 0 := by
        simp [y, rootPairVec, hp_iff, hq_iff]
      have h3P : 3 * Pfun r = (m r : ℝ) := by dsimp [Pfun, m, dF, u_i]; push_cast; linarith
      linarith
    have hcomb : ∀ (d : Fin 3 → Fin 3) (a' b' : Fin 3),
        (∀ x y, d x = d y → x = y) → a' ≠ b' →
        ((d a' : ℕ) : ZMod 3) - ((d b' : ℕ) : ZMod 3) = 2 →
        ∀ r₁ r₂ : Fin 3, (3 : ℤ) ∣
          (((if r₁ = a' then (1 : ℤ) else 0) - (if r₁ = b' then 1 else 0) - (d r₁ : ℕ) + 1) -
           ((if r₂ = a' then 1 else 0) - (if r₂ = b' then 1 else 0) -
             (d r₂ : ℕ) + 1)) := by decide
    intro r₁ r₂; obtain ⟨t, ht⟩ := hcomb dF rp rq hdF_inj hrpq hd_diff r₁ r₂
    exact ⟨t, by
      rw [hPm r₁, hPm r₂]; have hcast : (m r₁ : ℝ) - m r₂ = 3 * t := by dsimp [m]; exact_mod_cast ht
      linarith⟩
  · rw [Euclidean.deleteCoord_apply, doubleDelete_apply, show r = r.cast rfl from rfl,
      doubleDeleteEmb_succ_last (by decide : 1 ≤ 3)]
    simp only [Fin.cast_eq_self]
    change (y : EuclideanSpace ℝ (Fin 4)) (i.succAbove r) =
      Pfun r + u_i ((i.succAbove r).castSucc)
    dsimp [Pfun]; ring

/-- For `fourDimAnchor`, `unclippedPrismCrossSection` equals `(1 / 3) • voronoiCell A_3`. -/
theorem unclippedPrismCrossSection_four_eq_smul_voronoiCell (hF : Fintype.card F = 4)
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) :
    unclippedPrismCrossSection 4 (by decide) (fourDimAnchor hF a α hα) =
      (1 / 3 : ℝ) • ZLattice.voronoiCell (Euclidean.rootLatticeA 3) := by
  rw [unclippedPrismCrossSection_def]
  exact voronoi_eq_smul_voronoiCell_rootLatticeA 3 (by norm_num)
    (skewCompetitorUnion_four_subset hF a α hα)
    (fun p q hpq ↦ one_third_root_mem_skewCompetitorUnion_four hF a α hα hpq)

/-- `(1 / 3) • voronoiCell (rootLatticeA 3)` is contained in `voronoiCell (A*_3)`. -/
theorem one_third_voronoiCell_rootLatticeA_subset_permutohedral :
    (1 / 3 : ℝ) • ZLattice.voronoiCell (Euclidean.rootLatticeA 3) ⊆
      ZLattice.voronoiCell (Euclidean.permutohedralLattice 3) := by
  intro x hx
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (1 / 3 : ℝ) ≠ 0),
    voronoiCell_rootLatticeA_eq 3, Set.mem_ofPred_eq] at hx
  have hdiff (i j : Fin 4) (hij : i ≠ j) :
      ((x : EuclideanSpace ℝ (Fin 4)) i - (x : EuclideanSpace ℝ (Fin 4)) j) ^ 2 ≤ 1 / 9 := by
    have h1 := hx i j hij; have h2 := hx j i hij.symm
    simp only [SetLike.val_smul, PiLp.smul_apply, smul_eq_mul] at h1 h2; nlinarith
  have hsum : (x : EuclideanSpace ℝ (Fin 4)) 0 + (x : EuclideanSpace ℝ (Fin 4)) 1 +
      (x : EuclideanSpace ℝ (Fin 4)) 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 := by
    have h := Euclidean.sum_coe_zeroSumHyperplane x; rwa [Fin.sum_univ_four] at h
  have hnorm_x : ‖x‖ ^ 2 ≤ 1 / 6 := by
    let x0 := (x : EuclideanSpace ℝ (Fin 4)) 0; let x1 := (x : EuclideanSpace ℝ (Fin 4)) 1
    let x2 := (x : EuclideanSpace ℝ (Fin 4)) 2; let x3 := (x : EuclideanSpace ℝ (Fin 4)) 3
    have hnx : ‖x‖ ^ 2 = x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 := by
      change ‖(x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = _
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    have hid : 4 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) =
        (x0 + x1 + x2 + x3) ^ 2 + ((x0 - x1) ^ 2 + (x0 - x2) ^ 2 + (x0 - x3) ^ 2 +
          (x1 - x2) ^ 2 + (x1 - x3) ^ 2 + (x2 - x3) ^ 2) := by ring
    have hsum0 : (x0 + x1 + x2 + x3) ^ 2 = 0 := by dsimp [x0, x1, x2, x3]; rw [hsum]; ring
    rw [hnx]
    linarith [hid, hsum0, hdiff 0 1 (by decide), hdiff 0 2 (by decide), hdiff 0 3 (by decide),
      hdiff 1 2 (by decide), hdiff 1 3 (by decide), hdiff 2 3 (by decide)]
  rw [ZLattice.mem_voronoiCell_iff]; intro y hy
  rcases eq_or_ne y 0 with rfl | hy0; · simp
  rw [norm_le_norm_sub_iff_two_inner_le]
  have hny := Euclidean.norm_sq_ge_of_mem_permutohedralLattice hy hy0; norm_num at hny
  change (3 / 4 : ℝ) ≤ ‖y‖ ^ 2 at hny
  have h2x_le : 2 * ‖x‖ ≤ ‖y‖ := (sq_le_sq₀ (by positivity) (norm_nonneg y)).1 (by nlinarith)
  have hprod : 2 * ‖x‖ * ‖y‖ ≤ ‖y‖ ^ 2 := by
    simpa [sq] using mul_le_mul_of_nonneg_right h2x_le (norm_nonneg y)
  linarith [real_inner_le_norm x y]

/-- For `fourDimAnchor`, `prismCrossSection` coincides with `unclippedPrismCrossSection`. -/
theorem prismCrossSection_four_eq_unclipped (hF : Fintype.card F = 4)
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) :
    prismCrossSection 4 (by decide) (fourDimAnchor hF a α hα) =
      unclippedPrismCrossSection 4 (by decide) (fourDimAnchor hF a α hα) :=
  prismCrossSection_eq_unclipped_of_subset
    (by rw [unclippedPrismCrossSection_four_eq_smul_voronoiCell hF a α hα]
        exact one_third_voronoiCell_rootLatticeA_subset_permutohedral)

/-- For `fourDimAnchor`, `prismCrossSection` equals `(1 / 3) • voronoiCell (rootLatticeA 3)`. -/
theorem prismCrossSection_four_eq_smul_voronoiCell (hF : Fintype.card F = 4)
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) :
    prismCrossSection 4 (by decide) (fourDimAnchor hF a α hα) =
      (1 / 3 : ℝ) • ZLattice.voronoiCell (Euclidean.rootLatticeA 3) :=
  (prismCrossSection_four_eq_unclipped hF a α hα).trans
    (unclippedPrismCrossSection_four_eq_smul_voronoiCell hF a α hα)

/-- Inequality description `{x ∈ H_3 | ∀ i ≠ j, x_i - x_j ≤ 1 / 3}` of `V` for `n = 4`. -/
theorem prismCrossSection_four_eq_ineq (hF : Fintype.card F = 4) (a : Fin (Fintype.card F) ≃ F)
    (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) :
    prismCrossSection 4 (by decide) (fourDimAnchor hF a α hα) =
      {x : Euclidean.zeroSumHyperplane 3 | ∀ i j : Fin 4, i ≠ j →
        (x : EuclideanSpace ℝ (Fin 4)) i - (x : EuclideanSpace ℝ (Fin 4)) j ≤ 1 / 3} := by
  rw [prismCrossSection_four_eq_smul_voronoiCell hF a α hα]; ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (1 / 3 : ℝ) ≠ 0),
    voronoiCell_rootLatticeA_eq 3, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
  simp only [SetLike.val_smul, PiLp.smul_apply, smul_eq_mul]
  constructor <;> intro h <;> linarith

end DimensionFour

/-! ### 4. Rhombic Dodecahedron Vertices, Extreme Points, Volume & Coverage -/

section RhombicDodecahedron

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private noncomputable def mkZeroSumThree (f : Fin 4 → ℝ) (hf : f 0 + f 1 + f 2 + f 3 = 0) :
    Euclidean.zeroSumHyperplane 3 :=
  ⟨WithLp.toLp 2 f, by rw [Euclidean.mem_zeroSumHyperplane_iff, Fin.sum_univ_four]; exact hf⟩

private noncomputable def permZeroSumThree (σ : Equiv.Perm (Fin 4))
    (v : Euclidean.zeroSumHyperplane 3) : Euclidean.zeroSumHyperplane 3 :=
  ⟨WithLp.toLp 2 fun k : Fin 4 ↦ (v : EuclideanSpace ℝ (Fin 4)) (σ k), by
    rw [Euclidean.mem_zeroSumHyperplane_iff]
    change ∑ k : Fin 4, (v : EuclideanSpace ℝ (Fin 4)) (σ k) = 0
    rw [Equiv.sum_comp σ (fun k ↦ (v : EuclideanSpace ℝ (Fin 4)) k)]
    exact Euclidean.sum_coe_zeroSumHyperplane v⟩

@[simp]
private lemma coe_permZeroSumThree_apply (σ : Equiv.Perm (Fin 4))
    (v : Euclidean.zeroSumHyperplane 3) (k : Fin 4) :
    (permZeroSumThree σ v : EuclideanSpace ℝ (Fin 4)) k =
      (v : EuclideanSpace ℝ (Fin 4)) (σ k) := rfl

private noncomputable def seedPos : Euclidean.zeroSumHyperplane 3 :=
  mkZeroSumThree ![1 / 4, -1 / 12, -1 / 12, -1 / 12] (by norm_num)
private noncomputable def seedNeg : Euclidean.zeroSumHyperplane 3 :=
  mkZeroSumThree ![-1 / 4, 1 / 12, 1 / 12, 1 / 12] (by norm_num)
private noncomputable def seedMid : Euclidean.zeroSumHyperplane 3 :=
  mkZeroSumThree ![1 / 6, 1 / 6, -1 / 6, -1 / 6] (by norm_num)

/-- The `Finset` of vertices of the rhombic dodecahedron in `H_3`, given by all coordinate
permutations of `±(1/4, -1/12, -1/12, -1/12)` and `(1/6, 1/6, -1/6, -1/6)`. -/
noncomputable def rhombicDodecahedronVertices : Finset (Euclidean.zeroSumHyperplane 3) :=
  let _ : DecidableEq (Euclidean.zeroSumHyperplane 3) := Classical.decEq _
  (Finset.univ : Finset (Equiv.Perm (Fin 4))).biUnion fun σ ↦
    {permZeroSumThree σ seedPos, permZeroSumThree σ seedNeg, permZeroSumThree σ seedMid}

/-- Definitional unfolding of `rhombicDodecahedronVertices` via coordinate permutations. -/
theorem rhombicDodecahedronVertices_def :
    (rhombicDodecahedronVertices : Set (Euclidean.zeroSumHyperplane 3)) =
      {v : Euclidean.zeroSumHyperplane 3 | ∃ σ : Equiv.Perm (Fin 4),
        (∀ k : Fin 4, (v : EuclideanSpace ℝ (Fin 4)) k =
          (![1 / 4, -1 / 12, -1 / 12, -1 / 12] : Fin 4 → ℝ) (σ k)) ∨
        (∀ k : Fin 4, (v : EuclideanSpace ℝ (Fin 4)) k =
          (![-1 / 4, 1 / 12, 1 / 12, 1 / 12] : Fin 4 → ℝ) (σ k)) ∨
        (∀ k : Fin 4, (v : EuclideanSpace ℝ (Fin 4)) k =
          (![1 / 6, 1 / 6, -1 / 6, -1 / 6] : Fin 4 → ℝ) (σ k))} := by
  let _ : DecidableEq (Euclidean.zeroSumHyperplane 3) := Classical.decEq _
  ext v; simp only [rhombicDodecahedronVertices, Finset.mem_coe, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq]
  refine exists_congr fun σ ↦
    ⟨by rintro (rfl | rfl | rfl) <;> [exact Or.inl fun _ ↦ rfl;
          exact Or.inr (Or.inl fun _ ↦ rfl); exact Or.inr (Or.inr fun _ ↦ rfl)],
     by rintro (h | h | h) <;> [exact Or.inl (by ext k; exact h k);
          exact Or.inr (Or.inl (by ext k; exact h k));
          exact Or.inr (Or.inr (by ext k; exact h k))]⟩

/-- Membership characterization for `rhombicDodecahedronVertices`. -/
@[simp, grind =]
theorem mem_rhombicDodecahedronVertices_iff {v : Euclidean.zeroSumHyperplane 3} :
    v ∈ rhombicDodecahedronVertices ↔
      ∃ σ : Equiv.Perm (Fin 4),
        (∀ k : Fin 4, (v : EuclideanSpace ℝ (Fin 4)) k =
          (![1 / 4, -1 / 12, -1 / 12, -1 / 12] : Fin 4 → ℝ) (σ k)) ∨
        (∀ k : Fin 4, (v : EuclideanSpace ℝ (Fin 4)) k =
          (![-1 / 4, 1 / 12, 1 / 12, 1 / 12] : Fin 4 → ℝ) (σ k)) ∨
        (∀ k : Fin 4, (v : EuclideanSpace ℝ (Fin 4)) k =
          (![1 / 6, 1 / 6, -1 / 6, -1 / 6] : Fin 4 → ℝ) (σ k)) := by
  rw [← Finset.mem_coe, rhombicDodecahedronVertices_def]; rfl

/-- `rhombicDodecahedronVertices` consists of `14` distinct vertices (`4 + 4 + 6 = 14`). -/
theorem card_rhombicDodecahedronVertices : rhombicDodecahedronVertices.card = 14 := by
  let _ : DecidableEq (Euclidean.zeroSumHyperplane 3) := Classical.decEq _
  let fP (i : Fin 4) := mkZeroSumThree (fun k ↦ if k = i then 1 / 4 else -1 / 12)
    (by fin_cases i <;> simp <;> norm_num)
  let fN (i : Fin 4) := mkZeroSumThree (fun k ↦ if k = i then -1 / 4 else 1 / 12)
    (by fin_cases i <;> simp <;> norm_num)
  let S2 : Finset (Finset (Fin 4)) := (Finset.univ : Finset (Fin 4)).powersetCard 2
  let fM (s : {s : Finset (Fin 4) // s ∈ S2}) :=
    mkZeroSumThree (fun k ↦ if k ∈ s.1 then 1 / 6 else -1 / 6) (by
      obtain ⟨a, b, hab, hs_eq⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 s.2).2
      rw [hs_eq]; fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
      all_goals simp; norm_num)
  let oP := (Finset.univ : Finset (Fin 4)).image fP
  let oN := (Finset.univ : Finset (Fin 4)).image fN
  let oM := (Finset.univ : Finset {s : Finset (Fin 4) // s ∈ S2}).image fM
  have hinjP : Function.Injective fP := fun i j h ↦ by
    by_contra hij
    have h' := congrArg (fun v : Euclidean.zeroSumHyperplane 3 ↦
      (v : EuclideanSpace ℝ (Fin 4)) i) h
    simp [fP, mkZeroSumThree, hij] at h'; norm_num at h'
  have hinjN : Function.Injective fN := fun i j h ↦ by
    by_contra hij
    have h' := congrArg (fun v : Euclidean.zeroSumHyperplane 3 ↦
      (v : EuclideanSpace ℝ (Fin 4)) i) h
    simp [fN, mkZeroSumThree, hij] at h'; norm_num at h'
  have hinjM : Function.Injective fM := fun s₁ s₂ h ↦ by
    ext k; refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩ <;> by_contra hnk <;>
      have h' := congrArg (fun v : Euclidean.zeroSumHyperplane 3 ↦
        (v : EuclideanSpace ℝ (Fin 4)) k) h <;>
      simp [fM, mkZeroSumThree, hk, hnk] at h' <;> norm_num at h'
  have hdisjPN : Disjoint oP oN := Finset.disjoint_left.2 fun v hvP hvN ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hvP; obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hvN
    have h' := congrArg (fun w : Euclidean.zeroSumHyperplane 3 ↦
      (w : EuclideanSpace ℝ (Fin 4)) i) hj
    simp [fP, fN, mkZeroSumThree] at h'; split_ifs at h' <;> norm_num at h'
  have hdisjPM : Disjoint (oP ∪ oN) oM := Finset.disjoint_left.2 fun v hvPN hvM ↦ by
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hvM
    rcases Finset.mem_union.1 hvPN with hvP | hvN
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hvP
      have hi' := congrArg (fun w : Euclidean.zeroSumHyperplane 3 ↦
        (w : EuclideanSpace ℝ (Fin 4)) i) hi
      simp [fP, fM, mkZeroSumThree] at hi'; split_ifs at hi' <;> norm_num at hi'
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hvN
      have hi' := congrArg (fun w : Euclidean.zeroSumHyperplane 3 ↦
        (w : EuclideanSpace ℝ (Fin 4)) i) hi
      simp [fN, fM, mkZeroSumThree] at hi'; split_ifs at hi' <;> norm_num at hi'
  have hex : ∀ a b : Fin 4, a ≠ b → ∃ σ : Equiv.Perm (Fin 4), σ a = 0 ∧ σ b = 1 := by decide
  have hunion : rhombicDodecahedronVertices = (oP ∪ oN) ∪ oM := by
    ext v; simp only [mem_rhombicDodecahedronVertices_iff, oP, oN, oM, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨σ, h | h | h⟩
      · refine Or.inl (Or.inl ⟨σ.symm 0, ?_⟩); ext k; rw [h k]; simp only [fP, mkZeroSumThree]
        have hiff : (k = σ.symm 0) ↔ (σ k = 0) :=
          ⟨fun hk ↦ by rw [hk, Equiv.apply_symm_apply],
           fun hk ↦ by rw [← hk, Equiv.symm_apply_apply]⟩
        simp only [hiff]; generalize σ k = j; fin_cases j <;> simp
      · refine Or.inl (Or.inr ⟨σ.symm 0, ?_⟩); ext k; rw [h k]; simp only [fN, mkZeroSumThree]
        have hiff : (k = σ.symm 0) ↔ (σ k = 0) :=
          ⟨fun hk ↦ by rw [hk, Equiv.apply_symm_apply],
           fun hk ↦ by rw [← hk, Equiv.symm_apply_apply]⟩
        simp only [hiff]; generalize σ k = j; fin_cases j <;> simp
      · let s0 : Finset (Fin 4) := {σ.symm 0, σ.symm 1}
        have hs0 : s0 ∈ S2 := Finset.mem_powersetCard.2 ⟨Finset.subset_univ _,
          Finset.card_pair (σ.symm.injective.ne (by decide))⟩
        refine Or.inr ⟨⟨s0, hs0⟩, ?_⟩; ext k; rw [h k]
        simp only [fM, mkZeroSumThree, s0, Finset.mem_insert, Finset.mem_singleton]
        have hiff : (k = σ.symm 0 ∨ k = σ.symm 1) ↔ (σ k = 0 ∨ σ k = 1) :=
          ⟨by rintro (rfl | rfl) <;> simp,
           by rintro (hk | hk) <;> [left; right] <;> rw [← hk, Equiv.symm_apply_apply]⟩
        simp only [hiff]; generalize σ k = j; fin_cases j <;> simp
    · rintro ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨⟨s, hs⟩, rfl⟩)
      · exact ⟨Equiv.swap 0 i, Or.inl fun k ↦ by
          fin_cases i <;> fin_cases k <;> simp [fP, mkZeroSumThree, Equiv.swap_apply_def]⟩
      · exact ⟨Equiv.swap 0 i, Or.inr (Or.inl fun k ↦ by
          fin_cases i <;> fin_cases k <;> simp [fN, mkZeroSumThree, Equiv.swap_apply_def])⟩
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hs).2
        obtain ⟨σ, hσa, hσb⟩ := hex a b hab
        refine ⟨σ, Or.inr (Or.inr fun k ↦ ?_)⟩
        simp only [fM, mkZeroSumThree, Finset.mem_insert, Finset.mem_singleton]
        have hiff : (k = a ∨ k = b) ↔ (σ k = 0 ∨ σ k = 1) :=
          ⟨by rintro (rfl | rfl) <;> simp [hσa, hσb],
           by rintro (hk | hk) <;> [left; right] <;> apply σ.injective <;> simp [hk, hσa, hσb]⟩
        simp only [hiff]; generalize σ k = j; fin_cases j <;> simp
  rw [hunion, Finset.card_union_of_disjoint hdisjPM, Finset.card_union_of_disjoint hdisjPN,
    Finset.card_image_of_injective _ hinjP, Finset.card_image_of_injective _ hinjN,
    Finset.card_image_of_injective _ hinjM, Finset.card_univ, Fintype.card_fin,
    Finset.card_univ, Fintype.card_coe]
  simp only [S2, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide

private lemma ineqSet_four_eq_convexHull_rhombic :
    {x : Euclidean.zeroSumHyperplane 3 | ∀ i j : Fin 4, i ≠ j →
      (x : EuclideanSpace ℝ (Fin 4)) i - (x : EuclideanSpace ℝ (Fin 4)) j ≤ 1 / 3} =
      convexHull ℝ (rhombicDodecahedronVertices : Set (Euclidean.zeroSumHyperplane 3)) := by
  let S : Set (Euclidean.zeroSumHyperplane 3) := {x | ∀ i j : Fin 4, i ≠ j →
    (x : EuclideanSpace ℝ (Fin 4)) i - (x : EuclideanSpace ℝ (Fin 4)) j ≤ 1 / 3}
  let Vset : Set (Euclidean.zeroSumHyperplane 3) := rhombicDodecahedronVertices
  have hS_conv : Convex ℝ S := fun x hx y hy a b ha hb hab i j hij ↦ by
    have hx' := hx i j hij; have hy' := hy i j hij
    simp only [Submodule.coe_add, SetLike.val_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ hS_conv)
  · intro x hx
    have h0_mem : (0 : Euclidean.zeroSumHyperplane 3) ∈ convexHull ℝ Vset := by
      have hp : seedPos ∈ convexHull ℝ Vset := subset_convexHull ℝ Vset
        (Finset.mem_coe.2 (mem_rhombicDodecahedronVertices_iff.2 ⟨1, Or.inl fun _ ↦ rfl⟩))
      have hn : seedNeg ∈ convexHull ℝ Vset := subset_convexHull ℝ Vset
        (Finset.mem_coe.2
          (mem_rhombicDodecahedronVertices_iff.2 ⟨1, Or.inr (Or.inl fun _ ↦ rfl)⟩))
      have hmid := (convex_convexHull ℝ Vset).midpoint_mem hp hn
      have heq : midpoint ℝ seedPos seedNeg = 0 := by
        ext k; fin_cases k <;> simp [midpoint_eq_smul_add, seedPos, seedNeg, mkZeroSumThree] <;>
          norm_num
      rwa [heq] at hmid
    let xFun (k : Fin 4) : ℝ := (x : EuclideanSpace ℝ (Fin 4)) k
    let σ : Equiv.Perm (Fin 4) := Tuple.sort xFun
    have hmono : Monotone (xFun ∘ σ) := Tuple.monotone_sort xFun
    have h01 : xFun (σ 0) ≤ xFun (σ 1) := hmono (by decide)
    have h12 : xFun (σ 1) ≤ xFun (σ 2) := hmono (by decide)
    have h23 : xFun (σ 2) ≤ xFun (σ 3) := hmono (by decide)
    have h30 : xFun (σ 3) - xFun (σ 0) ≤ 1 / 3 := hx (σ 3) (σ 0) (σ.injective.ne (by decide))
    have hsum := Fin.sum_univ_four (f := xFun ∘ σ) ▸
      (Equiv.sum_comp σ xFun).trans (Euclidean.sum_coe_zeroSumHyperplane x)
    let τ₁ := σ.symm.trans (Equiv.swap 0 3)
    let τ₂ := σ.symm.trans ((Equiv.swap 0 2).trans (Equiv.swap 1 3))
    let u₁ := permZeroSumThree τ₁ seedPos; let u₂ := permZeroSumThree τ₂ seedMid
    let u₃ := permZeroSumThree σ.symm seedNeg
    have hu₁ : u₁ ∈ convexHull ℝ Vset := subset_convexHull ℝ Vset
      (Finset.mem_coe.2 (mem_rhombicDodecahedronVertices_iff.2 ⟨τ₁, Or.inl fun _ ↦ rfl⟩))
    have hu₂ : u₂ ∈ convexHull ℝ Vset := subset_convexHull ℝ Vset
      (Finset.mem_coe.2 (mem_rhombicDodecahedronVertices_iff.2 ⟨τ₂, Or.inr (Or.inr fun _ ↦ rfl)⟩))
    have hu₃ : u₃ ∈ convexHull ℝ Vset := subset_convexHull ℝ Vset (Finset.mem_coe.2
      (mem_rhombicDodecahedronVertices_iff.2 ⟨σ.symm, Or.inr (Or.inl fun _ ↦ rfl)⟩))
    let w₁ := 3 * (xFun (σ 3) - xFun (σ 2)); let w₂ := 3 * (xFun (σ 2) - xFun (σ 1))
    let w₃ := 3 * (xFun (σ 1) - xFun (σ 0))
    let wVec : Fin 4 → ℝ := ![1 - (w₁ + w₂ + w₃), w₁, w₂, w₃]
    let pVec : Fin 4 → Euclidean.zeroSumHyperplane 3 := ![0, u₁, u₂, u₃]
    have hcomb := (convex_convexHull ℝ Vset).sum_mem (t := Finset.univ) (w := wVec) (z := pVec)
      (fun k _ ↦ by fin_cases k <;> simp [wVec, w₁, w₂, w₃] <;> linarith)
      (by rw [Fin.sum_univ_four]; simp [wVec]; ring)
      (fun k _ ↦ by fin_cases k <;> simp [pVec, h0_mem, hu₁, hu₂, hu₃])
    have hx_eq : ∑ k : Fin 4, wVec k • pVec k = x := by
      ext r; obtain ⟨k, rfl⟩ := σ.surjective r; rw [Fin.sum_univ_four]
      simp only [wVec, pVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        smul_zero, zero_add, Submodule.coe_add, SetLike.val_smul, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, u₁, u₂, u₃, coe_permZeroSumThree_apply, τ₁, τ₂, Equiv.trans_apply,
        Equiv.symm_apply_apply]
      dsimp only [xFun, Function.comp_apply] at hsum w₁ w₂ w₃
      fin_cases k <;>
        simp [seedPos, seedMid, seedNeg, mkZeroSumThree, Equiv.swap_apply_def, w₁, w₂, w₃,
          xFun] <;>
        linarith
    rwa [hx_eq] at hcomb
  · intro v hv i j _
    rw [Finset.mem_coe, mem_rhombicDodecahedronVertices_iff] at hv
    obtain ⟨σ, h | h | h⟩ := hv <;> rw [h i, h j]
    all_goals generalize σ i = a; generalize σ j = b; fin_cases a <;> fin_cases b <;> norm_num

/-- `prismCrossSection` for `n = 4` is the `convexHull ℝ` of `rhombicDodecahedronVertices`. -/
theorem prismCrossSection_four_eq_convexHull (hF : Fintype.card F = 4)
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) :
    prismCrossSection 4 (by decide) (fourDimAnchor hF a α hα) =
      convexHull ℝ (rhombicDodecahedronVertices : Set (Euclidean.zeroSumHyperplane 3)) :=
  (prismCrossSection_four_eq_ineq hF a α hα).trans ineqSet_four_eq_convexHull_rhombic

/-- Every vertex in `rhombicDodecahedronVertices` is an extreme point of `prismCrossSection`. -/
theorem mem_extremePoints_prismCrossSection_four_of_mem (hF : Fintype.card F = 4)
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤)
    {v : Euclidean.zeroSumHyperplane 3} (hv : v ∈ rhombicDodecahedronVertices) :
    v ∈ Set.extremePoints ℝ (prismCrossSection 4 (by decide) (fourDimAnchor hF a α hα)) := by
  rw [prismCrossSection_four_eq_ineq hF a α hα]
  let S : Set (Euclidean.zeroSumHyperplane 3) := {x | ∀ i j : Fin 4, i ≠ j →
    (x : EuclideanSpace ℝ (Fin 4)) i - (x : EuclideanSpace ℝ (Fin 4)) j ≤ 1 / 3}
  have hS_sub : (rhombicDodecahedronVertices : Set _) ⊆ S := by
    change _ ⊆ {x | _}; rw [ineqSet_four_eq_convexHull_rhombic]; exact subset_convexHull ℝ _
  have hextreme (u : Euclidean.zeroSumHyperplane 3) (hu : u ∈ S)
      (huniq : ∀ x₁ ∈ S, ∀ x₂ ∈ S,
        (x₁ : EuclideanSpace ℝ (Fin 4)) 0 + (x₁ : EuclideanSpace ℝ (Fin 4)) 1 +
          (x₁ : EuclideanSpace ℝ (Fin 4)) 2 + (x₁ : EuclideanSpace ℝ (Fin 4)) 3 = 0 →
        (x₂ : EuclideanSpace ℝ (Fin 4)) 0 + (x₂ : EuclideanSpace ℝ (Fin 4)) 1 +
          (x₂ : EuclideanSpace ℝ (Fin 4)) 2 + (x₂ : EuclideanSpace ℝ (Fin 4)) 3 = 0 →
        ∀ a' b' : ℝ, 0 < a' → 0 < b' → a' + b' = 1 → a' • x₁ + b' • x₂ = u → x₁ = u)
      (σ : Equiv.Perm (Fin 4)) : permZeroSumThree σ u ∈ Set.extremePoints ℝ S := by
    rw [mem_extremePoints_iff_left]
    refine ⟨fun i j hij ↦ hu (σ i) (σ j) (σ.injective.ne hij),
      fun x₁ hx₁ x₂ hx₂ ⟨a', b', ha', hb', hab', htu⟩ ↦ ?_⟩
    let y₁ := permZeroSumThree σ.symm x₁; let y₂ := permZeroSumThree σ.symm x₂
    have hy₁ : y₁ ∈ S := fun i j hij ↦ hx₁ (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij)
    have hy₂ : y₂ ∈ S := fun i j hij ↦ hx₂ (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij)
    have hs1 := Fin.sum_univ_four (f := fun k ↦ (y₁ : EuclideanSpace ℝ (Fin 4)) k) ▸
      Euclidean.sum_coe_zeroSumHyperplane y₁
    have hs2 := Fin.sum_univ_four (f := fun k ↦ (y₂ : EuclideanSpace ℝ (Fin 4)) k) ▸
      Euclidean.sum_coe_zeroSumHyperplane y₂
    have hcomb : a' • y₁ + b' • y₂ = u := by
      ext k; simpa [y₁, y₂] using congrArg
        (fun w : Euclidean.zeroSumHyperplane 3 ↦ (w : EuclideanSpace ℝ (Fin 4)) (σ.symm k)) htu
    have heq := huniq y₁ hy₁ y₂ hy₂ hs1 hs2 a' b' ha' hb' hab' hcomb
    ext k; simpa [y₁] using
      congrArg (fun w : Euclidean.zeroSumHyperplane 3 ↦ (w : EuclideanSpace ℝ (Fin 4)) (σ k)) heq
  rw [mem_rhombicDodecahedronVertices_iff] at hv; obtain ⟨σ, h | h | h⟩ := hv
  · rw [show v = permZeroSumThree σ seedPos by ext k; exact h k]
    refine hextreme seedPos (hS_sub (Finset.mem_coe.2
      (mem_rhombicDodecahedronVertices_iff.2 ⟨1, Or.inl fun _ ↦ rfl⟩)))
      (fun x₁ hx₁ x₂ hx₂ hs1 hs2 a' b' ha' hb' hab' hc ↦ ?_) σ
    have hc0 : a' * (x₁ : EuclideanSpace ℝ (Fin 4)) 0 +
        b' * (x₂ : EuclideanSpace ℝ (Fin 4)) 0 = 1 / 4 := by
      simpa [seedPos, mkZeroSumThree] using
        congrArg (fun w : Euclidean.zeroSumHyperplane 3 ↦ (w : EuclideanSpace ℝ (Fin 4)) 0) hc
    have : (x₁ : EuclideanSpace ℝ (Fin 4)) 0 = 1 / 4 := by
      nlinarith [hx₁ 0 1 (by decide), hx₁ 0 2 (by decide), hx₁ 0 3 (by decide),
        hx₂ 0 1 (by decide), hx₂ 0 2 (by decide), hx₂ 0 3 (by decide)]
    ext k; fin_cases k <;> simp [seedPos, mkZeroSumThree] <;>
      linarith [hx₁ 0 1 (by decide), hx₁ 0 2 (by decide), hx₁ 0 3 (by decide)]
  · rw [show v = permZeroSumThree σ seedNeg by ext k; exact h k]
    refine hextreme seedNeg (hS_sub (Finset.mem_coe.2
      (mem_rhombicDodecahedronVertices_iff.2 ⟨1, Or.inr (Or.inl fun _ ↦ rfl)⟩)))
      (fun x₁ hx₁ x₂ hx₂ hs1 hs2 a' b' ha' hb' hab' hc ↦ ?_) σ
    have hc0 : a' * (x₁ : EuclideanSpace ℝ (Fin 4)) 0 +
        b' * (x₂ : EuclideanSpace ℝ (Fin 4)) 0 = -1 / 4 := by
      simpa [seedNeg, mkZeroSumThree] using
        congrArg (fun w : Euclidean.zeroSumHyperplane 3 ↦ (w : EuclideanSpace ℝ (Fin 4)) 0) hc
    have : (x₁ : EuclideanSpace ℝ (Fin 4)) 0 = -1 / 4 := by
      nlinarith [hx₁ 1 0 (by decide), hx₁ 2 0 (by decide), hx₁ 3 0 (by decide),
        hx₂ 1 0 (by decide), hx₂ 2 0 (by decide), hx₂ 3 0 (by decide)]
    ext k; fin_cases k <;> simp [seedNeg, mkZeroSumThree] <;>
      linarith [hx₁ 1 0 (by decide), hx₁ 2 0 (by decide), hx₁ 3 0 (by decide)]
  · rw [show v = permZeroSumThree σ seedMid by ext k; exact h k]
    refine hextreme seedMid (hS_sub (Finset.mem_coe.2
      (mem_rhombicDodecahedronVertices_iff.2 ⟨1, Or.inr (Or.inr fun _ ↦ rfl)⟩)))
      (fun x₁ hx₁ x₂ hx₂ hs1 hs2 a' b' ha' hb' hab' hc ↦ ?_) σ
    have hc0 : a' * (x₁ : EuclideanSpace ℝ (Fin 4)) 0 +
        b' * (x₂ : EuclideanSpace ℝ (Fin 4)) 0 = 1 / 6 := by
      simpa [seedMid, mkZeroSumThree] using
        congrArg (fun w : Euclidean.zeroSumHyperplane 3 ↦ (w : EuclideanSpace ℝ (Fin 4)) 0) hc
    have hc1 : a' * (x₁ : EuclideanSpace ℝ (Fin 4)) 1 +
        b' * (x₂ : EuclideanSpace ℝ (Fin 4)) 1 = 1 / 6 := by
      simpa [seedMid, mkZeroSumThree] using
        congrArg (fun w : Euclidean.zeroSumHyperplane 3 ↦ (w : EuclideanSpace ℝ (Fin 4)) 1) hc
    have : (x₁ : EuclideanSpace ℝ (Fin 4)) 0 + (x₁ : EuclideanSpace ℝ (Fin 4)) 1 = 1 / 3 := by
      nlinarith [hx₁ 0 2 (by decide), hx₁ 0 3 (by decide),
        hx₁ 1 2 (by decide), hx₁ 1 3 (by decide), hx₂ 0 2 (by decide), hx₂ 0 3 (by decide),
        hx₂ 1 2 (by decide), hx₂ 1 3 (by decide)]
    ext k; fin_cases k <;> simp [seedMid, mkZeroSumThree] <;>
      linarith [hx₁ 0 2 (by decide), hx₁ 0 3 (by decide),
        hx₁ 1 2 (by decide), hx₁ 1 3 (by decide)]

/-- The extreme points of `prismCrossSection` for `n = 4` are `rhombicDodecahedronVertices`. -/
theorem extremePoints_prismCrossSection_four_eq (hF : Fintype.card F = 4)
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) :
    Set.extremePoints ℝ (prismCrossSection 4 (by decide) (fourDimAnchor hF a α hα)) =
      (rhombicDodecahedronVertices : Set (Euclidean.zeroSumHyperplane 3)) := by
  refine Set.Subset.antisymm ?_ fun v hv ↦
    mem_extremePoints_prismCrossSection_four_of_mem hF a α hα (Finset.mem_coe.1 hv)
  rw [prismCrossSection_four_eq_convexHull hF a α hα]; exact extremePoints_convexHull_subset

/-- The `3`-dimensional volume of the rhombic dodecahedron cross-section equals `2 / 27`. -/
theorem volume_prismCrossSection_four_eq (hF : Fintype.card F = 4) (a : Fin (Fintype.card F) ≃ F)
    (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) :
    volume.real (prismCrossSection 4 (by decide) (fourDimAnchor hF a α hα)) = 2 / 27 := by
  rw [prismCrossSection_four_eq_smul_voronoiCell hF a α hα,
    volume_smul_voronoiCell_rootLatticeA 3 (by norm_num),
    show ((3 : ℕ) : ℝ) + 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Evaluating `(n + 1) √n λ(V)` at `n = 4` for `fourDimAnchor` yields `20 / 27`. -/
theorem coverageFormula_prismCrossSection_four_eq (hF : Fintype.card F = 4)
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) :
    ((4 : ℝ) + 1) * Real.sqrt 4 *
      volume.real (prismCrossSection 4 (by decide) (fourDimAnchor hF a α hα)) = 20 / 27 := by
  rw [volume_prismCrossSection_four_eq hF a α hα,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Direct cross-section volume `2 / 27` for `primePowerAnchor` when `Fintype.card F = 4`. -/
theorem volume_prismCrossSection_primePowerAnchor_of_card_four (hF : Fintype.card F = 4)
    (hn : 2 ≤ Fintype.card F) (a : Fin (Fintype.card F) ≃ F) (α : Fˣ)
    (hα : Subgroup.zpowers α = ⊤) :
    volume.real (prismCrossSection (Fintype.card F) hn (primePowerAnchor a α hα)) = 2 / 27 := by
  have heq : ∀ (m : ℕ) (hm : 2 ≤ m) (hnm : Fintype.card F = m)
      (v : Fin (m + 1) → Euclidean.zeroSumHyperplane m),
      (∀ i j, (primePowerAnchor a α hα i : EuclideanSpace ℝ (Fin (Fintype.card F + 1))) j =
        (v (i.cast (congrArg (· + 1) hnm)) : EuclideanSpace ℝ (Fin (m + 1)))
          (j.cast (congrArg (· + 1) hnm))) →
      volume.real (prismCrossSection (Fintype.card F) hn (primePowerAnchor a α hα)) =
        volume.real (prismCrossSection m hm v) := by
    intro m hm hnm v huv; subst hnm
    rw [show primePowerAnchor a α hα = v by ext i j; exact huv i j]
  rw [heq 4 (by decide) hF (fourDimAnchor hF a α hα)
    (fun i j ↦ by simp [coe_primePowerAnchor_apply])]
  exact volume_prismCrossSection_four_eq hF a α hα

/-- Direct coverage formula `20 / 27` for `primePowerAnchor` when `Fintype.card F = 4`. -/
theorem coverageFormula_primePowerAnchor_of_card_four (hF : Fintype.card F = 4)
    (hn : 2 ≤ Fintype.card F) (a : Fin (Fintype.card F) ≃ F) (α : Fˣ)
    (hα : Subgroup.zpowers α = ⊤) :
    ((Fintype.card F : ℝ) + 1) * Real.sqrt (Fintype.card F) *
      volume.real (prismCrossSection (Fintype.card F) hn (primePowerAnchor a α hα)) =
      20 / 27 := by
  rw [volume_prismCrossSection_primePowerAnchor_of_card_four hF hn a α hα, hF,
    show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Cardinality `4` of `GaloisField 2 2` under `Fintype.ofFinite`. -/
theorem card_galoisField_two_two :
    @Fintype.card (GaloisField 2 2) (Fintype.ofFinite (GaloisField 2 2)) = 4 := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  rw [← Nat.card_eq_fintype_card]; simpa using GaloisField.card 2 2 (by decide)

/-- Concrete optimal four-dimensional anchor family in `H_4` over `GaloisField 2 2`. -/
noncomputable def galoisFourAnchor : Fin 5 → Euclidean.zeroSumHyperplane 4 :=
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  let _ : DecidableEq (GaloisField 2 2) := Classical.decEq _
  let a : Fin (Fintype.card (GaloisField 2 2)) ≃ GaloisField 2 2 :=
    (Fintype.equivFin (GaloisField 2 2)).symm
  let hgen := IsCyclic.exists_generator (α := (GaloisField 2 2)ˣ)
  fourDimAnchor card_galoisField_two_two a (Classical.choose hgen)
    (eq_top_iff.2 fun x _ ↦ Classical.choose_spec hgen x)

/-- Definitional unfolding of `galoisFourAnchor`. -/
theorem galoisFourAnchor_def :
    ∃ (inst : Fintype (GaloisField 2 2)) (dec : DecidableEq (GaloisField 2 2))
      (hF : @Fintype.card (GaloisField 2 2) inst = 4)
      (a : Fin (@Fintype.card (GaloisField 2 2) inst) ≃ GaloisField 2 2)
      (α : (GaloisField 2 2)ˣ) (hα : Subgroup.zpowers α = ⊤),
      galoisFourAnchor = @fourDimAnchor (GaloisField 2 2) _ inst dec hF a α hα := by
  let inst : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  let dec : DecidableEq (GaloisField 2 2) := Classical.decEq _
  let hgen := IsCyclic.exists_generator (α := (GaloisField 2 2)ˣ)
  exact ⟨inst, dec, card_galoisField_two_two, @Equiv.symm _ _ (@Fintype.equivFin _ inst),
    Classical.choose hgen, eq_top_iff.2 fun x _ ↦ Classical.choose_spec hgen x, rfl⟩

/-- Concrete rhombic-dodecahedron cross-section, extreme-point, volume `2 / 27`, and coverage
`20 / 27` bundle for `galoisFourAnchor` over `GaloisField 2 2`. -/
theorem galoisFourAnchor_rhombicDodecahedron :
    prismCrossSection 4 (by decide) galoisFourAnchor =
      convexHull ℝ (rhombicDodecahedronVertices : Set (Euclidean.zeroSumHyperplane 3)) ∧
    Set.extremePoints ℝ (prismCrossSection 4 (by decide) galoisFourAnchor) =
      (rhombicDodecahedronVertices : Set (Euclidean.zeroSumHyperplane 3)) ∧
    volume.real (prismCrossSection 4 (by decide) galoisFourAnchor) = 2 / 27 ∧
    ((4 : ℝ) + 1) * Real.sqrt 4 *
      volume.real (prismCrossSection 4 (by decide) galoisFourAnchor) = 20 / 27 := by
  obtain ⟨inst, dec, hF, a, α, hα, heq⟩ := galoisFourAnchor_def
  rw [heq]
  exact ⟨@prismCrossSection_four_eq_convexHull _ _ inst dec hF a α hα,
    @extremePoints_prismCrossSection_four_eq _ _ inst dec hF a α hα,
    @volume_prismCrossSection_four_eq _ _ inst dec hF a α hα,
    @coverageFormula_prismCrossSection_four_eq _ _ inst dec hF a α hα⟩

end RhombicDodecahedron

end Papers.arxiv_2408_07112

end
